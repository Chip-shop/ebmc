/*******************************************************************\

Module: Verilog Register-Transfer Level Representation

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "verilog_rtl.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/expr_iterator.h>
#include <util/expr_util.h>
#include <util/mathematical_types.h>
#include <util/namespace.h>
#include <util/replace_expr.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/string2int.h>
#include <util/symbol_table.h>
#include <util/symbol_table_base.h>
#include <util/union_find.h>

#include <ebmc/ebmc_error.h>
#include <temporal-logic/temporal_logic.h>

#include "aval_bval_encoding.h"
#include "expr2verilog.h"
#include "sva_expr.h"
#include "verilog_bits.h"
#include "verilog_constant_folding.h"
#include "verilog_expr.h"
#include "verilog_frontend_attrs.h"
#include "verilog_initializer.h"
#include "verilog_layout.h"
#include "verilog_lowering.h"
#include "verilog_simplifier.h"
#include "verilog_tristate.h"
#include "verilog_typecheck_base.h"
#include "verilog_typecheck_expr.h"
#include "verilog_types.h"

#include <algorithm>
#include <functional>
#include <limits>
#include <optional>
#include <ostream>
#include <set>
#include <unordered_map>
#include <unordered_set>

/*******************************************************************\

   Class: verilog_rtl_buildert

 Purpose: Constructs the RTL representation of a module from the
          type-checked module items, before synthesis.

\*******************************************************************/

class verilog_rtl_buildert : public verilog_typecheck_baset
{
public:
  verilog_rtl_buildert(
    verilog_standardt _standard,
    const symbol_table_baset &_symbol_table,
    symbol_table_baset &_auxiliary_symbol_table,
    const namespacet &_ns,
    const irep_idt &_module,
    message_handlert &_message_handler,
    verilog_semanticst _semantics = {})
    : verilog_typecheck_baset(_standard, _ns, _message_handler),
      semantics(_semantics),
      module(_module),
      symbol_table(_symbol_table),
      message_handler(_message_handler),
      auxiliary_symbol_table(_auxiliary_symbol_table)
  {
    if(semantics.multi_clock)
      rtl.events = std::make_unique<verilog_rtlt::event_plant>();
  }

  void typecheck() override
  {
  }

  // throws errort on error
  verilog_rtlt
  build(
    verilog_undriven_modet,
    const verilog_undriven_reportert &,
    const verilog_undriven_overridest &);

  /// The RTL properties of module-level property items that are added at
  /// the end of the given type-checked module instance. Throws errort.
  std::vector<verilog_rtl_propertyt> build_appended_properties(
    const symbolt &module_symbol,
    const std::vector<verilog_assert_assume_cover_module_itemt> &);

protected:
  const verilog_semanticst semantics;
  const irep_idt module;
  const symbol_table_baset &symbol_table;
  message_handlert &message_handler;
  verilog_rtlt rtl;

  /// The symbols of the auxiliary wires introduced by bind_value.
  /// The namespace \ref ns includes this table.
  symbol_table_baset &auxiliary_symbol_table;

  /// Procedural code can make the expression for a variable grow
  /// exponentially in the number of statements, e.g., a conditional
  /// increment 'if(c) n++;' in an unrolled loop yields c ? n+1 : n,
  /// which refers to the previous value of n twice, and a write with a
  /// non-constant index refers to the previous value of the array both
  /// as the array that is updated and as the element that is modified.
  /// The expression is shared in memory, but many passes, here and in
  /// the engines, traverse it as a tree. Hence a value whose tree has
  /// more than this many nodes is bound to an auxiliary wire, which is
  /// defined by the value; later expressions refer to the wire.
  static constexpr std::size_t auxiliary_wire_threshold = 1000;
  /// the same for the operands of an operator on x/z, which occur many times
  static constexpr std::size_t auxiliary_plane_threshold = 48;

  /// Bind large procedural values in always constructs and in functions
  /// called from module-level properties.
  bool bind_values = false;
  /// Bind the operands of large values without x/z, see known_value.
  bool bind_known_values = false;
  bool combinational = false;

  /// the auxiliary wires, per value, to share a wire between the
  /// identical values that are merged in the maps of a state
  std::unordered_map<exprt, symbol_exprt, irep_hash> auxiliary_wires;

  /// Returns a symbol of an auxiliary wire for the given value of the
  /// given identifier if the value is large, and the value otherwise.
  exprt
  bind_value(exprt value, const irep_idt &identifier, bool sample = false);

  /// binds large value or unknown planes of a four-state value
  std::function<exprt(exprt)>
  bind_plane(const irep_idt &identifier, bool known = false);

  // Each expansion needs its own property, guard and event owner.
  std::map<irep_idt, unsigned> check_instances;

  /// the context in which properties are recorded
  verilog_rtl_propertyt::contextt property_context =
    verilog_rtl_propertyt::contextt::MODULE_LEVEL;

  /// the default disable iff condition, per module or generate block
  std::optional<exprt> default_disable_iff;

  using kindt = verilog_rtl_definitiont::kindt;

  /// the state while processing the statements of one always construct
  class statet
  {
  public:
    /// values assigned so far, per identifier and slice
    using slice_valuest = std::map<verilog_rtl_slicet, exprt>;
    using value_mapt = std::map<irep_idt, slice_valuest>;

    /// values assigned so far, by blocking and non-blocking assignments
    value_mapt values;

    /// values assigned by blocking assignments;
    /// these are substituted into subsequent right-hand sides
    value_mapt blocking_values;

    // Branches of a process append to the same queue in execution order.
    struct scheduledt
    {
      exprt lhs, rhs, guard;
    };
    std::vector<scheduledt> *scheduled = nullptr;

    // While sampling a procedural concurrent assertion, disable iff
    // still uses the live procedural bindings.
    statet *unsampled = nullptr;

    /// the path condition; 'false' is pushed by break, continue
    /// and return statements to mark the rest of the path dead
    exprt::operandst guard;
  };

  /// An lvalue, decomposed into its base symbol and the slice selected.
  ///
  /// The slice gives the bits of \ref symbol that the lvalue denotes,
  /// as zero-based indices into the bit-level representation of the
  /// symbol's type (see \ref verilog_rtl_slicet for the layout). The
  /// symbol's type is expected to have a bit width, i.e.,
  /// verilog_bits_opt() returns a value; for types without one (e.g.,
  /// real or string) the only slice that is produced is {0, 0},
  /// which denotes the entire value.
  ///
  /// The slice is not required to lie within the width of the symbol:
  /// bit and part selects with constant but out-of-range indices yield
  /// slices that extend below bit 0 or beyond the most significant bit.
  /// The caller (assign_to) clips such slices to the symbol's
  /// width before recording them, following 1800-2017 11.5.1.
  /// Slices that are stored in \ref statet or in the resulting
  /// \ref verilog_rtlt are always within the width of the symbol.
  class lhst
  {
  public:
    symbol_exprt symbol;
    verilog_rtl_slicet slice;

    lhst(symbol_exprt _symbol, verilog_rtl_slicet _slice)
      : symbol(std::move(_symbol)), slice(std::move(_slice))
    {
    }
  };

  // module items
  void build_module(const symbolt &module_symbol);
  void build_module_item(const verilog_module_itemt &);
  void build_always(const verilog_always_baset &);
  void build_reset_values(const verilog_statementt &, statet &);
  void check_feedback_and_lower_events();
  std::vector<std::pair<verilog_initialt, std::optional<exprt>>>
    initial_processes;
  void build_initial(const verilog_initialt &, statet::value_mapt &);
  // Reads from the common declaration image, excluding blocking forwards.
  std::set<irep_idt> *initial_reads = nullptr;
  void build_continuous_assign(const verilog_continuous_assignt &);
  void build_module_item_decl(const verilog_declt &);
  void build_property(const verilog_assert_assume_cover_module_itemt &);
  void build_instances(const verilog_instt &);
  void build_gate_instances(const verilog_inst_builtint &);

  enum class net_assignment_kindt
  {
    DEFINITION,
    CONSTRAINT,
    INPUT_PORT,
    OUTPUT_PORT
  };

  struct pending_drivert
  {
    verilog_rtlt::drivert drive;
    source_locationt location;
    std::optional<exprt> constraint_lhs;
    net_assignment_kindt kind = net_assignment_kindt::DEFINITION;
  };
  std::map<irep_idt, std::vector<pending_drivert>> net_drivers;
  /// Connections that drive a part of a word through a constraint
  std::map<irep_idt, std::vector<verilog_rtlt::drivert>> partial_connections;
  std::set<irep_idt> declared_nets;
  using net_bitt = verilog_rtlt::net_bitt;
  struct net_bit_hasht
  {
    std::size_t operator()(const net_bitt &bit) const
    {
      return std::hash<irep_idt>{}(bit.first) ^
             std::hash<std::size_t>{}(bit.second);
    }
  };
  union_find<net_bitt, net_bit_hasht> inout_bits;
  bool collapse_port(
    const symbol_exprt &port,
    const exprt &actual,
    const source_locationt &);
  void connect_inout(
    const symbol_exprt &port,
    const exprt &actual,
    std::size_t &port_offset,
    const source_locationt &);
  void net_assignment(
    const exprt &,
    exprt,
    const source_locationt &,
    net_assignment_kindt = net_assignment_kindt::DEFINITION);
  exprt net_value(const exprt &target, exprt value);
  verilog_rtlt::undriven_mapt find_undriven(bool only_reads);
  void collapse_inout_drivers();
  void substitute_net_slices(const irep_idt &, std::vector<pending_drivert> &);
  void finish_net_drivers();

  // module instantiation
  void build_port_connections(
    const verilog_instt::instancet &,
    const symbolt &module_symbol);
  void build_port_connection(
    const module_typet::portt &,
    const exprt &value,
    const irep_idt &instance_identifier,
    const source_locationt &);
  static exprt port_connection_conversion(exprt src, const typet &dest_type);
  /// The pairs of identifiers that a connection equates, and that denote
  /// the same variable: a member of the interface instantiated under a
  /// port and the corresponding member of the bound interface instance,
  /// or a ref port and its actual (1800-2017 23.2.2.3). A write on either
  /// side is visible on the other, so the side without a driver of its
  /// own must follow the driven side rather than hold its value.
  std::vector<std::pair<irep_idt, irep_idt>> interface_port_connections;

  /// Marks the members equated by a connection that have no driver of
  /// their own, but are equated to a driven member, as forced. This is
  /// done once the entire module hierarchy has been built, since the
  /// driver may be in any module.
  void force_interface_port_connections();

  /// per-loop state for break and continue statements
  class loop_framet
  {
  public:
    std::vector<statet> break_states, continue_states;
    loop_framet *parent = nullptr;
    irep_idt named_block;
    bool escaped = false;
  };

  /// per-task/function state for return statements
  class tf_framet
  {
  public:
    std::vector<statet> return_states;
    std::optional<symbol_exprt> return_value;
    // locals without a lifetime are automatic (1800-2017 6.21)
    bool automatic = false;
  };

  /// The frames of the enclosing loop and of the enclosing task or
  /// function, if any. Passed down the statement recursion; break,
  /// continue and return statements record their state in the
  /// respective frame.
  class framest
  {
  public:
    loop_framet *loop = nullptr;
    tf_framet *tf = nullptr;
  };

  // statements
  void build_process(const verilog_statementt &, statet &);
  void capture_indices(exprt &, statet &);
  void build_statement(const verilog_statementt &, statet &, const framest &);
  void build_assign(const verilog_assignt &, statet &, bool blocking);
  void build_compound_assign(const verilog_assignt &, statet &, irep_idt op_id);
  void
  build_case(const verilog_case_statement_baset &, statet &, const framest &);
  void build_for(const verilog_fort &, statet &, const framest &);
  void build_function_call(
    const verilog_function_callt &,
    statet &,
    const framest &);
  void build_if(const verilog_ift &, statet &, const framest &);
  template <typename Then, typename Else>
  void build_branches(const exprt &, statet &, Then, Else);
  void build_incdec(const verilog_statementt &, statet &);

  /// record an assert, assume or cover statement as a property;
  /// the optional label stems from an enclosing labeled statement
  void build_check(
    const verilog_assert_assume_cover_statementt &,
    const irep_idt &label,
    statet &);

  /// assign the given (already substituted) rhs to the given lvalue
  void assign_to(
    const exprt &lhs,
    exprt rhs,
    statet &,
    bool blocking,
    bool continuous = false);

  /// record the assignment of the given value to the given slice
  /// of the given symbol, maintaining the invariants of the state.
  void record_assignment(
    const symbol_exprt &,
    const verilog_rtl_slicet &,
    exprt value,
    statet &,
    bool blocking);

  /// prefixes of identifiers that are local to a function or task;
  /// these are not part of the RTL representation
  std::set<std::string> cycle_local_prefixes;

  bool is_cycle_local(const irep_idt &identifier) const
  {
    for(auto &prefix : cycle_local_prefixes)
      if(identifier.starts_with(prefix))
        return true;
    return false;
  }

  /// the property kind of the given assert, assume or cover
  /// statement or module item, or {} for other ids
  static std::optional<verilog_rtl_propertyt::kindt>
  property_kind(const irep_idt &id)
  {
    using kindt = verilog_rtl_propertyt::kindt;

    if(
      id == ID_verilog_immediate_assert || id == ID_verilog_assert_property ||
      id == ID_verilog_smv_assert)
    {
      return kindt::ASSERT;
    }
    else if(
      id == ID_verilog_immediate_assume || id == ID_verilog_assume_property ||
      id == ID_verilog_restrict_property || id == ID_verilog_smv_assume)
    {
      return kindt::ASSUME;
    }
    else if(
      id == ID_verilog_immediate_cover || id == ID_verilog_cover_property ||
      id == ID_verilog_cover_sequence)
    {
      return kindt::COVER;
    }
    else
      return {};
  }

  /// Record that the given lvalue is forced to a value,
  /// e.g. by a port connection; forced variables become wires.
  /// Identifiers inside the given instance are not affected, since
  /// the instance has already been processed.
  void record_forced(const exprt &lhs, const irep_idt &instance_identifier)
  {
    if(lhs.id() == ID_symbol)
    {
      auto &identifier = to_symbol_expr(lhs).identifier();
      if(!identifier.starts_with(id2string(instance_identifier) + '.'))
        rtl.forced.insert(identifier);
    }
    else if(lhs.id() == ID_concatenation)
    {
      for(auto &op : lhs.operands())
        record_forced(op, instance_identifier);
    }
    else if(lhs.id() == ID_typecast)
      record_forced(to_typecast_expr(lhs).op(), instance_identifier);
    else if(
      lhs.id() == ID_verilog_bit_select ||
      lhs.id() == ID_verilog_non_indexed_part_select ||
      lhs.id() == ID_verilog_indexed_part_select_plus ||
      lhs.id() == ID_verilog_indexed_part_select_minus || lhs.id() == ID_member)
    {
      record_forced(to_multi_ary_expr(lhs).op0(), instance_identifier);
    }
  }

  /// record a declared variable; unassigned variables hold
  /// their value
  void record_variable(const irep_idt &identifier)
  {
    if(is_cycle_local(identifier))
      return;

    const symbolt *symbol;
    if(ns.lookup(identifier, symbol))
      return;

    if(
      !symbol->is_lvalue && !symbol->is_macro &&
      (semantics.four_state || is_tristate_net_type(symbol->type)))
      declared_nets.insert(identifier);

    if(symbol->is_lvalue && !symbol->is_macro)
    {
      rtl.variables.insert(identifier);
    }
  }

  /// is the given statement an assertion or a similar check?
  static bool is_check(const irep_idt &id)
  {
    return property_kind(id).has_value();
  }

  /// does the given statement consist of checks only,
  /// i.e., is free of side effects on the state?
  static bool is_check_only(const verilog_statementt &);

  /// the bits of a constant pattern as a string of
  /// '0', '1', 'x', 'z', '?' characters, most significant first,
  /// or {} if the pattern is not constant
  static std::optional<std::string> pattern_bits(const exprt &);

  /// the constant value of a supply0 or supply1 net
  exprt supply_value(const irep_idt &decl_class, const typet &);

  /// is the given pattern bit a wildcard, given the kind of
  /// case statement?
  static bool is_wildcard_bit(const irep_idt &case_type, char bit);

  /// the condition under which the case operand matches the
  /// given pattern
  exprt case_comparison(
    const irep_idt &case_type,
    const exprt &case_operand,
    const exprt &pattern,
    bool lost_unknowns);

  /// the condition under which the case operand matches one of the
  /// patterns of a case item
  exprt case_values(
    const irep_idt &case_type,
    const exprt &values,
    const exprt &case_operand,
    statet &);

  void merge(
    const exprt &cond,
    const statet &then_state,
    const statet &else_state,
    statet &dest);

  /// is the path condition of the given state unsatisfiable, i.e.,
  /// has the path been terminated by break, continue or return?
  static bool is_dead(const statet &);

  /// The part of the path condition of the given state beyond the
  /// first \p base_size conjuncts, as a single expression.
  /// Yields 'false' if the path is dead.
  static exprt relative_guard(const statet &, std::size_t base_size);

  /// Sets the path condition of \p dest to the disjunction of the path
  /// conditions of the given states. All given states must have path
  /// conditions that extend \p base_guard.
  void merge_guards(
    const exprt::operandst &base_guard,
    const std::vector<const statet *> &states,
    statet &dest);

  /// the slice values recorded for the given identifier,
  /// or an empty map if none are recorded
  static const statet::slice_valuest &
  slice_values_of(const statet::value_mapt &, const irep_idt &);

  /// is any part of the given fragment assigned in the given map?
  static bool covers(const statet::slice_valuest &, const verilog_rtl_slicet &);

  /// merge the values assigned in the two branches
  void merge_maps(
    const exprt &cond,
    const statet::value_mapt &then_map,
    const statet::value_mapt &else_map,
    statet::value_mapt &dest_map);

  /// merge the slice values assigned to one identifier
  /// in the two branches
  void merge_slices(
    const exprt &cond,
    const statet::slice_valuest &then_map,
    const statet::slice_valuest &else_map,
    const symbol_exprt &,
    statet::slice_valuest &dest_map);

  /// Decompose an lvalue into its base symbol and the slice selected.
  /// Returns {} if the lvalue does not correspond to a constant slice.
  std::optional<lhst> decompose_lhs(const exprt &lhs, statet &);

  /// evaluates an index expression to a constant, if possible
  using index_functiont =
    std::function<std::optional<mp_integer>(const exprt &)>;

  /// decompose a select expression into the symbol and the slice
  /// selected, using the given function to evaluate indices
  std::optional<lhst> decompose(const exprt &, const index_functiont &);

  /// The slices of the given identifier that the given expression reads.
  /// Selects with constant indices yield the bits they read; any other
  /// read of the identifier, including one that cannot be resolved,
  /// yields the whole slice given. Given \p auxiliary_visited, the reads
  /// in the definitions of the auxiliary wires that the expression reads
  /// are included, as if the definitions were written in place; the set
  /// holds the auxiliary wires that have been visited.
  void collect_reads(
    const exprt &,
    const irep_idt &,
    const verilog_rtl_slicet &whole,
    std::vector<verilog_rtl_slicet> &dest,
    std::set<irep_idt> *auxiliary_visited = nullptr);
  void collect_reads(
    const exprt &,
    const irep_idt &,
    const verilog_rtl_slicet &whole,
    std::vector<verilog_rtl_slicet> &dest,
    std::set<irep_idt> *auxiliary_visited,
    std::unordered_set<const void *> &visited);

  /// mark the wire slices that depend on themselves
  void mark_self_dependent_wires();

  /// an lvalue lowered to an assignment of a whole symbol
  class loweredt
  {
  public:
    symbol_exprt symbol;
    exprt value;

    loweredt(symbol_exprt _symbol, exprt _value)
      : symbol(std::move(_symbol)), value(std::move(_value))
    {
    }
  };

  /// Rewrite the assignment lhs = rhs into an equivalent assignment
  /// to a whole symbol, using with-expressions. Used for lvalues that
  /// do not correspond to a constant slice, e.g., array elements with
  /// a non-constant index. The \p blocking flag selects which
  /// values are visible as the old value in the with-expressions
  /// (see read_lhs).
  loweredt lower_lhs(const exprt &lhs, exprt rhs, statet &, bool blocking);

  /// the current value of the given lvalue-shaped expression,
  /// composing the values recorded in the given state. For a blocking
  /// assignment only the blocking-assignment values are visible
  /// (1800-2017 4.9.3, 10.4.2); for a non-blocking assignment the
  /// values recorded so far (including earlier non-blocking updates in
  /// the same block) are used, since the result becomes the committed
  /// next-state value.
  exprt read_lhs(exprt, statet &, bool blocking);

  /// the LSB offset and the width of the given member
  /// of a struct or union type
  std::pair<mp_integer, mp_integer> member_slice(
    const typet &compound,
    const irep_idt &component_name,
    const source_locationt &);

  /// evaluate the given expression to a constant, using the
  /// blocking-assignment values in the given state
  std::optional<mp_integer> constant_index(const exprt &, statet &);

  /// constant-fold the given index expression, without substitution
  std::optional<mp_integer> constant_index(const exprt &) const;

  /// constant-fold system function calls such as $bits
  exprt fold_system_functions(exprt) const;
  /// The memo holds the result for each node visited, with the node to keep
  /// it alive.
  using fold_memot = std::unordered_map<const void *, std::pair<exprt, exprt>>;
  exprt fold_system_functions(exprt, fold_memot &) const;

  /// Folds the system functions in the given expression, and then
  /// simplifies it, when the simplifier supports its types. The result is
  /// a constant of the Verilog type of the expression if the expression
  /// folds to a constant, and the given expression otherwise. Unless
  /// \p thorough is set, an expression that refers to a variable or net
  /// is not simplified; this saves the lowering of the right-hand sides of
  /// assignments, which are rarely constants.
  exprt fold_and_simplify(const exprt &, bool thorough = false) const;

  /// the results of fold_and_simplify, for both values of 'thorough'
  mutable std::unordered_map<exprt, exprt, irep_hash> fold_cache[2];

  /// the current value of the given slice of the given symbol
  exprt slice_of(const symbol_exprt &, const verilog_rtl_slicet &);

  /// given the value of slice \p from, extract the value of the
  /// sub-slice \p sub
  exprt extract_range(
    const exprt &value,
    const verilog_rtl_slicet &from,
    const verilog_rtl_slicet &sub);

  /// record the value of a slice, splitting any previously recorded
  /// overlapping slices
  void
  write_slice(statet::slice_valuest &, const verilog_rtl_slicet &, exprt value);

  /// the value of the given fragment as recorded in the given map,
  /// or the current value of the fragment if not recorded
  exprt fragment_value(
    const statet::slice_valuest &,
    const verilog_rtl_slicet &fragment,
    const symbol_exprt &);

  /// apply the blocking-assignment values to the given rvalue,
  /// and expand function calls
  exprt substitute(exprt, statet &);

  /// Gives the x/z bits of a value that a sampled value function or a bit
  /// select reads fresh unconstrained values, as if the value had been stored.
  exprt sample_read_unknowns(exprt);

  /// a fresh unconstrained value
  exprt unknown_value(const typet &type)
  {
    return nondet_symbol_exprt{
      id2string(module) + "::read_x" + std::to_string(read_unknowns++), type};
  }

  /// The four-state value of an operand that is tested for x/z. Any bit that
  /// comes from two-valued storage may have been x or z, by free choice.
  exprt restore_unknowns(exprt);
  bool reads_lost_unknown(const exprt &) const;
  void keep_exact_nets();

  /// The four-state bits of a value, with its lost x/z restored
  exprt restored_vector(const exprt &);

  /// Substitute an operator that tests its operands for x/z.
  exprt substitute_unknown_test(exprt, statet &);

  /// The state in which sampled values are read: static variables are
  /// sampled before the process runs, automatic ones have their value.
  statet sampled_state(statet &) const;

  /// The value before the first clock tick (1800-2017 16.5.1, 16.9.3)
  exprt default_sampled_value(exprt);
  exprt declared_value(const symbol_exprt &);
  exprt substitute_sampled_value(function_call_exprt, statet &);

  /// the declarations, with the initializer or nil
  std::map<irep_idt, exprt> declarations;
  void collect_declarations(const symbolt &module_symbol);
  /// the values for initializers that are not constant
  std::map<irep_idt, exprt> undecided_defaults;
  /// the clock ticks that precede the evaluation of the subproperty
  mp_integer preceding_ticks = 0;

  /// The comparisons of casez and casex, and the values compared. A stored
  /// x/z in either is a wildcard, but storage has lost it.
  struct stored_wildcardt
  {
    irep_idt case_type;
    exprt operand, pattern;
  };
  std::vector<stored_wildcardt> stored_wildcards;
  std::unordered_map<exprt, exprt, irep_hash> wildcard_choices;
  std::unordered_map<exprt, exprt, irep_hash> restored_unknowns;
  /// the free choices of restore_unknowns, and the value each is for
  std::map<irep_idt, exprt> unknown_choices;
  /// the variables that are assigned z, or a value that may have one
  std::set<irep_idt> released_variables;

  /// \p match, or a match once the stored wildcards are ignored
  exprt match_stored_wildcards(
    const irep_idt &case_type,
    const exprt &case_operand,
    const exprt &pattern,
    exprt match);
  enum class unknown_sourcest
  {
    RELEASED, // z only
    INTERNAL, // x/z, with the primary inputs driven
    ALL
  };
  std::set<irep_idt> may_hold_unknown(unknown_sourcest);
  void drop_unneeded_choices();

  /// $test$plusargs and $value$plusargs
  exprt plusargs(const function_call_exprt &, statet &);

  /// A free value that a query of the command line gives in every cycle
  /// (1800-2017 21.6). The same query always has the same value.
  exprt plusarg_choice(const exprt &query, const typet &);
  std::map<std::pair<exprt, typet>, symbol_exprt> plusarg_choices;

  /// inline a function call in an rvalue
  exprt expand_function_call(const function_call_exprt &, statet &);

  /// Assigns the actuals of a function or task call to its input
  /// parameters. All actuals are evaluated in the caller's bindings
  /// before any parameter is assigned.
  void assign_input_parameters(
    const code_typet::parameterst &,
    const exprt::operandst &actuals,
    statet &);

  /// The bindings of the parameters and locals of a function or task,
  /// saved while a nested call of the same function or task is
  /// expanded, and restored afterwards.
  struct saved_bindingst
  {
    statet::value_mapt values, blocking_values;
  };

  /// save the bindings of the symbols with the given prefix
  static saved_bindingst
  save_bindings(const statet &, const std::string &prefix);

  /// restore the bindings of the symbols with the given prefix
  static void
  restore_bindings(statet &, const std::string &prefix, saved_bindingst);

  /// the value of the given symbol composed from the given
  /// slice values
  exprt composed_value(const statet::slice_valuest &, const symbol_exprt &);

  /// the value of the given slice of the given symbol, composed from
  /// the given slice values; fragments that are not recorded hold the
  /// current value of the symbol
  exprt sub_slice_value(
    const statet::slice_valuest &,
    const verilog_rtl_slicet &,
    const symbol_exprt &);

  // Dynamic, whole-word nonblocking writes made by this clocked process.
  std::map<irep_idt, exprt> process_word_updates;
  struct ram_portt
  {
    exprt clock, enable, address;
  };
  std::map<irep_idt, ram_portt> first_ram_ports;
  bool
  commit_ram_port(const irep_idt &, const exprt &value, const exprt &clock);
  /// The x/z bits of a value that is stored in a slice of a variable, or of
  /// an element of it, of the given type: fresh unconstrained values for
  /// four-state bits, and 0 for two-state bits.
  exprt sample_committed_unknowns(
    const irep_idt &identifier,
    const typet &,
    const verilog_rtl_slicet &,
    const exprt &value);
  std::size_t committed_unknowns = 0;
  // Automatic variables are captured when a procedural assertion executes.
  std::set<irep_idt> automatic_variables;

  // fresh values of automatic variables without an initializer
  std::size_t automatic_unknowns = 0;
  std::size_t read_unknowns = 0;
  std::optional<exprt>
  automatic_default(const typet &, const irep_idt &identifier);
  void initialize_automatic_locals(const symbolt &, statet &, const framest &);

  void commit(
    const statet &,
    kindt,
    const source_locationt &,
    const exprt *clock = nullptr,
    bool sample_unknowns = false);

  /// The width of the entire identifier as a slice. Types without
  /// a fixed number of bits, e.g. chandles, are treated as a single
  /// slice; they are always assigned as a whole.
  verilog_rtl_slicet whole_slice(const exprt &symbol)
  {
    auto bits_opt = verilog_bits_opt(symbol.type());
    if(bits_opt.has_value())
      return verilog_rtl_slicet{0, *bits_opt - 1};
    else
      return verilog_rtl_slicet{0, 0};
  }
};

/*******************************************************************\

Function: verilog_rtl_buildert::fold_system_functions

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::fold_system_functions(exprt expr) const
{
  fold_memot memo;
  return fold_system_functions(std::move(expr), memo);
}

exprt verilog_rtl_buildert::fold_system_functions(exprt expr, fold_memot &memo)
  const
{
  // A mutable operands() access detaches a shared expression.
  for(std::size_t i = 0; i < std::as_const(expr).operands().size(); ++i)
  {
    const exprt op = std::as_const(expr).operands()[i];
    auto entry = memo.find(&op.read());
    if(entry == memo.end())
      entry =
        memo
          .emplace(
            &op.read(), std::make_pair(op, fold_system_functions(op, memo)))
          .first;
    const auto &folded = entry->second.second;
    if(&folded.read() != &op.read())
      expr.operands()[i] = folded;
  }

  if(expr.id() == ID_function_call)
  {
    auto &call = to_function_call_expr(expr);

    if(call.is_system_function_call() && !is_undecided_isunknown(call))
    {
      verilog_typecheck_exprt verilog_typecheck_expr(
        standard, false, ns, message_handler);

      try
      {
        auto result =
          verilog_typecheck_expr.elaborate_constant_system_function_call(call);
        if(result.is_constant())
          return result;
      }
      catch(verilog_typecheck_exprt::errort &)
      {
        // not constant; leave as is
      }
    }
  }

  return expr;
}

/*******************************************************************\

Function: verilog_rtl_buildert::fold_and_simplify

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::fold_and_simplify(const exprt &expr, bool thorough)
  const
{
  // The legacy folder interprets storage as binary before lowering.
  if(semantics.four_state)
    return expr;

  // Constants and symbols cannot be folded any further.
  if(expr.is_constant() || expr.id() == ID_symbol)
    return expr;

  // The same expression, e.g. an index, is folded many times.
  auto &cache = fold_cache[thorough ? 1 : 0];
  auto cache_it = cache.find(expr);
  if(cache_it != cache.end())
    return cache_it->second;

  auto folded = fold_system_functions(expr);

  // Elaboration-time constants have been substituted; an expression that
  // still refers to a variable or net is a constant only in degenerate
  // cases, e.g. x & 0. This does not hold for the free value of an invalid
  // read, which is one arm of a conditional.
  auto has_symbol = [](const exprt &expr) -> bool
  {
    std::unordered_set<const void *> visited;
    std::vector<const exprt *> pending{&expr};
    while(!pending.empty())
    {
      const exprt &e = *pending.back();
      pending.pop_back();
      if(!visited.insert(&e.read()).second)
        continue;
      if(e.id() == ID_symbol)
        return true;
      for(const auto &op : e.operands())
        pending.push_back(&op);
    }
    return false;
  };

  exprt result;

  if(!thorough && has_symbol(folded))
    result = std::move(folded);
  else
  {
    // The expression is not lowered yet. verilog_constant_folding lowers
    // it, simplifies it, and lifts a constant result back to the Verilog
    // type. A result that is not constant is lowered, and is not used,
    // since the RTL construction works on Verilog expressions.
    auto simplified = verilog_constant_folding(folded, ns);

    if(simplified.is_constant())
      result = std::move(simplified);
    else
      result = std::move(folded);
  }

  cache.emplace(expr, result);

  return result;
}

/*******************************************************************\

Function: tree_size_exceeds

  Inputs:

 Outputs:

 Purpose: Does the given expression, written out as a tree, have
          more than the given number of nodes? A shared subexpression
          counts once per occurrence. The cost is linear in the number
          of distinct nodes.

\*******************************************************************/

static bool tree_size_exceeds(const exprt &expr, std::size_t limit)
{
  // the size of the tree below each distinct node, saturated at limit+1
  std::unordered_map<const void *, std::size_t> sizes;

  std::function<std::size_t(const exprt &)> size =
    [&](const exprt &e) -> std::size_t
  {
    auto entry = sizes.find(&e.read());
    if(entry != sizes.end())
      return entry->second;

    std::size_t result = 1;
    for(auto &op : e.operands())
    {
      result += size(op);
      if(result > limit)
      {
        result = limit + 1;
        break;
      }
    }

    sizes.emplace(&e.read(), result);
    return result;
  };

  return size(expr) > limit;
}

/// Each operand occurs several times in the four-state encoding of an
/// operator, so that a small nested expression can have a huge encoding.
static bool four_state_size_exceeds(const exprt &expr, std::size_t limit)
{
  // Constants must stay visible to loop bounds and other folding.
  if(!tree_size_exceeds(expr, 8) || !has_subexpr(expr, ID_symbol))
    return false;
  try
  {
    return tree_size_exceeds(verilog_four_state_lowering(expr), limit);
  }
  catch(const ebmc_errort &)
  {
    return false; // reported when the expression is lowered for good
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::bind_value

  Inputs:

 Outputs:

 Purpose: See the declaration. The auxiliary wire is combinational: it
          is defined by the value in every state, and the value is a
          function of the values of the current state, as are all
          values of procedural assignments.

\*******************************************************************/

/// Whether \p type has four-state bits, also when they are stored
/// two-valued (see make_two_valued).
static bool has_four_state_bits(const typet &type)
{
  if(is_four_state_vector(type))
    return true;
  if(type.id() == ID_struct || type.id() == ID_union)
  {
    for(const auto &component : to_struct_union_type(type).components())
      if(has_four_state_bits(component.type()))
        return true;
  }
  if(type.id() == ID_array)
    return has_four_state_bits(to_array_type(type).element_type());
  return false;
}

/// Whether \p type is or contains a real (real, shortreal, realtime).
static bool has_real(const typet &type)
{
  if(
    type.id() == ID_verilog_real || type.id() == ID_verilog_shortreal ||
    type.id() == ID_verilog_realtime || type.id() == ID_floatbv)
  {
    return true;
  }
  if(type.id() == ID_struct)
  {
    for(const auto &component : to_struct_type(type).components())
      if(has_real(component.type()))
        return true;
    return false;
  }
  if(type.id() == ID_array)
    return has_real(to_array_type(type).element_type());
  return false;
}

/// Whether \p type has two-state bits.
static bool has_two_state_bits(const typet &type)
{
  if(type.id() == ID_struct)
  {
    for(const auto &component : to_struct_type(type).components())
      if(has_two_state_bits(component.type()))
        return true;
    return false;
  }
  if(type.id() == ID_array)
    return has_two_state_bits(to_array_type(type).element_type());
  return (type.id() == ID_unsignedbv || type.id() == ID_signedbv ||
          type.id() == ID_bool) &&
         !is_four_state_vector(type);
}

/// The default of an automatic variable without an initializer
/// (1800-2017 6.8): x for four-state bits, i.e., a fresh unconstrained
/// value, as an x written to a four-state variable (see
/// sample_committed_unknowns); 0 for two-state bits; none for other types.
/// Structs are defaulted memberwise. An array with four-state elements is
/// one fresh value; one whose elements mix two-state and four-state bits
/// has none here (a single fresh array would lose the two-state zeros).
std::optional<exprt> verilog_rtl_buildert::automatic_default(
  const typet &type,
  const irep_idt &identifier)
{
  if(semantics.four_state)
    return verilog_default_initializer(type, true);
  if(type.id() == ID_struct && !type.get_bool(ID_packed))
  {
    exprt::operandst members;
    for(const auto &component : to_struct_type(type).components())
    {
      auto member = automatic_default(component.type(), identifier);
      if(!member.has_value())
        return {};
      members.push_back(std::move(*member));
    }
    return struct_exprt{std::move(members), type};
  }
  if(
    type.id() == ID_array && has_four_state_bits(type) &&
    has_two_state_bits(type))
  {
    return {};
  }
  if(has_four_state_bits(type))
  {
    return nondet_symbol_exprt{
      id2string(identifier) + "::automatic_x" +
        std::to_string(automatic_unknowns++),
      type};
  }
  return verilog_default_initializer(type);
}

/// Initialize the automatic locals of a function or task on each call
/// (1800-2017 6.21): those declared automatic, and those without a lifetime
/// in an automatic function or task. Static locals are left alone. The
/// formals keep the values bound from the arguments, also where an
/// old-style declaration redeclares them (13.3).
void verilog_rtl_buildert::initialize_automatic_locals(
  const symbolt &symbol,
  statet &state,
  const framest &frames)
{
  std::set<irep_idt> formals;
  for(const auto &parameter : to_code_type(symbol.type).parameters())
    formals.insert(parameter.get_identifier());
  for(const auto &local : symbol.value.find(ID_verilog_declarations).get_sub())
  {
    if(local.id() != ID_decl)
      continue; // e.g., localparam, let, import
    verilog_declt decl = to_verilog_decl(local);
    const auto decl_class = decl.get_class();
    const auto lifetime = decl.find(ID_verilog_lifetime).id();
    if(
      decl_class == ID_input || decl_class == ID_output ||
      decl_class == ID_output_register || decl_class == ID_inout ||
      decl_class == ID_verilog_ref || decl_class == ID_verilog_no_direction ||
      lifetime == ID_static ||
      (lifetime != ID_automatic && !frames.tf->automatic))
    {
      continue;
    }
    auto &declarators = decl.declarators();
    declarators.erase(
      std::remove_if(
        declarators.begin(),
        declarators.end(),
        [this, &formals](const verilog_declaratort &declarator)
        {
          const symbolt *port;
          return formals.count(declarator.identifier()) != 0 ||
                 (!ns.lookup(declarator.identifier(), port) &&
                  (port->is_input || port->is_output));
        }),
      declarators.end());
    if(!declarators.empty())
      build_statement(to_verilog_statement(decl), state, frames);
  }
}

/// The value with 0 instead of x/z, e.g., for a two-state variable, or for a
/// condition, where x/z does not count as true (1800-2017 6.11.2, 12.4)
static exprt known_value(
  const exprt &value,
  const namespacet &ns,
  const std::function<exprt(exprt)> &bind = {})
{
  if(!has_unknown_literal(value))
    return value;
  return verilog_sample_drive(
    value,
    [](const typet &type) { return from_integer(0, type); },
    ns,
    bind);
}

/// Has x/z in a variable or function result that \p e reads? The type of
/// these is two-valued, and does not tell the lowering about the x/z.
static bool reads_unknown(const exprt &e)
{
  return has_subexpr(
    e,
    [](const exprt &op)
    {
      return op.id() == ID_typecast && !is_four_valued(op) &&
             has_unknown_literal(to_typecast_expr(op).op());
    });
}

/// Is the given condition known to be \p value? This keeps the operands of
/// long conditions apart, and does not repeat them.
static exprt known_test(exprt condition, bool value, const namespacet &ns)
{
  while(condition.id() == ID_typecast &&
        verilog_bits_opt(condition.operands()[0].type()) == mp_integer{1})
    condition = exprt{to_typecast_expr(condition).op()};
  if(condition.id() == ID_not)
    return known_test(to_not_expr(condition).op(), !value, ns);
  if(condition.id() == ID_and || condition.id() == ID_or)
  {
    const bool all = (condition.id() == ID_and) == value;
    for(auto &op : condition.operands())
      op = known_test(op, value, ns);
    return all ? conjunction(condition.operands())
               : disjunction(condition.operands());
  }
  condition = typecast_exprt::conditional_cast(condition, bool_typet{});
  return known_value(
    value ? std::move(condition) : not_exprt{std::move(condition)}, ns);
}

/// A property that reads x/z: these are not true (1800-2017 16.6).
static exprt known_property(exprt property, const namespacet &ns)
{
  if(!reads_unknown(property))
    return property;
  if(
    !has_temporal_operator(property) &&
    verilog_bits_opt(property.type()).has_value())
    return property.type().id() == ID_bool ? known_test(property, true, ns)
                                           : known_value(property, ns);
  for(auto &op : property.operands())
    op = known_property(std::move(op), ns);
  return property;
}

std::function<exprt(exprt)>
verilog_rtl_buildert::bind_plane(const irep_idt &identifier, bool known)
{
  if(!bind_values && !(known && bind_known_values))
    return {};
  return [this, identifier](exprt plane) -> exprt
  {
    if(!tree_size_exceeds(plane, auxiliary_plane_threshold))
      return plane;
    const unsignedbv_typet word{to_bv_type(plane.type()).get_width()};
    const typecast_exprt value{plane, word};
    auto bound = bind_value(value, identifier, true);
    return bound == value ? plane
                          : typecast_exprt{std::move(bound), plane.type()};
  };
}

exprt verilog_rtl_buildert::bind_value(
  exprt value,
  const irep_idt &identifier,
  bool sample)
{
  if(
    (!bind_values && !sample) || value.id() == ID_symbol ||
    value.is_constant() ||
    (semantics.four_state && !sample && !::is_four_valued(value) &&
     !(value.type().id() == ID_array &&
       ::is_four_valued(to_array_type(value.type()).element_type()))))
    return value;

  if(
    !sample && !tree_size_exceeds(value, auxiliary_wire_threshold) &&
    !(semantics.four_state &&
      four_state_size_exceeds(value, auxiliary_wire_threshold)))
    return value;

  // A wire would hide the two-state view from later blocking reads.
  if(skip_typecast(value).find("#zero_x_value").is_not_nil())
    return value;

  // Keep explicit x/z visible until the value is committed, see
  // sample_committed_unknowns: bind the data and the unknown bits separately.
  // A four-state auxiliary wire carries both planes through every read.
  if(!semantics.four_state && has_unknown_literal(value))
  {
    if(!verilog_bits_opt(value.type()).has_value())
      return value;
    exprt encoded = verilog_four_state_value(value, ns, bind_plane(identifier));
    encoded.set("#unknown_bits", true);
    return typecast_exprt{std::move(encoded), value.type()};
  }

  // A module wire has one value per cycle. A local assertion variable
  // can have a different value for each overlapping sequence match.
  std::unordered_set<exprt, irep_hash> visited;
  std::vector<const exprt *> pending{&value};
  while(!pending.empty())
  {
    const exprt &op = *pending.back();
    pending.pop_back();
    if(op.id() == ID_sva_local)
      return value;
    if(visited.insert(op).second)
      for(const auto &sub : op.operands())
        pending.push_back(&sub);
  }

  auto existing = auxiliary_wires.find(value);
  if(existing != auxiliary_wires.end())
  {
    // Ordinary irep equality ignores declared ranges and direction.
    if(semantics.four_state && !existing->first.full_eq(value))
      return value;
    return existing->second;
  }

  // types without a fixed number of bits are not bound
  auto bits_opt = verilog_bits_opt(value.type());
  if(!bits_opt.has_value() || *bits_opt < 1)
    return value;

  const symbolt &variable = ns.lookup(identifier);
  const auto suffix = "value" + std::to_string(auxiliary_wires.size() + 1);

  symbolt symbol{
    id2string(variable.name) + "::" + suffix, value.type(), variable.mode};
  symbol.base_name = id2string(variable.base_name) + "::" + suffix;
  symbol.pretty_name = id2string(variable.display_name()) + "::" + suffix;
  symbol.module = variable.module;
  symbol.location = variable.location;
  symbol.is_auxiliary = true;
  symbol.is_lvalue = false;
  symbol.is_state_var = false;

  auto symbol_expr = symbol.symbol_expr();

  if(auxiliary_symbol_table.add(symbol))
  {
    throw errort().with_location(variable.location)
      << "auxiliary wire `" << symbol.name << "' exists already";
  }

  rtl.auxiliary_wires.insert(symbol.name);
  rtl.identifier_map[symbol.name].emplace(
    verilog_rtl_slicet{0, *bits_opt - 1},
    verilog_rtl_definitiont{kindt::WIRE, value, variable.location});

  auxiliary_wires.emplace(std::move(value), symbol_expr);

  return std::move(symbol_expr);
}

/*******************************************************************\

Function: verilog_rtl_buildert::constant_index

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<mp_integer>
verilog_rtl_buildert::constant_index(const exprt &expr, statet &state)
{
  // In persistent mode Slang marks checked static coordinates as
  // integers. Keep runtime selectors intact for one evaluation below.
  if(semantics.four_state && expr.type().id() != ID_integer)
  {
    // A binary loop counter can become constant after unrolling. A
    // run-time or X/Z index must still go through the guarded store.
    if(
      (expr.type().id() == ID_signedbv || expr.type().id() == ID_unsignedbv) &&
      !has_subexpr(expr, ID_function_call) &&
      !has_subexpr(
        expr,
        [&](const exprt &e)
        {
          return e.id() == ID_symbol &&
                 !automatic_variables.count(e.get(ID_identifier)) &&
                 !ns.lookup(e.get(ID_identifier)).is_macro;
        }))
      return numeric_cast<mp_integer>(simplify_expr(
        verilog_four_state_lowering(substitute(expr, state)), ns));
    return {};
  }
  return constant_index(substitute(expr, state));
}

std::optional<mp_integer>
verilog_rtl_buildert::constant_index(const exprt &expr) const
{
  return numeric_cast<mp_integer>(fold_and_simplify(expr, true));
}

/*******************************************************************\

Function: verilog_rtl_buildert::member_slice

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::pair<mp_integer, mp_integer> verilog_rtl_buildert::member_slice(
  const typet &compound,
  const irep_idt &component_name,
  const source_locationt &source_location)
{
  if(compound.id() != ID_struct && compound.id() != ID_union)
  {
    throw errort().with_location(source_location)
      << "member select on unexpected type `" << compound.id() << "'";
  }

  auto range_opt = verilog_member_bit_range(compound, component_name);

  if(!range_opt.has_value())
  {
    throw errort().with_location(source_location)
      << "member `" << component_name << "' not found";
  }

  return {range_opt->lower, range_opt->width()};
}

/*******************************************************************\

Function: verilog_rtl_buildert::decompose_lhs

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<verilog_rtl_buildert::lhst>
verilog_rtl_buildert::decompose_lhs(const exprt &lhs, statet &state)
{
  // Retain typed array stores for state updates. A combinational bank
  // of four-state words can keep its static lanes separate until commit.
  if(semantics.four_state)
  {
    const exprt *base = &lhs;
    while(!base->operands().empty())
    {
      base = &base->operands().front();
      if(
        base->type().id() == ID_array && combinational &&
        ::is_four_valued(to_array_type(base->type()).element_type()))
        continue;
      if(base->type().id() == ID_array || base->type().id() == ID_struct)
        return {};
    }
  }
  return decompose(
    lhs,
    [this, &state](const exprt &expr) { return constant_index(expr, state); });
}

/// The bit slice, relative to \p lower, of the elements from..to (declared
/// indices) of the packed array \p src. This follows the layout of the
/// read side (to_bitvector/from_bitvector in verilog_lowering.cpp).
static verilog_rtl_slicet packed_array_slice(
  const exprt &src,
  const mp_integer &lower,
  const mp_integer &from,
  const mp_integer &to,
  const source_locationt &source_location)
{
  auto &array_type = to_verilog_array_type(src.type());
  auto element_width = verilog_bits(array_type.element_type());
  auto size = array_type.size_int();
  auto offset = array_type.offset();

  if(from - offset < 0 || to - offset >= size)
  {
    throw verilog_typecheck_baset::errort().with_location(source_location)
      << "array index out of range";
  }

  auto slice_lower =
    lower + verilog_packed_array_lower_bit(array_type, from, to);

  auto slice_width = (to - from + 1) * element_width;

  return verilog_rtl_slicet{slice_lower, slice_lower + slice_width - 1};
}

/*******************************************************************\

Function: verilog_rtl_buildert::decompose

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<verilog_rtl_buildert::lhst>
verilog_rtl_buildert::decompose(const exprt &lhs, const index_functiont &index)
{
  if(lhs.id() == ID_symbol)
  {
    auto &symbol_expr = to_symbol_expr(lhs);
    return lhst{symbol_expr, whole_slice(symbol_expr)};
  }
  else if(
    lhs.id() == ID_extractbits && semantics.four_state &&
    lhs.operands().front().id() == ID_symbol)
  {
    const auto low = index(lhs.operands().back());
    if(!low)
      return {};
    return lhst{
      to_symbol_expr(lhs.operands().front()),
      {*low, *low + verilog_bits(lhs) - 1}};
  }
  else if(lhs.id() == ID_verilog_bit_select)
  {
    auto &bit_select = to_verilog_bit_select_expr(lhs);
    auto &src = bit_select.src();

    auto index_opt = index(bit_select.index());

    if(!index_opt.has_value())
      return {};

    auto sub_opt = decompose(src, index);

    if(!sub_opt.has_value())
      return {};

    if(src.type().id() == ID_array)
    {
      // a bit select on an array selects an element
      auto &array_type = to_verilog_array_type(src.type());
      auto element_width = get_width(array_type.element_type());

      // A nested out-of-range select cannot spill into a sibling. It is
      // a slice outside of the symbol, as for the select of a symbol.
      if(
        src.id() != ID_symbol &&
        (*index_opt < array_type.offset() ||
         *index_opt >= array_type.offset() + array_type.size_int()))
        return lhst{
          sub_opt->symbol, verilog_rtl_slicet{-element_width, mp_integer{-1}}};

      // The bit-level layout is defined in verilog_layout.h.
      //
      // Per 1800-2017 7.4.6, writing to an array with an invalid index
      // shall perform no operation. The out-of-range element maps to a
      // bit slice that lies entirely outside the symbol; assign_to
      // clips it to nothing (11.5.1), making the write a silent no-op.
      mp_integer lower;

      if(array_type.is_unpacked())
      {
        lower = sub_opt->slice.lower +
                verilog_unpacked_array_element_index(array_type, *index_opt) *
                  element_width;
      }
      else
      {
        lower = sub_opt->slice.lower + verilog_packed_array_lower_bit(
                                         array_type, *index_opt, *index_opt);
      }

      return lhst{
        sub_opt->symbol, verilog_rtl_slicet{lower, lower + element_width - 1}};
    }
    else
    {
      // The bit-level layout is defined in verilog_layout.h.
      auto range = verilog_vector_bit_range(
        verilog_bits(src.type()),
        to_verilog_vector_type(src.type()).offset(),
        src.type().get_bool(ID_C_increasing),
        *index_opt,
        *index_opt);

      // A nested out-of-range select cannot spill into a sibling.
      if(
        src.id() != ID_symbol &&
        (range.lower < 0 || range.lower >= verilog_bits(src.type())))
        return {};

      auto bit = sub_opt->slice.lower + range.lower;

      return lhst{sub_opt->symbol, verilog_rtl_slicet{bit, bit}};
    }
  }
  else if(lhs.id() == ID_verilog_non_indexed_part_select)
  {
    auto &part_select = to_verilog_non_indexed_part_select_expr(lhs);
    auto &src = part_select.src();

    // A non-indexed part-select on an unpacked array selects a range of
    // ELEMENTS (1800-2017 7.4.3). An unpacked array is not stored as a
    // contiguous bit slice of its symbol, so it cannot be decomposed into
    // a bit slice; defer to lower_lhs, which rewrites the slice write into
    // element-wise with-expressions.
    if(
      src.type().id() == ID_array &&
      src.type().get(ID_C_verilog_type) == ID_verilog_unpacked_array)
    {
      return {};
    }

    auto from_opt = index(part_select.lsb());
    auto to_opt = index(part_select.msb());

    if(!from_opt.has_value() || !to_opt.has_value())
      return {};

    auto sub_opt = decompose(src, index);

    if(!sub_opt.has_value())
      return {};

    auto from = *from_opt, to = *to_opt;

    if(from > to)
      std::swap(from, to);

    auto offset = mp_integer{src.type().get_int(ID_C_offset)};
    auto lower = sub_opt->slice.lower;
    if(
      src.id() != ID_symbol && src.type().id() != ID_array &&
      (from < offset || to >= offset + get_width(src.type())))
      return {};

    // A non-indexed part-select on a packed array selects a range of
    // ELEMENTS, not bits (1800-2017 7.4.5/7.4.6, 11.5.1). Map the selected
    // element range to a contiguous bit slice, following the same layout as
    // the read side (to_bitvector/from_bitvector in verilog_lowering.cpp)
    // and the single-element case above.
    if(
      src.type().id() == ID_array &&
      src.type().get(ID_C_verilog_type) == ID_verilog_packed_array)
    {
      return lhst{
        sub_opt->symbol,
        packed_array_slice(src, lower, from, to, lhs.source_location())};
    }

    auto range = verilog_vector_bit_range(
      get_width(src.type()),
      offset,
      src.type().get_bool(ID_C_increasing),
      from,
      to);

    return lhst{
      sub_opt->symbol,
      verilog_rtl_slicet{lower + range.lower, lower + range.upper}};
  }
  else if(
    lhs.id() == ID_verilog_indexed_part_select_plus ||
    lhs.id() == ID_verilog_indexed_part_select_minus)
  {
    auto &part_select = to_verilog_indexed_part_select_plus_or_minus_expr(lhs);
    auto &src = part_select.src();

    // An indexed part-select on an unpacked array selects a range of
    // ELEMENTS (1800-2017 7.4.6); defer to lower_lhs, as for the
    // non-indexed case above.
    if(
      src.type().id() == ID_array &&
      src.type().get(ID_C_verilog_type) == ID_verilog_unpacked_array)
    {
      return {};
    }

    auto index_opt = index(part_select.index());
    auto width_opt = index(part_select.width());

    if(!index_opt.has_value() || !width_opt.has_value())
      return {};

    auto sub_opt = decompose(src, index);

    if(!sub_opt.has_value())
      return {};

    mp_integer lo, hi;

    if(lhs.id() == ID_verilog_indexed_part_select_plus)
    {
      lo = *index_opt;
      hi = *index_opt + *width_opt - 1;
    }
    else // ID_verilog_indexed_part_select_minus
    {
      lo = *index_opt - *width_opt + 1;
      hi = *index_opt;
    }

    auto offset = mp_integer{src.type().get_int(ID_C_offset)};
    auto lower = sub_opt->slice.lower;
    if(
      src.id() != ID_symbol && src.type().id() != ID_array &&
      (lo < offset || hi >= offset + get_width(src.type())))
      return {};

    // An indexed part-select on a packed array selects a range of
    // ELEMENTS (1800-2017 7.4.6, 11.5.1), as for the non-indexed case.
    if(
      src.type().id() == ID_array &&
      src.type().get(ID_C_verilog_type) == ID_verilog_packed_array)
    {
      return lhst{
        sub_opt->symbol,
        packed_array_slice(src, lower, lo, hi, lhs.source_location())};
    }

    auto range = verilog_vector_bit_range(
      get_width(src.type()),
      offset,
      src.type().get_bool(ID_C_increasing),
      lo,
      hi);

    return lhst{
      sub_opt->symbol,
      verilog_rtl_slicet{lower + range.lower, lower + range.upper}};
  }
  else if(lhs.id() == ID_member)
  {
    auto &member_expr = to_member_expr(lhs);
    auto &compound = member_expr.struct_op();

    // Aggregate-typed members are assigned via with-expressions,
    // since their values cannot be reinterpreted by a typecast.
    // Packed aggregates, however, have a well-defined contiguous bit
    // layout (1800-2017 7.2.1), so they can be decomposed into a bit
    // slice and need not fall back to with-expressions.
    auto is_packed_aggregate = [](const typet &type)
    {
      if(type.id() == ID_struct || type.id() == ID_union)
        return type.get_bool(ID_packed);
      else if(type.id() == ID_array)
        return type.get(ID_C_verilog_type) == ID_verilog_packed_array;
      else
        return false;
    };

    if(
      (lhs.type().id() == ID_array || lhs.type().id() == ID_struct ||
       lhs.type().id() == ID_union) &&
      !is_packed_aggregate(lhs.type()))
    {
      return {};
    }

    auto sub_opt = decompose(compound, index);

    if(!sub_opt.has_value())
      return {};

    auto offset_width = member_slice(
      compound.type(), member_expr.get_component_name(), lhs.source_location());

    auto lower = sub_opt->slice.lower + offset_width.first;

    return lhst{
      sub_opt->symbol,
      verilog_rtl_slicet{lower, lower + offset_width.second - 1}};
  }
  else if(lhs.id() == ID_typecast)
  {
    // assumed to be a reinterpret cast; the bit positions are unchanged
    return decompose(to_typecast_expr(lhs).op(), index);
  }
  else
    return {};
}

/*******************************************************************\

Function: verilog_rtl_buildert::read_lhs

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::read_lhs(exprt expr, statet &state, bool blocking)
{
  if(expr.id() == ID_symbol)
  {
    auto &symbol_expr = to_symbol_expr(expr);

    // Compose the value from all recorded slices, taking any
    // unrecorded fragments from the current state. Using
    // fragment_value on the whole symbol would drop all partial
    // slices whenever no single recorded slice covers the whole
    // symbol, losing earlier partial assignments.
    //
    // A blocking assignment only sees the values written by earlier
    // blocking assignments (non-blocking updates are not visible to
    // the block yet, 1800-2017 4.9.3, 10.4.2). A non-blocking
    // assignment's with-expression becomes the committed next-state
    // value, so it uses the values recorded so far, which include
    // earlier non-blocking updates in the same block.
    const auto &value_map = blocking ? state.blocking_values : state.values;

    return composed_value(
      slice_values_of(value_map, symbol_expr.identifier()), symbol_expr);
  }

  // an lvalue-shaped expression: the first operand is the base
  auto &operands = expr.operands();

  PRECONDITION(!operands.empty());

  operands.front() = read_lhs(operands.front(), state, blocking);

  for(std::size_t i = 1; i < operands.size(); i++)
    operands[i] = substitute(operands[i], state);

  return expr;
}

/*******************************************************************\

Function: verilog_rtl_buildert::lower_lhs

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

/// An array update a WITH [i:=v] with a single index, as built below.
static const with_exprt *single_array_update(const exprt &value)
{
  if(
    value.id() != ID_with || value.operands().size() != 3 ||
    !value.get(ID_statement).empty() || value.type().id() != ID_array)
    return nullptr;
  return &to_with_expr(value);
}

/// The element at internal index \p index of \p array. An element that was
/// just written at the same index is taken directly.
static exprt array_element(const exprt &array, const exprt &index)
{
  if(const auto *update = single_array_update(array))
    if(update->where() == index)
      return update->new_value();
  return index_exprt{array, index, to_array_type(array.type()).element_type()};
}

/// \p array WITH [index:=value]. An earlier update of the same index is
/// overwritten, so it is dropped: (a WITH [i:=v1]) WITH [i:=v2] is
/// a WITH [i:=v2]. Successive writes to one element, e.g. the byte and bit
/// writes of a memory word at a runtime address, then remain a single
/// update of the array, and only the element value grows.
static exprt update_array_element(exprt array, exprt index, exprt value)
{
  if(const auto *update = single_array_update(array))
    if(update->where() == index)
      array = update->old();
  return with_exprt{std::move(array), std::move(index), std::move(value)};
}

verilog_rtl_buildert::loweredt verilog_rtl_buildert::lower_lhs(
  const exprt &lhs,
  exprt rhs,
  statet &state,
  bool blocking)
{
  if(lhs.id() == ID_symbol)
  {
    return loweredt{to_symbol_expr(lhs), std::move(rhs)};
  }
  if(
    !semantics.four_state && has_unknown_literal(rhs) &&
    (lhs.id() == ID_member || lhs.operands().front().type().id() == ID_array))
  {
    // The update of an element or a member does not keep x/z.
    const exprt *base = &lhs;
    while(base->id() != ID_symbol)
      base = &base->operands().front();
    if(const auto width = verilog_bits_opt(lhs.type()))
      rhs = sample_committed_unknowns(
        to_symbol_expr(*base).get_identifier(),
        lhs.type(),
        {0, *width - 1},
        rhs);
  }
  if(
    semantics.four_state && (lhs.id() == ID_verilog_bit_select ||
                             lhs.id() == ID_verilog_non_indexed_part_select ||
                             lhs.id() == ID_verilog_indexed_part_select_plus ||
                             lhs.id() == ID_verilog_indexed_part_select_minus))
  {
    // Keep the declared coordinate until both planes are available.
    // A fixed slice inside a dynamic element starts at its numeric low.
    const auto &src = lhs.operands().front();
    const bool fixed = lhs.id() == ID_verilog_non_indexed_part_select;
    auto index = substitute(lhs.operands()[fixed ? 2 : 1], state);
    auto update = with_exprt{
      read_lhs(src, state, blocking), std::move(index), std::move(rhs)};
    update.set(
      ID_statement, fixed ? ID_verilog_indexed_part_select_plus : lhs.id());
    update.type() = src.type();
    return lower_lhs(src, std::move(update), state, blocking);
  }
  else if(lhs.id() == ID_verilog_bit_select)
  {
    // an array element or a bit of a vector; turn
    //   a[i]=e
    // into
    //   a = a WITH [i:=e]
    auto &bit_select = to_verilog_bit_select_expr(lhs);
    auto &src = bit_select.src();

    auto old_value = read_lhs(src, state, blocking);
    auto index = substitute(bit_select.index(), state);

    // 1800-2017 7.4.6 and 11.5.1: an out-of-range write is a no-op
    std::optional<exprt> in_range;

    // The with-expression uses the internal index, whereas the Verilog
    // index follows the declared range. Map the Verilog index to the
    // internal index, mirroring the read side (verilog_lowering.cpp).
    if(src.type().id() == ID_array)
    {
      auto &array_type = to_verilog_array_type(src.type());
      auto index_type = array_type.index_type();

      // The range check uses the Verilog index, which the conversion to
      // the index type below may truncate.
      in_range = index_in_range(
        index,
        array_type.offset(),
        array_type.offset() + array_type.size_int() - 1);

      index = typecast_exprt{std::move(index), index_type};

      if(array_type.is_unpacked())
      {
        // Elements are stored starting from the left index of the range.
        auto array_size = array_type.size_int();
        auto offset = array_type.offset();

        if(array_type.increasing())
        {
          // internal index = verilog_index - offset
          if(offset != 0)
            index = minus_exprt{index, from_integer(offset, index_type)};
        }
        else
        {
          // internal index = (offset + size - 1) - verilog_index
          index = minus_exprt{
            minus_exprt{
              plus_exprt{
                from_integer(offset, index_type),
                from_integer(array_size, index_type)},
              from_integer(1, index_type)},
            index};
        }

        // A write with an out-of-range index leaves every element
        // unchanged. If the index type has a value that is not the
        // internal index of an element, the write uses the smallest one,
        // array_size, which the with-expression below matches with no
        // element. Unlike larger values, array_size is also not mapped to
        // an element by encodings that compute the bit offset
        // index * element width modulo the width of the array.
        // Otherwise, the write stores the old value of element 0 into
        // element 0. Both avoid a conditional over the whole array, which
        // the netlist would turn into one multiplexer per bit of the
        // array.
        if(in_range.has_value())
        {
          auto index_width = to_bitvector_type(index_type).get_width();

          if(power(2, index_width) > array_size)
          {
            index = if_exprt{
              std::move(*in_range),
              std::move(index),
              from_integer(array_size, index_type)};
          }
          else
          {
            auto element_zero = from_integer(0, index_type);
            index_exprt old_element{
              old_value, element_zero, array_type.element_type()};
            rhs = if_exprt{*in_range, std::move(rhs), std::move(old_element)};
            index = if_exprt{
              std::move(*in_range), std::move(index), std::move(element_zero)};
          }

          in_range.reset();
        }
      }
      else if(array_type.offset() != 0)
      {
        // as on the read side, packed elements start at the lowest index
        index =
          minus_exprt{index, from_integer(array_type.offset(), index_type)};
      }
    }
    else
    {
      // A bit-select on a vector.
      auto width = verilog_bits(src.type());
      auto offset = to_verilog_vector_type(src.type()).offset();
      const auto index_bits = verilog_bits_opt(index.type());
      // a shift past width yields 0: no write (bv_utils: index <= size_t bits)
      const bool index_is_position =
        offset == 0 && !src.type().get_bool(ID_C_increasing) &&
        (index.type().id() == ID_unsignedbv ||
         index.type().id() == ID_verilog_unsignedbv) &&
        index_bits.has_value() && *index_bits <= width &&
        *index_bits <= std::numeric_limits<std::size_t>::digits;

      if(!index_is_position)
      {
        in_range = index_in_range(index, offset, offset + width - 1);
        // index - offset is exact modulo a type that holds every bit position
        index = typecast_exprt{
          std::move(index), unsignedbv_typet{address_bits(width)}};

        if(offset != 0)
          index = minus_exprt{index, from_integer(offset, index.type())};

        if(src.type().get_bool(ID_C_increasing))
          index = minus_exprt{from_integer(width - 1, index.type()), index};
      }
    }

    if(src.type().id() == ID_array)
    {
      // A read of the element being written, e.g. by the read-modify-write
      // of a part-select write, is the element of the pending update of the
      // same index, if there is one. Out of range, the update is ignored
      // either way.
      if(const auto *update = single_array_update(old_value))
      {
        if(update->where() == index)
        {
          auto element_read = read_lhs(lhs, state, blocking);
          replace_expr(
            element_read,
            typecast_exprt::conditional_cast(
              update->new_value(), element_read.type()),
            rhs);
        }
      }
      exprt new_value =
        update_array_element(old_value, std::move(index), std::move(rhs));

      if(in_range.has_value())
      {
        new_value =
          if_exprt{std::move(*in_range), std::move(new_value), old_value};
      }

      // recursive call
      return lower_lhs(src, std::move(new_value), state, blocking);
    }

    exprt new_value = with_exprt{old_value, std::move(index), std::move(rhs)};

    if(in_range.has_value())
    {
      new_value =
        if_exprt{std::move(*in_range), std::move(new_value), old_value};
    }

    // recursive call
    return lower_lhs(src, std::move(new_value), state, blocking);
  }
  else if(
    lhs.id() == ID_verilog_non_indexed_part_select ||
    lhs.id() == ID_verilog_indexed_part_select_plus ||
    lhs.id() == ID_verilog_indexed_part_select_minus)
  {
    // A part-select on a vector whose base is not a constant slice,
    // e.g. the byte-enabled write mem[addr][7:0] <= e with a
    // non-constant array index, or t[i*2 +: 2] = e with a non-constant
    // index (1800-2017 7.4.5, 7.4.6, 11.5.1). The constant-index case is
    // handled by decompose_lhs; here the position within the base is
    // reduced to a read-modify-write of the whole base:
    //   base[sel] = e  becomes
    //   base = (base & ~(mask << lsb)) | ((e & mask) << lsb)
    // where lsb is the lowest internal bit of the selection, mask is a
    // width-bit all-ones value, and the operations are performed on the
    // bit-level representation of the base. This mirrors the read side
    // (verilog_non_indexed_part_select_exprt::lower and
    // verilog_indexed_part_select_plus_or_minus_exprt::lower in
    // verilog_expr.cpp).
    auto &src = to_multi_ary_expr(lhs).op0();

    if(src.type().id() == ID_array)
    {
      auto &array_type = to_verilog_array_type(src.type());

      // Part-selects of packed-array element ranges are not handled here;
      // the base of a part-select on a packed array that reaches lower_lhs
      // is a vector.
      if(!array_type.is_unpacked())
      {
        throw errort().with_location(lhs.source_location())
          << "unsupported lvalue for RTL construction: `" << lhs.id() << "'";
      }

      // A part-select (slice) write on an unpacked array assigns a range of
      // ELEMENTS (1800-2017 7.4.3, 7.4.6). Turn
      //   a[lsb:msb] = e
      // into element-wise with-expressions
      //   a = a WITH [i0:=e[0]] WITH [i1:=e[1]] ...
      // The source array is not stored as a contiguous bit slice, so it
      // cannot be handled by decompose_lhs; this case is reached only for
      // slice writes of unpacked arrays.
      auto index_type = array_type.index_type();
      auto array_size = array_type.size_int();
      auto offset = array_type.offset();

      // Determine the declared index range lsb..msb (msb>=lsb) of the slice.
      mp_integer lsb, msb;

      if(lhs.id() == ID_verilog_non_indexed_part_select)
      {
        auto &part_select = to_verilog_non_indexed_part_select_expr(lhs);
        lsb = numeric_cast_v<mp_integer>(to_constant_expr(part_select.lsb()));
        msb = numeric_cast_v<mp_integer>(to_constant_expr(part_select.msb()));
        if(lsb > msb)
          std::swap(lsb, msb);
      }
      else
      {
        auto &part_select =
          to_verilog_indexed_part_select_plus_or_minus_expr(lhs);
        auto base =
          numeric_cast_v<mp_integer>(to_constant_expr(part_select.index()));
        auto width =
          numeric_cast_v<mp_integer>(to_constant_expr(part_select.width()));

        if(lhs.id() == ID_verilog_indexed_part_select_plus)
        {
          lsb = base;
          msb = base + width - 1;
        }
        else // ID_verilog_indexed_part_select_minus
        {
          lsb = base - width + 1;
          msb = base;
        }
      }

      auto slice_size = msb - lsb + 1;

      auto old_value = read_lhs(src, state, blocking);

      // Map a declared index v to the internal element index: elements are
      // stored starting from the left index of the declared range.
      auto internal_of = [&](const mp_integer &v)
      {
        return array_type.increasing() ? (v - offset)
                                       : (offset + array_size - 1 - v);
      };

      // Element j of the right-hand side (an unpacked array) corresponds to
      // the slice's j-th element in left-to-right order; both are stored
      // starting from the left index.
      auto &element_type = array_type.element_type();

      exprt new_value = std::move(old_value);

      for(mp_integer j = 0; j < slice_size; ++j)
      {
        auto v = array_type.increasing() ? (lsb + j) : (msb - j);
        auto internal = internal_of(v);

        exprt rhs_element =
          index_exprt{rhs, from_integer(j, index_type), element_type};

        new_value = with_exprt{
          std::move(new_value),
          from_integer(internal, index_type),
          std::move(rhs_element)};
      }

      // recursive call
      return lower_lhs(src, std::move(new_value), state, blocking);
    }

    auto src_width = verilog_bits(src.type());
    auto src_width_int = numeric_cast_v<std::size_t>(src_width);
    auto offset = mp_integer{src.type().get_int(ID_C_offset)};
    bool increasing = src.type().get_bool(ID_C_increasing);

    unsignedbv_typet bv_type{src_width_int};

    // The shift amount is kept in a bit-vector type (not an unbounded
    // integer) so that the shifts below are handled by the bit-vector
    // backend. The base width is wide enough to hold any in-range
    // internal position.
    auto index_type = bv_type;

    // The width of the selection (a constant) and the lowest internal
    // bit of the selection (an expression, since the index may be
    // non-constant).
    mp_integer sel_width;
    exprt lsb_internal;

    if(lhs.id() == ID_verilog_non_indexed_part_select)
    {
      auto &part_select = to_verilog_non_indexed_part_select_expr(lhs);

      auto msb = numeric_cast_v<mp_integer>(
        to_constant_expr(part_select.msb())); // declared
      auto lsb =
        numeric_cast_v<mp_integer>(to_constant_expr(part_select.lsb()));

      auto from = msb, to = lsb;
      if(from > to)
        std::swap(from, to);

      sel_width = to - from + 1;

      // decreasing: internal lsb is from-offset; increasing: it is
      // (width-1)-(to-offset).
      mp_integer lsb_const =
        increasing ? (src_width - 1) - (to - offset) : from - offset;

      lsb_internal = from_integer(lsb_const, index_type);
    }
    else // indexed part select, +: or -:
    {
      auto &part_select =
        to_verilog_indexed_part_select_plus_or_minus_expr(lhs);

      auto sel_width_opt = constant_index(part_select.width(), state);

      // The type checker ensures that the width is an elaboration-time
      // constant (1800-2017 11.5.1).
      if(!sel_width_opt.has_value())
      {
        throw errort().with_location(part_select.width().source_location())
          << "width of indexed part-select is not constant";
      }

      sel_width = *sel_width_opt;

      auto index = substitute(part_select.index(), state);
      // the lowest internal bit may be negative or past the base
      const auto index_bits = verilog_bits_opt(index.type()).value_or(32);
      const signedbv_typet lsb_type{std::max(
        numeric_cast_v<std::size_t>(index_bits) + 2,
        address_bits((offset < 0 ? -offset : offset) + src_width + sel_width) +
          2)};
      index = typecast_exprt{std::move(index), lsb_type};

      // Mirror the read-side lowering (verilog_expr.cpp): compute the
      // lowest internal bit of the selection as an expression.
      mp_integer delta;

      if(lhs.id() == ID_verilog_indexed_part_select_plus)
        delta = increasing ? sel_width - 1 : 0;
      else // ID_verilog_indexed_part_select_minus
        delta = increasing ? 0 : -(sel_width - 1);

      lsb_internal = verilog_vector_bit_position(
        std::move(index), delta, src_width, offset, increasing);

      // The position is not truncated to the width of the base, which
      // would map a position outside of the base onto one of its bits.
      std::size_t position_width = src_width_int;
      if(can_cast_type<bitvector_typet>(lsb_internal.type()))
      {
        position_width = std::max(
          position_width, to_bitvector_type(lsb_internal.type()).get_width());
      }

      // a constant base, e.g. after loop unrolling, keeps the unsigned shift
      if(!has_subexpr(lsb_internal, ID_symbol))
      {
        const auto lsb =
          numeric_cast<mp_integer>(simplify_expr(lsb_internal, ns));
        if(lsb.has_value() && *lsb >= 0 && *lsb < src_width)
          lsb_internal = from_integer(*lsb, index_type);
      }
    }

    auto sel_width_int = numeric_cast_v<std::size_t>(sel_width);

    // The old value of the base, as an unsigned bit vector.
    auto old_value =
      typecast_exprt::conditional_cast(read_lhs(src, state, blocking), bv_type);

    // A width-bit all-ones mask, extended to the base width and shifted
    // to the internal position of the selection.
    auto mask = from_integer(power(2, sel_width_int) - 1, bv_type);
    exprt shifted_mask, rhs_shifted;
    if(lsb_internal.type() == index_type)
    {
      shifted_mask = shl_exprt{mask, lsb_internal};

      // The right-hand side, truncated/zero-extended to the width of the
      // base and shifted into position.
      auto rhs_bv = typecast_exprt::conditional_cast(std::move(rhs), bv_type);
      auto rhs_masked = bitand_exprt{std::move(rhs_bv), mask};
      rhs_shifted = shl_exprt{std::move(rhs_masked), lsb_internal};
    }
    else
    {
      // a signed lowest bit: shift in a frame with sel_width - 1 low pad bits
      const auto pad = sel_width - 1;
      const unsignedbv_typet frame_type{
        numeric_cast_v<std::size_t>(src_width + pad)};
      const unsignedbv_typet sel_type{sel_width_int};
      const typecast_exprt distance{
        plus_exprt{lsb_internal, from_integer(pad, lsb_internal.type())},
        frame_type};
      auto place = [&](exprt value) -> exprt
      {
        return extractbits_exprt{
          shl_exprt{typecast_exprt{std::move(value), frame_type}, distance},
          numeric_cast_v<std::size_t>(pad),
          bv_type};
      };
      shifted_mask = place(from_integer(power(2, sel_width_int) - 1, sel_type));
      rhs_shifted =
        place(typecast_exprt::conditional_cast(std::move(rhs), sel_type));
    }

    // base = (base & ~(mask << lsb)) | (rhs << lsb)
    auto cleared = bitand_exprt{old_value, bitnot_exprt{shifted_mask}};
    exprt combined = bitor_exprt{std::move(cleared), std::move(rhs_shifted)};

    // no bit of the selection lies in the base: no write (1800-2017 11.5.1)
    if(lsb_internal.type() != index_type)
    {
      combined = if_exprt{
        and_exprt{
          binary_relation_exprt{
            lsb_internal, ID_gt, from_integer(-sel_width, lsb_internal.type())},
          binary_relation_exprt{
            lsb_internal,
            ID_lt,
            from_integer(src_width, lsb_internal.type())}},
        std::move(combined),
        std::move(old_value)};
    }

    auto new_value =
      typecast_exprt::conditional_cast(std::move(combined), src.type());

    // recursive call
    return lower_lhs(src, std::move(new_value), state, blocking);
  }
  else if(lhs.id() == ID_member)
  {
    // turn
    //   s.m=e
    // into
    //   s = s WITH [m:=e]
    auto &member_expr = to_member_expr(lhs);
    auto &compound = member_expr.struct_op();

    // The members of a packed union share their bits, but the solver layout
    // of a struct is not the one of a vector.  Convert the value.
    if(
      compound.type().id() == ID_union && compound.type().get_bool(ID_packed) &&
      get_width(compound.type()) == get_width(rhs.type()))
    {
      return lower_lhs(
        compound,
        typecast_exprt::conditional_cast(std::move(rhs), compound.type()),
        state,
        blocking);
    }

    auto old_value = read_lhs(compound, state, blocking);

    with_exprt new_value{
      std::move(old_value),
      member_designatort{member_expr.get_component_name()},
      std::move(rhs)};

    // recursive call
    return lower_lhs(compound, std::move(new_value), state, blocking);
  }
  else if(lhs.id() == ID_typecast)
  {
    // assumed to be a reinterpret cast
    auto &typecast_expr = to_typecast_expr(lhs);

    auto new_value =
      typecast_exprt::conditional_cast(rhs, typecast_expr.op().type());

    // recursive call
    return lower_lhs(typecast_expr.op(), std::move(new_value), state, blocking);
  }
  else
  {
    throw errort().with_location(lhs.source_location())
      << "unsupported lvalue for RTL construction: `" << lhs.id() << "'";
  }
}

/// The bits [offset, offset + width) of the bit-level representation
/// (to_bitvector) of the given value. Struct members, array elements,
/// concatenation operands, constant extracts, reinterpretations of a
/// bit-vector as an aggregate, and conditionals are navigated, so that
/// the result only refers to the parts of the value that hold the bits,
/// rather than to the flattening of the entire value. The result has
/// type bool when width is 1, and unsignedbv[width] otherwise.
static exprt
extract_bits(const exprt &value, const mp_integer &offset, std::size_t width)
{
  PRECONDITION(width != 0);
  const typet &type = value.type();

  // A conditional: extract from the branches.
  if(value.id() == ID_if)
  {
    auto &if_expr = to_if_expr(value);
    auto true_bits = extract_bits(if_expr.true_case(), offset, width);
    auto false_bits = extract_bits(if_expr.false_case(), offset, width);
    auto result_type = true_bits.type();
    return if_exprt{
      if_expr.cond(), std::move(true_bits), std::move(false_bits), result_type};
  }

  // A bit-vector reinterpreted as an aggregate: extract from the
  // bit-vector, as to_bitvector does.
  if(
    value.id() == ID_typecast &&
    (type.id() == ID_struct || type.id() == ID_array))
  {
    auto &op = to_typecast_expr(value).op();
    if(
      (op.type().id() == ID_unsignedbv || op.type().id() == ID_signedbv ||
       op.type().id() == ID_bv || is_four_valued(op)) &&
      to_bitvector_type(op.type()).get_width() == verilog_bits(type))
    {
      return extract_bits(op, offset, width);
    }
  }

  // An extract with a constant index: extract from its source.
  if(value.id() == ID_extractbits)
  {
    auto index_opt =
      numeric_cast<mp_integer>(to_extractbits_expr(value).index());
    if(index_opt.has_value())
      return extract_bits(
        to_extractbits_expr(value).src(), offset + *index_opt, width);
  }
  else if(value.id() == ID_extractbit)
  {
    auto index_opt =
      numeric_cast<mp_integer>(to_extractbit_expr(value).index());
    if(index_opt.has_value())
      return extract_bits(
        to_extractbit_expr(value).src(), offset + *index_opt, width);
  }

  const auto value_width_opt = verilog_bits_opt(type);

  // All bits of a bit-vector or Boolean: the value itself, cast to the
  // result type if needed. The cast from a four-valued vector type is
  // resolved by the lowering.
  if(offset == 0 && value_width_opt.has_value() && *value_width_opt == width)
  {
    const bool is_vector = type.id() == ID_unsignedbv ||
                           type.id() == ID_signedbv || type.id() == ID_bv ||
                           is_four_valued(type);

    if(width == 1 && type.id() == ID_bool)
      return value;
    if(width == 1 && is_vector)
      return typecast_exprt{value, bool_typet{}};
    if(width != 1 && type == unsignedbv_typet{width})
      return value;
    if(width != 1 && is_vector)
      return typecast_exprt{value, unsignedbv_typet{width}};
  }

  // The parts of the value, with the position of their least
  // significant bit and their width, most significant part first.
  // Parts whose width is not known make the value opaque.
  struct partt
  {
    exprt expr;
    mp_integer lower, width;
  };
  std::vector<partt> parts;
  bool opaque = !value_width_opt.has_value();
  mp_integer position = value_width_opt.value_or(0);

  auto add_part = [&parts, &position, &opaque](exprt part, const typet &t)
  {
    auto part_width_opt = verilog_bits_opt(t);
    if(!part_width_opt.has_value())
    {
      opaque = true;
      return;
    }
    position -= *part_width_opt;
    parts.push_back({std::move(part), position, *part_width_opt});
  };

  if(opaque)
  {
  }
  else if(value.id() == ID_concatenation)
  {
    for(auto &op : value.operands())
      add_part(op, op.type());
  }
  else if(type.id() == ID_struct)
  {
    // the first struct member is the most significant
    auto &components = to_struct_type(type).components();
    for(std::size_t i = 0; i < components.size(); i++)
    {
      exprt part = value.id() == ID_struct
                     ? value.operands()[i]
                     : exprt{member_exprt{value, components[i]}};
      add_part(std::move(part), components[i].type());
    }
  }
  else if(type.id() == ID_array && to_array_type(type).size().is_constant())
  {
    auto &array_type = to_array_type(type);
    auto size =
      numeric_cast_v<std::size_t>(to_constant_expr(array_type.size()));

    // as in to_bitvector: for increasing packed arrays, element 0 is
    // the most significant; otherwise, the least significant
    bool element_zero_first = verilog_array_element_zero_is_msb(array_type);

    // the index type of the Verilog array, as in to_bitvector
    const typet index_type =
      array_type.find(ID_offset).is_nil()
        ? typet{integer_typet{}}
        : to_verilog_array_type(array_type).index_type();

    for(std::size_t i = 0; i < size; i++)
    {
      auto index = element_zero_first ? i : size - 1 - i;
      exprt part =
        value.id() == ID_array
          ? value.operands()[index]
          : exprt{index_exprt{value, from_integer(index, index_type)}};
      add_part(std::move(part), array_type.element_type());
    }
  }

  if(!opaque && !parts.empty() && position == 0)
  {
    exprt::operandst pieces;
    const mp_integer top = offset + width - 1;

    for(auto &[part, part_lower, part_width] : parts)
    {
      if(part_width == 0)
        continue;
      mp_integer part_higher = part_lower + part_width - 1;
      auto lower = std::max(offset, part_lower);
      auto higher = std::min(top, part_higher);
      if(lower <= higher)
      {
        pieces.push_back(extract_bits(
          part,
          lower - part_lower,
          numeric_cast_v<std::size_t>(higher - lower + 1)));
      }
    }

    if(pieces.size() == 1)
      return std::move(pieces.front());

    if(!pieces.empty())
      return concatenation_exprt{std::move(pieces), unsignedbv_typet{width}};
  }

  // otherwise, extract from the flattened value
  exprt bv_value = to_bitvector(value);

  if(width == 1)
    return extractbit_exprt{bv_value, from_integer(offset, integer_typet{})};

  return extractbits_exprt{
    bv_value, from_integer(offset, integer_typet{}), unsignedbv_typet{width}};
}

/*******************************************************************\

Function: verilog_rtl_buildert::slice_of

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::slice_of(
  const symbol_exprt &symbol,
  const verilog_rtl_slicet &slice)
{
  const auto whole = whole_slice(symbol);
  // Before procedural writes, initialized variables already have their
  // declaration values, including the untouched bits of a partial write.
  if(property_context == verilog_rtl_propertyt::contextt::INITIAL)
  {
    if(initial_reads)
      initial_reads->insert(symbol.identifier());
    const auto it = rtl.initial_values.find(symbol.get_identifier());
    if(it != rtl.initial_values.end())
      return extract_range(it->second.at(whole), whole, slice);
    if(
      semantics.four_state && rtl.variables.count(symbol.identifier()) &&
      !net_drivers.count(symbol.identifier()) &&
      !rtl.forced.count(symbol.identifier()))
    {
      const auto def = rtl.identifier_map.find(symbol.identifier());
      if(
        def == rtl.identifier_map.end() || def->second.empty() ||
        def->second.begin()->second.is_state_holding())
        if(auto value = verilog_default_initializer(symbol.type(), true))
          return extract_range(*value, whole, slice);
    }
  }

  if(semantics.four_state)
    return extract_range(symbol, whole, slice);
  if(slice == whole)
    return symbol;

  // A packed struct/union/array does not have a bit-vector type; its
  // bit-level layout (1800-2017 7.2.1) is only realized by to_bitvector.
  // Select the members or elements that hold the slice, rather than
  // extracting the slice from the flattening of the entire symbol.
  return extract_bits(
    symbol, slice.lower, numeric_cast_v<std::size_t>(slice.width()));
}

namespace
{
/// Replaces nodes top down, and visits each shared node once.
class dag_rewritert
{
public:
  explicit dag_rewritert(std::function<exprt(const exprt &)> _replace)
    : replace(std::move(_replace))
  {
  }

  exprt operator()(const exprt &expr)
  {
    if(!expr.has_operands())
      return replace(expr);
    const auto found = done.find(&expr.read());
    if(found != done.end())
      return found->second.second;
    exprt result = replace(expr);
    if(&result.read() != &expr.read())
      result = (*this)(result);
    else
      for(std::size_t i = 0; i < expr.operands().size(); ++i)
      {
        auto op = (*this)(expr.operands()[i]);
        if(&op.read() != &expr.operands()[i].read())
          result.operands()[i] = std::move(op);
      }
    done.emplace(&expr.read(), std::make_pair(expr, result));
    return result;
  }

protected:
  std::function<exprt(const exprt &)> replace;
  // the original keeps the key of the node alive
  std::unordered_map<const void *, std::pair<exprt, exprt>> done;
};
} // namespace

/*******************************************************************\

Function: verilog_rtl_buildert::substitute

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::sample_read_unknowns(exprt value)
{
  if(
    semantics.four_state || !has_unknown_literal(value) ||
    !verilog_bits_opt(value.type()).has_value())
    return value;
  if(value.id() == ID_typecast)
  {
    // The inner type tells the four-state from the two-state bits.
    auto &op = to_typecast_expr(value).op();
    if(!::is_four_valued(op))
    {
      op = sample_read_unknowns(op);
      return value;
    }
  }
  auto fresh = [this](const typet &type)
  {
    return nondet_symbol_exprt{
      id2string(module) + "::read_x" + std::to_string(read_unknowns++), type};
  };
  if(tree_size_exceeds(value, auxiliary_wire_threshold))
  {
    // The four-state value of nested selects would be too large. Sample the
    // literals instead.
    dag_rewritert rewrite{
      [&](const exprt &e) -> exprt
      {
        if(e.has_operands() || !has_unknown_literal(e))
          return e;
        return typecast_exprt{verilog_sample_drive(e, fresh, ns), e.type()};
      }};
    return rewrite(value);
  }
  return has_four_state_bits(value.type())
           ? sample_committed_unknowns(
               module, value.type(), whole_slice(value), value)
           : verilog_sample_drive(value, fresh, ns);
}

static bool
drive_sources(const exprt &, std::set<irep_idt> &, bool release_only = false);
static std::vector<verilog_rtl_slicet>
  merged_ranges(std::vector<verilog_rtl_slicet>);

/// Does the value depend on a stored bit that may have been x/z? The x/z of
/// literals and of blocking assignments is exact.
bool verilog_rtl_buildert::reads_lost_unknown(const exprt &value) const
{
  return has_subexpr(
    value,
    [this](const exprt &e)
    {
      return e.id() == ID_nondet_symbol ||
             (e.id() == ID_symbol &&
              (has_four_state_bits(e.type()) ||
               rtl.auxiliary_wires.count(e.get(ID_identifier)) != 0));
    });
}

exprt verilog_rtl_buildert::restore_unknowns(exprt value)
{
  if(!reads_lost_unknown(value) || !verilog_bits_opt(value.type()).has_value())
    return value;

  // A part select with an explicit x for the missing bits. The four-state
  // evaluation of the select itself has these, and also keeps z.
  if(value.id() == ID_bitor)
  {
    const auto &select =
      static_cast<const exprt &>(value.find("#zero_x_value"));
    if(select.is_not_nil())
      return restore_unknowns(select);
  }

  // Restore the operands of an operator, unless that is too large.
  const auto &id = value.id();
  const bool is_select =
    id == ID_member || id == ID_index || id == ID_extractbit ||
    id == ID_extractbits || id == ID_verilog_bit_select ||
    id == ID_verilog_non_indexed_part_select ||
    id == ID_verilog_indexed_part_select_plus ||
    id == ID_verilog_indexed_part_select_minus;
  if(id == ID_typecast && is_aval_bval(to_typecast_expr(value).op()))
    return value;
  if(
    (id == ID_typecast || id == ID_concatenation || id == ID_replication ||
     id == ID_if || is_select ||
     (is_verilog_drive_operator(id) && id != ID_div && id != ID_mod &&
      id != ID_power)) &&
    std::all_of(
      value.operands().begin(),
      value.operands().end(),
      [](const exprt &op)
      {
        return op.is_constant() ||
               verilog_bits_opt(op.type()).value_or(auxiliary_wire_threshold) <
                 auxiliary_wire_threshold;
      }) &&
    !tree_size_exceeds(value, auxiliary_wire_threshold))
  {
    for(auto &op : value.operands())
      op = restore_unknowns(std::move(op));
    return value;
  }

  // The same value has the same x/z wherever it is read.
  auto &restored = restored_unknowns[value];
  if(!restored.id().empty())
    return restored;
  const auto raw = verilog_four_state_value(value, ns, {});
  const bv_typet word{aval_bval_width(raw.type())};
  auto choice = [&]
  {
    auto bits = unknown_value(unsignedbv_typet{word.get_width()});
    set_undecided_unknowns(bits);
    unknown_choices.emplace(bits.get(ID_identifier), value);
    return typecast_exprt{std::move(bits), word};
  };
  const auto unknown = choice();
  const auto known = bitand_exprt{aval(raw), bitnot_exprt{unknown}};
  concatenation_exprt encoded{
    {bitor_exprt{bval(raw), unknown},
     bitor_exprt{known, bitand_exprt{choice(), unknown}}},
    raw.type()};
  encoded.set("#unknown_bits", true);
  restored = typecast_exprt{std::move(encoded), value.type()};
  return restored;
}

/// the operands of ===, ==?, inside and $countbits that are compared
static std::vector<exprt *> tested_operands(exprt &expr)
{
  std::vector<exprt *> result;
  const auto &id = expr.id();
  if(id == ID_function_call)
  {
    auto &call = to_function_call_expr(expr);
    if(
      call.is_system_function_call() &&
      to_verilog_identifier_expr(call.function()).base_name() == "$countbits")
      for(auto &argument : call.arguments())
        result.push_back(&argument);
  }
  else if(
    id == ID_verilog_case_equality || id == ID_verilog_case_inequality ||
    id == ID_verilog_wildcard_equality || id == ID_verilog_wildcard_inequality)
    result = {&expr.operands()[0], &expr.operands()[1]};
  else if(id == ID_verilog_inside)
  {
    result.push_back(&expr.operands()[0]);
    for(auto &item : expr.operands()[1].operands())
      if(item.id() == ID_verilog_value_range)
        for(auto &bound : item.operands())
          result.push_back(&bound);
      else
        result.push_back(&item);
  }
  return result;
}

exprt verilog_rtl_buildert::restored_vector(const exprt &value)
{
  exprt encoded = verilog_four_state_value(restore_unknowns(value), ns, {});
  encoded.set("#unknown_bits", true);
  const verilog_unsignedbv_typet type{aval_bval_width(encoded.type())};
  return typecast_exprt{std::move(encoded), type};
}

exprt verilog_rtl_buildert::substitute_unknown_test(exprt expr, statet &state)
{
  const auto operands = tested_operands(expr);
  std::vector<bool> lost;
  for(const auto *op : operands)
    lost.push_back(has_lost_unknowns(*op));
  for(auto *op : operands)
    *op = substitute(std::move(*op), state);

  if(
    (expr.id() == ID_verilog_case_equality ||
     expr.id() == ID_verilog_case_inequality) &&
    *operands[0] == *operands[1])
    return make_boolean_expr(expr.id() == ID_verilog_case_equality);

  // Compare the lost x/z as four-state vectors.
  for(std::size_t i = 0; i < operands.size(); ++i)
    lost[i] = lost[i] && reads_lost_unknown(*operands[i]);
  if(std::find(lost.begin(), lost.end(), true) == lost.end())
    return expr;
  for(std::size_t i = 0; i < operands.size(); ++i)
  {
    auto &op = *operands[i];
    if(lost[i])
    {
      auto restored = restored_vector(op);
      to_typecast_expr(restored).op().add("#lost_value") = op;
      op = std::move(restored);
    }
    else if(const auto bits = verilog_bits_opt(op.type());
            bits && !::is_four_valued(op))
    {
      const auto width = numeric_cast_v<std::size_t>(*bits);
      op = typecast_exprt{std::move(op), verilog_unsignedbv_typet{width}};
    }
  }
  return expr;
}

/// $past and the functions that compare with the previous tick
static bool is_sampled_value_function(const exprt &expr)
{
  if(expr.id() != ID_function_call)
    return false;
  const auto &call = to_function_call_expr(expr);
  if(!call.is_system_function_call())
    return false;
  const auto name = to_verilog_identifier_expr(call.function()).base_name();
  return name == "$past" || name == "$rose" || name == "$fell" ||
         name == "$stable" || name == "$changed";
}

verilog_rtl_buildert::statet
verilog_rtl_buildert::sampled_state(statet &state) const
{
  statet sampled;
  sampled.unsampled = &state;
  for(const auto &binding : state.blocking_values)
    if(
      automatic_variables.count(binding.first) || is_cycle_local(binding.first))
    {
      auto entry = sampled.blocking_values.insert(binding).first;
      if(rtl.events)
        for(auto &[slice, value] : entry->second)
          value.set("#active_capture", true);
    }
  return sampled;
}

/// Record the declarations in the module and its instances.
void verilog_rtl_buildert::collect_declarations(const symbolt &module_symbol)
{
  if(module_symbol.type.id() == ID_module)
    for(const auto &port : to_module_type(module_symbol.type).declared_ports())
      declarations.emplace(port.identifier(), nil_exprt{});
  const std::function<void(const verilog_module_itemt &)> collect =
    [&](const verilog_module_itemt &item)
  {
    if(item.id() == ID_generate_block)
      for(const auto &block_item :
          to_verilog_generate_block(item).module_items())
        collect(block_item);
    else if(item.id() == ID_inst)
      for(const auto &instance : to_verilog_inst(item).instances())
        collect_declarations(ns.lookup(instance.module_identifier()));
    else if(item.id() == ID_decl)
      for(const auto &declarator : to_verilog_decl(item).declarators())
        if(declarator.id() == ID_declarator)
          declarations.insert_or_assign(
            declarator.symbol_expr().identifier(),
            declarator.has_value() ? declarator.value() : nil_exprt{});
  };
  for(const auto &item :
      to_verilog_module_expr(module_symbol.value).module_items())
    collect(item);
}

/// The initializer of a static variable, nil if it has none, and an
/// arbitrary value if the initializer is not a constant.
exprt verilog_rtl_buildert::declared_value(const symbol_exprt &expr)
{
  const auto &identifier = expr.identifier();
  const auto undecided = [&]
  {
    auto entry = undecided_defaults.emplace(identifier, nil_exprt{}).first;
    if(entry->second.is_nil())
    {
      entry->second = unknown_value(expr.type());
      set_undecided_unknowns(entry->second);
    }
    return entry->second;
  };

  if(declarations.empty())
    collect_declarations(ns.lookup(module));
  const auto found = declarations.find(identifier);
  if(found == declarations.end())
    return undecided();
  // the value of a net declaration is a driver
  if(found->second.is_nil() || !ns.lookup(identifier).is_lvalue)
    return nil_exprt{};
  statet state;
  auto value = substitute(found->second, state);
  const bool is_constant = !has_subexpr(
    value,
    [](const exprt &e)
    {
      return e.id() == ID_symbol || e.id() == ID_nondet_symbol ||
             e.id() == ID_function_call;
    });
  return is_constant ? typecast_exprt::conditional_cast(value, expr.type())
                     : undecided();
}

exprt verilog_rtl_buildert::default_sampled_value(exprt expr)
{
  // see substitute_sampled_value
  if(expr.id() == ID_if && expr.operands()[0].id() == ID_verilog_past)
    return default_sampled_value(to_if_expr(expr).true_case());
  if(is_sampled_value_function(expr))
  {
    const auto &call = to_function_call_expr(expr);
    const auto name = to_verilog_identifier_expr(call.function()).base_name();
    return name == "$past" ? default_sampled_value(call.arguments().front())
                           : make_boolean_expr(name == "$stable");
  }

  // the variable or net that is read, possibly in part
  const exprt *read = &expr;
  while(read->id() == ID_member || read->id() == ID_index ||
        read->id() == ID_verilog_bit_select ||
        read->id() == ID_verilog_non_indexed_part_select)
    read = &read->operands().front();
  if(read->id() == ID_symbol)
  {
    auto value = declared_value(to_symbol_expr(*read));
    if(value.is_not_nil() && read == &expr)
      return value;
    if(value.is_nil())
    {
      const auto initial = verilog_default_initializer(expr.type(), true);
      return initial.has_value() ? *initial : unknown_value(expr.type());
    }
  }
  for(auto &op : expr.operands())
    op = default_sampled_value(std::move(op));
  return expr;
}

/// Before the first clock ticks, these functions read the default sampled
/// value (1800-2017 16.9.3), which may have x/z. Make that value explicit,
/// unless it is zero.
exprt verilog_rtl_buildert::substitute_sampled_value(
  function_call_exprt call,
  statet &state)
{
  auto &arguments = call.arguments();
  const bool is_binary = !semantics.four_state && !rtl.events;
  // Blocking writes do not change the sampled value.
  auto sampled = sampled_state(state);
  const auto what = substitute(arguments[0], is_binary ? sampled : state);
  arguments[0] = sample_read_unknowns(what);
  for(std::size_t i = 1; i < arguments.size(); ++i)
    arguments[i] = substitute(arguments[i], state);

  if(
    !is_binary || !reads_default_sampled_value(call) || arguments.size() > 2 ||
    !verilog_bits_opt(what.type()).has_value())
    return std::move(call);
  const auto ticks =
    arguments.size() == 2 ? arguments[1] : from_integer(1, integer_typet{});
  const auto ticks_int = numeric_cast<mp_integer>(ticks);
  if(!ticks_int.has_value() || *ticks_int <= preceding_ticks)
    return std::move(call);

  const auto before = default_sampled_value(what);
  if(!has_unknown_literal(before))
  {
    const auto simplified = simplify_expr(verilog_lowering(before), ns);
    const auto zero = verilog_default_initializer(simplified.type());
    if(zero.has_value() && simplified == *zero)
      return std::move(call);
  }

  // The current value may have x/z as well, which storage has lost. As
  // elsewhere, the two-valued sample decides if there is a doubt.
  const auto equal = [&](const exprt &current, const exprt &other)
  {
    auto restored = restored_vector(current);
    for(auto it = restored.depth_begin(); it != restored.depth_end(); ++it)
      if(is_undecided_unknowns(*it))
        clear_undecided_unknowns(it.mutate());
    return verilog_case_equality_exprt{
      std::move(restored), restored_vector(other)};
  };
  const auto name = to_verilog_identifier_expr(call.function()).base_name();
  exprt first;
  if(name == "$past")
    first = before;
  else if(name == "$stable")
    first = equal(what, before);
  else if(name == "$changed")
    first = not_exprt{equal(what, before)};
  else
  {
    const verilog_unsignedbv_typet bit{1};
    const auto edge = verilog_from_integer(name == "$rose" ? 1 : 0, bit);
    first = and_exprt{
      equal(typecast_exprt::conditional_cast(what, bit), edge),
      not_exprt{equal(typecast_exprt::conditional_cast(before, bit), edge)}};
  }
  // false in these cycles
  const verilog_past_exprt ticked{true_exprt{}, ticks};
  return if_exprt{
    ticked,
    call,
    typecast_exprt::conditional_cast(std::move(first), call.type())};
}

exprt verilog_rtl_buildert::substitute(exprt expr, statet &state)
{
  if(expr.id() == ID_symbol)
  {
    const bool zero = is_zero_x_read(expr);
    if(zero)
      clear_zero_x_read(expr);
    auto &symbol_expr = to_symbol_expr(expr);

    // Elaboration-time constants, e.g. parameters, are substituted.
    const symbolt *symbol;
    if(!ns.lookup(symbol_expr.identifier(), symbol))
    {
      if(symbol->is_macro && symbol->value.is_not_nil())
      {
        return typecast_exprt::conditional_cast(
          substitute(symbol->value, state), expr.type());
      }
    }

    auto value_it = state.blocking_values.find(symbol_expr.identifier());

    if(value_it != state.blocking_values.end())
    {
      auto composed = composed_value(value_it->second, symbol_expr);
      if(zero)
      {
        // Only a direct copy or resize preserves the invalid result. Do
        // not zero unknowns in indices, divisors or other computations.
        auto *value = &composed;
        while(value->id() == ID_typecast)
          value = &to_typecast_expr(*value).op();
        const auto &converted = value->find("#zero_x_value");
        if(converted.is_not_nil())
          *value = exprt{static_cast<const exprt &>(converted)};
      }

      // Preserve the declared type of the symbol, including its
      // attributes (e.g. the range direction), which are stored
      // in comments and hence invisible to type comparison.
      if(!composed.type().full_eq(symbol_expr.type()))
        composed = typecast_exprt{std::move(composed), symbol_expr.type()};

      return composed;
    }

    // Only active process reads need the declaration fallback. Concurrent
    // properties and previously captured NBA indices use separate states.
    if(
      state.scheduled &&
      property_context == verilog_rtl_propertyt::contextt::INITIAL)
      return slice_of(symbol_expr, whole_slice(symbol_expr));

    return expr;
  }
  else if(
    expr.id() == ID_verilog_bit_select ||
    expr.id() == ID_verilog_non_indexed_part_select ||
    expr.id() == ID_verilog_indexed_part_select_plus ||
    expr.id() == ID_verilog_indexed_part_select_minus || expr.id() == ID_member)
  {
    // The samples in assertion local variables are two-valued.
    if(!semantics.four_state && is_sva_local_target(expr))
      expr.type() = make_two_valued(expr.type());

    if(expr.id() == ID_verilog_bit_select && is_sva_local_target(expr))
    {
      const auto &select = to_verilog_bit_select_expr(expr);
      const auto &src = select.src();
      if(is_signed_or_unsigned_bitvector(src.type()))
      {
        if(const auto index = constant_index(select.index(), state))
        {
          // Map the declared index before narrowing it to the index type.
          // A one-bit constant can address bit zero of e.g. bit [0:7].
          const auto &type = to_verilog_vector_type(src.type());
          mp_integer offset = *index - type.offset();
          if(type.increasing())
            offset = verilog_bits(type) - 1 - offset;
          return extractbit_exprt{
            substitute(src, state), from_integer(offset, integer_typet{})}
            .with_source_location(expr);
        }
      }
    }

    // A select on a symbol that has been assigned by blocking assignments
    // in this block. When the indices are constants, only the selected
    // slice is read, rather than substituting the composed value of the
    // entire symbol and selecting from that: the latter copies the
    // values of all slices into every read, which grows exponentially
    // with the number of assignments and reads, e.g., in a loop that
    // reads and writes the members of an array of structs.
    // Out-of-range constant indices are errors for lvalues, but yield
    // 'x' when reading (1800-2017 11.5.1); such reads are left to the
    // generic path.
    std::optional<lhst> read_opt;

    try
    {
      read_opt = decompose(
        expr,
        [this, &state](const exprt &index)
        { return constant_index(index, state); });
    }
    catch(const errort &)
    {
    }

    if(read_opt.has_value())
    {
      auto &symbol = read_opt->symbol;
      auto value_it = state.blocking_values.find(symbol.identifier());

      if(
        value_it != state.blocking_values.end() &&
        !(semantics.four_state &&
          (symbol.type().id() == ID_struct ||
           (symbol.type().id() == ID_array &&
            (value_it->second.empty() ||
             value_it->second.begin()->second.type().id() == ID_array)))))
      {
        auto whole = whole_slice(symbol);
        auto &slice = read_opt->slice;

        // within the symbol only; out-of-range selects take the
        // generic path below
        if(whole.lower <= slice.lower && slice.higher <= whole.higher)
        {
          auto slice_value = sub_slice_value(value_it->second, slice, symbol);
          // the range of the type, needed by an enclosing select, is
          // invisible to type comparison
          if(!slice_value.type().full_eq(expr.type()))
            slice_value = typecast_exprt{std::move(slice_value), expr.type()};
          return slice_value;
        }
      }
    }
  }
  else if(
    state.unsampled && (expr.id() == ID_sva_disable_iff ||
                        expr.id() == ID_sva_sequence_disable_iff))
  {
    auto &ops = expr.operands();
    ops[0] = substitute(ops[0], *state.unsampled);
    ops[1] = substitute(ops[1], state);
    return expr;
  }
  else if(expr.id() == ID_sva_sequence_property_instance)
  {
    // an instance of a named property or sequence
    auto &instance = to_sva_sequence_property_instance_expr(expr);
    return substitute(instance.declaration().cond(), state);
  }
  else if(expr.id() == ID_function_call)
  {
    auto &call = to_function_call_expr(expr);

    // User-defined functions are inlined; system functions
    // remain in the representation.
    if(!call.is_system_function_call())
      return expand_function_call(call, state);

    // Attempt to fold constant system functions before substitution,
    // since functions such as $left depend on the argument type.
    // Only functions that depend on the argument type alone
    // may be folded here.
    auto base_name = to_verilog_identifier_expr(call.function()).base_name();

    if(base_name == "$test$plusargs" || base_name == "$value$plusargs")
      return plusargs(call, state);

    if(
      base_name == "$bits" || base_name == "$left" || base_name == "$right" ||
      base_name == "$low" || base_name == "$high" || base_name == "$size" ||
      base_name == "$increment" || base_name == "$typename")
    {
      verilog_typecheck_exprt verilog_typecheck_expr(
        standard, false, ns, message_handler);

      try
      {
        auto result =
          verilog_typecheck_expr.elaborate_constant_system_function_call(call);
        if(result.is_constant())
          return result;
      }
      catch(verilog_typecheck_exprt::errort &)
      {
        // not constant; leave as is
      }
    }
  }

  // A four-state condition evaluates both arms when ambiguous. Slang
  // requires pure calls here, but their qualifier checks are observable.
  if(
    semantics.four_state && ::is_four_valued(expr) &&
    (expr.id() == ID_if || expr.id() == ID_and || expr.id() == ID_or ||
     expr.id() == ID_verilog_implies) &&
    expr.operands().size() == (expr.id() == ID_if ? 3u : 2u) &&
    (expr.id() != ID_if || !expr.operands().front().is_boolean()) &&
    has_subexpr(expr, ID_function_call))
  {
    auto &ops = expr.operands();
    ops[0] = substitute(ops[0], state);
    auto is_false = unary_exprt{ID_not, ops[0], verilog_unsignedbv_typet{1}};
    state.guard.push_back(not_exprt{
      typecast_exprt{expr.id() == ID_or ? ops[0] : is_false, bool_typet{}}});
    ops[1] = substitute(ops[1], state);
    if(expr.id() == ID_if)
    {
      state.guard.back() = not_exprt{typecast_exprt{ops[0], bool_typet{}}};
      ops[2] = substitute(ops[2], state);
    }
    state.guard.pop_back();
    return expr;
  }

  // A call can write through output arguments. Evaluate it only on the
  // path selecting its operand (1800-2017 11.4.7, 11.4.11). Keep ordinary
  // expressions on the cheap recursive path.
  if(
    (expr.id() == ID_if || is_short_circuit(expr)) &&
    expr.operands().front().type().id() == ID_bool &&
    has_subexpr(expr, ID_function_call))
  {
    auto &ops = expr.operands();
    auto cond = substitute(ops[0], state);
    // Calls on either path can happen when the condition is x. The result
    // is x where the values of the paths differ, as given by cond.
    auto choice = cond;
    if(!semantics.four_state && has_unknown_literal(cond))
    {
      auto fresh = [&](const typet &type)
      {
        return nondet_symbol_exprt{
          id2string(module) + "::read_x" + std::to_string(read_unknowns++),
          type};
      };
      choice = verilog_sample_drive(cond, fresh, ns);
    }
    exprt yes = nil_exprt(), no = nil_exprt();
    build_branches(
      choice,
      state,
      [&](statet &branch)
      { yes = expr.id() == ID_or ? true_exprt{} : substitute(ops[1], branch); },
      [&](statet &branch)
      {
        if(expr.id() == ID_verilog_implies)
          no = true_exprt{};
        else
          no = expr.id() == ID_and ? false_exprt{}
                                   : substitute(ops.back(), branch);
      });

    // A constant condition visits only one branch.
    if(yes.is_nil() || no.is_nil())
      return typecast_exprt::conditional_cast(
        yes.is_nil() ? std::move(no) : std::move(yes), expr.type());
    return if_exprt{std::move(cond), std::move(yes), std::move(no), expr.type()}
      .with_source_location(expr);
  }

  if(!semantics.four_state && !tested_operands(expr).empty())
    return substitute_unknown_test(std::move(expr), state);

  if(is_sampled_value_function(expr))
    return substitute_sampled_value(to_function_call_expr(expr), state);

  if(
    expr.id() == ID_sva_nexttime || expr.id() == ID_sva_s_nexttime ||
    expr.id() == ID_sva_non_overlapped_implication)
  {
    // The antecedent of an implication may match the empty sequence.
    auto &ops = expr.operands();
    const bool ticks =
      ops.size() == 1 || !has_subexpr(ops[0], ID_sva_sequence_repetition_star);
    for(std::size_t i = 0; i + 1 < ops.size(); ++i)
      ops[i] = substitute(ops[i], state);
    preceding_ticks += ticks;
    ops.back() = substitute(ops.back(), state);
    preceding_ticks -= ticks;
    return expr;
  }

  for(auto &op : expr.operands())
    op = substitute(op, state);

  if(expr.id() == ID_verilog_bit_select)
  {
    auto &index = to_verilog_bit_select_expr(expr).index();
    index = sample_read_unknowns(index);
  }

  // Bind large operators before they become operands themselves. Selects,
  // casts and concatenations stay visible to the projection of fields.
  if(
    semantics.four_state && bind_values && ::is_four_valued(expr) &&
    expr.id() != ID_concatenation && expr.id() != ID_typecast &&
    expr.id() != ID_extractbits && !has_subexpr(expr, ID_function_call))
    return bind_value(std::move(expr), module);

  if(is_free_choice(expr))
    return unknown_value(expr.type());

  // Slang represents four-state storage with one bit per bit. Allocate X
  // after substitution so loop iterations and inlined calls get independent
  // choices, while all uses of a captured result share the same choice.
  if(!semantics.four_state && is_free_x_read(expr))
  {
    clear_free_x_read(expr);
    const bool zero = is_zero_x_read(expr);
    clear_zero_x_read(expr);
    // Keep the two-state view with the captured value, after substitution.
    // Both views use the same operands even if the source changes later.
    const auto invalid = [&]() -> exprt
    {
      const auto &type = expr.type();
      if(type.id() != ID_bool && !can_cast_type<bitvector_typet>(type))
        return unknown_value(type);
      // An explicit x is sampled when it is stored.
      const auto width = numeric_cast_v<std::size_t>(verilog_bits(type));
      return typecast_exprt::conditional_cast(
        verilog_unsignedbv_typet{width}.all_x_expr(), type);
    };
    const auto is_known_true = [&](const exprt &e)
    {
      return !tree_size_exceeds(e, auxiliary_wire_threshold) &&
             simplify_expr(verilog_lowering(e), ns) == true;
    };
    const auto guarded = [&](const exprt &valid) -> exprt
    {
      const auto select = [&](exprt fallback)
      { return valid == false ? fallback : if_exprt{valid, expr, fallback}; };
      // A selected element can itself be a packed array or record.
      const auto &type = expr.type();
      const auto width = numeric_cast_v<std::size_t>(verilog_bits(type));
      auto converted = select(typecast_exprt::conditional_cast(
        from_integer(0, unsignedbv_typet{width}), type));
      if(zero)
        return converted;
      auto result = select(invalid());
      result.add("#zero_x_value") = std::move(converted);
      return result;
    };
    if(expr.id() == ID_div || expr.id() == ID_mod)
    {
      const auto &divisor = to_binary_expr(expr).op1();
      const notequal_exprt valid{
        divisor, verilog_from_integer(0, divisor.type())};
      if(is_known_true(valid))
        return expr;
      return guarded(
        is_known_true(not_exprt{valid}) ? false_exprt{}
                                        : static_cast<exprt>(valid));
    }
    if(expr.id() == ID_verilog_bit_select)
    {
      const auto &select = to_verilog_bit_select_expr(expr);
      const auto &type = select.src().type();
      const auto *array =
        type.id() == ID_array ? &to_verilog_array_type(type) : nullptr;
      const auto low =
        array ? array->offset() : to_verilog_vector_type(type).offset();
      const auto size = array ? array->size_int() : verilog_bits(type);
      if(auto valid = index_in_range(select.index(), low, low + size - 1))
      {
        // Keep a repeated lookup, e.g. of the next enum value, a constant.
        if(is_known_true(*valid))
        {
          if(tree_size_exceeds(expr, auxiliary_wire_threshold))
            return expr;
          const auto value = simplify_expr(verilog_lowering(expr), ns);
          return value.is_constant()
                   ? typecast_exprt::conditional_cast(value, expr.type())
                   : expr;
        }
        return guarded(*valid);
      }
    }
    else
    {
      if(zero)
        return expr;
      // The lowering of explicit x/z gives x for the missing bits.
      if(has_unknown_literal(expr))
        return expr;
      // The normal indexed slice zero-fills missing bits. Slice all ones
      // with the same coordinates to identify just those missing bits.
      auto mask = expr;
      auto &src = to_verilog_indexed_part_select_plus_or_minus_expr(mask).src();
      src = verilog_from_integer(-1, src.type());
      exprt result =
        bitor_exprt{expr, bitand_exprt{invalid(), bitnot_exprt{mask}}};
      result.add("#zero_x_value") = expr;
      return result;
    }
  }

  return expr;
}

/*******************************************************************\

Function: verilog_rtl_buildert::assign_input_parameters

  Inputs:

 Outputs:

 Purpose: Assigns the actuals of a function or task call to the input
          parameters. All actuals are evaluated before any parameter
          is assigned: an actual may read a parameter of an enclosing
          call of the same function, which must not yet be overwritten
          by the arguments of this call.

\*******************************************************************/

void verilog_rtl_buildert::assign_input_parameters(
  const code_typet::parameterst &parameters,
  const exprt::operandst &actuals,
  statet &state)
{
  PRECONDITION(parameters.size() == actuals.size());

  // the input parameters, with the values of their actuals
  std::vector<std::pair<symbol_exprt, exprt>> assignments;

  for(std::size_t i = 0; i < parameters.size(); i++)
  {
    if(parameters[i].get_bool(ID_input))
    {
      const symbolt &parameter_symbol =
        ns.lookup(parameters[i].get_identifier());
      assignments.emplace_back(
        parameter_symbol.symbol_expr(), substitute(actuals[i], state));
    }
  }

  for(auto &assignment : assignments)
    assign_to(assignment.first, std::move(assignment.second), state, true);
}

/*******************************************************************\

Function: verilog_rtl_buildert::save_bindings

  Inputs:

 Outputs:

 Purpose: Saves the bindings of the symbols with the given prefix,
          i.e., the parameters and locals of a function or task.

\*******************************************************************/

verilog_rtl_buildert::saved_bindingst verilog_rtl_buildert::save_bindings(
  const statet &state,
  const std::string &prefix)
{
  saved_bindingst saved;

  auto save = [&prefix](const statet::value_mapt &src, statet::value_mapt &dest)
  {
    for(auto &entry : src)
      if(entry.first.starts_with(prefix))
        dest.insert(entry);
  };

  save(state.values, saved.values);
  save(state.blocking_values, saved.blocking_values);

  return saved;
}

/*******************************************************************\

Function: verilog_rtl_buildert::restore_bindings

  Inputs:

 Outputs:

 Purpose: Restores the bindings of the symbols with the given prefix
          to the saved ones; bindings that have no saved counterpart
          are removed.

\*******************************************************************/

void verilog_rtl_buildert::restore_bindings(
  statet &state,
  const std::string &prefix,
  saved_bindingst saved)
{
  auto restore = [&prefix](statet::value_mapt &dest, statet::value_mapt &src)
  {
    for(auto it = dest.begin(); it != dest.end();)
    {
      if(it->first.starts_with(prefix))
        it = dest.erase(it);
      else
        ++it;
    }

    for(auto &entry : src)
      dest.insert(std::move(entry));
  };

  restore(state.values, saved.values);
  restore(state.blocking_values, saved.blocking_values);
}

exprt verilog_rtl_buildert::plusarg_choice(
  const exprt &query,
  const typet &type)
{
  if(has_subexpr(
       query,
       [](const exprt &e)
       { return e.id() == ID_symbol || e.id() == ID_nondet_symbol; }))
    return unknown_value(type);

  const auto found = plusarg_choices.find({query, type});
  if(found != plusarg_choices.end())
    return found->second;

  // An unassigned variable, which holds its value. Initial values that read
  // it use the value that it starts with.
  const auto name = "$plusarg" + std::to_string(plusarg_choices.size());
  symbolt symbol{id2string(module) + "::" + name, type, ID_Verilog};
  symbol.base_name = symbol.pretty_name = name;
  symbol.module = module;
  symbol.is_auxiliary = symbol.is_lvalue = symbol.is_state_var = true;
  auxiliary_symbol_table.add(symbol);
  rtl.auxiliary_symbols.push_back(symbol);
  rtl.variables.insert(symbol.name);
  rtl.initial_values[symbol.name].emplace(
    whole_slice(symbol.symbol_expr()), symbol.symbol_expr());
  if(has_four_state_bits(type))
    released_variables.insert(symbol.name); // e.g., +V=z
  return plusarg_choices
    .emplace(std::make_pair(query, type), symbol.symbol_expr())
    .first->second;
}

exprt verilog_rtl_buildert::plusargs(
  const function_call_exprt &call,
  statet &state)
{
  // The simulator may be given any plusargs (1800-2017 21.6).
  const auto &name = to_verilog_identifier_expr(call.function()).base_name();
  exprt query{name};
  query.add_to_operands(substitute(call.arguments()[0], state));
  const auto found = plusarg_choice(query, bool_typet{});
  if(name == "$value$plusargs")
  {
    if(!state.scheduled)
      throw errort().with_location(call.source_location())
        << "$value$plusargs requires a procedural statement";
    // The variable keeps its value if there is no match. The value depends on
    // the format and the width, and may have x/z bits.
    const auto &lhs = call.arguments()[1];
    const auto width = verilog_bits_opt(lhs.type());
    exprt value;
    if(
      !width.has_value() ||
      (semantics.four_state && is_four_valued(lhs.type())))
      value = unknown_value(lhs.type());
    else
    {
      typet type = unsignedbv_typet{numeric_cast_v<std::size_t>(*width)};
      type.set(ID_C_verilog_vector_type, ID_verilog_logic);
      value = typecast_exprt{plusarg_choice(query, type), lhs.type()};
    }
    assign_to(
      lhs,
      if_exprt{found, std::move(value), substitute(lhs, state), lhs.type()},
      state,
      true);
  }
  return typecast_exprt{found, call.type()};
}

/*******************************************************************\

Function: verilog_rtl_buildert::expand_function_call

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::expand_function_call(
  const function_call_exprt &call,
  statet &state)
{
  auto &function = to_symbol_expr(call.function());
  const symbolt &symbol = ns.lookup(function.identifier());

  if(symbol.type.id() != ID_code)
  {
    throw errort().with_location(call.source_location())
      << "function call expects function argument";
  }

  auto &code_type = to_code_type(symbol.type);

  if(code_type.return_type() == empty_typet{})
  {
    throw errort().with_location(call.source_location())
      << "function call cannot call task";
  }

  // the local symbols of the function are not part
  // of the RTL representation
  cycle_local_prefixes.insert(id2string(symbol.name) + '.');

  auto &parameters = code_type.parameters();
  auto &actuals = call.arguments();

  if(parameters.size() != actuals.size())
  {
    throw errort().with_location(call.source_location())
      << "wrong number of arguments";
  }

  // The writes would be lost elsewhere (1800-2017 13.4.3).
  if(
    !state.scheduled && std::any_of(
                          parameters.begin(),
                          parameters.end(),
                          [](const code_typet::parametert &parameter)
                          { return parameter.get_bool(ID_output); }))
  {
    throw errort().with_location(call.source_location())
      << "call with output arguments requires a procedural statement";
  }

  // The return value is assigned to the symbol
  // with the function's name.
  const symbolt &return_symbol =
    ns.lookup(id2string(symbol.name) + "." + id2string(symbol.base_name));

  tf_framet tf_frame;
  tf_frame.return_value = return_symbol.symbol_expr();
  tf_frame.automatic = symbol.type.get(ID_verilog_lifetime) == ID_automatic;
  framest body_frames{nullptr, &tf_frame};

  // remember the guard
  auto entry_guard = state.guard;

  // The call may be nested in another call of the same function, e.g.,
  // as an argument or in a recursive call. The bindings of the
  // parameters and locals of that call are saved, and restored once
  // this call has been expanded.
  const auto prefix = id2string(symbol.name) + '.';
  auto saved = save_bindings(state, prefix);

  // do assignments to input parameters
  assign_input_parameters(parameters, actuals, state);

  // the body
  initialize_automatic_locals(symbol, state, body_frames);

  for(auto &body_statement : symbol.value.operands())
    build_statement(to_verilog_statement(body_statement), state, body_frames);

  // merge in edges from 'return' statements, if any
  for(auto &return_state : tf_frame.return_states)
  {
    statet current(state);
    merge(conjunction(return_state.guard), return_state, current, state);
  }

  // restore the guard
  state.guard = std::move(entry_guard);

  // the result is the value of the return symbol
  auto result = typecast_exprt::conditional_cast(
    substitute(return_symbol.symbol_expr(), state), call.type());

  // the values of the output parameters
  exprt::operandst output_values;
  output_values.reserve(parameters.size());

  for(std::size_t i = 0; i < parameters.size(); i++)
  {
    if(parameters[i].get_bool(ID_output))
    {
      const symbolt &parameter_symbol =
        ns.lookup(parameters[i].get_identifier());
      output_values.push_back(
        substitute(parameter_symbol.symbol_expr(), state));
    }
    else
      output_values.push_back(nil_exprt{});
  }

  restore_bindings(state, prefix, std::move(saved));

  // do assignments to output parameters
  for(std::size_t i = 0; i < parameters.size(); i++)
    if(parameters[i].get_bool(ID_output))
      assign_to(actuals[i], std::move(output_values[i]), state, true);

  return result;
}

/*******************************************************************\

Function: verilog_rtl_buildert::composed_value

  Inputs:

 Outputs:

 Purpose: Composes the value of the given symbol from the given
          slice values. Slices that are not recorded hold the
          current value of the symbol.

\*******************************************************************/

exprt verilog_rtl_buildert::composed_value(
  const statet::slice_valuest &slice_values,
  const symbol_exprt &symbol)
{
  auto whole = whole_slice(symbol);

  // Rebuild static element writes in declaration order, retaining the
  // original array for unwritten lanes and subsequent dynamic updates.
  if(
    semantics.four_state && symbol.type().id() == ID_array &&
    !slice_values.empty() &&
    slice_values.begin()->second.type().id() != ID_array)
  {
    const auto &array = to_array_type(symbol.type());
    const auto width = verilog_bits(array.element_type());
    exprt::operandst elements;
    for(mp_integer low = 0; low < whole.width(); low += width)
      elements.push_back(typecast_exprt::conditional_cast(
        sub_slice_value(slice_values, {low, low + width - 1}, symbol),
        array.element_type()));
    return array_exprt{std::move(elements), array};
  }

  // the fragment boundaries
  std::set<mp_integer> cut_points;

  cut_points.insert(whole.lower);
  cut_points.insert(whole.higher + 1);

  for(auto &entry : slice_values)
  {
    cut_points.insert(entry.first.lower);
    cut_points.insert(entry.first.higher + 1);
  }

  // the fragment values, from least to most significant
  exprt::operandst fragments;

  for(auto it = cut_points.begin(); it != cut_points.end();)
  {
    auto next = std::next(it);
    if(next == cut_points.end())
      break;

    verilog_rtl_slicet fragment{*it, *next - 1};
    it = next;

    fragments.push_back(fragment_value(slice_values, fragment, symbol));
  }

  DATA_INVARIANT(!fragments.empty(), "symbol must have at least one fragment");

  if(fragments.size() == 1)
    return typecast_exprt::conditional_cast(fragments.front(), symbol.type());

  // concatenations take the most significant operand first
  std::reverse(fragments.begin(), fragments.end());

  auto width = numeric_cast_v<std::size_t>(whole.width());

  if(semantics.four_state && ::is_four_valued(symbol))
    return concatenation_exprt{std::move(fragments), symbol.type()};

  // The fragments may have aggregate types; the concatenation requires
  // their bit-level representation.
  for(auto &fragment : fragments)
    fragment = to_bitvector(fragment);

  return typecast_exprt::conditional_cast(
    concatenation_exprt{std::move(fragments), unsignedbv_typet{width}},
    symbol.type());
}

/*******************************************************************\

Function: verilog_rtl_buildert::sub_slice_value

  Inputs:

 Outputs:

 Purpose: Composes the value of the given slice of the given symbol
          from the given slice values. Like composed_value, but
          restricted to the fragments within the slice.

\*******************************************************************/

exprt verilog_rtl_buildert::sub_slice_value(
  const statet::slice_valuest &slice_values,
  const verilog_rtl_slicet &slice,
  const symbol_exprt &symbol)
{
  // the fragment boundaries within the slice
  std::set<mp_integer> cut_points;

  cut_points.insert(slice.lower);
  cut_points.insert(slice.higher + 1);

  for(auto &entry : slice_values)
  {
    if(entry.first.lower > slice.lower && entry.first.lower <= slice.higher)
      cut_points.insert(entry.first.lower);
    if(entry.first.higher >= slice.lower && entry.first.higher < slice.higher)
      cut_points.insert(entry.first.higher + 1);
  }

  // the fragment values, from least to most significant
  exprt::operandst fragments;

  for(auto it = cut_points.begin(); it != cut_points.end();)
  {
    auto next = std::next(it);
    if(next == cut_points.end())
      break;

    verilog_rtl_slicet fragment{*it, *next - 1};
    it = next;

    fragments.push_back(fragment_value(slice_values, fragment, symbol));
  }

  DATA_INVARIANT(!fragments.empty(), "slice must have at least one fragment");

  auto width = numeric_cast_v<std::size_t>(slice.width());
  typet result_type =
    width == 1 ? typet{bool_typet{}} : typet{unsignedbv_typet{width}};

  if(
    semantics.four_state &&
    (::is_four_valued(symbol) ||
     (symbol.type().id() == ID_array &&
      ::is_four_valued(to_array_type(symbol.type()).element_type()))))
  {
    result_type = verilog_unsignedbv_typet{width};
    if(fragments.size() > 1)
    {
      std::reverse(fragments.begin(), fragments.end());
      return concatenation_exprt{std::move(fragments), result_type};
    }
  }
  if(fragments.size() == 1)
    return typecast_exprt::conditional_cast(fragments.front(), result_type);

  // The fragments may have aggregate types; the concatenation requires
  // their bit-level representation.
  for(auto &fragment : fragments)
    fragment = to_bitvector(fragment);

  // concatenations take the most significant operand first
  std::reverse(fragments.begin(), fragments.end());

  return concatenation_exprt{std::move(fragments), unsignedbv_typet{width}};
}

/*******************************************************************\

Function: verilog_rtl_buildert::extract_range

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::extract_range(
  const exprt &value,
  const verilog_rtl_slicet &from,
  const verilog_rtl_slicet &sub)
{
  PRECONDITION(from.lower <= sub.lower && sub.higher <= from.higher);

  if(sub == from)
    return value;
  if(
    semantics.four_state && value.type().id() == ID_array &&
    ::is_four_valued(to_array_type(value.type()).element_type()))
  {
    const auto &array = to_verilog_array_type(value.type());
    const auto width = verilog_bits(array.element_type());
    // Only materialize the requested words of an unpacked bank.
    const auto first = (sub.lower - from.lower) / width;
    const auto end = (sub.higher - from.lower) / width + 1;
    exprt::operandst parts;
    for(auto i = end; i > first; --i)
      parts.emplace_back(
        index_exprt{value, from_integer(i - 1, array.index_type())});
    const auto size = numeric_cast_v<size_t>((end - first) * width);
    const auto start = from.lower + first * width;
    return extract_range(
      parts.size() == 1
        ? parts.front()
        : concatenation_exprt{std::move(parts), verilog_unsignedbv_typet{size}},
      {start, start + size - 1},
      sub);
  }
  if(semantics.four_state && ::is_four_valued(value))
    return extractbits_exprt{
      value,
      from_integer(sub.lower - from.lower, integer_typet{}),
      verilog_unsignedbv_typet{numeric_cast_v<std::size_t>(sub.width())}};

  // A packed struct/union/array does not have a bit-vector type; its
  // bit-level layout (1800-2017 7.2.1) is only realized by to_bitvector.
  // Select the parts of the value that hold the range, rather than
  // extracting the range from the flattening of the entire value.
  return extract_bits(
    value, sub.lower - from.lower, numeric_cast_v<std::size_t>(sub.width()));
}

/*******************************************************************\

Function: verilog_rtl_buildert::write_slice

  Inputs:

 Outputs:

 Purpose: Records the value of a slice. Any previously recorded
          overlapping slice is split so that the slices in the
          map remain pairwise disjoint.

\*******************************************************************/

void verilog_rtl_buildert::write_slice(
  statet::slice_valuest &slice_values,
  const verilog_rtl_slicet &slice,
  exprt value)
{
  for(auto it = slice_values.begin(); it != slice_values.end();)
  {
    if(it->first.overlaps(slice))
    {
      auto old_slice = it->first;
      auto old_value = it->second;
      it = slice_values.erase(it);

      // keep the part below the new slice, if any
      if(old_slice.lower < slice.lower)
      {
        verilog_rtl_slicet below{old_slice.lower, slice.lower - 1};
        slice_values.emplace(below, extract_range(old_value, old_slice, below));
      }

      // keep the part above the new slice, if any
      if(old_slice.higher > slice.higher)
      {
        verilog_rtl_slicet above{slice.higher + 1, old_slice.higher};
        slice_values.emplace(above, extract_range(old_value, old_slice, above));
      }
    }
    else
      ++it;
  }

  slice_values.emplace(slice, std::move(value));
}

/*******************************************************************\

Function: verilog_rtl_buildert::fragment_value

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::fragment_value(
  const statet::slice_valuest &slice_values,
  const verilog_rtl_slicet &fragment,
  const symbol_exprt &symbol)
{
  for(auto &entry : slice_values)
  {
    if(
      entry.first.lower <= fragment.lower &&
      fragment.higher <= entry.first.higher)
    {
      return extract_range(entry.second, entry.first, fragment);
    }
  }

  // not recorded: the fragment holds its current value
  return slice_of(symbol, fragment);
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_assign

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_assign(
  const verilog_assignt &assign,
  statet &state,
  bool blocking)
{
  auto rhs = substitute(assign.rhs(), state);

  // Can the rhs be simplified to a constant, for propagation?
  // Explicit x/z stay visible: the conversion to the two-valued
  // representation would fold them to 0 before they are committed.
  auto rhs_simplified = fold_and_simplify(rhs);

  if(rhs_simplified.is_constant() && !has_unknown_literal(rhs))
    rhs = rhs_simplified;

  if(blocking || !state.scheduled)
    assign_to(assign.lhs(), std::move(rhs), state, blocking);
  else if(!is_dead(state))
  {
    auto lhs = assign.lhs();
    capture_indices(lhs, state);
    state.scheduled->push_back(
      {std::move(lhs), std::move(rhs), conjunction(state.guard)});
  }
}

// The target indices, like the RHS, are evaluated in the active region.
// Leave the base untouched so the update can use the final blocking value.
void verilog_rtl_buildert::capture_indices(exprt &lhs, statet &state)
{
  if(lhs.id() == ID_concatenation)
  {
    for(auto &op : lhs.operands())
      capture_indices(op, state);
  }
  else if(!lhs.operands().empty())
  {
    capture_indices(lhs.operands().front(), state);
    for(std::size_t i = 1; i < lhs.operands().size(); ++i)
      lhs.operands()[i] = substitute(lhs.operands()[i], state);
  }
}

void verilog_rtl_buildert::build_process(
  const verilog_statementt &body,
  statet &state)
{
  std::vector<statet::scheduledt> scheduled;
  state.scheduled = &scheduled;
  build_statement(body, state, framest{});
  state.scheduled = nullptr;

  // NBA updates follow all blocking writes (1800-2017 4.9.4). Use a
  // fresh substitution map so captured indices are not evaluated again
  // against later blocking assignments.
  statet nba;
  nba.values = state.blocking_values;
  for(auto &write : scheduled)
  {
    nba.guard = {write.guard};
    assign_to(write.lhs, std::move(write.rhs), nba, false);
  }
  state.values = std::move(nba.values);
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_compound_assign

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_compound_assign(
  const verilog_assignt &assign,
  statet &state,
  irep_idt op_id)
{
  // turn lhs op= rhs into lhs = lhs op rhs
  auto rhs = substitute(
    binary_exprt{assign.lhs(), op_id, assign.rhs(), assign.rhs().type()},
    state);

  // Can the rhs be simplified to a constant, for propagation?
  auto rhs_simplified = fold_and_simplify(rhs);

  if(rhs_simplified.is_constant())
    rhs = rhs_simplified;

  assign_to(assign.lhs(), std::move(rhs), state, true);
}

/*******************************************************************\

Function: verilog_rtl_buildert::assign_to

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::assign_to(
  const exprt &lhs,
  exprt rhs,
  statet &state,
  bool blocking,
  bool continuous)
{
  if(lhs.id() == ID_concatenation)
  {
    // split it up, from right to left
    mp_integer offset = 0;

    for(auto it = lhs.operands().rbegin(); it != lhs.operands().rend(); it++)
    {
      auto offset_constant = from_integer(offset, integer_typet{});
      auto width = get_width(it->type());

      exprt part;

      if(semantics.four_state && ::is_four_valued(rhs))
        part = typecast_exprt::conditional_cast(
          extractbits_exprt{
            rhs,
            offset_constant,
            verilog_unsignedbv_typet{numeric_cast_v<std::size_t>(width)}},
          it->type());
      else if(width == 1 && it->type().id() == ID_bool)
        part = extractbit_exprt{rhs, std::move(offset_constant)};
      else
      {
        part = extractbits_exprt{
          rhs,
          std::move(offset_constant),
          unsignedbv_typet{numeric_cast_v<std::size_t>(width)}};
      }

      assign_to(
        *it, std::move(part), state, blocking, continuous); // recursive call

      offset += width;
    }

    return;
  }

  if(
    auto lhs_opt =
      semantics.four_state && continuous
        ? decompose(
            lhs,
            [this, &state](const exprt &i) { return constant_index(i, state); })
        : decompose_lhs(lhs, state))
  {
    auto whole = whole_slice(lhs_opt->symbol);
    auto slice = lhs_opt->slice;

    // Bits outside of the symbol are ignored (1800-2017 11.5.1).
    if(slice.lower < whole.lower || slice.higher > whole.higher)
    {
      auto clipped_lower = std::max(slice.lower, whole.lower);
      auto clipped_higher = std::min(slice.higher, whole.higher);

      if(clipped_lower > clipped_higher)
        return; // nothing to assign

      verilog_rtl_slicet clipped{clipped_lower, clipped_higher};
      rhs = extract_range(rhs, slice, clipped);
      slice = clipped;
    }

    if(
      !semantics.four_state && lhs.id() == ID_member &&
      !has_four_state_bits(lhs.type()))
      rhs = known_value(rhs, ns);
    record_assignment(lhs_opt->symbol, slice, std::move(rhs), state, blocking);
  }
  else
  {
    // Not a constant slice, e.g., an array element with a
    // non-constant index. Rewrite into an assignment to the
    // whole symbol.
    auto lowered = lower_lhs(lhs, std::move(rhs), state, blocking);
    if(
      continuous && !ns.lookup(lowered.symbol.get_identifier()).is_lvalue &&
      ((semantics.four_state && ::is_four_valued(lowered.symbol)) ||
       lowered.symbol.type().id() == ID_unsignedbv ||
       lowered.symbol.type().id() == ID_signedbv))
    {
      // A net_lvalue requires a constant select (1800-2017, A.8.5).
      // Preserving the old word here would feed the resolved net back
      // into its own driver on every bit outside the selection.
      throw errort{}.with_location(lhs.source_location())
        << "unsupported non-constant select of a net lvalue";
    }
    if(
      !blocking && !continuous && lhs.id() == ID_verilog_bit_select &&
      to_verilog_bit_select_expr(lhs).src().id() == ID_symbol &&
      lowered.symbol.type().id() == ID_array &&
      to_verilog_array_type(lowered.symbol.type()).is_unpacked())
      process_word_updates[lowered.symbol.get_identifier()] = lowered.value;

    record_assignment(
      lowered.symbol,
      whole_slice(lowered.symbol),
      std::move(lowered.value),
      state,
      blocking);
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::record_assignment

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::record_assignment(
  const symbol_exprt &symbol,
  const verilog_rtl_slicet &slice,
  exprt value,
  statet &state,
  bool blocking)
{
  const auto &identifier = symbol.identifier();
  if(!semantics.four_state && !has_four_state_bits(symbol.type()))
    value = known_value(value, ns, bind_plane(identifier, true));
  value = bind_value(std::move(value), identifier);
  if(blocking)
  {
    write_slice(state.blocking_values[identifier], slice, value);
    if(state.scheduled)
      return; // build_process starts the NBA region with these values
  }

  auto &values = state.values[identifier];

  if(!blocking && !state.guard.empty() && !state.guard.front().is_true())
  {
    auto updated = values;
    write_slice(updated, slice, std::move(value));
    statet::slice_valuest merged;
    merge_slices(state.guard.front(), updated, values, symbol, merged);
    values = std::move(merged);
  }
  else
    write_slice(values, slice, std::move(value));
}

/*******************************************************************\

Function: verilog_rtl_buildert::slice_values_of

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

const verilog_rtl_buildert::statet::slice_valuest &
verilog_rtl_buildert::slice_values_of(
  const statet::value_mapt &value_map,
  const irep_idt &identifier)
{
  static const statet::slice_valuest empty_slice_values;

  auto it = value_map.find(identifier);
  return it == value_map.end() ? empty_slice_values : it->second;
}

/*******************************************************************\

Function: verilog_rtl_buildert::covers

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool verilog_rtl_buildert::covers(
  const statet::slice_valuest &slice_values,
  const verilog_rtl_slicet &fragment)
{
  for(auto &entry : slice_values)
    if(entry.first.overlaps(fragment))
      return true;

  return false;
}

/*******************************************************************\

Function: verilog_rtl_buildert::merge_slices

  Inputs:

 Outputs:

 Purpose: Merges the slice values assigned to one identifier in the
          two branches. The slices assigned in the two branches may
          differ, and may overlap. They are split into fragments at
          the slice boundaries of both branches.

\*******************************************************************/

void verilog_rtl_buildert::merge_slices(
  const exprt &cond,
  const statet::slice_valuest &then_map,
  const statet::slice_valuest &else_map,
  const symbol_exprt &symbol_expr,
  statet::slice_valuest &dest_map)
{
  std::set<mp_integer> cut_points;

  for(auto &entry : then_map)
  {
    cut_points.insert(entry.first.lower);
    cut_points.insert(entry.first.higher + 1);
  }

  for(auto &entry : else_map)
  {
    cut_points.insert(entry.first.lower);
    cut_points.insert(entry.first.higher + 1);
  }

  for(auto it = cut_points.begin(); it != cut_points.end();)
  {
    auto next = std::next(it);
    if(next == cut_points.end())
      break;

    verilog_rtl_slicet fragment{*it, *next - 1};
    it = next;

    // only fragments that are assigned in at least one branch
    if(!covers(then_map, fragment) && !covers(else_map, fragment))
      continue;

    auto then_value = fragment_value(then_map, fragment, symbol_expr);
    auto else_value = fragment_value(else_map, fragment, symbol_expr);

    exprt merged;

    // A guarded whole-word nonblocking write keeps its choice between the
    // updated and the original memory, which commit_ram_port matches.
    const auto word_update =
      process_word_updates.find(symbol_expr.get_identifier());
    auto element_update = [&](const exprt &value) -> const with_exprt *
    {
      if(
        word_update != process_word_updates.end() &&
        value == word_update->second)
        return nullptr;
      return single_array_update(value);
    };
    const auto *then_update = element_update(then_value);
    const auto *else_update = element_update(else_value);
    if(then_value == else_value)
      merged = then_value;
    else if(
      then_update && else_update &&
      then_update->where() == else_update->where() &&
      then_update->old() == else_update->old())
    {
      // c ? (a WITH [i:=v1]) : (a WITH [i:=v2])  is  a WITH [i:=(c ? v1 : v2)]
      exprt element =
        if_exprt{cond, then_update->new_value(), else_update->new_value()};
      element = bind_value(std::move(element), symbol_expr.get_identifier());
      merged = with_exprt{then_update->old(), then_update->where(), element};
    }
    else if(then_update && then_update->old() == else_value)
    {
      // c ? (a WITH [i:=v]) : a  is  a WITH [i:=(c ? v : a[i])], an update
      // of one element instead of a choice between two arrays.
      const auto &index = then_update->where();
      exprt element = if_exprt{
        cond, then_update->new_value(), array_element(else_value, index)};
      element = bind_value(std::move(element), symbol_expr.get_identifier());
      merged = update_array_element(else_value, index, std::move(element));
    }
    else if(else_update && else_update->old() == then_value)
    {
      const auto &index = else_update->where();
      exprt element = if_exprt{
        cond, array_element(then_value, index), else_update->new_value()};
      element = bind_value(std::move(element), symbol_expr.get_identifier());
      merged = update_array_element(then_value, index, std::move(element));
    }
    else
    {
      merged = if_exprt{
        cond,
        then_value,
        typecast_exprt::conditional_cast(else_value, then_value.type())};

      merged = bind_value(std::move(merged), symbol_expr.get_identifier());
    }

    write_slice(dest_map, fragment, std::move(merged));
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::merge_maps

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::merge_maps(
  const exprt &cond,
  const statet::value_mapt &then_map,
  const statet::value_mapt &else_map,
  statet::value_mapt &dest_map)
{
  std::set<irep_idt> identifiers;

  for(auto &entry : then_map)
    identifiers.insert(entry.first);

  for(auto &entry : else_map)
    identifiers.insert(entry.first);

  dest_map.clear();

  for(auto &identifier : identifiers)
  {
    const symbolt &symbol = ns.lookup(identifier);
    const symbol_exprt symbol_expr{identifier, symbol.type};

    merge_slices(
      cond,
      slice_values_of(then_map, identifier),
      slice_values_of(else_map, identifier),
      symbol_expr,
      dest_map[identifier]);
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::merge

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::merge(
  const exprt &cond,
  const statet &then_state,
  const statet &else_state,
  statet &dest)
{
  merge_maps(cond, then_state.values, else_state.values, dest.values);

  merge_maps(
    cond,
    then_state.blocking_values,
    else_state.blocking_values,
    dest.blocking_values);
}

/*******************************************************************\

Function: verilog_rtl_buildert::is_dead

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool verilog_rtl_buildert::is_dead(const statet &state)
{
  for(auto &conjunct : state.guard)
    if(conjunct == false)
      return true;

  return false;
}

/*******************************************************************\

Function: verilog_rtl_buildert::relative_guard

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::relative_guard(
  const statet &state,
  std::size_t base_size)
{
  PRECONDITION(state.guard.size() >= base_size);

  if(is_dead(state))
    return false_exprt{};

  return conjunction(
    exprt::operandst{state.guard.begin() + base_size, state.guard.end()});
}

/*******************************************************************\

Function: verilog_rtl_buildert::merge_guards

  Inputs:

 Outputs:

 Purpose: Computes the path condition at a point where the
          given paths join, e.g., after an if statement or after
          a loop. The paths share the path condition \p base_guard
          at the point where they fork. The joined path condition is
          \p base_guard conjoined with the disjunction of the
          conditions the given paths have added since the fork.

\*******************************************************************/

void verilog_rtl_buildert::merge_guards(
  const exprt::operandst &base_guard,
  const std::vector<const statet *> &states,
  statet &dest)
{
  // base_guard may alias dest.guard
  exprt::operandst result = base_guard;
  exprt::operandst disjuncts;
  bool have_unconditional = false;

  for(auto state : states)
  {
    auto relative = relative_guard(*state, base_guard.size());

    if(relative == true)
    {
      // The paths that join are mutually exclusive, hence
      // at most one of them can be unconditional.
      DATA_INVARIANT(
        !have_unconditional, "at most one joining path is unconditional");
      have_unconditional = true;
    }
    else if(relative != false) // dead paths do not contribute
      disjuncts.push_back(std::move(relative));
  }

  if(have_unconditional)
  {
    // one of the paths is unconditional
  }
  else if(disjuncts.empty())
  {
    // all paths are dead
    result.push_back(false_exprt{});
  }
  else
  {
    // The constant folding recognises complementary disjuncts, e.g.
    // c || !c, which arise when neither branch of an if statement
    // alters the path condition.
    auto disjunction_simplified =
      fold_and_simplify(disjunction(std::move(disjuncts)), true);

    if(disjunction_simplified != true)
      result.push_back(std::move(disjunction_simplified));
  }

  dest.guard = std::move(result);
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_if

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_if(
  const verilog_ift &if_statement,
  statet &state,
  const framest &frames)
{
  auto cond = typecast_exprt::conditional_cast(
    substitute(if_statement.cond(), state), bool_typet{});
  build_branches(
    cond,
    state,
    [&](statet &branch)
    { build_statement(if_statement.then_case(), branch, frames); },
    [&](statet &branch)
    {
      if(if_statement.has_else_case())
        build_statement(if_statement.else_case(), branch, frames);
    });
}

template <typename Then, typename Else>
void verilog_rtl_buildert::build_branches(
  const exprt &condition,
  statet &state,
  Then take_then,
  Else take_else)
{
  const auto cond =
    semantics.four_state ? condition
                         : known_value(condition, ns, bind_plane(module, true));

  // Constant conditions do not branch; the path condition
  // of break, continue and return statements in the branch
  // that is taken becomes the path condition of the if statement.
  auto cond_simplified = fold_and_simplify(cond, true);
  if(
    semantics.four_state && !cond_simplified.is_constant() &&
    !has_subexpr(cond, ID_symbol) && !has_subexpr(cond, ID_nondet_symbol))
    cond_simplified = simplify_expr(verilog_four_state_lowering(cond), ns);

  if(cond_simplified == true)
  {
    take_then(state);
    return;
  }
  else if(cond_simplified == false)
  {
    take_else(state);
    return;
  }

  statet then_state(state), else_state(state);

  then_state.guard.push_back(cond);
  else_state.guard.push_back(not_exprt{cond});

  take_then(then_state);
  take_else(else_state);

  // A branch that has been terminated by a break, continue or return
  // statement does not reach the end of the if statement; what it
  // assigned is carried by the state recorded with that statement,
  // which is merged in at the end of the loop body, the loop or the
  // subroutine (1800-2017 12.8). The values after the if statement are
  // hence those of the other branch. Selecting between the branches
  // would refer to the previous value of a variable twice, e.g., in
  // 'if(c) break; else x++;', and the expression for x would then
  // double in size with every iteration of an unrolled loop.
  const bool then_dead = is_dead(then_state);
  const bool else_dead = is_dead(else_state);

  if(then_dead && !else_dead)
  {
    state.values = std::move(else_state.values);
    state.blocking_values = std::move(else_state.blocking_values);
  }
  else if(else_dead && !then_dead)
  {
    state.values = std::move(then_state.values);
    state.blocking_values = std::move(then_state.blocking_values);
  }
  else
    merge(cond, then_state, else_state, state);

  // The path condition after the if statement is the disjunction of
  // the path conditions of the two branches. These differ from the
  // path condition before the if statement when a branch is
  // terminated by break, continue or return (1800-2017 12.8), or
  // contains a nested statement that is.
  auto base_size = state.guard.size();

  if(
    then_state.guard.size() != base_size + 1 ||
    else_state.guard.size() != base_size + 1)
  {
    merge_guards(state.guard, {&then_state, &else_state}, state);
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::is_check_only

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool verilog_rtl_buildert::is_check_only(const verilog_statementt &statement)
{
  if(statement.id() == ID_skip || is_check(statement.id()))
    return true;
  else if(statement.id() == ID_block)
  {
    for(auto &block_statement : to_verilog_block(statement).statements())
      if(!is_check_only(block_statement))
        return false;
    return true;
  }
  else if(statement.id() == ID_verilog_label_statement)
  {
    return is_check_only(to_verilog_label_statement(statement).statement());
  }
  else
    return false;
}

/*******************************************************************\

Function: verilog_rtl_buildert::case_comparison

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

/*******************************************************************\

Function: verilog_rtl_buildert::pattern_bits

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<std::string>
verilog_rtl_buildert::pattern_bits(const exprt &pattern)
{
  auto width_opt = verilog_bits_opt(pattern.type());

  if(!width_opt.has_value())
    return {};

  auto width = numeric_cast_v<std::size_t>(*width_opt);

  if(pattern.is_constant())
  {
    if(is_four_valued(pattern.type()))
    {
      auto &value = id2string(to_constant_expr(pattern).get_value());

      // pad from the left with '0'
      std::string result(width, '0');

      for(std::size_t bit = 0; bit < width && bit < value.size(); bit++)
        result[width - 1 - bit] = value[value.size() - 1 - bit];

      return result;
    }
    else
    {
      auto value_opt = numeric_cast<mp_integer>(pattern);
      if(!value_opt.has_value())
        return {};

      std::string result(width, '0');

      for(std::size_t bit = 0; bit < width; bit++)
        if(((*value_opt >> bit) % 2) != 0)
          result[width - 1 - bit] = '1';

      return result;
    }
  }
  else if(pattern.id() == ID_concatenation)
  {
    // most significant operand first
    std::string result;

    for(auto &op : pattern.operands())
    {
      auto op_bits = pattern_bits(op);
      if(!op_bits.has_value())
        return {};
      result += *op_bits;
    }

    // Concatenations are unsigned (1800-2017 11.8.1); the type of the
    // pattern may be wider, e.g. owing to the type of the case
    // expression, in which case the value is zero-extended.
    if(result.size() < width)
      result.insert(0, width - result.size(), '0');
    else if(result.size() > width)
      result.erase(0, result.size() - width);

    return result;
  }
  else if(pattern.id() == ID_typecast)
  {
    // The type checker gives all case expressions the max type
    // (1800-2017 12.5), which may widen the pattern.
    auto &op = to_typecast_expr(pattern).op();
    auto op_bits = pattern_bits(op);

    if(!op_bits.has_value())
      return {};

    auto bits = *op_bits;

    if(bits.size() < width)
    {
      const bool is_signed =
        op.type().id() == ID_signedbv || op.type().id() == ID_verilog_signedbv;

      char pad = '0';

      if(is_signed && !bits.empty())
      {
        // sign extension; give up on x/z sign bits
        if(bits.front() != '0' && bits.front() != '1')
          return {};
        pad = bits.front();
      }

      bits.insert(0, width - bits.size(), pad);
    }
    else if(bits.size() > width)
      bits.erase(0, bits.size() - width);

    return bits;
  }
  else
    return {};
}

/*******************************************************************\

Function: verilog_rtl_buildert::is_wildcard_bit

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool verilog_rtl_buildert::is_wildcard_bit(const irep_idt &case_type, char bit)
{
  // 1800-2017 12.5.1: the case items of a plain 'case' statement are
  // compared using 4-state equality, i.e., x and z in a case item are
  // not wildcards. Only casex and casez have wildcards: casez treats
  // z (and ?) bits in a case item as wildcards, whereas casex treats
  // x, z (and ?) bits as wildcards.
  if(case_type == ID_verilog_casex)
    return bit == 'x' || bit == 'z' || bit == '?';
  else if(case_type == ID_verilog_casez)
    return bit == 'z' || bit == '?';
  else
    return false;
}

/*******************************************************************\

Function: verilog_rtl_buildert::case_comparison

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::case_comparison(
  const irep_idt &case_type,
  const exprt &case_operand,
  const exprt &pattern,
  bool lost_unknowns)
{
  PRECONDITION(
    case_type == ID_verilog_case || case_type == ID_verilog_casex ||
    case_type == ID_verilog_casez);

  // The type checker gives the pattern the max type,
  // per 1800-2017 12.5.
  const typet &pattern_type = pattern.type();

  // We need to take care of the wildcards in the pattern, which
  // depend on the kind of the case statement.
  auto bits_opt = pattern_bits(pattern);

  const auto is_unknown = [&](char bit)
  { return bit != '0' && bit != '1' && !is_wildcard_bit(case_type, bit); };
  if(
    !semantics.four_state && lost_unknowns && bits_opt.has_value() &&
    std::any_of(bits_opt->begin(), bits_opt->end(), is_unknown))
    return case_comparison(
      case_type, restore_unknowns(case_operand), pattern, false);

  if(
    !semantics.four_state &&
    (has_unknown_literal(case_operand) || has_unknown_literal(pattern)) &&
    (has_unknown_literal(case_operand) || !bits_opt.has_value()))
  {
    // The operand or the item holds an explicit x or z, which matches as is,
    // or is a wildcard on either side (1800-2017 12.5.1).
    const auto type = make_four_valued(pattern_type);
    const auto lhs = typecast_exprt::conditional_cast(case_operand, type);
    const auto rhs = typecast_exprt::conditional_cast(pattern, type);

    if(case_type == ID_verilog_case)
      return verilog_case_equality_exprt{lhs, rhs};

    const auto l = verilog_four_state_value(lhs, ns, {});
    const auto r = verilog_four_state_value(rhs, ns, {});
    const auto wildcards = [&](const exprt &e) -> exprt
    {
      if(case_type == ID_verilog_casex)
        return bval(e);
      return bitand_exprt{aval(e), bval(e)};
    };
    const auto differ = bitor_exprt{
      bitxor_exprt{aval(l), aval(r)}, bitxor_exprt{bval(l), bval(r)}};
    return equal_exprt{
      bitand_exprt{
        differ, bitnot_exprt{bitor_exprt{wildcards(l), wildcards(r)}}},
      from_integer(0, differ.type())};
  }

  if(bits_opt.has_value())
  {
    // We are using masking based on the pattern: the wildcard bits
    // are masked out, and the remaining bits are compared.
    auto &bits = *bits_opt;
    auto width = bits.size();

    mp_integer mask = 0, comparison_value = 0;
    bool wildcards = false, four_state = false;

    for(std::size_t bit = 0; bit < width; bit++)
    {
      char bit_char = bits[width - 1 - bit];

      if(is_wildcard_bit(case_type, bit_char))
        wildcards = true;
      else if(bit_char == '0' || bit_char == '1')
      {
        mask += mp_integer{1} << bit;

        if(bit_char == '1')
          comparison_value += mp_integer{1} << bit;
      }
      else
      {
        // An x or z bit that is not a wildcard: such a bit is
        // compared using 4-state equality.
        four_state = true;
      }
    }

    if(wildcards && four_state)
    {
      // The case item has both wildcard bits and x or z bits that are
      // not wildcards. The values of the transition system are
      // two-valued, and hence the x or z bits never match.
      return false_exprt{};
    }

    if(wildcards)
    {
      auto mask_type = unsignedbv_typet{width};

      auto case_operand_casted =
        typecast_exprt::conditional_cast(case_operand, mask_type);

      return equal_exprt{
        bitand_exprt{case_operand_casted, from_integer(mask, mask_type)},
        from_integer(comparison_value, mask_type)};
    }

    // No wildcards: fall through to the comparison below, which is
    // a 4-state comparison when the pattern is four-valued.
  }
  else if(is_aval_bval(pattern_type))
  {
    // We are using masking based on the pattern.
    // The aval is the comparison value, and the
    // negation of bval is the mask.
    auto pattern_aval = ::aval(pattern);
    auto pattern_bval = ::bval(pattern);

    // The wildcard bits depend on the kind of the case statement:
    // in the aval/bval encoding, a bit is x when bval=1 and aval=0,
    // and z when bval=1 and aval=1.
    exprt keep_mask;

    if(case_type == ID_verilog_casex)
    {
      // Any bit with bval=1, i.e., x or z, is a wildcard.
      keep_mask = bitnot_exprt{pattern_bval};
    }
    else if(case_type == ID_verilog_casez)
    {
      // Only z bits, i.e., bval=1 and aval=1, are wildcards.
      keep_mask = bitnot_exprt{bitand_exprt{pattern_bval, pattern_aval}};
    }
    else
    {
      // Plain case: no wildcards, compare all bits.
      keep_mask = to_bv_type(pattern_aval.type()).all_ones_expr();
    }

    auto case_operand_lowered = typecast_exprt::conditional_cast(
      case_operand, aval_bval_underlying(pattern_type));
    auto operand_aval =
      typecast_exprt{::aval(case_operand_lowered), pattern_aval.type()};
    auto operand_bval =
      typecast_exprt{::bval(case_operand_lowered), pattern_bval.type()};

    // On the compared bits, require 4-state equality, i.e., both the
    // aval and the bval have to match.
    return and_exprt{
      equal_exprt{
        bitand_exprt{operand_aval, keep_mask},
        bitand_exprt{pattern_aval, keep_mask}},
      equal_exprt{
        bitand_exprt{operand_bval, keep_mask},
        bitand_exprt{pattern_bval, keep_mask}}};
  }

  // 2-valued comparison
  exprt case_operand_casted =
    typecast_exprt::conditional_cast(case_operand, pattern_type);

  return equal_exprt{case_operand_casted, pattern};
}

/*******************************************************************\

Function: verilog_rtl_buildert::case_values

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::case_values(
  const irep_idt &case_type,
  const exprt &values,
  const exprt &case_operand,
  statet &state)
{
  if(values.id() == ID_default)
    return true_exprt{};

  exprt::operandst disjuncts;

  disjuncts.reserve(values.operands().size());

  // The patterns may refer to elaboration-time constants, e.g.
  // parameters, which are substituted so that the wildcard bits
  // of the pattern are known.
  for(auto &pattern : values.operands())
  {
    const auto item = substitute(pattern, state);
    disjuncts.push_back(match_stored_wildcards(
      case_type,
      case_operand,
      item,
      case_comparison(
        case_type, case_operand, item, has_lost_unknowns(case_operand))));
  }

  return disjunction(disjuncts);
}

exprt verilog_rtl_buildert::match_stored_wildcards(
  const irep_idt &case_type,
  const exprt &case_operand,
  const exprt &pattern,
  exprt match)
{
  if(
    case_type == ID_verilog_case || semantics.four_state ||
    (!reads_lost_unknown(case_operand) && !reads_lost_unknown(pattern)))
    return match;

  const unsignedbv_typet word{
    numeric_cast_v<std::size_t>(verilog_bits(pattern.type()))};
  // The same value has the same wildcards in each comparison.
  const auto stored = [&](const exprt &value) -> exprt
  {
    if(!reads_lost_unknown(value))
      return from_integer(0, word);
    auto &choice = wildcard_choices[typecast_exprt{value, word}];
    if(choice.id().empty())
    {
      choice = unknown_value(word);
      set_undecided_unknowns(choice);
    }
    return choice;
  };

  exprt ignore = bitor_exprt{stored(case_operand), stored(pattern)};
  const auto known = [&](const exprt &value)
  { return typecast_exprt::conditional_cast(known_value(value, ns), word); };
  exprt differ = bitxor_exprt{known(case_operand), known(pattern)};
  if(auto bits = pattern_bits(pattern))
  {
    // An x/z of the item that is not a wildcard only matches a wildcard.
    mp_integer wildcards = 0, value = 0, unknown = 0;
    for(const char bit : *bits)
    {
      wildcards = wildcards * 2 + (is_wildcard_bit(case_type, bit) ? 1 : 0);
      value = value * 2 + (bit == '1' ? 1 : 0);
      unknown =
        unknown * 2 +
        (bit != '0' && bit != '1' && !is_wildcard_bit(case_type, bit) ? 1 : 0);
    }
    differ = bitor_exprt{
      bitxor_exprt{known(case_operand), from_integer(value, word)},
      from_integer(unknown, word)};
    ignore = bitor_exprt{ignore, from_integer(wildcards, word)};
  }
  or_exprt result{
    std::move(match),
    equal_exprt{
      bitand_exprt{differ, bitnot_exprt{ignore}}, from_integer(0, word)}};
  result.set("#stored_wildcard", stored_wildcards.size());
  stored_wildcards.push_back({case_type, case_operand, pattern});
  return std::move(result);
}

/// The identifiers that may hold x/z, although two-valued storage has lost it
std::set<irep_idt>
verilog_rtl_buildert::may_hold_unknown(unknown_sourcest from)
{
  const bool release_only = from == unknown_sourcest::RELEASED;
  auto result = released_variables;
  result.insert(rtl.may_release.begin(), rtl.may_release.end());
  if(from == unknown_sourcest::ALL)
    for(const auto &port : to_module_type(ns.lookup(module).type).ports())
      if(port.input() && has_four_state_bits(port.type()))
        result.insert(port.identifier());
  if(!release_only)
  {
    for(const auto *nets :
        {&rtl.literal_nets,
         &rtl.merging_nets,
         &rtl.binary_conflicts,
         &rtl.ambiguous_drives})
      result.insert(nets->begin(), nets->end());
    for(const auto &id : rtl.variables)
    {
      const auto &symbol = ns.lookup(id);
      if(!has_four_state_bits(symbol.type) || rtl.forced.count(id))
        continue;
      const auto definitions = rtl.identifier_map.find(id);
      if(
        definitions != rtl.identifier_map.end() &&
        std::all_of(
          definitions->second.begin(),
          definitions->second.end(),
          [](const auto &d) { return d.second.is_wire(); }))
        continue;
      std::vector<verilog_rtl_slicet> initialized;
      const auto values = rtl.initial_values.find(id);
      if(values != rtl.initial_values.end())
        for(const auto &entry : values->second)
          initialized.push_back(entry.first);
      initialized = merged_ranges(std::move(initialized));
      if(
        initialized.size() != 1 ||
        !(initialized.front() == whole_slice(symbol.symbol_expr())))
        result.insert(id);
    }
  }

  std::map<irep_idt, std::set<irep_idt>> readers;
  const auto assign = [&](const irep_idt &id, const exprt &value)
  {
    if(
      !rtl.auxiliary_wires.count(id) &&
      !has_four_state_bits(ns.lookup(id).type))
      return;
    std::set<irep_idt> sources;
    if(release_only)
      drive_sources(value, sources, true);
    else
      value.visit_pre(
        [&](const exprt &e)
        {
          if(e.id() == ID_symbol)
            sources.insert(e.get(ID_identifier));
          else if(e.id() == ID_nondet_symbol)
            result.insert(id);
        });
    for(const auto &source : sources)
      readers[source].insert(id);
  };
  for(const auto &[id, slices] : rtl.identifier_map)
    for(const auto &entry : slices)
      assign(id, entry.second.value);
  for(const auto &[id, slices] : rtl.initial_values)
    for(const auto &entry : slices)
      assign(id, entry.second);
  for(const auto &[id, drivers] : rtl.resolved_nets)
    for(const auto &driver : drivers)
      assign(id, driver.value);
  // A connection can drive either side.
  for(const auto &constraint : rtl.constraints)
    for(const auto &side : constraint.operands())
      side.visit_pre(
        [&](const exprt &e)
        {
          if(e.id() == ID_symbol)
            for(const auto &other : constraint.operands())
              assign(e.get(ID_identifier), other);
        });

  std::vector<irep_idt> work(result.begin(), result.end());
  while(!work.empty())
  {
    const auto source = work.back();
    work.pop_back();
    for(const auto &id : readers[source])
      if(result.insert(id).second)
        work.push_back(id);
  }
  return result;
}

/// The resolution of net drivers keeps the x/z of nets that are only driven
/// by literals and by other such nets. A driver that tests them is exact.
void verilog_rtl_buildert::keep_exact_nets()
{
  if(restored_unknowns.empty())
    return;
  std::map<irep_idt, bool> exact;
  std::function<bool(const exprt &)> is_exact = [&](const exprt &value)
  {
    return !has_subexpr(
      value,
      [&](const exprt &e)
      {
        if(e.id() != ID_symbol)
          return e.id() == ID_nondet_symbol;
        const auto &id = e.get(ID_identifier);
        const auto entry = exact.emplace(id, false);
        const auto drivers = net_drivers.find(id);
        if(
          entry.second && drivers != net_drivers.end() &&
          declared_nets.count(id) != 0 && !rtl.identifier_map.count(id))
        {
          std::vector<verilog_rtl_slicet> slices;
          bool all = true;
          for(const auto &d : drivers->second)
          {
            slices.push_back(d.drive.slice);
            all = all && is_exact(d.drive.value);
          }
          slices = merged_ranges(std::move(slices));
          exact[id] =
            all && slices.size() == 1 && slices.front() == whole_slice(e);
        }
        return !exact[id];
      });
  };
  dag_rewritert rewrite{
    [&](const exprt &expr) -> exprt
    {
      if(expr.id() != ID_typecast)
        return expr;
      const auto &lost = to_typecast_expr(expr).op().find("#lost_value");
      if(lost.is_nil())
        return expr;
      const auto &value = static_cast<const exprt &>(lost);
      return is_exact(value) ? value : expr;
    }};
  for(auto &entry : net_drivers)
    for(auto &d : entry.second)
      d.drive.value = rewrite(d.drive.value);
}

/// Without a source of x/z, a value has none, and a casez or casex compares
/// as usual. The environment is assumed to drive the inputs of a casez or
/// casex; otherwise, any decoder would have a stored wildcard.
void verilog_rtl_buildert::drop_unneeded_choices()
{
  if(stored_wildcards.empty() && unknown_choices.empty())
    return;

  using sourcest = unknown_sourcest;
  std::map<sourcest, std::set<irep_idt>> unknown;
  const auto may_be_unknown = [&](const exprt &value, sourcest from)
  {
    auto ids = unknown.find(from);
    if(ids == unknown.end())
      ids = unknown.emplace(from, may_hold_unknown(from)).first;
    return has_subexpr(
      value,
      [&](const exprt &e)
      {
        return e.id() == ID_nondet_symbol || e.id() == ID_function_call ||
               (e.id() == ID_symbol && reads_lost_unknown(e) &&
                ids->second.count(e.get(ID_identifier)) != 0);
      });
  };
  std::vector<bool> keep;
  for(const auto &wildcard : stored_wildcards)
  {
    const auto from = wildcard.case_type == ID_verilog_casez
                        ? sourcest::RELEASED
                        : sourcest::INTERNAL;
    keep.push_back(
      may_be_unknown(wildcard.operand, from) ||
      may_be_unknown(wildcard.pattern, from));
  }
  // Neither do the sampled value functions doubt the inputs.
  std::map<std::pair<irep_idt, bool>, bool> known;
  const auto is_known = [&](const exprt &choice)
  {
    const auto value = unknown_choices.find(choice.get(ID_identifier));
    if(value == unknown_choices.end())
      return false;
    const bool tested = is_undecided_unknowns(choice);
    const auto entry = known.emplace(std::pair{value->first, tested}, false);
    if(entry.second)
      entry.first->second = !may_be_unknown(
        value->second, tested ? sourcest::ALL : sourcest::INTERNAL);
    return entry.first->second;
  };

  dag_rewritert rewrite{
    [&](const exprt &expr) -> exprt
    {
      if(expr.id() == ID_nondet_symbol && is_known(expr))
        return from_integer(0, expr.type());
      const auto &index = expr.get("#stored_wildcard");
      return expr.id() == ID_or && !index.empty() &&
                 !keep[safe_string2size_t(id2string(index))]
               ? expr.operands()[0]
               : expr;
    }};
  for(auto &entry : rtl.identifier_map)
    for(auto &definition : entry.second)
      definition.second.value = rewrite(definition.second.value);
  for(auto &entry : rtl.initial_values)
    for(auto &value : entry.second)
      value.second = rewrite(value.second);
  for(auto &entry : rtl.resolved_nets)
    for(auto &driver : entry.second)
      driver.value = rewrite(driver.value);
  for(auto &constraint : rtl.constraints)
    constraint = rewrite(constraint);
  for(auto &property : rtl.properties)
    property.condition = rewrite(property.condition);
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_case

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_case(
  const verilog_case_statement_baset &statement,
  statet &state,
  const framest &frames)
{
  if(statement.operands().size() < 1)
  {
    throw errort().with_location(statement.source_location())
      << "case statement expected to have at least one operand";
  }

  auto case_operand = substitute(statement.case_operand(), state);
  if(has_lost_unknowns(statement.case_operand()))
    set_lost_unknowns(case_operand);

  // We convert the case statement into an if-then-else chain,
  // and any 'default' becomes the final 'else'.
  std::optional<verilog_statementt> chain;

  for(std::size_t i = 1; i < statement.operands().size(); i++)
  {
    auto &case_item = to_verilog_case_item(statement.operands()[i]);

    if(case_item.is_default())
      chain = case_item.case_statement();
  }

  // Iterate over the case items in reverse to build the chain
  // inside out.
  for(std::size_t i = statement.operands().size(); i >= 2; i--)
  {
    auto &case_item = to_verilog_case_item(statement.operands()[i - 1]);

    if(case_item.is_default())
      continue;

    auto cond =
      case_values(statement.id(), case_item.case_value(), case_operand, state);

    if(chain.has_value())
    {
      chain = verilog_ift{
        std::move(cond), case_item.case_statement(), std::move(*chain)};
    }
    else
      chain = verilog_ift{std::move(cond), case_item.case_statement()};
  }

  if(chain.has_value())
    build_statement(*chain, state, frames);
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_incdec

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_incdec(
  const verilog_statementt &statement,
  statet &state)
{
  if(statement.operands().size() != 1)
  {
    throw errort().with_location(statement.source_location())
      << statement.id() << " expected to have one operand";
  }

  auto &op = to_unary_expr(statement).op();

  const bool increment =
    statement.id() == ID_preincrement || statement.id() == ID_postincrement;

  // Per 1800-2017 11.4.2, the increment and decrement operators
  // behave as blocking assignments. A scalar counts as a one-bit vector
  // (1800-2017 6.9), and wraps around in one bit. A packed aggregate is a
  // vector as well (1800-2017 7.2.1, 7.4.1).
  const auto &op_id = op.type().id();
  const typet arithmetic_type =
    op_id == ID_bool || op_id == ID_struct || op_id == ID_union ||
        op_id == ID_array
      ? typet{unsignedbv_typet{
          numeric_cast_v<std::size_t>(verilog_bits(op.type()))}}
      : op.type();
  const auto operand = typecast_exprt::conditional_cast(op, arithmetic_type);
  const auto one = verilog_from_integer(1, arithmetic_type);

  exprt rhs;

  if(increment)
    rhs = plus_exprt{operand, one};
  else
    rhs = minus_exprt{operand, one};

  rhs = typecast_exprt::conditional_cast(rhs, op.type());

  verilog_blocking_assignt assignment{op, std::move(rhs)};
  assignment.add_source_location() = statement.source_location();

  build_assign(assignment, state, true);
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_for

  Inputs:

 Outputs:

 Purpose: Unrolls the loop. The loop guard must evaluate to a
          constant in every iteration.

\*******************************************************************/

void verilog_rtl_buildert::build_for(
  const verilog_fort &statement,
  statet &state,
  const framest &frames)
{
  // the initialization: assignments or declarations with values
  for(auto &init : statement.initialization())
  {
    if(
      init.id() == ID_verilog_blocking_assign ||
      init.id() == ID_verilog_non_blocking_assign)
    {
      build_statement(init, state, frames);
    }
    else if(init.id() == ID_decl)
    {
      // turn into blocking assignments
      for(auto &declarator : to_verilog_decl(init).declarators())
      {
        DATA_INVARIANT(
          declarator.value().is_not_nil(),
          "for-init declarator must have value");
        automatic_variables.insert(declarator.identifier());
        assign_to(
          declarator.symbol_expr(),
          substitute(declarator.value(), state),
          state,
          true);
      }
    }
    else
    {
      throw errort().with_location(init.source_location())
        << "unexpected initialization in for loop";
    }
  }

  // the frame for the break and continue statements of this loop
  loop_framet loop_frame;
  loop_frame.parent = frames.loop;
  loop_frame.named_block = statement.get(ID_named_block);
  framest body_frames{&loop_frame, frames.tf};

  // The path condition on entry to the loop. The iterations of the
  // loop may narrow the path condition, by means of break, continue
  // and return statements (1800-2017 12.8).
  const auto entry_guard = state.guard;

  // the number of return statements seen before the loop
  const std::size_t returns_before =
    frames.tf == nullptr ? 0 : frames.tf->return_states.size();

  // If no path falls through, the first live edge supplies all values.
  // Including unreachable assignments in the merge can turn a constant
  // induction variable into a symbolic expression at the next guard.
  const auto join = [&](const statet &edge, bool first)
  {
    if(first && is_dead(state))
    {
      state.values = edge.values;
      state.blocking_values = edge.blocking_values;
    }
    else
    {
      statet current(state);
      merge(conjunction(edge.guard), edge, current, state);
    }
  };

  const auto bound = statement.get_size_t(ID_C_bound);
  for(std::size_t iteration = 0;; ++iteration)
  {
    loop_frame.continue_states.clear();

    // The path is dead once the loop has been left by means of
    // a break or return statement.
    if(is_dead(state))
      break;

    // A post-test loop enters once without evaluating its guard. Continue
    // still rejoins at the step, before the next guard evaluation.
    auto guard = iteration == 0 && statement.get_bool(ID_dowhile)
                   ? true_exprt{}
                   : fold_and_simplify(
                       typecast_exprt::conditional_cast(
                         substitute(statement.condition(), state),
                         bool_typet{}),
                       true);

    if(semantics.four_state && !guard.is_constant())
    {
      // Simplify only after truth conversion. Keep the source expression
      // for symbolic exits so that its symbols are packed exactly once.
      auto folded = simplify_expr(verilog_four_state_lowering(guard), ns);
      if(folded.is_constant())
        guard = std::move(folded);
      else if(bound)
      {
        // A nontrue guard exits like a break before the body. The
        // continuing path must still terminate within the unroll limit.
        auto &exit = loop_frame.break_states.emplace_back(state);
        exit.guard.push_back(not_exprt{guard});
        state.guard.push_back(guard);
        guard = true_exprt{};
      }
    }
    if(guard == false)
      break;

    if(guard != true)
    {
      throw errort().with_location(statement.condition().source_location())
        << "RTL construction failed to evaluate loop guard: `"
        << to_string(statement.condition()) << '\'';
    }

    // A frontend-supplied bound limits work, never the modeled behavior.
    if(bound && iteration >= bound)
      throw errort().with_location(statement.source_location())
        << "loop exceeds the unrolling limit of " << bound << " iterations";

    // execute the body
    build_statement(statement.body(), state, body_frames);

    // merge in edges from 'continue' statements, if any
    if(!loop_frame.continue_states.empty())
    {
      std::vector<const statet *> joined_states{&state};

      for(auto &continue_state : loop_frame.continue_states)
      {
        join(continue_state, joined_states.size() == 1);
        joined_states.push_back(&continue_state);
      }

      // The path condition after the body is the disjunction of the
      // path conditions of the paths that reach the end of the body.
      merge_guards(entry_guard, joined_states, state);
    }

    // execute the step statement
    build_statement(statement.inc_statement(), state, body_frames);
  }

  // Merge in edges from 'break' statements, if any. These come
  // in program order, hence process in reverse order.
  auto &break_states = loop_frame.break_states;

  for(auto state_it = break_states.rbegin(); state_it != break_states.rend();
      ++state_it)
    join(*state_it, state_it == break_states.rbegin());

  // The path condition after the loop is the disjunction of the path
  // conditions of the paths that leave the loop, i.e., the path on
  // which the loop guard is false and the paths through the break
  // statements. Restore the entry guard only if no path escaped to
  // an enclosing block, loop or subroutine.
  if(
    !loop_frame.escaped &&
    (frames.tf == nullptr || frames.tf->return_states.size() == returns_before))
  {
    state.guard = entry_guard;
  }
  else
  {
    std::vector<const statet *> exit_states{&state};

    for(auto &break_state : break_states)
      exit_states.push_back(&break_state);

    merge_guards(entry_guard, exit_states, state);
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_function_call

  Inputs:

 Outputs:

 Purpose: Tasks and functions called as a statement are inlined.

\*******************************************************************/

void verilog_rtl_buildert::build_function_call(
  const verilog_function_callt &call,
  statet &state,
  const framest &frames)
{
  if(call.is_system_function_call())
  {
    // System tasks such as $display do not contribute to the RTL
    // representation, but evaluating their arguments may. Others write a
    // value that is not known.
    if(
      to_verilog_identifier_expr(call.function()).base_name() ==
      "$value$plusargs")
    {
      plusargs(to_function_call_expr(static_cast<const exprt &>(call)), state);
      return;
    }
    for(const auto &argument : call.arguments())
      if(is_evaluated_argument(argument))
        substitute(argument, state);
    const auto [first, last] = call.written_arguments();
    for(auto i = first; i < last; i++)
    {
      const auto &lhs = call.arguments()[i];
      assign_to(lhs, unknown_value(lhs.type()), state, true);
    }
    return;
  }

  auto &function = to_symbol_expr(call.function());
  const symbolt &symbol = ns.lookup(function.identifier());

  if(symbol.type.id() != ID_code)
  {
    throw errort().with_location(call.source_location())
      << "expected function or task as first operand";
  }

  // the local symbols of the function or task are not part
  // of the RTL representation
  cycle_local_prefixes.insert(id2string(symbol.name) + '.');

  auto &code_type = to_code_type(symbol.type);
  auto &parameters = code_type.parameters();
  auto &actuals = call.arguments();

  if(parameters.size() != actuals.size())
  {
    throw errort().with_location(call.source_location())
      << "wrong number of arguments";
  }

  // the frame for the return statements of this call
  tf_framet tf_frame;
  tf_frame.automatic = symbol.type.get(ID_verilog_lifetime) == ID_automatic;
  framest body_frames{frames.loop, &tf_frame};

  // A function with a return value may be called as a statement,
  // e.g., in a cast to void (1800-2017 13.4.1). The return value is
  // assigned to the symbol with the function's name, and is discarded.
  const symbolt *return_symbol;
  if(!ns.lookup(
       id2string(symbol.name) + "." + id2string(symbol.base_name),
       return_symbol))
  {
    tf_frame.return_value = return_symbol->symbol_expr();
  }

  // remember the guard
  auto entry_guard = state.guard;

  // The call may be nested in another call of the same function or
  // task, e.g., in an argument. The bindings of the parameters and
  // locals of that call are saved, and restored once this call has
  // been expanded.
  const auto prefix = id2string(symbol.name) + '.';
  auto saved = save_bindings(state, prefix);

  // do assignments to input parameters
  assign_input_parameters(parameters, actuals, state);

  // the body
  initialize_automatic_locals(symbol, state, body_frames);

  for(auto &body_statement : symbol.value.operands())
    build_statement(to_verilog_statement(body_statement), state, body_frames);

  // merge in edges from 'return' statements, if any
  for(auto &return_state : tf_frame.return_states)
  {
    statet current(state);
    merge(conjunction(return_state.guard), return_state, current, state);
  }

  // restore the guard
  state.guard = std::move(entry_guard);

  // the values of the output parameters
  exprt::operandst output_values;
  output_values.reserve(parameters.size());

  for(std::size_t i = 0; i < parameters.size(); i++)
  {
    if(parameters[i].get_bool(ID_output))
    {
      const symbolt &parameter_symbol =
        ns.lookup(parameters[i].get_identifier());
      output_values.push_back(
        substitute(parameter_symbol.symbol_expr(), state));
    }
    else
      output_values.push_back(nil_exprt{});
  }

  restore_bindings(state, prefix, std::move(saved));

  // do assignments to output parameters
  for(std::size_t i = 0; i < parameters.size(); i++)
    if(parameters[i].get_bool(ID_output))
      assign_to(actuals[i], std::move(output_values[i]), state, true);
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_check

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_check(
  const verilog_assert_assume_cover_statementt &statement,
  const irep_idt &label,
  statet &state)
{
  auto kind_opt = property_kind(statement.id());
  CHECK_RETURN(kind_opt.has_value());

  auto identifier = statement.identifier();
  if(statement.id() == ID_verilog_immediate_assert)
  {
    auto &instance = check_instances[identifier];
    if(++instance > 1)
    {
      auto copy = ns.lookup(identifier);
      const auto suffix = "::" + std::to_string(instance);
      identifier = copy.name = id2string(identifier) + suffix;
      copy.base_name = id2string(copy.base_name) + suffix;
      copy.pretty_name = id2string(copy.pretty_name) + suffix;
      if(auxiliary_symbol_table.add(copy))
        throw errort{}.with_location(copy.location)
          << "duplicate check " << identifier;
      rtl.auxiliary_symbols.push_back(std::move(copy));
    }
  }
  auto condition = statement.condition();

  // A 'default disable iff (expr)' (1800-2017 16.15) applies to all
  // concurrent assertions in the module, including procedural concurrent
  // assertions written inside an always/initial block (16.14.6). It does
  // not apply to immediate assertions.
  const bool is_concurrent_assertion =
    statement.id() == ID_verilog_assert_property ||
    statement.id() == ID_verilog_assume_property ||
    statement.id() == ID_verilog_restrict_property ||
    statement.id() == ID_verilog_cover_property ||
    statement.id() == ID_verilog_cover_sequence;

  if(
    is_concurrent_assertion && default_disable_iff.has_value() &&
    condition.id() != ID_sva_disable_iff)
  {
    condition =
      sva_disable_iff_exprt{*default_disable_iff, std::move(condition)};
  }

  if(is_concurrent_assertion)
  {
    // Static variables are sampled before the active region. Only automatic
    // values are captured at the assertion site (1800-2017 16.5.1, 16.14.6).
    auto sampled = sampled_state(state);
    condition = substitute(std::move(condition), sampled);
  }
  else
    condition = substitute(std::move(condition), state);
  if(!semantics.four_state)
    condition = known_property(std::move(condition), ns);

  // The procedural guard uses the active region values in either case.
  using reportt = verilog_rtl_propertyt::reportt;
  auto report = reportt::IMMEDIATE;
  if(const auto deferred = deferred_report(statement); rtl.events && deferred)
    report =
      *deferred == deferred_reportt::FINAL ? reportt::FINAL : reportt::OBSERVED;
  if(
    rtl.events &&
    (is_concurrent_assertion || rtl.events->current ||
     report != reportt::IMMEDIATE) &&
    !state.guard.empty())
    rtl.events->active_guards.emplace(identifier, conjunction(state.guard));
  else if(!state.guard.empty())
  {
    // A cover needs an enabled attempt. A false guard is only a
    // vacuous success for an assertion or assumption.
    if(statement.id() == ID_verilog_cover_sequence)
      condition = sva_and_exprt{
        sva_boolean_exprt{
          conjunction(state.guard), verilog_sva_sequence_typet{}},
        std::move(condition),
        verilog_sva_sequence_typet{}};
    else if(*kind_opt == verilog_rtl_propertyt::kindt::COVER)
      condition = and_exprt{conjunction(state.guard), std::move(condition)};
    else
      condition = verilog_implies_exprt{
        conjunction(state.guard),
        typecast_exprt::conditional_cast(std::move(condition), bool_typet{})};
  }

  // The type checker sets the base name for labeled property
  // statements; immediate checks get the label of the enclosing
  // labeled statement, if any.
  auto property_label =
    statement.base_name().empty() ? label : statement.base_name();

  rtl.properties.emplace_back(
    *kind_opt,
    property_context,
    identifier,
    property_label,
    std::move(condition),
    statement.condition());

  rtl.properties.back().report = report;
  if(rtl.events && rtl.events->current)
    rtl.events->checks.emplace(identifier, *rtl.events->current);

  rtl.properties.back().is_sequence =
    statement.id() == ID_verilog_cover_sequence;
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_statement

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_statement(
  const verilog_statementt &statement,
  statet &state,
  const framest &frames)
{
  if(statement.id() == ID_block)
  {
    for(auto &block_statement : to_verilog_block(statement).statements())
      build_statement(block_statement, state, frames);
  }
  else if(statement.id() == ID_verilog_blocking_assign)
  {
    build_assign(to_verilog_assign(statement), state, true);
  }
  else if(statement.id() == ID_verilog_blocking_assign_plus)
    build_compound_assign(to_verilog_assign(statement), state, ID_plus);
  else if(statement.id() == ID_verilog_blocking_assign_minus)
    build_compound_assign(to_verilog_assign(statement), state, ID_minus);
  else if(statement.id() == ID_verilog_blocking_assign_mult)
    build_compound_assign(to_verilog_assign(statement), state, ID_mult);
  else if(statement.id() == ID_verilog_blocking_assign_div)
    build_compound_assign(to_verilog_assign(statement), state, ID_div);
  else if(statement.id() == ID_verilog_blocking_assign_mod)
    build_compound_assign(to_verilog_assign(statement), state, ID_mod);
  else if(statement.id() == ID_verilog_blocking_assign_bitand)
    build_compound_assign(to_verilog_assign(statement), state, ID_bitand);
  else if(statement.id() == ID_verilog_blocking_assign_bitor)
    build_compound_assign(to_verilog_assign(statement), state, ID_bitor);
  else if(statement.id() == ID_verilog_blocking_assign_bitxor)
    build_compound_assign(to_verilog_assign(statement), state, ID_bitxor);
  else if(statement.id() == ID_verilog_blocking_assign_lshr)
    build_compound_assign(to_verilog_assign(statement), state, ID_verilog_lshr);
  else if(statement.id() == ID_verilog_blocking_assign_lshl)
    build_compound_assign(to_verilog_assign(statement), state, ID_verilog_lshl);
  else if(statement.id() == ID_verilog_blocking_assign_ashr)
    build_compound_assign(to_verilog_assign(statement), state, ID_verilog_ashr);
  else if(statement.id() == ID_verilog_blocking_assign_ashl)
    build_compound_assign(to_verilog_assign(statement), state, ID_verilog_ashl);
  else if(statement.id() == ID_verilog_non_blocking_assign)
  {
    build_assign(to_verilog_assign(statement), state, false);
  }
  else if(statement.id() == ID_if)
  {
    build_if(to_verilog_if(statement), state, frames);
  }
  else if(
    statement.id() == ID_verilog_case || statement.id() == ID_verilog_casex ||
    statement.id() == ID_verilog_casez)
  {
    build_case(to_verilog_case_statement_base(statement), state, frames);
  }
  else if(
    statement.id() == ID_preincrement || statement.id() == ID_predecrement ||
    statement.id() == ID_postincrement || statement.id() == ID_postdecrement)
  {
    build_incdec(statement, state);
  }
  else if(statement.id() == ID_for)
  {
    build_for(to_verilog_for(statement), state, frames);
  }
  else if(statement.id() == ID_break || statement.id() == ID_continue)
  {
    // A named break implements disable. Untargeted jumps skip the
    // single-pass frames of named blocks and reach the nearest real loop.
    auto *target = frames.loop;
    while(target && target->named_block != statement.get(ID_named_block))
    {
      if(!is_dead(state))
        target->escaped = true;
      target = target->parent;
    }
    if(!target)
      throw errort().with_location(statement.source_location())
        << statement.id() << " outside of loop";

    if(!is_dead(state))
    {
      auto &exits = statement.id() == ID_break ? target->break_states
                                               : target->continue_states;
      exits.push_back(state);
    }
    state.guard.push_back(false_exprt{});
  }
  else if(statement.id() == ID_return)
  {
    if(frames.tf == nullptr)
    {
      throw errort().with_location(statement.source_location())
        << "return outside of function or task";
    }

    auto &return_statement = to_verilog_return(statement);

    if(return_statement.has_value())
    {
      if(!frames.tf->return_value.has_value())
      {
        throw errort().with_location(statement.source_location())
          << "return with value requires a function";
      }

      assign_to(
        *frames.tf->return_value,
        substitute(return_statement.value(), state),
        state,
        true);
    }

    // record the state for the merge at the end of the function or
    // task, unless this statement is unreachable
    if(!is_dead(state))
      frames.tf->return_states.push_back(state);

    // the rest of the path is dead
    state.guard.push_back(false_exprt{});
  }
  else if(statement.id() == ID_function_call)
  {
    build_function_call(to_verilog_function_call(statement), state, frames);
  }
  else if(statement.id() == ID_forever)
  {
    throw errort().with_location(statement.source_location())
      << "cannot synthesize `forever'";
  }
  else if(statement.id() == ID_dowhile)
  {
    throw errort().with_location(statement.source_location())
      << "statement `do while' is not supported by RTL construction";
  }
  else if(statement.id() == ID_procedural_continuous_assign)
  {
    // 1800-2017 10.6.1: the procedural continuous assignment "assign
    // lhs = rhs;" is deprecated. Inside a function or task body it is
    // evaluated once, so we may approximate it by a blocking assignment.
    // In a module-level procedural block its continuous semantics (and the
    // matching 'deassign') are not supported, so we keep the error there.
    if(frames.tf == nullptr)
    {
      throw errort().with_location(statement.source_location())
        << "synthesis of procedural continuous assignment not supported";
    }

    for(auto &assignment : statement.operands())
    {
      auto &equal = to_binary_expr(assignment);
      verilog_blocking_assignt blocking_assign{equal.lhs(), equal.rhs()};
      blocking_assign.add_source_location() = assignment.source_location();
      build_assign(blocking_assign, state, true);
    }
  }
  else if(statement.id() == ID_verilog_expect_property)
  {
    throw errort().with_location(statement.source_location())
      << "synthesis of expect property not supported";
  }
  else if(statement.id() == ID_delay)
  {
    // the delay is ignored
    build_statement(to_verilog_delay(statement).body(), state, frames);
  }
  else if(statement.id() == ID_decl)
  {
    // Block-level declarations of static variables do not contribute
    // statements to the RTL representation; the values of declarators
    // yield the initial state. The declared variables are recorded.
    auto &decl = to_verilog_decl(statement);
    auto decl_class = decl.get_class();
    const auto lifetime = decl.find(ID_verilog_lifetime).id();
    const bool automatic =
      lifetime == ID_automatic ||
      (lifetime != ID_static && frames.tf != nullptr && frames.tf->automatic);

    if(
      decl_class != ID_function && decl_class != ID_task &&
      decl_class != ID_typedef)
    {
      for(auto &declarator : decl.declarators())
      {
        auto lhs = declarator.symbol_expr();
        record_variable(lhs.identifier());

        // An automatic variable is initialized on each entry to its
        // block (1800-2017 6.21), like a blocking assignment here, to its
        // initializer or else to the default of its type (6.8). Four-state
        // bits default to X, sampled only in the binary abstraction.
        if(automatic)
        {
          automatic_variables.insert(lhs.get_identifier());
          // assignments to reals are ignored: no value on entry is modelled
          if(has_real(lhs.type()))
          {
            throw errort().with_location(decl.source_location())
              << "automatic real variable: unsupported";
          }
          auto value = declarator.has_value()
                         ? std::optional<exprt>{declarator.value()}
                         : automatic_default(lhs.type(), lhs.get_identifier());
          if(!value.has_value())
          {
            const typet &type = lhs.type();
            throw errort().with_location(decl.source_location())
              << (type.id() == ID_array && has_four_state_bits(type) &&
                      has_two_state_bits(type)
                    ? "automatic array of mixed two/four-state structs: "
                      "unsupported"
                    : "no default value for an automatic variable of this "
                      "type");
          }
          verilog_blocking_assignt assignment{lhs, std::move(*value)};
          assignment.add_source_location() = decl.source_location();
          build_assign(assignment, state, true);
          continue;
        }

        // A static variable declared inside a procedural block with an
        // initializer yields an initial value, exactly like a
        // module-level variable with an initializer. Per IEEE
        // 1800-2017 6.21 and 10.5 the declaration assignment is
        // performed once, before any procedure starts.
        if(declarator.has_value())
        {
          statet init_state;
          write_slice(
            rtl.initial_values[lhs.identifier()],
            whole_slice(lhs),
            substitute(declarator.value(), init_state));
        }
      }
    }
  }
  else if(statement.id() == ID_verilog_label_statement)
  {
    auto &label_statement = to_verilog_label_statement(statement);
    auto &sub_statement = label_statement.statement();

    // the label is passed on to assert/assume/cover statements
    if(is_check(sub_statement.id()))
    {
      build_check(
        to_verilog_assert_assume_cover_statement(sub_statement),
        label_statement.label(),
        state);
    }
    else
      build_statement(sub_statement, state, frames);
  }
  else if(is_check(statement.id()))
  {
    build_check(
      to_verilog_assert_assume_cover_statement(statement), irep_idt{}, state);
  }
  else if(statement.id() == ID_skip)
  {
    // ignore
  }
  else
  {
    throw errort().with_location(statement.source_location())
      << "statement `" << statement.id()
      << "' is not supported by RTL construction";
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::commit

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static std::string
driver_slice(const verilog_rtl_slicet &slice, const typet &type)
{
  // For vectors report the declared coordinates, including ascending ranges.
  mp_integer left = slice.higher, right = slice.lower;
  if(
    type.id() == ID_signedbv || type.id() == ID_unsignedbv ||
    is_four_valued(type))
  {
    auto offset = to_verilog_vector_type(type).offset();
    if(type.get_bool(ID_C_increasing))
    {
      const auto last = offset + verilog_bits(type) - 1;
      left = last - slice.higher;
      right = last - slice.lower;
    }
    else
    {
      left += offset;
      right += offset;
    }
  }
  if(left == right)
    return "[" + integer2string(left) + "]";
  return "[" + integer2string(left) + ":" + integer2string(right) + "]";
}

// A guarded nonblocking word write selects either its with-expression or
// the original memory. Keep the address, data and enables sampled before
// the clock edge (1800-2017 4.9.4), even when another port also writes.
// Returns true if this port was combined with an existing definition.
bool verilog_rtl_buildert::commit_ram_port(
  const irep_idt &id,
  const exprt &value,
  const exprt &clock)
{
  const auto update = process_word_updates.find(id);
  if(update == process_word_updates.end())
    return false;
  const auto memory = ns.lookup(id).symbol_expr();
  const exprt *write = &value;
  exprt::operandst guards;
  while(write->id() == ID_if)
  {
    const auto &branch = to_if_expr(*write);
    if(branch.false_case() == memory)
    {
      guards.push_back(branch.cond());
      write = &branch.true_case();
    }
    else if(branch.true_case() == memory)
    {
      guards.push_back(not_exprt{branch.cond()});
      write = &branch.false_case();
    }
    else
      return false;
  }
  // the saved update of a range-guarded write is if(in_range, store, memory)
  const exprt *saved = &update->second;
  while(saved->id() == ID_if && to_if_expr(*saved).false_case() == memory)
    saved = &to_if_expr(*saved).true_case();
  if(
    *write != *saved || write->id() != ID_with ||
    to_with_expr(*write).old() != memory)
    return false;

  const auto &store = to_with_expr(*write);
  auto enable = conjunction(guards);
  auto &definitions = rtl.identifier_map[id];
  if(definitions.empty())
  {
    first_ram_ports.emplace(
      id, ram_portt{clock, std::move(enable), store.where()});
    return false;
  }
  auto first = first_ram_ports.find(id);
  if(
    first == first_ram_ports.end() || first->second.clock != clock ||
    definitions.size() != 1)
    return false;

  // Different enabled addresses both commit. An enabled collision admits
  // either complete word, since separate processes have no defined NBA
  // order (1800-2017 4.6, 4.7). Unwritten words keep their old contents.
  nondet_symbol_exprt second_wins{
    id2string(id) + "::write_order", bool_typet{}};
  auto allowed = and_exprt{
    enable,
    or_exprt{
      not_exprt{first->second.enable},
      notequal_exprt{first->second.address, store.where()},
      second_wins}};
  auto &previous = definitions.begin()->second.value;
  previous = if_exprt{
    allowed, with_exprt{previous, store.where(), store.new_value()}, previous};
  first_ram_ports.erase(first);
  return true;
}

void verilog_rtl_buildert::commit(
  const statet &state,
  kindt kind,
  const source_locationt &source_location,
  const exprt *clock,
  bool sample_unknowns)
{
  for(auto &value_entry : state.values)
  {
    auto &identifier = value_entry.first;

    // Cycle-local values are visible during the process, with no committed state.
    if(is_cycle_local(identifier))
      continue;
    if(
      (rtl.events || semantics.four_state) &&
      automatic_variables.count(identifier))
    {
      // Each invocation initializes these locals. Their substituted
      // values (including captured NBA targets) never cross processes.
      rtl.variables.erase(identifier);
      continue;
    }

    if(
      semantics.four_state && kind == kindt::WIRE &&
      !value_entry.second.empty() &&
      ns.lookup(identifier).type.id() == ID_array &&
      value_entry.second.begin()->second.type().id() != ID_array)
    {
      for(const auto &[slice, element] : value_entry.second)
        net_drivers[identifier].push_back(
          {{slice, element}, source_location, {}});
      continue;
    }

    // Variables declared with the Verilog 'integer' type are idiomatically
    // used as loop counters and combinational scratch. They are effectively
    // a fresh temporary in each always/initial block, so the same counter
    // may legitimately be assigned by more than one block (e.g. a shared
    // 'for' loop index). Exempt them from the multiple-driver check, which
    // would otherwise flag the reuse as a spurious driver conflict. The
    // driver is still recorded, so a singly-driven 'integer' net (e.g.
    // 'wire integer') keeps its definition. This mirrors verilog_synthesist,
    // which excludes 'integer'-typed symbols from its driver-conflict
    // tracking.
    const symbolt *symbol_ptr;
    bool is_integer = !ns.lookup(identifier, symbol_ptr) &&
                      symbol_ptr->type.get(ID_C_verilog_type) == ID_integer;

    auto &slice_map = rtl.identifier_map[identifier];

    for(auto &slice_entry : value_entry.second)
    {
      auto &slice = slice_entry.first;

      if(
        !rtl.events && !semantics.four_state && clock &&
        state.blocking_values.count(identifier) == 0 &&
        commit_ram_port(identifier, slice_entry.second, *clock))
        continue;

      if(rtl.events && rtl.events->current)
      {
        if(state.blocking_values.count(identifier))
          throw errort().with_location(source_location)
            << "blocking clocked write to " << identifier
            << " in --slang-multi-clock";
        rtl.events->writers.emplace(
          std::make_pair(identifier, slice), *rtl.events->current);
      }

      if(!is_integer || rtl.events || semantics.four_state)
      {
        for(auto &existing : slice_map)
        {
          if(existing.first.overlaps(slice))
          {
            throw errort().with_location(source_location)
              << "`" << identifier << "' has multiple drivers\n  "
              << driver_slice(slice, ns.lookup(identifier).type) << " overlaps "
              << driver_slice(existing.first, ns.lookup(identifier).type)
              << " driven at " << existing.second.driver_location.as_string();
          }
        }
      }

      slice_map.emplace(
        slice,
        verilog_rtl_definitiont{
          kind,
          sample_unknowns && !semantics.four_state
            ? sample_committed_unknowns(
                identifier,
                ns.lookup(identifier).type,
                slice,
                slice_entry.second)
            : slice_entry.second,
          source_location});
    }
  }
}

/// The bit ranges of a variable of \p type that hold x/z (1800-2017 6.3,
/// 6.11), with bit 0 the least significant bit of the packed value.
static void four_state_ranges(
  const typet &type,
  const mp_integer &offset,
  std::vector<std::pair<mp_integer, mp_integer>> &dest)
{
  const auto width = verilog_bits_opt(type);
  if(!width.has_value() || *width < 1)
    return;
  // A packed struct with a four-state member is four-state as a whole
  // (1800-2017 7.2.1).
  if(type.id() == ID_struct && !type.get_bool(ID_packed))
  {
    // the first member is the most significant one
    mp_integer member_offset = offset;
    const auto &components = to_struct_type(type).components();
    for(auto it = components.rbegin(); it != components.rend(); ++it)
    {
      four_state_ranges(it->type(), member_offset, dest);
      member_offset += verilog_bits_opt(it->type()).value_or(0);
    }
    return;
  }
  bool four_state = is_four_valued(type) || is_four_state_vector(type);
  if(type.id() == ID_array)
  {
    std::vector<std::pair<mp_integer, mp_integer>> element;
    four_state_ranges(to_array_type(type).element_type(), 0, element);
    four_state = !element.empty();
  }
  else if(type.id() == ID_struct || type.id() == ID_union)
  {
    for(const auto &component : to_struct_union_type(type).components())
    {
      std::vector<std::pair<mp_integer, mp_integer>> member;
      four_state_ranges(component.type(), 0, member);
      four_state = four_state || !member.empty();
    }
  }
  if(four_state)
    dest.emplace_back(offset, offset + *width - 1);
}

exprt verilog_rtl_buildert::sample_committed_unknowns(
  const irep_idt &identifier,
  const typet &variable_type,
  const verilog_rtl_slicet &slice,
  const exprt &value)
{
  if(!has_unknown_literal(value))
    return value;

  std::set<irep_idt> sources;
  if(drive_sources(value, sources, true))
    released_variables.insert(identifier);

  // The variable is stored with two-valued bits. An explicit x or z
  // committed to a four-state bit is modelled like an x/z net drive: it
  // gets a fresh unconstrained value at this write, which the variable
  // holds until the next write. A two-state bit keeps the conversion
  // to 0 (1800-2017 6.12.2). Reads within the process saw the x/z.
  std::vector<std::pair<mp_integer, mp_integer>> ranges;
  four_state_ranges(variable_type, 0, ranges);

  // the four-state bits of the slice, relative to the slice
  std::vector<bool> unknown_bits(
    numeric_cast_v<std::size_t>(slice.width()), false);
  bool any = false;
  for(const auto &range : ranges)
    for(auto bit = std::max(range.first, slice.lower);
        bit <= std::min(range.second, slice.higher);
        ++bit)
    {
      unknown_bits[numeric_cast_v<std::size_t>(bit - slice.lower)] = true;
      any = true;
    }
  if(!any)
    return known_value(value, ns);

  auto fresh = [&](const typet &type)
  {
    return nondet_symbol_exprt{
      id2string(identifier) + "::committed_x" +
        std::to_string(committed_unknowns++),
      type};
  };
  auto sampled = verilog_sample_drive(value, fresh, ns, bind_plane(identifier));
  if(std::all_of(
       unknown_bits.begin(), unknown_bits.end(), [](bool b) { return b; }))
    return sampled;

  // Mixed: take the four-state bits from the sampled value and the
  // two-state bits from the value converted as before.
  const auto width = unknown_bits.size();
  const unsignedbv_typet word{width};
  const auto sampled_word =
    typecast_exprt::conditional_cast(std::move(sampled), word);
  const auto converted_word =
    typecast_exprt::conditional_cast(known_value(value, ns), word);
  exprt::operandst parts; // most significant first
  for(std::size_t high = width; high > 0;)
  {
    std::size_t low = high - 1;
    while(low > 0 && unknown_bits[low - 1] == unknown_bits[high - 1])
      --low;
    const auto &source = unknown_bits[high - 1] ? sampled_word : converted_word;
    parts.push_back(extractbits_exprt{
      source,
      from_integer(low, integer_typet{}),
      unsignedbv_typet{high - low}});
    high = low;
  }
  return typecast_exprt::conditional_cast(
    concatenation_exprt{std::move(parts), word}, value.type());
}

/*******************************************************************\

Function: verilog_rtl_buildert::mark_self_dependent_wires

  Inputs:

 Outputs:

 Purpose: A wire slice depends on itself if its value reads a bit of
          the slice, or a bit of another slice of the same wire that
          in turn depends on it. For each such slice, the slices whose
          reads close the cycle are recorded; these are the slices in
          the same strongly connected component of the dependency
          graph. Reads of these are later treated as non-determinism.
          Reads of slices that do not lead back to the slice are
          kept as they are, since these are defined separately.

\*******************************************************************/

void verilog_rtl_buildert::mark_self_dependent_wires()
{
  for(auto &identifier_entry : rtl.identifier_map)
  {
    auto &identifier = identifier_entry.first;
    auto &slice_map = identifier_entry.second;

    // only wires are affected; auxiliary wires do not depend on
    // themselves, since they are defined by values computed before
    // they were introduced
    if(
      std::none_of(
        slice_map.begin(),
        slice_map.end(),
        [](const auto &entry) { return entry.second.is_wire(); }) ||
      rtl.auxiliary_wires.count(identifier) != 0)
    {
      continue;
    }

    const symbolt *symbol;
    if(ns.lookup(identifier, symbol))
      continue;

    auto whole = whole_slice(symbol_exprt{identifier, symbol->type});

    // The dependency graph: the slices that a slice reads. The reads
    // are collected once per definition, and then matched against the
    // defined slices.
    using slice_ptrt = const verilog_rtl_slicet *;
    std::map<slice_ptrt, std::vector<slice_ptrt>> successors;

    for(auto &entry : slice_map)
    {
      // A register breaks combinational feedback, even when another
      // element of the same unpacked array is a wire.
      if(!entry.second.is_wire())
        continue;

      // The reads include those via auxiliary wires, which stand for
      // their definitions.
      std::vector<verilog_rtl_slicet> reads;
      std::set<irep_idt> auxiliary_visited;
      collect_reads(
        entry.second.value, identifier, whole, reads, &auxiliary_visited);

      auto &dest = successors[&entry.first];

      for(auto &other : slice_map)
      {
        if(!other.second.is_wire())
          continue;
        for(auto &read : reads)
          if(read.overlaps(other.first))
          {
            dest.push_back(&other.first);
            break;
          }
      }
    }

    // the slices reachable from a slice
    auto reachable = [&successors](slice_ptrt from)
    {
      std::set<slice_ptrt> result;
      std::vector<slice_ptrt> stack = {from};

      while(!stack.empty())
      {
        auto *slice = stack.back();
        stack.pop_back();

        for(auto *successor : successors[slice])
          if(result.insert(successor).second)
            stack.push_back(successor);
      }

      return result;
    };

    std::map<slice_ptrt, std::set<slice_ptrt>> reachable_map;

    for(const auto &entry : successors)
      reachable_map[entry.first] = reachable(entry.first);

    // A slice depends on itself if it can reach itself. The slices in
    // the cycle are those that it reaches and that reach it.
    for(auto &entry : slice_map)
    {
      if(!entry.second.is_wire())
        continue;
      auto &from_slice = reachable_map.at(&entry.first);

      if(from_slice.find(&entry.first) == from_slice.end())
        continue; // not self-dependent

      for(auto *other : from_slice)
      {
        auto &from_other = reachable_map[other];
        if(from_other.find(&entry.first) != from_other.end())
          entry.second.cyclic_slices.push_back(*other);
      }
    }
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::collect_reads

  Inputs:

 Outputs:

 Purpose: Collects the slices of the given identifier that the given
          expression reads. Selects with constant indices are
          resolved to the bits they read; any other read of the
          identifier is assumed to read all of its bits.

\*******************************************************************/

void verilog_rtl_buildert::collect_reads(
  const exprt &expr,
  const irep_idt &identifier,
  const verilog_rtl_slicet &whole,
  std::vector<verilog_rtl_slicet> &dest,
  std::set<irep_idt> *auxiliary_visited)
{
  std::unordered_set<const void *> visited;
  collect_reads(expr, identifier, whole, dest, auxiliary_visited, visited);
}

void verilog_rtl_buildert::collect_reads(
  const exprt &expr,
  const irep_idt &identifier,
  const verilog_rtl_slicet &whole,
  std::vector<verilog_rtl_slicet> &dest,
  std::set<irep_idt> *auxiliary_visited,
  std::unordered_set<const void *> &visited)
{
  // A shared subexpression reads the same slices at each occurrence.
  if(!visited.insert(&expr.read()).second)
    return;

  // the reads in the definition of an auxiliary wire, once per wire
  auto through_auxiliary = [&](const irep_idt &read_identifier)
  {
    if(
      auxiliary_visited != nullptr &&
      rtl.auxiliary_wires.count(read_identifier) != 0 &&
      auxiliary_visited->insert(read_identifier).second)
    {
      for(auto &definition : rtl.identifier_map.at(read_identifier))
        collect_reads(
          definition.second.value,
          identifier,
          whole,
          dest,
          auxiliary_visited,
          visited);
    }
  };

  if(
    expr.id() == ID_symbol || expr.id() == ID_verilog_bit_select ||
    expr.id() == ID_verilog_non_indexed_part_select ||
    expr.id() == ID_verilog_indexed_part_select_plus ||
    expr.id() == ID_verilog_indexed_part_select_minus ||
    expr.id() == ID_member || expr.id() == ID_typecast)
  {
    std::optional<lhst> read_opt;

    // Out-of-range constant indices are errors for lvalues, but yield
    // 'x' when reading (1800-2017 11.5.1); such reads are unresolved.
    try
    {
      read_opt = decompose(
        expr, [this](const exprt &index) { return constant_index(index); });
    }
    catch(const errort &)
    {
    }

    // When the select is resolved, all indices are constants, and
    // hence the only symbol that is read is the base symbol.
    if(read_opt.has_value())
    {
      if(read_opt->symbol.identifier() == identifier)
      {
        // clip to the width of the identifier
        auto lower = std::max(read_opt->slice.lower, whole.lower);
        auto higher = std::min(read_opt->slice.higher, whole.higher);
        if(lower <= higher)
          dest.emplace_back(lower, higher);
      }
      else
        through_auxiliary(read_opt->symbol.get_identifier());

      return;
    }
  }

  // Unresolved: any read of the identifier reads all of its bits.
  if(expr.id() == ID_symbol)
  {
    if(to_symbol_expr(expr).identifier() == identifier)
      dest.push_back(whole);
    else
      through_auxiliary(to_symbol_expr(expr).get_identifier());
    return;
  }

  for(auto &op : expr.operands())
    collect_reads(op, identifier, whole, dest, auxiliary_visited, visited);
}

// The original process (including its checks) still runs through NBA
// replay. Collect the constant reset image separately for frame zero.
void verilog_rtl_buildert::build_reset_values(
  const verilog_statementt &statement,
  statet &reset)
{
  if(statement.id() == ID_block)
  {
    for(const auto &item : to_verilog_block(statement).statements())
      build_reset_values(item, reset);
  }
  else if(!is_check_only(statement))
  {
    if(statement.id() == ID_verilog_non_blocking_assign)
    {
      const auto &assign = to_verilog_assign(statement);
      auto lhs = decompose_lhs(assign.lhs(), reset);
      auto rhs = assign.rhs();
      ns.follow_macros(rhs);
      // Packed arrays can fold to an aggregate of constants.
      auto value = semantics.four_state
                     ? rhs
                     : verilog_constant_folding(fold_system_functions(rhs), ns);
      if(
        lhs && (semantics.four_state
                  ? verilog_is_constant(
                      simplify_expr(verilog_four_state_lowering(value), ns))
                  : verilog_is_constant(value) && !has_unknown_literal(rhs)))
      {
        assign_to(assign.lhs(), std::move(value), reset, false);
        return;
      }
    }
    throw errort().with_location(statement.source_location())
      << "asynchronous reset requires constant nonblocking writes to static "
         "slices";
  }
}

// At this point every port and pure wire has its final driver, and each
// process has committed its own slices. No word has been composed yet.
void verilog_rtl_buildert::check_feedback_and_lower_events()
{
  std::set<irep_idt> inputs;
  for(const auto &port : to_module_type(ns.lookup(module).type).ports())
    if(
      port.direction() == ID_input ||
      (semantics.four_state && port.direction() == ID_inout))
      inputs.insert(port.identifier());
  for(const auto &symbol : rtl.auxiliary_symbols)
    if(symbol.is_input)
      inputs.insert(symbol.name);

  // Port bindings are equalities, whereas continuous assignments and
  // combinational processes normally produce wire definitions.
  std::map<irep_idt, exprt> drivers;
  auto drive = [&](const irep_idt &id, const exprt &value)
  {
    if(!drivers.emplace(id, value).second)
      drivers.at(id) = nil_exprt{};
  };
  for(const auto &constraint : rtl.constraints)
    if(
      constraint.id() == ID_equal &&
      to_equal_expr(constraint).lhs().id() == ID_symbol)
      drive(
        to_symbol_expr(to_equal_expr(constraint).lhs()).identifier(),
        to_equal_expr(constraint).rhs());

  // Both can also drive a word in parts.
  std::map<irep_idt, std::vector<verilog_rtlt::drivert>> partial;
  if(semantics.multi_clock)
    for(const auto &[id, connections] : partial_connections)
      if(!rtl.resolved_values.count(id))
        partial[id] = connections;
  for(const auto &[id, slices] : rtl.identifier_map)
    for(const auto &[slice, def] : slices)
    {
      if(!def.cyclic_slices.empty())
        throw errort().with_location(def.driver_location)
          << (semantics.four_state
                ? "combinational feedback with --four-state"
                : "combinational feedback in --slang-multi-clock");
      if(!def.is_wire())
        continue;
      if(slice == whole_slice(ns.lookup(id).symbol_expr()))
        drive(id, def.value);
      else if(semantics.multi_clock)
        partial[id].push_back({slice, def.value});
    }

  // Name each part of such a word. A static read then depends only on the
  // parts that it selects, which keeps acyclic trees of bit drivers and
  // chains of instances free of word-level cycles.
  struct word_partt
  {
    irep_idt word;
    // An undriven part does not change during a slot.
    exprt undriven = nil_exprt{};
  };
  std::map<irep_idt, word_partt> parts;
  std::map<irep_idt, verilog_rtlt::slice_value_mapt> words;
  for(auto &[id, slices] : partial)
  {
    const auto symbol = ns.lookup(id).symbol_expr();
    const auto defs = rtl.identifier_map.find(id);
    std::sort(
      slices.begin(),
      slices.end(),
      [](const auto &a, const auto &b) { return a.slice < b.slice; });
    auto &word = words[id];
    const auto name_part = [&](
                             const verilog_rtl_slicet &slice,
                             const typet &type) -> const irep_idt &
    {
      const symbol_exprt part{
        id2string(symbol.identifier()) + "::part" + integer2string(slice.lower),
        type};
      word.emplace(slice, part);
      return parts.emplace(part.identifier(), word_partt{symbol.identifier()})
        .first->first;
    };
    mp_integer next = 0;
    const auto skip_to = [&](const mp_integer &lower)
    {
      if(next == lower)
        return;
      const verilog_rtl_slicet gap{next, lower - 1};
      auto value = slice_of(symbol, gap);
      parts.at(name_part(gap, value.type())).undriven = std::move(value);
    };
    const auto end = whole_slice(symbol).higher + 1;
    // Only a word with disjoint drivers has a settled value.
    bool unique = !drivers.count(id) && !rtl.binary_conflicts.count(id) &&
                  (semantics.four_state || !rtl.resolved_nets.count(id)) &&
                  (defs == rtl.identifier_map.end() ||
                   std::all_of(
                     defs->second.begin(),
                     defs->second.end(),
                     [](const auto &def) { return def.second.is_wire(); }));
    for(const auto &[slice, value] : slices)
    {
      unique = unique && value.is_not_nil() && slice.lower >= next &&
               slice.higher < end;
      if(!unique)
        break;
      skip_to(slice.lower);
      drive(name_part(slice, value.type()), value);
      next = slice.higher + 1;
    }
    if(unique)
    {
      skip_to(end);
      drive(id, composed_value(word, symbol));
    }
    else
      drivers[id] = nil_exprt{};
  }

  // The named parts that a static select of such a word reads
  auto selected = [&](const exprt &e) -> std::optional<exprt>
  {
    if(
      e.id() != ID_verilog_bit_select &&
      e.id() != ID_verilog_non_indexed_part_select &&
      e.id() != ID_verilog_indexed_part_select_plus &&
      e.id() != ID_verilog_indexed_part_select_minus && e.id() != ID_member &&
      e.id() != ID_extractbits)
      return {};
    const exprt *base = &e;
    while(!base->operands().empty())
      base = &base->operands().front();
    const auto word = words.find(base->get(ID_identifier));
    if(
      base->id() != ID_symbol || word == words.end() ||
      drivers.at(word->first).is_nil())
      return {};
    std::optional<lhst> read;
    try
    {
      read = decompose(e, [this](const exprt &i) { return constant_index(i); });
    }
    catch(const errort &)
    {
      // An out-of-range read is not an error.
    }
    const auto whole = whole_slice(to_symbol_expr(*base));
    if(!read || read->slice.lower < 0 || read->slice.higher > whole.higher)
      return {};
    const auto part = word->second.find(read->slice);
    if(part != word->second.end() && part->second.type() == e.type())
      return part->second;
    return typecast_exprt::conditional_cast(
      sub_slice_value(word->second, read->slice, read->symbol), e.type());
  };

  for(const auto &[id, value] : rtl.resolved_values)
  {
    inputs.erase(id);
    drive(id, typecast_exprt{value, ns.lookup(id).type});
  }

  // A field read depends on that field alone. Project direct reads of
  // unique record constructors before the word-level cycle check. The
  // same reduced drivers must also be used by the event sampler below.
  if(semantics.multi_clock && !semantics.four_state)
    for(auto &[name, value] : drivers)
      value.visit_post(
        [&](exprt &e)
        {
          if(e.id() != ID_member)
            return;
          const auto &m = to_member_expr(e);
          const auto &record = m.struct_op();
          if(record.id() != ID_symbol)
            return;
          const auto &id = to_symbol_expr(record).identifier();
          const auto it = drivers.find(id);
          if(
            id != name && it != drivers.end() && it->second.id() == ID_struct &&
            it->second.type() == record.type() && !inputs.count(id) &&
            !rtl.resolved_nets.count(id) && !rtl.binary_conflicts.count(id))
          {
            auto index = to_struct_type(record.type())
                           .component_number(m.get_component_name());
            e = it->second.operands().at(index);
          }
        });

  // Packed records and generated trees use concatenations in four-state
  // mode. Project a static field through simple port aliases, so a sibling
  // field on a return path cannot create a word-level dependency.
  if(semantics.four_state)
  {
    // Project from the original definitions. Reusing expanded expressions
    // here would grow a tree of sibling reads exponentially.
    const auto sources = drivers;
    for(auto &driver : drivers)
      driver.second.visit_post(
        [&](exprt &read)
        {
          exprt *current = &read;
          std::set<irep_idt> seen;
          while(true)
          {
            auto &e = *current;
            if(
              (e.id() != ID_verilog_bit_select &&
               e.id() != ID_verilog_non_indexed_part_select &&
               e.id() != ID_verilog_indexed_part_select_plus &&
               e.id() != ID_verilog_indexed_part_select_minus &&
               e.id() != ID_extractbits) ||
              !::is_four_valued(e) || e.operands().front().id() != ID_symbol)
              return;
            const exprt *src = &e.operands().front();
            if(!::is_four_valued(*src))
              return;
            auto field = decompose(
              e, [this](const exprt &i) { return constant_index(i); });
            if(!field)
              return;
            const auto &slice = field->slice;
            unsigned inversions = 0;
            while(src->id() == ID_symbol)
            {
              const auto id = src->get(ID_identifier);
              auto it = sources.find(id);
              if(
                it == sources.end() || inputs.count(id) ||
                rtl.resolved_nets.count(id) || !seen.insert(id).second ||
                !::is_four_valued(it->second) ||
                verilog_bits(it->second) != verilog_bits(*src))
                return;
              src = &it->second;
              while(src->id() == ID_bitnot)
              {
                ++inversions;
                src = &src->operands().front();
                if(
                  !::is_four_valued(*src) ||
                  verilog_bits(*src) != verilog_bits(it->second))
                  return;
              }
            }
            if(src->id() != ID_concatenation)
              return;
            auto high = verilog_bits(*src);
            for(const auto &part : src->operands())
            {
              const auto low = high - verilog_bits(part);
              if(low <= slice.lower && slice.higher < high)
              {
                if(!::is_four_valued(part))
                  return;
                exprt projected = typecast_exprt::conditional_cast(
                  extract_range(part, {low, high - 1}, slice), e.type());
                // Even a double inversion changes Z to X.
                for(unsigned i = 0; i < inversions; ++i)
                  projected = bitnot_exprt{projected};
                e = std::move(projected);
                // A field can itself be a cast of another packed read.
                while(current->id() == ID_typecast ||
                      current->id() == ID_verilog_explicit_type_cast ||
                      current->id() == ID_bitnot)
                  current = &current->operands().front();
                break;
              }
              high = low;
            }
            if(high == 0)
              return;
          }
        });
  }

  // mark_self_dependent_wires handles intra-word cycles. Also reject
  // feedback through another wire or through hierarchy bindings.
  std::map<irep_idt, bool> settled;
  auto visit = [&](auto &&self, const exprt &value) -> void
  {
    for(auto it = value.unique_depth_begin(); it != value.unique_depth_end();)
    {
      if(const auto part = selected(*it))
      {
        self(self, *part);
        it.next_sibling_or_parent();
        continue;
      }
      const auto def = it->id() == ID_symbol
                         ? drivers.find(it->get(ID_identifier))
                         : drivers.end();
      ++it;
      if(def == drivers.end())
        continue;
      const auto &id = def->first;
      auto [entry, fresh] = settled.emplace(id, false);
      if(fresh)
      {
        self(self, def->second);
        entry->second = true;
      }
      else if(!entry->second)
      {
        const auto part = parts.find(id);
        const auto &word = part == parts.end() ? id : part->second.word;
        throw errort().with_location(ns.lookup(word).location)
          << "combinational feedback through " << word;
      }
    }
  };
  for(const auto &[id, value] : drivers)
    visit(visit, symbol_exprt{id, value.type()});

  if(!rtl.events)
    return;
  const auto &plan = *rtl.events;

  // S uses the same settled expression as L with each primary input
  // replaced by its unique saved level. M uses D1 and the current inputs.
  // O differs from M only for storage updated by the second wave.
  enum regiont
  {
    PRE,
    ACTIVE,
    MIDDLE,
    OBSERVED
  };
  std::map<irep_idt, exprt> previous, middle, observed;
  std::set<irep_idt> saved_inputs;
  std::map<irep_idt, verilog_rtlt::slice_value_mapt> first_writes;
  auto saved = [&](const symbolt &input)
  {
    symbolt p{id2string(input.name) + "::previous", input.type, input.mode};
    p.base_name = id2string(input.base_name) + "::previous";
    p.pretty_name = id2string(input.display_name()) + "::previous";
    p.module = input.module;
    p.location = input.location;
    p.is_auxiliary = p.is_lvalue = p.is_state_var = true;
    const symbolt *existing;
    if(!ns.lookup(p.name, existing))
      throw errort().with_location(input.location)
        << "previous level symbol already exists for " << input.name;
    saved_inputs.insert(p.name);
    if(semantics.four_state)
      rtl.variables.insert(p.name);
    const auto bit = whole_slice(input.symbol_expr());
    rtl.initial_values[p.name].emplace(bit, input.symbol_expr());
    rtl.identifier_map[p.name].emplace(
      bit,
      verilog_rtl_definitiont{
        kindt::STATE_HOLDING, input.symbol_expr(), input.location});
    rtl.auxiliary_symbols.push_back(p);
    return p.symbol_expr();
  };
  bool bind_samples = false;
  auto view =
    [&](auto &&self, exprt e, regiont region, const source_locationt &loc)
    -> exprt
  {
    if(auto part = selected(e))
      return self(self, std::move(*part), region, loc);
    if(e.id() == ID_symbol)
    {
      const auto id = to_symbol_expr(e).identifier();
      const auto part = parts.find(id);
      if(part != parts.end() && part->second.undriven.is_not_nil())
        return part->second.undriven;
      // Resolution is already packed. Replace its leaves with the packed
      // view of the source, keeping the regional cache in source types.
      if(semantics.four_state && is_aval_bval(e))
        return verilog_four_state_lowering(
          self(self, ns.lookup(id).symbol_expr(), region, loc));
      auto &cache = region == PRE      ? previous
                    : region == MIDDLE ? middle
                                       : observed;
      if(auto it = cache.find(id); it != cache.end())
        return it->second;
      const auto driver = drivers.find(id);
      const auto defs = rtl.identifier_map.find(id);
      if(
        !semantics.four_state &&
        (rtl.resolved_nets.count(id) || rtl.binary_conflicts.count(id)))
        throw errort().with_location(loc)
          << "unresolved event or sample source " << id;
      if(
        driver != drivers.end() && driver->second.is_not_nil() &&
        !inputs.count(id))
        e = self(self, driver->second, region, loc);
      else if(
        driver == drivers.end() && inputs.count(id) &&
        defs == rtl.identifier_map.end())
      {
        if(region == PRE)
          e = saved(ns.lookup(id));
      }
      else if(
        driver == drivers.end() &&
        (defs != rtl.identifier_map.end()
           ? defs->second.begin()->second.is_state_holding()
           : rtl.variables.count(id) && ns.lookup(id).is_lvalue))
      {
        if(region == MIDDLE && first_writes.count(id))
          e = composed_value(first_writes.at(id), to_symbol_expr(e));
        if(region == OBSERVED && first_writes.count(id))
        {
          verilog_rtlt::slice_value_mapt writes;
          for(const auto &[slice, def] : defs->second)
            writes.emplace(slice, def.value);
          e = composed_value(writes, to_symbol_expr(e));
        }
      }
      else
        throw errort().with_location(loc)
          << "untracked event or sample source " << id;
      // Preserve sharing in sampled cones. Event validation needs
      // transparent expressions until every clock source is known.
      const auto &word = part == parts.end() ? id : part->second.word;
      return cache.emplace(id, bind_value(std::move(e), word, bind_samples))
        .first->second;
    }
    if(e.id() == ID_nondet_symbol || e.id() == ID_side_effect)
      throw errort().with_location(loc) << "unstable event or sample source";
    for(auto &op : e.operands())
      op = self(self, op, region, loc);
    return e;
  };

  const auto known_level = [](const exprt &level, bool high)
  {
    return binary_predicate_exprt{
      level,
      ID_verilog_case_equality,
      constant_exprt{high ? "1" : "0", level.type()}};
  };
  const auto transition = [&](const exprt &event, exprt from, exprt to) -> exprt
  {
    if(semantics.four_state && ::is_four_valued(to))
    {
      // IEEE 1800 9.4.2. For a rise, leave 0 or enter 1.
      // Neither term holds for X <-> Z. Reverse the roles for a fall.
      const bool rise = event.id() == ID_posedge;
      return or_exprt{
        and_exprt{known_level(from, !rise), not_exprt{known_level(to, !rise)}},
        and_exprt{not_exprt{known_level(from, rise)}, known_level(to, rise)}};
    }
    auto before = typecast_exprt::conditional_cast(from, bool_typet{});
    auto now = typecast_exprt::conditional_cast(to, bool_typet{});
    return event.id() == ID_posedge ? and_exprt{not_exprt{before}, now}
                                    : and_exprt{before, not_exprt{now}};
  };

  // Every storage leaf in any event cone must be owned by a primary
  // clock. Thus no second-wave write can reach any event, including
  // property-only events. S,L,M are three binary levels, so at most one
  // of S->L and L->M can be a given directed edge.
  using edgest = verilog_rtlt::event_plant::edgest;
  auto &edges = rtl.events->edges;
  auto edge = [&](const exprt &event) -> edgest &
  {
    if(auto it = edges.find(event); it != edges.end())
      return it->second;
    const auto &level = event.operands().front();
    const auto &loc = event.source_location();
    auto old = view(view, level, PRE, loc);
    bool generated = false;
    std::set<irep_idt> sources;
    for(auto it = old.depth_begin(); it != old.depth_end(); ++it)
    {
      const auto &op = it->id();
      if(
        verilog_bits_opt(it->type()) != 1 ||
        !(op == ID_symbol || (it->is_constant() && !has_unknown_literal(*it)) ||
          op == ID_and || op == ID_or || op == ID_xor || op == ID_not ||
          op == ID_bitand || op == ID_bitor || op == ID_bitxor ||
          op == ID_bitnot || op == ID_typecast || op == ID_if ||
          op == ID_equal || op == ID_notequal))
        throw errort().with_location(loc) << "unsupported binary event cone";
      if(op != ID_symbol)
        continue;
      const auto id = it->get(ID_identifier);
      if(!sources.insert(id).second)
        throw errort().with_location(loc)
          << "reconvergent clock input in --slang-multi-clock";
      if(saved_inputs.count(id))
        continue;
      const auto writer = plan.writers.find({id, {0, 0}});
      if(writer != plan.writers.end())
      {
        const auto &root = plan.processes[writer->second].clock_edge;
        const auto source = view(view, root.operands().front(), PRE, loc);
        if(
          source.id() == ID_symbol &&
          saved_inputs.count(source.get(ID_identifier)))
        {
          generated = true;
          continue;
        }
      }
      throw errort().with_location(loc)
        << "event requires an acyclic binary primary-input cone or a "
           "root register (feedback or deeper generated clock)";
    }
    // A four-state gate can rise twice in one slot (0 -> X -> 1).
    if(
      generated && semantics.four_state && ::is_four_valued(level) &&
      std::any_of(
        sources.begin(),
        sources.end(),
        [&](const irep_idt &id) { return saved_inputs.count(id); }))
      throw errort().with_location(loc)
        << "four-state generated clock may fire twice";
    if(sources.empty())
      throw errort().with_location(loc) << "event requires a primary input";
    return edges
      .emplace(event, edgest{transition(event, old, level), generated})
      .first->second;
  };

  std::vector<exprt> fires;
  for(const auto &process : plan.processes)
  {
    exprt fire = edge(process.clock_edge).first;
    if(process.reset_edge)
    {
      const auto &reset = *process.reset_edge;
      const auto &level = reset.operands().front();
      auto old = view(view, level, PRE, process.location);
      if(
        old.id() != ID_symbol || !saved_inputs.count(old.get(ID_identifier)) ||
        old ==
          view(
            view, process.clock_edge.operands().front(), PRE, process.location))
        throw errort().with_location(process.location)
          << "asynchronous reset must be a distinct primary input";
      fire = or_exprt{fire, edge(reset).first};
      exprt active = typecast_exprt::conditional_cast(level, bool_typet{});
      if(semantics.four_state && ::is_four_valued(level))
        active = known_level(level, reset.id() == ID_posedge);
      else if(reset.id() == ID_negedge)
        active = not_exprt{active};
      for(const auto &[id, values] : process.reset_values)
      {
        const auto q = ns.lookup(id).symbol_expr();
        auto &initial = rtl.initial_values[id];
        if(semantics.four_state && initial.empty())
          initial.emplace(
            whole_slice(q), *verilog_default_initializer(q.type(), true));
        for(const auto &[slice, value] : values)
        {
          auto prior =
            extract_range(composed_value(initial, q), whole_slice(q), slice);
          write_slice(
            initial,
            slice,
            if_exprt{
              active,
              value,
              typecast_exprt::conditional_cast(prior, value.type())});
        }
      }
    }
    fires.push_back(std::move(fire));
  }

  // Retaining the original reset branch under the union of assertion
  // and clock edges gives reset priority and holds on a release alone.
  for(const auto &[target, owner] : plan.writers)
  {
    const auto &[id, slice] = target;
    auto &value = rtl.identifier_map.at(id).at(slice).value;
    auto hold = slice_of(ns.lookup(id).symbol_expr(), slice);
    first_writes[id].emplace(
      slice,
      if_exprt{
        fires[owner],
        value,
        typecast_exprt::conditional_cast(hold, value.type())});
  }

  // Validate all sampling edges before calculating any second wave.
  for(const auto &property : rtl.properties)
    if(property.condition.id() == ID_verilog_clocked)
      for(auto it = property.condition.unique_depth_begin();
          it != property.condition.unique_depth_end();
          ++it)
        if(
          it->id() == ID_verilog_clocked ||
          it->id() == ID_verilog_sample_history)
          edge(it->operands().front());
  bind_samples = semantics.four_state;
  for(auto &[event, pair] : edges)
    if(pair.generated)
    {
      const auto &level = event.operands().front();
      pair.second = transition(
        event, level, view(view, level, MIDDLE, event.source_location()));
    }
  for(const auto &[target, owner] : plan.writers)
  {
    const auto &[id, slice] = target;
    auto &value = rtl.identifier_map.at(id).at(slice).value;
    const auto &first = first_writes.at(id).at(slice);
    const auto &process = plan.processes[owner];
    const auto &pair = edges.at(process.clock_edge);
    value =
      pair.generated
        ? if_exprt{pair.second, view(view, value, MIDDLE, process.location), first}
        : first;
  }

  using reportt = verilog_rtl_propertyt::reportt;
  // The condition and guard have already seen the blocking assignments
  // up to this site. NBA writes do not change either in this activation.
  auto report = [&](const verilog_rtl_propertyt &site) -> exprt
  {
    auto result = site.is_cover() ? site.condition : not_exprt{site.condition};
    if(auto guard = plan.active_guards.find(site.identifier);
       guard != plan.active_guards.end())
      return and_exprt{guard->second, result};
    return result;
  };
  auto mature = [](verilog_rtl_propertyt &site, const exprt &pending)
  {
    // No Reactive writes or re-entry are admitted. The same last report
    // survives to Observed (#0) and Postponed (final), in this slot.
    site.condition = site.is_cover() ? pending : not_exprt{pending};
  };

  std::optional<symbol_exprt> baseline;
  auto first_slot = [&]()
  {
    if(baseline)
      return *baseline;
    symbolt startup{id2string(module) + "::$startup", bool_typet{}, ID_Verilog};
    startup.base_name = "$startup";
    startup.module = module;
    startup.is_auxiliary = startup.is_lvalue = startup.is_state_var = true;
    const auto bit = whole_slice(startup.symbol_expr());
    rtl.initial_values[startup.name].emplace(bit, true_exprt{});
    rtl.identifier_map[startup.name].emplace(
      bit,
      verilog_rtl_definitiont{
        kindt::STATE_HOLDING, false_exprt{}, startup.location});
    rtl.auxiliary_symbols.push_back(startup);
    return baseline.emplace(startup.symbol_expr());
  };

  for(const auto &[first, end] : plan.combinational)
  {
    // Sensitivity belongs to the process, including guards and sites
    // skipped along the current path. Compare the actual read values,
    // not just the truth of each check.
    std::set<exprt> reads;
    std::vector<exprt> reports;
    for(auto i = first; i < end; ++i)
    {
      const auto &site = rtl.properties[i];
      reports.push_back(report(site));
      const auto &e = reports.back();
      for(auto it = e.unique_depth_begin(); it != e.unique_depth_end(); ++it)
        if(it->id() == ID_symbol)
          reads.insert(*it);
    }
    const auto &loc = ns.lookup(rtl.properties[first].identifier).location;
    exprt::operandst active{first_slot()}, middle_changes, post;
    for(const auto &read : reads)
    {
      active.emplace_back(notequal_exprt{view(view, read, PRE, loc), read});
      const auto mid = view(view, read, MIDDLE, loc);
      if(mid != read)
        middle_changes.emplace_back(notequal_exprt{read, mid});
      const auto last = view(view, read, OBSERVED, loc);
      if(last != mid)
        post.emplace_back(notequal_exprt{mid, last});
    }
    const auto start = disjunction(active);
    const auto nba = disjunction(middle_changes);
    const auto settle = disjunction(post);
    for(auto i = first; i < end; ++i)
    {
      auto &site = rtl.properties[i];
      const auto &bad = reports[i - first];
      exprt pending = and_exprt{start, bad};
      auto resume = [&](const exprt &wake, regiont region)
      {
        if(wake == false)
          return;
        // Flush every deferred site on wake, even if its new guard is
        // false. Immediate reports from prior activations survive.
        auto current = view(view, bad, region, loc);
        if(site.report == reportt::IMMEDIATE)
          pending = or_exprt{pending, and_exprt{wake, current}};
        else
          pending = if_exprt{wake, current, pending};
      };
      resume(nba, MIDDLE);
      resume(settle, OBSERVED);
      mature(site, pending);
    }
  }

  for(auto &property : rtl.properties)
  {
    auto &condition = property.condition;
    if(
      property.context == verilog_rtl_propertyt::contextt::INITIAL &&
      property.report != reportt::IMMEDIATE)
    {
      // A cover is searched over all frames, even in an initial block.
      auto pending = report(property);
      if(property.is_cover())
        pending = and_exprt{first_slot(), pending};
      mature(property, pending);
    }
    else if(condition.id() == ID_verilog_clocked)
    {
      const auto &loc = condition.source_location();
      auto &ops = condition.operands();
      const auto &pair = edges.at(ops[0]);
      const auto active = [&](exprt e)
      {
        return pair.generated
                 ? if_exprt{pair.second, view(view, e, MIDDLE, loc), e}
                 : e;
      };
      auto sample = [&](auto &&self, exprt e, regiont region) -> exprt
      {
        if(e.get_bool("#active_capture"))
        {
          if(region != PRE || ops[1].id() != ID_verilog_clocked)
            throw errort().with_location(loc)
              << "automatic capture in temporal assertion or disable iff";
          e.remove("#active_capture");
          return active(e);
        }
        if(e.id() == ID_verilog_sample_history || e.id() == ID_verilog_clocked)
        {
          auto &args = e.operands();
          args[1] = self(self, args[1], PRE);
          if(e.get(ID_function) == "$sampled")
            return args[1];
          args[0] = edges.at(args[0]).fired();
          if(e.id() == ID_verilog_sample_history)
            args[3] = self(self, args[3], PRE);
        }
        else if(e.id() == ID_symbol || e.id() == ID_nondet_symbol)
          return region == ACTIVE ? e : view(view, e, region, loc);
        else
          for(auto &op : e.operands())
            op = self(self, op, region);
        return e;
      };
      ops[0] = pair.fired();
      if(auto guard = plan.active_guards.find(property.identifier);
         guard != plan.active_guards.end())
        ops[0] = and_exprt{ops[0], active(guard->second)};
      ops[1] = sample(sample, ops[1], PRE);
      if(ops.size() == 3)
      {
        // A launch begins in Observed. Only older attempts were live
        // during changes in Active and the intermediate NBA image.
        auto post = sample(sample, ops[2], OBSERVED);
        ops[0] = and_exprt{ops[0], not_exprt{post}};
        ops[2] = disjunction(
          {sample(sample, ops[2], ACTIVE),
           sample(sample, ops[2], MIDDLE),
           post});
      }
    }
    else if(auto owner = plan.checks.find(property.identifier);
            owner != plan.checks.end())
    {
      const auto &process = plan.processes[owner->second];
      const auto &pair = edges.at(process.clock_edge);
      // A directed edge can occur at most once. A generated edge
      // executes in M only when its second-wave enable is true.
      auto bad = report(property);
      exprt pending = and_exprt{fires[owner->second], bad};
      if(pair.generated)
        pending = or_exprt{
          pending,
          and_exprt{pair.second, view(view, bad, MIDDLE, process.location)}};
      mature(property, pending);
    }
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_always

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_always(const verilog_always_baset &always)
{
  const verilog_statementt *body = &always.statement();
  bool clocked = false;
  const exprt *ram_clock = nullptr;
  process_word_updates.clear();

  if(always.id() == ID_verilog_always_latch)
  {
    throw errort().with_location(always.source_location())
      << "always_latch is not supported by RTL construction";
  }

  if(body->id() == ID_event_guard)
  {
    auto &event_guard = to_verilog_event_guard(*body);
    auto &guard = event_guard.guard();

    for(auto &op : guard.operands())
      if(op.id() == ID_verilog_event_iff)
        throw errort().with_location(op.source_location())
          << "conditional event controls are not supported by RTL "
             "construction";

    // Any edge in the guard makes this a clocked process. The clock is
    // abstracted: a clocked process takes one step per transition of
    // the model, whatever the clock signal and the kind of edge. An
    // edge event (1800-2017 9.4.2) is hence treated like a posedge or
    // a negedge event, and an edge process does not run at twice the
    // rate of a posedge process that uses the same signal.
    auto is_edge = [](const exprt &expr)
    {
      return expr.id() == ID_posedge || expr.id() == ID_negedge ||
             expr.id() == ID_verilog_edge;
    };

    if(is_edge(guard))
    {
      clocked = true;
      if(always.id() == ID_verilog_always)
        ram_clock = &guard;
    }
    else
    {
      for(auto &op : guard.operands())
        if(is_edge(op))
        {
          clocked = true;
          if(always.id() == ID_verilog_always && guard.operands().size() == 1)
            ram_clock = &op;
        }
    }

    body = &event_guard.body();
    if(clocked && rtl.events)
    {
      auto &plan = *rtl.events;
      const auto &edges = guard.operands();
      if(guard.id() != ID_verilog_event || edges.empty() || edges.size() > 2)
        throw errort().with_location(always.source_location())
          << "unsupported event list in --slang-multi-clock";
      plan.current = plan.processes.size();
      plan.processes.push_back(
        {edges.front(), {}, always.source_location(), {}});
      auto &process = plan.processes.back();
      if(edges.size() == 2)
      {
        process.reset_edge = edges.back();
        const auto *test = body;
        while(test->id() == ID_block)
        {
          const auto &items = to_verilog_block(*test).statements();
          if(
            items.empty() ||
            !std::all_of(items.begin() + 1, items.end(), is_check_only))
            break;
          test = &items.front();
        }
        if(test->id() != ID_if)
          throw errort().with_location(process.location)
            << "expected a top-level asynchronous reset test";
        statet reset;
        build_reset_values(to_verilog_if(*test).then_case(), reset);
        process.reset_values = std::move(reset.values);
      }
    }
  }
  else if(always.id() == ID_verilog_always)
  {
    // Guard-less always constructs are only supported when they
    // consist of checks only, e.g. always assert(...), which are
    // recorded as properties.
    if(!is_check_only(*body))
    {
      throw errort().with_location(always.source_location())
        << "assignment in 'always' context without event guard";
    }
  }

  statet state;

  auto old_context = property_context;
  property_context = verilog_rtl_propertyt::contextt::ALWAYS;

  // Large values are bound to auxiliary wires, see bind_value. This is
  // not done in initial constructs and continuous assignments, whose
  // values are post-processed (initial values, net drivers).
  bind_values = true;

  const auto first = rtl.properties.size();
  combinational = !clocked;
  build_process(*body, state);
  combinational = false;

  if(
    rtl.events &&
    std::any_of(
      rtl.properties.begin() + first,
      rtl.properties.end(),
      [](const auto &p)
      { return p.report != verilog_rtl_propertyt::reportt::IMMEDIATE; }))
  {
    if(clocked)
    {
      if(rtl.events->processes.at(*rtl.events->current).reset_edge)
        throw errort().with_location(always.source_location())
          << "deferred assertion requires a single edge";
    }
    else
    {
      if(!state.values.empty())
        throw errort().with_location(always.source_location())
          << "deferred assertion requires a check-only combinational process";
      rtl.events->combinational.emplace_back(first, rtl.properties.size());
    }
  }

  property_context = old_context;

  commit(
    state,
    clocked ? kindt::STATE_HOLDING : kindt::WIRE,
    always.source_location(),
    ram_clock,
    true);
  bind_values = false;
  if(rtl.events)
    rtl.events->current.reset();
}

/// The value of a net driver. Large four-state operands are bound, except
/// when the target reads itself: a wire would turn that dependency between
/// bits into a cycle.
exprt verilog_rtl_buildert::net_value(const exprt &target, exprt value)
{
  std::set<irep_idt> targets;
  target.visit_pre(
    [&](const exprt &e)
    {
      if(e.id() == ID_symbol)
        targets.insert(e.get(ID_identifier));
    });
  const bool reads_target = has_subexpr(
    value,
    [&](const exprt &e)
    { return e.id() == ID_symbol && targets.count(e.get(ID_identifier)); });
  // The drivers are searched for x/z, which a wire would hide. The operands
  // of a value that is known to have none can be bound.
  bind_values = semantics.four_state && !reads_target;
  bind_known_values = !reads_target;
  statet state;
  auto result = substitute(std::move(value), state);
  bind_values = bind_known_values = false;
  return result;
}

void verilog_rtl_buildert::net_assignment(
  const exprt &lhs,
  exprt rhs,
  const source_locationt &location,
  net_assignment_kindt kind)
{
  // The type checker replaces a bit that does not exist by a constant.
  if(lhs.is_constant())
    return;

  statet state;
  const bool constraint = kind != net_assignment_kindt::DEFINITION;
  // An interface or expression connected to a port can be an equality
  // without being a net lvalue.
  if(
    constraint && !semantics.four_state &&
    (!is_tristate_net_type(lhs.type()) ||
     (lhs.id() != ID_symbol && lhs.id() != ID_member &&
      lhs.id() != ID_concatenation && lhs.id() != ID_verilog_bit_select &&
      lhs.id() != ID_verilog_non_indexed_part_select &&
      lhs.id() != ID_verilog_indexed_part_select_plus &&
      lhs.id() != ID_verilog_indexed_part_select_minus)))
  {
    // The bits of such a part are not known. Event sampling rejects its word.
    if(lhs.id() != ID_symbol)
      lhs.visit_pre(
        [this](const exprt &e)
        {
          if(e.id() == ID_symbol)
            partial_connections[e.get(ID_identifier)].push_back(
              {{0, 0}, nil_exprt{}});
        });
    rtl.constraints.push_back(equal_exprt{lhs, rhs});
    return;
  }

  assign_to(lhs, std::move(rhs), state, false, true);
  for(auto &entry : state.values)
  {
    const auto &symbol = ns.lookup(entry.first);
    const symbol_exprt base{symbol.name, symbol.type};
    for(auto &part : entry.second)
    {
      std::optional<exprt> connected;
      if(constraint)
      {
        // Retain the original port/gate connection for ordinary nets.
        connected = state.values.size() == 1 && entry.second.size() == 1
                      ? lhs
                      : extract_range(base, whole_slice(base), part.first);
      }
      net_drivers[entry.first].push_back(
        {{part.first, std::move(part.second)},
         location,
         std::move(connected),
         kind});
    }
  }
}

// An assignment or connection can carry x/z through a select, a resize,
// a concatenation, or the arms of a conditional. Ordinary logic reads the
// public two-valued value of each net.
static bool drive_sources(
  const exprt &value,
  std::set<irep_idt> &sources,
  bool release_only)
{
  if(is_tristate_switch(value.id()))
  {
    for(const auto &op : value.operands())
      drive_sources(op, sources, release_only);
    return true;
  }
  if(value.id() == ID_function_call)
  {
    const auto &call = to_function_call_expr(value);
    const auto name = to_verilog_identifier_expr(call.function()).base_name();
    if(name == "$signed" || name == "$unsigned")
      return drive_sources(call.arguments().front(), sources, release_only);
  }
  if(is_verilog_unknown_literal(value, release_only))
    return true;
  if(value.id() == ID_symbol)
    sources.insert(to_symbol_expr(value).get_identifier());
  if(
    value.id() == ID_typecast || value.id() == ID_if ||
    value.id() == ID_member || value.id() == ID_index ||
    value.id() == ID_concatenation || value.id() == ID_replication ||
    value.id() == ID_extractbit || value.id() == ID_extractbits ||
    value.id() == ID_verilog_bit_select ||
    value.id() == ID_verilog_non_indexed_part_select ||
    value.id() == ID_verilog_indexed_part_select_plus ||
    value.id() == ID_verilog_indexed_part_select_minus ||
    is_verilog_drive_operator(value.id()))
  {
    if(
      release_only && is_verilog_drive_operator(value.id()) &&
      value.id() != ID_shl && value.id() != ID_lshr && value.id() != ID_ashr &&
      value.id() != ID_zero_extend)
      return false; // ordinary gates can produce X, but not high impedance
    auto first = value.operands().begin(), last = value.operands().end();
    if(release_only)
    {
      // A selector can make the selected value unknown, but cannot
      // release a net if neither data operand can release it.
      if(value.id() == ID_if || value.id() == ID_replication)
        ++first;
      else if(value.id() != ID_concatenation)
        last = first + 1;
    }
    bool four_valued = false;
    for(auto it = first; it != last; ++it)
      four_valued |= drive_sources(*it, sources, release_only);
    return four_valued;
  }
  return false;
}

static std::vector<verilog_rtl_slicet>
merged_ranges(std::vector<verilog_rtl_slicet> slices)
{
  std::sort(slices.begin(), slices.end());
  std::vector<verilog_rtl_slicet> result;
  for(const auto &slice : slices)
  {
    if(result.empty() || result.back().higher + 1 < slice.lower)
      result.push_back(slice);
    else
      result.back().higher = std::max(result.back().higher, slice.higher);
  }
  return result;
}

// Inspect the actual drivers before port collapse creates synthetic reads.
// A disabled driver (including an explicit Z) is still a driver.
verilog_rtlt::undriven_mapt verilog_rtl_buildert::find_undriven(bool only_reads)
{
  verilog_rtlt::undriven_mapt driven, reads, undriven;
  const auto &ports = to_module_type(ns.lookup(module).type).ports();
  std::set<irep_idt> inputs;
  for(const auto &port : ports)
    if(port.input())
      inputs.insert(port.identifier());
  const auto record_drive_ranges = [&](const irep_idt &id)
  {
    const auto &net = ns.lookup(id);
    const auto kind = net_kind(net.type);
    if(
      inputs.count(id) || kind == ID_tri0 || kind == ID_tri1 ||
      kind == ID_trireg || kind == ID_supply0 || kind == ID_supply1 ||
      (rtl.forced.count(id) && !net_drivers.count(id) &&
       !rtl.identifier_map.count(id)))
      return;
    auto &ranges = driven[id];
    auto pending = net_drivers.find(id);
    if(pending != net_drivers.end())
      for(const auto &d : pending->second)
        ranges.push_back(d.drive.slice);
    auto definitions = rtl.identifier_map.find(id);
    if(definitions != rtl.identifier_map.end())
      for(const auto &d : definitions->second)
        ranges.push_back(d.first);
    ranges = merged_ranges(std::move(ranges));
  };
  for(const auto &id : declared_nets)
    record_drive_ranges(id);
  if(only_reads)
  {
    // An output port can turn a variable into a wire while driving only a
    // slice of it. Report the uncovered reads without changing const lowering.
    for(const auto &id : rtl.forced)
      if(rtl.variables.count(id))
        record_drive_ranges(id);
  }

  // A bidirectional port and its actual have the same physical drivers.
  std::set<std::size_t> driven_groups;
  for(std::size_t i = 0; i < inout_bits.size(); ++i)
  {
    const auto &bit = inout_bits[i];
    auto entry = driven.find(bit.first);
    if(
      entry == driven.end() ||
      std::any_of(
        entry->second.begin(),
        entry->second.end(),
        [&](const verilog_rtl_slicet &s)
        { return s.lower <= bit.second && bit.second <= s.higher; }))
      driven_groups.insert(inout_bits.find_number(i));
  }
  for(std::size_t i = 0; i < inout_bits.size(); ++i)
  {
    const auto &bit = inout_bits[i];
    const auto group = inout_bits.find_number(i);
    auto entry = driven.find(bit.first);
    if(
      entry != driven.end() &&
      (driven_groups.count(group) || (!only_reads && i != group)))
      entry->second.emplace_back(bit.second, bit.second);
  }

  if(only_reads)
  {
    // Forwarding a variable slice into a child input reads only the bits
    // referenced downstream of that port. In particular, an oversized
    // input can carry unused padding. Preserve the existing scan for nets.
    std::map<irep_idt, lhst> forwarded_ports;
    for(const auto &entry : net_drivers)
    {
      const auto &drivers = entry.second;
      if(
        drivers.size() != 1 ||
        drivers.front().kind != net_assignment_kindt::INPUT_PORT)
        continue;
      const auto &drive = drivers.front().drive;
      if(!(drive.slice == whole_slice(ns.lookup(entry.first).symbol_expr())))
        continue;
      try
      {
        auto actual = decompose(
          drive.value,
          [this](const exprt &index) { return constant_index(index); });
        if(!actual.has_value())
          continue;
        const auto &id = actual->symbol.get_identifier();
        if(
          id != entry.first && rtl.variables.count(id) && driven.count(id) &&
          actual->slice.width() == drive.slice.width() &&
          actual->slice.lower >= 0 &&
          actual->slice.higher < get_width(actual->symbol.type()))
          forwarded_ports.emplace(entry.first, std::move(*actual));
      }
      catch(const errort &)
      {
        // As for a read with unresolved indices, scan the expression below.
      }
    }

    auto read = [&](const exprt &expr, const irep_idt &forwarded = irep_idt{})
    {
      std::set<irep_idt> ids;
      expr.visit_pre(
        [&](const exprt &op)
        {
          if(op.id() == ID_symbol)
          {
            const auto &id = to_symbol_expr(op).get_identifier();
            if(
              id != forwarded &&
              (driven.count(id) || forwarded_ports.count(id)))
              ids.insert(id);
          }
        });
      for(const auto &id : ids)
        collect_reads(
          expr, id, whole_slice(ns.lookup(id).symbol_expr()), reads[id]);
    };
    for(const auto &entry : net_drivers)
    {
      const auto port = forwarded_ports.find(entry.first);
      const auto forwarded = port == forwarded_ports.end()
                               ? irep_idt{}
                               : port->second.symbol.get_identifier();
      for(const auto &d : entry.second)
        read(d.drive.value, forwarded);
    }
    for(const auto &entry : rtl.identifier_map)
      for(const auto &d : entry.second)
        read(d.second.value);
    for(const auto &entry : rtl.initial_values)
      for(const auto &d : entry.second)
        read(d.second);
    for(const auto &constraint : rtl.constraints)
      read(constraint);
    for(const auto &property : rtl.properties)
      read(property.condition);
    for(const auto &port : ports)
      if(port.output() && !port.input() && driven.count(port.identifier()))
        read(ns.lookup(port.identifier()).symbol_expr());

    for(const auto &port : forwarded_ports)
    {
      const auto &actual = port.second;
      for(const auto &slice : reads[port.first])
        reads[actual.symbol.get_identifier()].emplace_back(
          actual.slice.lower + slice.lower, actual.slice.lower + slice.higher);
    }
  }
  for(auto &entry : driven)
  {
    const auto &id = entry.first;
    const auto covered = merged_ranges(std::move(entry.second));
    auto requested = only_reads ? merged_ranges(std::move(reads[id]))
                                : std::vector<verilog_rtl_slicet>{
                                    whole_slice(ns.lookup(id).symbol_expr())};
    auto d = covered.begin();
    for(const auto &r : requested)
    {
      auto lo = r.lower;
      while(d != covered.end() && d->higher < lo)
        ++d;
      for(auto it = d; it != covered.end() && it->lower <= r.higher; ++it)
      {
        if(lo < it->lower)
          undriven[id].emplace_back(lo, it->lower - 1);
        lo = std::max(lo, it->higher + 1);
      }
      if(lo <= r.higher)
        undriven[id].emplace_back(lo, r.higher);
    }
  }
  return undriven;
}

static std::vector<verilog_undriven_nett> describe_undriven(
  const namespacet &ns,
  const verilog_rtlt::undriven_mapt &undriven)
{
  std::vector<verilog_undriven_nett> report;
  for(const auto &[id, ranges] : undriven)
  {
    const auto &net = ns.lookup(id);
    const auto width = verilog_bits(net.type);
    for(const auto &range : ranges)
    {
      auto name = id2string(net.display_name());
      if(range.width() != width)
        name += driver_slice(range, net.type);
      report.push_back({std::move(name), net.location});
    }
  }
  return report;
}

// Resolve the drivers of a collapsed inout bit once, at a single name.
// A group with several pulls or stored charges retains its separate defaults.
void verilog_rtl_buildert::collapse_inout_drivers()
{
  if(inout_bits.size() == 0)
    return;
  decltype(rtl.inout_groups) groups;
  for(std::size_t n = 0; n < inout_bits.size(); ++n)
    groups[inout_bits.find_number(n)].push_back(inout_bits[n]);

  std::map<irep_idt, std::map<std::size_t, net_bitt>> aliases;
  for(auto &group : groups)
  {
    const net_bitt *representative = &group.second.front(), *fallback = nullptr;
    bool keep_defaults = false;
    for(const auto &bit : group.second)
    {
      const auto &net = ns.lookup(bit.first);
      const auto kind = net_kind(net.type);
      if(kind == ID_tri0 || kind == ID_tri1 || kind == ID_trireg)
      {
        keep_defaults |= fallback != nullptr;
        fallback = &bit;
      }
      if(rtl.identifier_map.count(bit.first))
        throw errort{}.with_location(net.location)
          << "`" << net.name << "' has multiple drivers";
      // Pick the same physical owner for contiguous bits when possible.
      if(bit < *representative)
        representative = &bit;
    }
    if(keep_defaults)
    {
      rtl.inout_groups.emplace(group.first, std::move(group.second));
      continue;
    }
    if(fallback)
      representative = fallback;
    for(const auto &bit : group.second)
      if(bit != *representative)
        aliases[bit.first].emplace(bit.second, *representative);
  }

  // Move only the portions of a driver whose physical bit has another name.
  // Preserve wide drivers and untouched slices in their original form.
  for(const auto &[id, bits] : aliases)
  {
    auto &drivers = net_drivers[id];
    auto original = std::move(drivers);
    drivers.clear();
    for(auto &d : original)
    {
      const auto &slice = d.drive.slice;
      auto first = numeric_cast_v<std::size_t>(slice.lower);
      const auto last = numeric_cast_v<std::size_t>(slice.higher);
      auto it = bits.lower_bound(first);
      if(it == bits.end() || it->first > last)
      {
        drivers.push_back(std::move(d));
        continue;
      }
      auto move_slice =
        [&](const net_bitt &dest, std::size_t lo, std::size_t hi)
      {
        const verilog_rtl_slicet target{dest.second, dest.second + (hi - lo)};
        const auto &rhs = d.drive.value;
        exprt value;
        if(lo == slice.lower && hi == slice.higher)
          value = rhs;
        else if(
          can_cast_type<bitvector_typet>(rhs.type()) || ::is_four_valued(rhs))
        {
          // Extract from the original drive. Flattening it to a public
          // two-state vector here would discard a released bit.
          auto offset =
            from_integer(mp_integer(lo) - slice.lower, integer_typet{});
          value = lo == hi ? static_cast<exprt>(extractbit_exprt{rhs, offset})
                           : static_cast<exprt>(extractbits_exprt{
                               rhs, offset, unsignedbv_typet{hi - lo + 1}});
        }
        else
          value = extract_range(rhs, slice, {lo, hi});
        net_drivers[dest.first].push_back(
          {{target, std::move(value)}, d.location, {}});
      };
      while(it != bits.end() && it->first <= last)
      {
        const auto begin = it++;
        if(first < begin->first)
          move_slice({id, first}, first, begin->first - 1);
        auto end = begin->first;
        while(it != bits.end() && it->first <= last && it->first == end + 1 &&
              it->second.first == begin->second.first &&
              it->second.second ==
                begin->second.second + it->first - begin->first)
          end = (it++)->first;
        move_slice(begin->second, begin->first, end);
        first = end + 1;
      }
      if(first <= last)
        move_slice({id, first}, first, last);
    }
    for(const auto &[index, other] : bits)
    {
      const auto &net = ns.lookup(other.first);
      const auto source = net.symbol_expr();
      auto bit = extract_range(
        source, whole_slice(source), {other.second, other.second});
      drivers.push_back({{{index, index}, std::move(bit)}, net.location, {}});
    }
  }
}

// Reading another lane of the same word need not be feedback. Substitute
// only independent, singly driven lanes before checking the word graph.
// A second contributor invalidates the substitution even if it drives Z.
void verilog_rtl_buildert::substitute_net_slices(
  const irep_idt &id,
  std::vector<pending_drivert> &drivers)
{
  auto reads_self = [&](const pending_drivert &d)
  {
    return has_subexpr(
      d.drive.value,
      [&](const exprt &e)
      { return e.id() == ID_symbol && e.get(ID_identifier) == id; });
  };
  while(std::any_of(drivers.begin(), drivers.end(), reads_self))
  {
    statet::slice_valuest lanes;
    statet::slice_valuest words;
    std::set<mp_integer> seen;
    for(const auto &d : drivers)
    {
      const bool ready =
        !reads_self(d) && !is_tristate_switch(d.drive.value.id());
      const auto &slice = d.drive.slice;
      if(ready)
        words.emplace(slice, d.drive.value);
      for(auto i = slice.lower; i <= slice.higher; ++i)
      {
        const verilog_rtl_slicet bit{i, i};
        if(!seen.insert(i).second)
          lanes.erase(bit);
        else if(ready)
          lanes.emplace(bit, extract_range(d.drive.value, slice, bit));
      }
    }
    bool progress = false;
    for(auto &d : drivers)
      if(!lanes.empty() && reads_self(d))
      {
        // Only substitute reads whose entire slice is ready. A partial
        // substitution would turn the remaining reads into extracts of the
        // whole word and introduce a spurious cycle on the next pass.
        d.drive.value.visit_post(
          [&](exprt &e)
          {
            if(
              e.id() != ID_verilog_bit_select &&
              e.id() != ID_verilog_non_indexed_part_select &&
              e.id() != ID_verilog_indexed_part_select_plus &&
              e.id() != ID_verilog_indexed_part_select_minus)
              return;
            const auto read = decompose(
              e, [this](const exprt &i) { return constant_index(i); });
            if(!read || read->symbol.identifier() != id)
              return;
            const auto &slice = read->slice;
            for(auto i = slice.lower; i <= slice.higher; ++i)
              if(!lanes.count({i, i}))
                return;
            const auto exact = words.find(slice);
            e = typecast_exprt::conditional_cast(
              exact == words.end() ? sub_slice_value(lanes, slice, read->symbol)
                                   : exact->second,
              e.type());
          });
        if(reads_self(d))
          continue;
        progress = true;
        // The next readers copy this value, so share its large operands.
        if(!is_tristate_switch(d.drive.value.id()))
          d.drive.value =
            net_value(ns.lookup(id).symbol_expr(), std::move(d.drive.value));
      }
    if(!progress)
      break;
  }
}

void verilog_rtl_buildert::finish_net_drivers()
{
  // An input port that has a driver in the module is coerced to inout,
  // 1800-2017 23.3.3.1.
  for(auto &[id, drivers] : net_drivers)
  {
    const auto is_port_connection = [](const pending_drivert &d)
    { return d.kind == net_assignment_kindt::INPUT_PORT; };
    if(std::all_of(drivers.begin(), drivers.end(), is_port_connection))
      continue;
    const auto port = ns.lookup(id).symbol_expr();
    drivers.erase(
      std::remove_if(
        drivers.begin(),
        drivers.end(),
        [&](const pending_drivert &d)
        {
          return is_port_connection(d) &&
                 d.drive.slice == whole_slice(port) &&
                 collapse_port(port, d.drive.value, d.location);
        }),
      drivers.end());
  }

  if(semantics.four_state)
  {
    auto implicit_drive = [](const irep_idt &kind)
    {
      return kind == ID_tri0 || kind == ID_tri1 || kind == ID_supply0 ||
             kind == ID_supply1;
    };
    std::set<irep_idt> connected;
    for(std::size_t i = 0; i < inout_bits.size(); ++i)
    {
      const auto &bit = inout_bits[i];
      rtl.inout_groups[inout_bits.find_number(i)].push_back(bit);
      connected.insert(bit.first);
    }

    // An open child contributes nothing. Only a primary port has an
    // external source, distinct from its public value when resolved.
    for(const auto &port : to_module_type(ns.lookup(module).type).ports())
      if(port.input())
      {
        const auto id = port.identifier();
        const auto &net = ns.lookup(id);
        const auto kind = net_kind(net.type);
        if(
          !connected.count(id) && !net_drivers.count(id) &&
          !implicit_drive(kind))
        {
          declared_nets.erase(id);
          continue;
        }
        symbolt external{id2string(id) + "::external", net.type, net.mode};
        external.base_name = id2string(net.base_name) + "::external";
        external.pretty_name = id2string(net.display_name()) + "::external";
        external.module = module;
        external.location = net.location;
        external.is_input = external.is_auxiliary = true;
        const symbolt *existing;
        if(
          !ns.lookup(external.name, existing) ||
          auxiliary_symbol_table.add(external))
          throw errort{}.with_location(net.location)
            << "external drive symbol already exists for " << id;
        rtl.auxiliary_symbols.push_back(external);
        net_drivers[id].push_back(
          {{whole_slice(net.symbol_expr()), external.symbol_expr()},
           net.location,
           {}});
      }

    for(const auto &id : declared_nets)
      net_drivers.try_emplace(id);
    for(auto &[id, drivers] : net_drivers)
    {
      const auto &net = ns.lookup(id);
      const auto kind = net_kind(net.type);
      if(auto found = rtl.identifier_map.find(id);
         found != rtl.identifier_map.end())
      {
        // Continuous and combinational assignments may own disjoint
        // fields of a variable. Check every slice together below.
        for(auto &[slice, def] : found->second)
        {
          if(!kind.empty() || !def.is_wire() || !::is_four_valued(net.type))
            throw errort{}.with_location(net.location)
              << "multiple drivers on " << id;
          drivers.push_back(
            {{slice, std::move(def.value)}, def.driver_location, {}});
        }
        rtl.identifier_map.erase(found);
      }
      // Keep simple bindings (including variables and two-state ports)
      // as typed definitions. Only physical four-state nets may resolve.
      if(
        !connected.count(id) && drivers.size() == 1 &&
        drivers.front().drive.slice == whole_slice(net.symbol_expr()) &&
        (net.type.id() != ID_array ||
         drivers.front().drive.value.type() == net.type) &&
        !is_tristate_switch(drivers.front().drive.value.id()) &&
        !implicit_drive(kind))
      {
        auto &driver = drivers.front();
        rtl.identifier_map[id].emplace(
          driver.drive.slice,
          verilog_rtl_definitiont{
            kindt::WIRE, std::move(driver.drive.value), driver.location});
        continue;
      }
      if(
        !connected.count(id) && !implicit_drive(kind) &&
        ::is_four_valued(net.type))
        substitute_net_slices(id, drivers);
      // Generated assignments and child outputs may own disjoint
      // fields. Reject overlaps and preserve the element layout.
      if(
        ((kind.empty() && ::is_four_valued(net.type)) ||
         ((kind.empty() || kind == ID_wire) && net.type.id() == ID_array)) &&
        !connected.count(id) && !drivers.empty() &&
        std::none_of(
          drivers.begin(),
          drivers.end(),
          [](const auto &d) { return is_tristate_switch(d.drive.value.id()); }))
      {
        std::sort(
          drivers.begin(),
          drivers.end(),
          [](const auto &a, const auto &b)
          { return a.drive.slice < b.drive.slice; });
        const auto whole = whole_slice(net.symbol_expr());
        auto it = drivers.begin();
        mp_integer next = 0;
        // Unpacked arrays start at the left bound. Packed fields start
        // at the least significant bit. Consume each driver exactly once.
        auto assemble = [&](auto &&self, const typet &type) -> exprt
        {
          const auto end = next + verilog_bits(type);
          if(
            it != drivers.end() &&
            it->drive.slice == verilog_rtl_slicet{next, end - 1} &&
            it->drive.value.type() == type)
          {
            next = end;
            return (it++)->drive.value;
          }
          exprt::operandst parts;
          if(type.id() == ID_array)
          {
            const auto &array = to_array_type(type);
            while(next < end)
            {
              auto part = self(self, array.element_type());
              if(part.is_nil())
                return nil_exprt{};
              parts.push_back(std::move(part));
            }
            return array_exprt{std::move(parts), array};
          }
          if(!::is_four_valued(type))
            return nil_exprt{};
          while(next < end)
          {
            if(it == drivers.end() || it->drive.slice.lower > next)
            {
              // Undriven variable lanes default to X. Never invent a
              // contributor to a physical net or replace an initializer.
              if(!kind.empty() || rtl.initial_values.count(id))
                return nil_exprt{};
              const auto stop = it == drivers.end()
                                  ? end
                                  : std::min(it->drive.slice.lower, end);
              const auto n = numeric_cast_v<size_t>(stop - next);
              parts.emplace_back(constant_exprt{
                std::string(n, 'x'), verilog_unsignedbv_typet{n}});
              next = stop;
              continue;
            }
            const auto &slice = it->drive.slice;
            const auto &value = it->drive.value;
            if(
              slice.lower != next || slice.higher >= end ||
              slice.width() != verilog_bits(value.type()))
              return nil_exprt{};
            parts.push_back(value);
            next = slice.higher + 1;
            ++it;
          }
          std::reverse(parts.begin(), parts.end());
          return concatenation_exprt{std::move(parts), type};
        };
        auto value = assemble(assemble, net.type);
        if(it == drivers.end() && value.is_not_nil())
        {
          rtl.identifier_map[id].emplace(
            whole,
            verilog_rtl_definitiont{
              kindt::WIRE, std::move(value), net.location});
          continue;
        }
      }
      if(kind.empty() || !::is_four_valued(net.type) || kind == ID_uwire)
        throw errort{}.with_location(net.location)
          << "unsupported resolution of " << id << " with --four-state";
      auto &raw = rtl.resolved_nets[id];
      for(auto &d : drivers)
        raw.push_back(std::move(d.drive));
    }
    verilog_resolve_nets(rtl, ns);
    return;
  }
  // Only primary inputs receive an external drive. An open net port on
  // an instance releases the net just like any other missing driver.
  std::set<irep_idt> primary_inputs;
  for(const auto &port : to_module_type(ns.lookup(module).type).ports())
    if(port.input())
      primary_inputs.insert(port.identifier());

  // The environment may drive these bits: they are not pulled.
  for(const auto &id : primary_inputs)
  {
    const auto &type = ns.lookup(id).type;
    if(net_kind(type) == ID_tri0 || net_kind(type) == ID_tri1)
      for(std::size_t i = 0; i < verilog_bits(type); ++i)
        rtl.external_bits[id].insert(i);
  }
  std::set<std::size_t> external_groups;
  for(std::size_t i = 0; i < inout_bits.size(); ++i)
    if(primary_inputs.count(inout_bits[i].first))
      external_groups.insert(inout_bits.find_number(i));
  for(std::size_t i = 0; i < inout_bits.size(); ++i)
    if(external_groups.count(inout_bits.find_number(i)))
      rtl.external_bits[inout_bits[i].first].insert(inout_bits[i].second);

  collapse_inout_drivers();
  std::set<irep_idt> resolved, may_release, overlaps, full, inouts;
  std::set<irep_idt> drive_roots;
  std::map<irep_idt, std::set<irep_idt>> dependencies;
  for(const auto &group : rtl.inout_groups)
    for(const auto &bit : group.second)
    {
      resolved.insert(bit.first);
      may_release.insert(bit.first);
      full.insert(bit.first);
      inouts.insert(bit.first);
    }
  using dependents_mapt = std::map<irep_idt, std::vector<irep_idt>>;
  dependents_mapt dependents, release_dependents;
  for(const auto &id : declared_nets)
  {
    const auto &symbol = ns.lookup(id);
    const auto kind = net_kind(symbol.type);
    if(
      (kind == ID_tri0 || kind == ID_tri1) && primary_inputs.count(id) &&
      !net_drivers.count(id))
    {
      continue;
    }
    if(
      kind == ID_trireg || kind == ID_tri0 || kind == ID_tri1 ||
      (!primary_inputs.count(id) && !net_drivers.count(id) &&
       !rtl.forced.count(id) && !rtl.identifier_map.count(id)))
    {
      resolved.insert(id);
      if(kind == ID_trireg || kind == ID_tri0 || kind == ID_tri1)
        full.insert(id);
      else
        may_release.insert(id);
    }
  }
  for(const auto &entry : net_drivers)
  {
    const auto &symbol = ns.lookup(entry.first);
    if(!is_tristate_net_type(symbol.type))
      continue;
    auto &sources = dependencies[entry.first];
    std::set<irep_idt> release_sources;
    std::map<mp_integer, mp_integer> ranges;
    for(const auto &d : entry.second)
    {
      if(drive_sources(d.drive.value, sources))
        drive_roots.insert(entry.first);
      if(has_subexpr(
           d.drive.value,
           [](const exprt &op) { return is_verilog_unknown_literal(op); }))
        rtl.literal_nets.insert(entry.first);
      if(drive_sources(d.drive.value, release_sources, true))
        may_release.insert(entry.first);
      const auto &s = d.drive.slice;
      auto after = ranges.upper_bound(s.higher);
      if(after != ranges.begin() && std::prev(after)->second >= s.lower)
      {
        if(symbol.is_lvalue || net_kind(symbol.type) == ID_uwire)
          throw errort{}.with_location(d.location)
            << "`" << symbol.name << "' has multiple drivers";
        resolved.insert(entry.first);
        overlaps.insert(entry.first);
      }
      auto interval = ranges.emplace(s.lower, s.higher).first;
      interval->second = std::max(interval->second, s.higher);
    }
    // A partially driven net releases its other bits. Preserve those z
    // bits when another net reads the vector as a four-state driver.
    if(declared_nets.count(entry.first))
    {
      mp_integer next = 0;
      for(const auto &range : ranges)
      {
        if(range.first > next)
          break;
        next = std::max(next, range.second + 1);
      }
      if(next < verilog_bits(symbol.type))
      {
        resolved.insert(entry.first);
        may_release.insert(entry.first);
      }
    }
    for(const auto &source : sources)
      dependents[source].push_back(entry.first);
    for(const auto &source : release_sources)
      release_dependents[source].push_back(entry.first);
  }
  auto propagate = [&](
                     std::set<irep_idt> &signals,
                     const dependents_mapt &edges,
                     bool release_only)
  {
    std::vector<irep_idt> work(signals.begin(), signals.end());
    while(!work.empty())
    {
      auto source = work.back();
      work.pop_back();
      if(release_only && !inouts.count(source))
      {
        const auto kind = net_kind(ns.lookup(source).type);
        if(kind == ID_tri0 || kind == ID_tri1 || kind == ID_trireg)
          continue; // A pull or a stored charge takes over on release.
      }
      auto next = edges.find(source);
      if(next != edges.end())
        for(const auto &dest : next->second)
        {
          if(signals.insert(dest).second)
            work.push_back(dest);
        }
    }
  };

  // Ordinary binary wires do not enter resolved_nets. Fold their bounds
  // checks before sampling a mux arm could introduce a fresh input.
  auto comparison = [&](const exprt &value) -> std::optional<bool>
  {
    const auto &e = skip_typecast(value);
    const auto &id = e.id();
    if(id != ID_lt && id != ID_le && id != ID_gt && id != ID_ge)
      return {};

    // verilog_four_state_value assumes binary leaves. Leave potentially
    // resolved operands to the evaluator with the actual net masks.
    // Avoid expanding nested muxes into large planes just to try a fold.
    const auto &type = e.operands().front().type();
    if(
      (!is_signed_or_unsigned_bitvector(type) && !is_four_valued(type)) ||
      tree_size_exceeds(e, auxiliary_plane_threshold) ||
      has_unknown_literal(e) ||
      has_subexpr(
        e,
        [&](const exprt &v)
        {
          return v.id() == ID_if ||
                 (v.id() == ID_symbol && resolved.count(v.get(ID_identifier)));
        }))
      return {};
    const auto result = verilog_four_state_value(e, ns, {});
    const bv_typet bit{1};
    if(bval(result) == bit.all_zeros_expr() && aval(result).is_constant())
      return aval(result) == bit.all_ones_expr();
    return {};
  };

  std::map<irep_idt, bool> guards;
  // Removing the last X/Z from a driver may make another guard binary.
  // Keep physical resolution and conflicting drivers independent of literals.
  const auto physical = std::move(resolved);
  for(;;)
  {
    resolved = physical;
    resolved.insert(drive_roots.begin(), drive_roots.end());
    propagate(resolved, dependents, false);
    for(auto &[id, drivers] : net_drivers)
    {
      if(drivers.size() != 1 || resolved.count(id))
        continue;
      auto &drive = drivers.front().drive;
      const auto result = comparison(drive.value);
      if(
        result && drive.slice.width() == 1 &&
        verilog_bits_opt(ns.lookup(id).type) == 1)
      {
        drive.value = verilog_from_integer(*result, drive.value.type());
        guards.emplace(id, *result);
      }
    }

    bool changed = false;
    for(auto it = rtl.literal_nets.begin(); it != rtl.literal_nets.end();)
    {
      bool literal = false, driven = false;
      for(auto &d : net_drivers.at(*it))
      {
        dag_rewritert fold{
          [&](const exprt &e) -> exprt
          {
            if(e.id() != ID_if)
              return e;
            const auto &mux = to_if_expr(e);
            const auto &test = skip_typecast(mux.cond());
            const auto guard = guards.find(test.get(ID_identifier));
            auto result = comparison(test);
            if(test.id() == ID_symbol && guard != guards.end())
              result = guard->second;
            if(!result)
              return e;
            return typecast_exprt::conditional_cast(
              *result ? mux.true_case() : mux.false_case(), e.type());
          }};
        d.drive.value = fold(d.drive.value);
        literal |= has_unknown_literal(d.drive.value);
        driven |= drive_sources(d.drive.value, dependencies.at(*it));
      }
      if(literal)
        ++it;
      else
      {
        if(!driven)
          changed |= drive_roots.erase(*it) != 0;
        it = rtl.literal_nets.erase(it);
      }
    }
    if(!changed)
      break;
  }

  propagate(rtl.literal_nets, dependents, false);
  propagate(may_release, release_dependents, true);
  for(const auto &entry : net_drivers)
  {
    const auto kind = net_kind(ns.lookup(entry.first).type);
    if(
      (kind == ID_tri0 || kind == ID_tri1) && !inouts.count(entry.first) &&
      !may_release.count(entry.first))
      full.erase(entry.first);
  }
  for(const auto &id : overlaps)
  {
    const auto &net = ns.lookup(id);
    const auto base = net.symbol_expr();
    const auto kind = net_kind(net.type);
    // Opposing wired drivers have a dominant value, not a binary conflict.
    if(
      kind == ID_wand || kind == ID_triand || kind == ID_wor ||
      kind == ID_trior)
    {
      full.insert(id);
      continue;
    }
    const bool has_default =
      kind == ID_tri0 || kind == ID_tri1 || kind == ID_trireg;
    std::vector<const pending_drivert *> sorted;
    for(const auto &d : net_drivers.at(id))
      sorted.push_back(&d);
    std::sort(
      sorted.begin(),
      sorted.end(),
      [](const auto *a, const auto *b)
      { return a->drive.slice < b->drive.slice; });
    mp_integer previous_end = -1;
    for(auto it = sorted.begin(); it != sorted.end(); ++it)
    {
      const auto &d = (*it)->drive;
      const bool shared =
        d.slice.lower <= previous_end ||
        (std::next(it) != sorted.end() &&
         (*std::next(it))->drive.slice.lower <= d.slice.higher);
      previous_end = std::max(previous_end, d.slice.higher);
      if(shared)
      {
        std::set<irep_idt> sources;
        if(
          drive_sources(d.value, sources, true) ||
          std::any_of(
            sources.begin(),
            sources.end(),
            [&](const auto &s)
            {
              const auto k = net_kind(ns.lookup(s).type);
              return may_release.count(s) &&
                     (inouts.count(s) ||
                      (k != ID_tri0 && k != ID_tri1 && k != ID_trireg));
            }))
          full.insert(id);
      }
      else if(!has_default && is_verilog_net_connection(d.value))
      {
        // This slice still has a direct connection, even if a different
        // bit of the vector has conflicting drivers.
        auto lhs = extract_range(base, whole_slice(base), d.slice);
        rtl.constraints.push_back(
          equal_exprt{lhs, port_connection_conversion(d.value, lhs.type())});
      }
    }
    if(!full.count(id))
      rtl.binary_conflicts.insert(id);
  }

  // Preserve the existing four-state evaluation of ambiguous mux and gate
  // controls. Their public two-state outputs need only constrain known bits.
  auto unknown_control = [&](const exprt &value)
  {
    std::set<irep_idt> sources;
    return drive_sources(value, sources) ||
           std::any_of(
             sources.begin(),
             sources.end(),
             [&](const auto &id) { return rtl.literal_nets.count(id) != 0; });
  };
  for(const auto &id : resolved)
  {
    auto it = net_drivers.find(id);
    if(it == net_drivers.end() || full.count(id) || overlaps.count(id))
      continue;
    for(const auto &d : it->second)
      if(has_subexpr(
           d.drive.value,
           [&](const exprt &op)
           {
             if(op.id() == ID_if)
               return unknown_control(to_if_expr(op).cond());
             if(is_verilog_drive_operator(op.id()))
               return unknown_control(op);
             if(
               op.id() == ID_verilog_bit_select || op.id() == ID_index ||
               op.id() == ID_verilog_indexed_part_select_plus ||
               op.id() == ID_verilog_indexed_part_select_minus ||
               op.id() == ID_extractbit || op.id() == ID_extractbits)
               return unknown_control(op.operands()[1]);
             if(op.id() == ID_replication)
             {
               const auto &part = to_replication_expr(op).op();
               return !part.is_constant() && unknown_control(part);
             }
             if(is_tristate_switch(op.id()))
               return std::any_of(
                 op.operands().begin() + 1,
                 op.operands().end(),
                 unknown_control);
             return false;
           }))
        rtl.ambiguous_drives.insert(id);
  }

  // Only sources consumed as drives need to retain release and unknown
  // information across aliases. A normal two-state read uses the public net.
  std::set<irep_idt> encoded = full;
  encoded.insert(rtl.binary_conflicts.begin(), rtl.binary_conflicts.end());
  encoded.insert(rtl.ambiguous_drives.begin(), rtl.ambiguous_drives.end());
  std::vector<irep_idt> pending(encoded.begin(), encoded.end());
  while(!pending.empty())
  {
    const auto id = pending.back();
    pending.pop_back();
    for(const auto &source : dependencies[id])
      if(resolved.count(source) && encoded.insert(source).second)
        pending.push_back(source);
  }
  rtl.merging_nets = std::move(full);
  rtl.may_release = std::move(may_release);
  for(const auto &id : encoded)
  {
    auto definitions = rtl.identifier_map.find(id);
    if(definitions != rtl.identifier_map.end())
    {
      // A merging net resolves all of its bits from physical drives, and
      // the physical drive of a net that may release has Z on the bits
      // without a net drive.
      if(rtl.merging_nets.count(id) || rtl.may_release.count(id))
        throw errort{}.with_location(ns.lookup(id).location)
          << "`" << id << "' has multiple drivers";
      // Otherwise the four-state value of a bit without a net drive is the
      // public bit (see verilog_resolve_nets), so a procedural definition
      // of other bits of the vector supplies those bits. A definition of a
      // bit that a net also drives is a conflict.
      const auto &type = ns.lookup(id).type;
      for(const auto &d : net_drivers[id])
        for(const auto &definition : definitions->second)
          if(definition.first.overlaps(d.drive.slice))
            throw errort{}.with_location(d.location)
              << "`" << id << "' has multiple drivers\n  "
              << driver_slice(d.drive.slice, type) << " overlaps "
              << driver_slice(definition.first, type) << " driven at "
              << definition.second.driver_location.as_string();
    }
    auto &drivers = rtl.resolved_nets[id];
    for(auto &d : net_drivers[id])
      drivers.push_back(d.drive);
    if(ns.lookup(id).is_lvalue)
      rtl.forced.insert(id);
  }
  for(auto &entry : net_drivers)
  {
    if(
      rtl.merging_nets.count(entry.first) ||
      rtl.binary_conflicts.count(entry.first) ||
      rtl.ambiguous_drives.count(entry.first))
      continue;
    // Ordinary port connections can contribute to the same wire definition
    // as a disjoint parent assignment. This gives the vector one definition,
    // with nondeterminism only on bits that have no drive.
    const auto definitions = rtl.identifier_map.find(entry.first);
    const bool merge_output_ports =
      !primary_inputs.count(entry.first) && !encoded.count(entry.first) &&
      !overlaps.count(entry.first) &&
      (definitions == rtl.identifier_map.end() ||
       std::all_of(
         definitions->second.begin(),
         definitions->second.end(),
         [](const auto &def) { return def.second.is_wire(); })) &&
      ((definitions != rtl.identifier_map.end() &&
        !definitions->second.empty()) ||
       std::any_of(
         entry.second.begin(),
         entry.second.end(),
         [](const auto &d)
         { return d.kind == net_assignment_kindt::DEFINITION; }));

    std::size_t next_unknown = 0;
    auto fresh = [&](const typet &type)
    {
      return nondet_symbol_exprt{
        id2string(entry.first) + "::sample" + std::to_string(next_unknown++),
        type};
    };
    for(auto &d : entry.second)
    {
      if(has_subexpr(
           d.drive.value,
           [](const exprt &op) {
             return is_tristate_switch(op.id()) ||
                    is_verilog_unknown_literal(op);
           }))
        d.drive.value = verilog_sample_drive(d.drive.value, fresh, ns);
      const bool merge_output =
        merge_output_ports && d.kind == net_assignment_kindt::OUTPUT_PORT &&
        (definitions == rtl.identifier_map.end() ||
         std::none_of(
           definitions->second.begin(),
           definitions->second.end(),
           [&](const auto &def) { return def.first.overlaps(d.drive.slice); }));
      if(d.constraint_lhs && !merge_output)
      {
        auto value = port_connection_conversion(
          std::move(d.drive.value), d.constraint_lhs->type());
        if(d.constraint_lhs->id() != ID_symbol)
          partial_connections[entry.first].push_back({d.drive.slice, value});
        rtl.constraints.push_back(
          equal_exprt{*d.constraint_lhs, std::move(value)});
      }
      else
      {
        statet state;
        state.values[entry.first].emplace(
          d.drive.slice, std::move(d.drive.value));
        commit(state, kindt::WIRE, d.location);
        if(merge_output)
          rtl.composed_output_ports.insert(entry.first);
      }
    }
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_continuous_assign

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_continuous_assign(
  const verilog_continuous_assignt &module_item)
{
  for(auto &assignment : module_item.operands())
  {
    auto &equal_expr = to_equal_expr(assignment);

    net_assignment(
      equal_expr.lhs(),
      net_value(equal_expr.lhs(), equal_expr.rhs()),
      module_item.source_location());
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::supply_value

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::supply_value(
  const irep_idt &decl_class,
  const typet &type)
{
  if(type.id() == ID_array)
  {
    auto &array_type = to_array_type(type);
    auto element = supply_value(decl_class, array_type.element_type());
    return array_of_exprt{std::move(element), array_type};
  }
  else if(type.id() == ID_unsignedbv || type.id() == ID_verilog_unsignedbv)
  {
    if(decl_class == ID_supply0)
      return verilog_from_integer(0, type);
    else
      return verilog_from_integer(
        power(2, to_bitvector_type(type).get_width()) - 1, type);
  }
  else if(type.id() == ID_signedbv || type.id() == ID_verilog_signedbv)
  {
    if(decl_class == ID_supply0)
      return verilog_from_integer(0, type);
    else
      return verilog_from_integer(-1, type);
  }
  else if(type.id() == ID_bool)
  {
    if(decl_class == ID_supply0)
      return false_exprt{};
    else
      return true_exprt{};
  }
  else
  {
    throw errort() << decl_class << " for unexpected type";
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_module_item_decl

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_module_item_decl(
  const verilog_declt &module_item)
{
  auto decl_class = module_item.get_class();

  // Function and task declarations are inlined at their call sites.
  // Type declarations do not contribute to the RTL representation.
  if(
    decl_class == ID_function || decl_class == ID_task ||
    decl_class == ID_typedef)
  {
    return;
  }

  // supply0 and supply1 nets are wired to a constant
  if(
    !semantics.four_state &&
    (decl_class == ID_supply0 || decl_class == ID_supply1))
  {
    for(auto &declarator : module_item.declarators())
    {
      DATA_INVARIANT(declarator.id() == ID_declarator, "must have declarator");

      auto lhs = declarator.symbol_expr();
      const symbolt &symbol = ns.lookup(lhs.identifier());

      if(!symbol.is_lvalue)
      {
        auto value = supply_value(decl_class, lhs.type());
        statet state;
        assign_to(lhs, std::move(value), state, false);
        commit(state, kindt::WIRE, declarator.source_location());
      }
    }
  }

  for(auto &declarator : module_item.declarators())
  {
    DATA_INVARIANT(declarator.id() == ID_declarator, "must have declarator");

    record_variable(declarator.symbol_expr().identifier());

    if(declarator.has_value())
    {
      auto lhs = declarator.symbol_expr();

      const symbolt &symbol = ns.lookup(lhs.identifier());

      if(!symbol.is_lvalue)
      {
        // a net declaration with a value is a continuous assignment
        net_assignment(
          lhs,
          net_value(lhs, declarator.value()),
          declarator.source_location());
      }
      else
      {
        // a variable declaration with a value yields an initial value
        statet state;
        // Read earlier declaration values before any initial process runs.
        if(semantics.four_state)
          for(auto it = declarator.value().unique_depth_begin();
              it != declarator.value().unique_depth_end();
              ++it)
          {
            if(it->id() != ID_symbol)
              continue;
            const auto &ref = to_symbol_expr(*it);
            const auto id = ref.identifier();
            if(
              const auto old = rtl.initial_values.find(id);
              old != rtl.initial_values.end())
              state.blocking_values.emplace(id, old->second);
            else if(ns.lookup(id).is_lvalue)
            {
              if(!rtl.variables.count(id))
                throw errort{}.with_location(declarator.source_location())
                  << "forward declaration initializer with --four-state";
              if(auto value = verilog_default_initializer(ref.type(), true))
                state.blocking_values[id].emplace(whole_slice(ref), *value);
            }
          }
        write_slice(
          rtl.initial_values[lhs.identifier()],
          whole_slice(lhs),
          substitute(declarator.value(), state));
      }
    }
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::force_interface_port_connections

  Inputs:

 Outputs:

 Purpose: The members equated by an interface port connection are
          the same variable. A member that is not assigned in the
          module hierarchy holds its value, unless it is equated
          to a member that is assigned, forced, or is a net; it is
          then driven by the connection, and is marked as forced,
          so that it becomes a wire. The connections may be
          chained, e.g., when a module passes on an interface port
          to a submodule, which requires a fixed point.

\*******************************************************************/

void verilog_rtl_buildert::force_interface_port_connections()
{
  // the members that are driven by way of a connection
  std::set<irep_idt> driven;

  auto is_driven = [this, &driven](const irep_idt &identifier)
  {
    if(driven.find(identifier) != driven.end())
      return true;

    if(rtl.identifier_map.find(identifier) != rtl.identifier_map.end())
      return true;

    if(rtl.forced.find(identifier) != rtl.forced.end())
      return true;

    const symbolt *symbol;
    if(ns.lookup(identifier, symbol))
      return false;

    // nets and inputs do not hold their value
    return !symbol->is_lvalue;
  };

  bool progress = true;

  while(progress)
  {
    progress = false;

    for(auto &connection : interface_port_connections)
    {
      bool first_driven = is_driven(connection.first);
      bool second_driven = is_driven(connection.second);

      if(first_driven && !second_driven)
      {
        driven.insert(connection.second);
        progress = true;
      }
      else if(second_driven && !first_driven)
      {
        driven.insert(connection.first);
        progress = true;
      }
    }
  }

  // Variables that are driven by way of a connection must not
  // hold their value.
  for(auto &identifier : driven)
    if(rtl.variables.find(identifier) != rtl.variables.end())
      rtl.forced.insert(identifier);
}

// An inout port collapses net bits across the instance boundary, including
// constant part selects and concatenations (IEEE 1800-2017, 23.3.3).
void verilog_rtl_buildert::connect_inout(
  const symbol_exprt &port,
  const exprt &actual,
  std::size_t &offset,
  const source_locationt &location)
{
  if(actual.id() == ID_concatenation)
  {
    for(auto it = actual.operands().rbegin(); it != actual.operands().rend();
        ++it)
      connect_inout(port, *it, offset, location);
    return;
  }

  statet state;
  const auto lvalue = decompose_lhs(actual, state);
  if(!lvalue || !verilog_bits_opt(lvalue->symbol.type()))
    throw errort{}.with_location(location)
      << "unsupported inout net connection";

  const auto width = numeric_cast_v<std::size_t>(lvalue->slice.width());
  const auto port_width =
    numeric_cast_v<std::size_t>(verilog_bits(port.type()));
  const auto net_width = verilog_bits(lvalue->symbol.type());
  for(std::size_t i = 0; i < width && offset + i < port_width; ++i)
  {
    const auto bit = lvalue->slice.lower + i;
    if(bit >= 0 && bit < net_width)
      inout_bits.make_union(
        {port.get_identifier(), offset + i},
        {lvalue->symbol.get_identifier(), numeric_cast_v<std::size_t>(bit)});
  }
  offset += width;
}

/// Makes a port and the net that is connected to it a single net,
/// 1800-2017 23.3.3.7.
/// \return false if there is no net for each bit of the port
bool verilog_rtl_buildert::collapse_port(
  const symbol_exprt &port,
  const exprt &actual,
  const source_locationt &location)
{
  const exprt *net = &actual;
  while(net->id() == ID_typecast)
    net = &to_typecast_expr(*net).op();

  if(
    !is_tristate_net_type(port.type()) || !is_verilog_net_connection(*net) ||
    verilog_bits(net->type()) < verilog_bits(port.type()) ||
    has_subexpr(
      *net,
      [this](const exprt &e)
      {
        return e.id() == ID_typecast ||
               (e.id() == ID_symbol &&
                ns.lookup(to_symbol_expr(e)).is_lvalue);
      }))
  {
    return false;
  }

  std::size_t offset = 0;
  connect_inout(port, *net, offset, location);
  return true;
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_port_connection

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_port_connection(
  const module_typet::portt &port,
  const exprt &value,
  const irep_idt &instance_identifier,
  const source_locationt &source_location)
{
  // Interface ports, and arrays of these, carry no value. The variables
  // and nets of their interfaces are ports of their own, which the type
  // checker connects to the members of the bound interface instances.
  if(
    port.type().id() == ID_verilog_module_instance ||
    is_interface_array_type(port.type()))
  {
    return;
  }

  symbol_exprt port_symbol{port.identifier(), port.type()};
  if(
    port.direction() == ID_inout &&
    is_tristate_net_type(port.type()))
  {
    std::size_t offset = 0;
    connect_inout(port_symbol, value, offset, source_location);
    return;
  }

  // The pull of a tri0 or tri1 port applies to the net on either side.
  const auto port_kind = net_kind(port.type());
  if(
    (port_kind == ID_tri0 || port_kind == ID_tri1) &&
    collapse_port(port_symbol, value, source_location))
  {
    return;
  }

  // A ref port and its actual denote the same variable (1800-2017
  // 23.2.2.3): a write on either side is visible on the other. The two
  // are tied by an equality constraint (below), and the side that has no
  // driver of its own must follow the driven side rather than hold its
  // value. We record the pair so that force_interface_port_connections()
  // can mark the undriven side as forced once all drivers are known.
  // Without this, an actual that is written through the ref port keeps
  // its hold-its-value transition, which contradicts the constraint and
  // makes the whole transition system unsatisfiable.
  if(port.ref() && value.id() == ID_symbol)
  {
    interface_port_connections.emplace_back(
      port.identifier(), to_symbol_expr(value).identifier());
  }

  // A member of an interface port is the member of the bound interface, and
  // either side can have the driver.
  if(port.is_interface_member() && value.id() == ID_symbol)
  {
    rtl.constraints.push_back(equal_exprt{port_symbol, value});
    return;
  }

  // Much like
  //   assign port = value for an input, and
  //   assign value = port for an output.
  // These are constraints rather than wire definitions, since
  // a net may have multiple drivers.
  exprt lhs, rhs;

  if(port.output())
  {
    lhs = value;
    rhs = port_connection_conversion(port_symbol, value.type());
  }
  else
  {
    lhs = port_symbol;
    rhs = port_connection_conversion(value, port_symbol.type());
  }

  statet state;
  record_forced(lhs, instance_identifier);
  auto kind = net_assignment_kindt::CONSTRAINT;
  if(port.direction() == ID_input)
  {
    kind = net_assignment_kindt::INPUT_PORT;
    rtl.bound_input_ports.insert(port.identifier());
  }
  else if(port.direction() == ID_output)
    kind = net_assignment_kindt::OUTPUT_PORT;
  rhs = net_value(lhs, std::move(rhs));
  net_assignment(
    substitute(std::move(lhs), state), std::move(rhs), source_location, kind);
}

/*******************************************************************\

Function: verilog_rtl_buildert::port_connection_conversion

  Inputs:

 Outputs:

 Purpose: Converts the given expression to the given type, as an
          assignment would. Note that the types need not match.

\*******************************************************************/

exprt verilog_rtl_buildert::port_connection_conversion(
  exprt src,
  const typet &dest_type)
{
  if(src.type() == dest_type)
    return src;

  if(
    dest_type.id() == ID_array &&
    dest_type.get(ID_C_verilog_type) == ID_verilog_unpacked_array)
  {
    // The type checker has established that the two unpacked arrays are
    // assignment compatible (1800-2017 7.6): they have the same number of
    // elements, and the element types can be converted. The elements are
    // assigned in left-to-right order, i.e., the i-th element from the
    // left of the source becomes the i-th element from the left of the
    // destination. Both are stored starting from the left index.
    auto &dest_array_type = to_verilog_array_type(dest_type);
    auto &src_array_type = to_verilog_array_type(src.type());
    auto size = src_array_type.size_int();
    auto src_offset = src_array_type.offset();
    DATA_INVARIANT(
      size == dest_array_type.size_int(),
      "unpacked arrays must have the same number of elements");

    exprt::operandst elements;
    elements.reserve(numeric_cast_v<std::size_t>(size));

    for(mp_integer i = 0; i < size; ++i)
    {
      auto src_index = src_array_type.increasing() ? src_offset + i
                                                   : src_offset + size - 1 - i;

      exprt element = verilog_bit_select_exprt{
        src,
        from_integer(src_index, integer_typet{}),
        src_array_type.element_type()};

      // rec. call
      elements.push_back(port_connection_conversion(
        std::move(element), dest_array_type.element_type()));
    }

    return array_exprt{std::move(elements), dest_array_type};
  }
  else if(dest_type.id() == ID_bool && src.type().id() != ID_bool)
  {
    // Narrowing to a one-bit net must take the least-significant bit,
    // as in assignment_conversion; a plain typecast to bool would
    // instead compute a (!= 0) reduction.
    return extractbit_exprt{std::move(src), from_integer(0, integer_typet{})};
  }
  else
    return typecast_exprt{std::move(src), dest_type};
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_port_connections

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_port_connections(
  const verilog_instt::instancet &instance,
  const symbolt &module_symbol)
{
  if(instance.connections().empty())
    return;

  auto &module_type = to_module_type(module_symbol.type);

  if(instance.named_port_connections())
  {
    const auto &ports = module_type.ports();
    auto port_map = module_type.port_map();

    // no requirement that all ports are connected
    for(const auto &connection : instance.connections())
    {
      DATA_INVARIANT(
        connection.id() != ID_verilog_wildcard_port_connection,
        "wildcard port connections are expanded by the type checker");

      auto &named_connection = to_verilog_named_port_connection(connection);
      auto port_it =
        port_map.find(to_symbol_expr(named_connection.port()).identifier());
      CHECK_RETURN(port_it != port_map.end());
      auto &port = port_it->second;
      const exprt &value = named_connection.value();

      if(value.is_not_nil())
      {
        build_port_connection(
          port, value, instance.identifier(), instance.source_location());
      }
    }

    std::set<irep_idt> connected_ports;

    for(const auto &connection : instance.connections())
    {
      auto &named_connection = to_verilog_named_port_connection(connection);
      connected_ports.insert(
        to_symbol_expr(named_connection.port()).identifier());
    }

    // unconnected inputs may be given a default value
    for(auto &port : ports)
      if(port.input())
      {
        auto identifier = port.identifier();
        if(connected_ports.find(identifier) == connected_ports.end())
        {
          auto &port_symbol = ns.lookup(identifier);
          if(port_symbol.value.is_not_nil())
          {
            build_port_connection(
              port,
              port_symbol.value,
              instance.identifier(),
              instance.source_location());
          }
        }
      }
  }
  else // just a list without names
  {
    const auto &ports = module_type.ports();

    if(instance.connections().size() != ports.size())
    {
      throw errort().with_location(instance.source_location())
        << "wrong number of ports: expected " << ports.size() << " but got "
        << instance.connections().size();
    }

    auto p_it = ports.begin();

    for(const auto &connection : instance.connections())
    {
      // An open port contributes no driver.
      if(connection.is_not_nil())
      {
        build_port_connection(
          *p_it, connection, instance.identifier(), instance.source_location());
      }

      p_it++;
    }
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_instances

  Inputs:

 Outputs:

 Purpose: Module instances are included recursively; the port
          connections become wire definitions or constraints.

\*******************************************************************/

void verilog_rtl_buildert::build_instances(const verilog_instt &module_item)
{
  for(auto &instance : module_item.instances())
  {
    const symbolt &module_symbol = ns.lookup(instance.module_identifier());

    // the instantiated module, recursively
    build_module(module_symbol);

    // the port connections
    build_port_connections(instance, module_symbol);
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_gate_instances

  Inputs:

 Outputs:

 Purpose: Primitive gates. 1800-2017 chapter 28.

\*******************************************************************/

void verilog_rtl_buildert::build_gate_instances(
  const verilog_inst_builtint &module_item)
{
  const irep_idt &module = module_item.module_base_name();

  for(auto &instance : module_item.instances())
  {
    if(is_tristate_switch(module))
    {
      const auto &ports = instance.connections();
      exprt drive{module, instance.type(), {ports.begin() + 1, ports.end()}};
      auto width = numeric_cast_v<std::size_t>(verilog_bits(instance.type()));
      if(width > 1 && verilog_bits(ports.front().type()) == 1)
      {
        // A scalar output collects a separate driver from every instance.
        for(std::size_t i = 0; i < width; ++i)
          net_assignment(
            ports.front(),
            extractbit_exprt{drive, i},
            module_item.source_location());
      }
      else
        net_assignment(
          ports.front(), std::move(drive), module_item.source_location());
    }
    else if(
      module == ID_and || module == ID_nand || module == ID_or ||
      module == ID_nor || module == ID_xor || module == ID_xnor)
    {
      // One output, one or more inputs.
      DATA_INVARIANT(
        instance.connections().size() >= 2,
        "binary primitive gates should have at least two connections");

      auto &connections = instance.connections();
      auto &output = connections[0];

      irep_idt id = instance.type().id() == ID_bool
                      ? module
                      : irep_idt{"bit" + id2string(module)};

      exprt::operandst operands;

      // iterate over the gate inputs
      for(std::size_t i = 1; i < connections.size(); i++)
        operands.push_back(connections[i]);

      auto op = exprt{id, instance.type(), std::move(operands)};

      // a constraint, since a net may have multiple drivers
      statet state;
      net_assignment(
        output,
        substitute(std::move(op), state),
        module_item.source_location(),
        net_assignment_kindt::CONSTRAINT);
    }
    else if(module == ID_buf || module == ID_not)
    {
      DATA_INVARIANT(
        instance.connections().size() >= 2,
        "buf/not gates should have at least two connections");

      // May have multiple outputs. The input is the last connection.
      auto &input = instance.connections().back();

      exprt rhs;

      if(module == ID_not)
      {
        if(input.type().id() == ID_bool)
          rhs = not_exprt{input};
        else
          rhs = bitnot_exprt{input};
      }
      else
        rhs = input;

      for(std::size_t i = 0; i < instance.connections().size() - 1; i++)
      {
        statet state;
        net_assignment(
          instance.connections()[i],
          substitute(rhs, state),
          module_item.source_location(),
          net_assignment_kindt::CONSTRAINT);
      }
    }
    else
    {
      throw errort().with_location(module_item.source_location())
        << "unsupported primitive " << module;
    }
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_module

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_module(const symbolt &module_symbol)
{
  // The module must be type checked, but not yet synthesized.
  if(module_symbol.value.id() != ID_verilog_module)
  {
    throw errort() << "module `" << module_symbol.name
                   << "' is not a type-checked Verilog module";
  }

  auto &module_items =
    to_verilog_module_expr(module_symbol.value).module_items();

  // Record the port-declared variables, since ANSI-style port
  // declarations do not appear as decl module items.
  // Not done for $root, which uses the identifiers of its submodules.
  if(module_symbol.name != verilog_root_module_identifier())
  {
    for(auto &port : to_module_type(module_symbol.type).declared_ports())
      record_variable(port.identifier());
  }

  // Modules have their own 'default disable iff'.
  auto old_default_disable_iff = std::move(default_disable_iff);
  default_disable_iff = {};

  for(auto &module_item : module_items)
    if(module_item.id() == ID_verilog_default_disable)
    {
      if(default_disable_iff.has_value())
      {
        throw errort().with_location(module_item.source_location())
          << "default disable iff already set";
      }
      default_disable_iff = to_verilog_default_disable(module_item).cond();
    }

  for(auto &module_item : module_items)
    build_module_item(module_item);

  default_disable_iff = std::move(old_default_disable_iff);
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_property

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_property(
  const verilog_assert_assume_cover_module_itemt &module_item)
{
  auto kind_opt = property_kind(module_item.id());
  CHECK_RETURN(kind_opt.has_value());

  // Function bodies in properties use the same procedural substitutions
  // as always constructs, including when expanded from a named property.
  statet state;
  bind_values = true;
  auto condition = substitute(module_item.condition(), state);
  bind_values = false;
  if(!semantics.four_state)
    condition = known_property(std::move(condition), ns);

  // apply the default disable iff, if any
  if(default_disable_iff.has_value() && condition.id() != ID_sva_disable_iff)
  {
    condition =
      sva_disable_iff_exprt{*default_disable_iff, std::move(condition)};
  }

  rtl.properties.emplace_back(
    *kind_opt,
    verilog_rtl_propertyt::contextt::MODULE_LEVEL,
    module_item.identifier(),
    module_item.base_name(),
    std::move(condition),
    module_item.condition());

  rtl.properties.back().is_sequence =
    module_item.id() == ID_verilog_cover_sequence;
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_initial

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_initial(
  const verilog_initialt &module_item,
  statet::value_mapt &writes)
{
  auto old_context = property_context;
  property_context = verilog_rtl_propertyt::contextt::INITIAL;

  statet state;
  std::set<irep_idt> reads;
  auto *previous_reads = initial_reads;
  if(semantics.four_state)
    initial_reads = &reads;
  build_process(module_item.statement(), state);
  initial_reads = previous_reads;

  property_context = old_context;

  if(previous_reads)
  {
    for(const auto &id : reads)
      if(writes.count(id))
        throw errort{}.with_location(module_item.source_location())
          << "racing initial read of " << id;
  }
  // record the assigned values as initial values
  for(auto &value_entry : state.values)
  {
    auto &identifier = value_entry.first;

    if(is_cycle_local(identifier))
      continue;

    auto &slice_map = writes[identifier];
    for(auto &slice_entry : value_entry.second)
    {
      if(previous_reads && previous_reads->count(identifier))
        throw errort{}.with_location(module_item.source_location())
          << "racing initial write to " << identifier;
      if(rtl.events || semantics.four_state)
        for(const auto &other : slice_map)
          if(other.first.overlaps(slice_entry.first))
            throw errort().with_location(module_item.source_location())
              << "conflicting initial writes to " << identifier;
      write_slice(slice_map, slice_entry.first, slice_entry.second);
    }
  }
  if(previous_reads)
    previous_reads->insert(reads.begin(), reads.end());
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_module_item

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_module_item(
  const verilog_module_itemt &module_item)
{
  if(
    module_item.id() == ID_verilog_always ||
    module_item.id() == ID_verilog_always_comb ||
    module_item.id() == ID_verilog_always_ff ||
    module_item.id() == ID_verilog_always_latch)
  {
    build_always(to_verilog_always_base(module_item));
  }
  else if(module_item.id() == ID_alias)
  {
    // Both sides may be slices. Use the first member's physical low bit
    // as the starting offset for each equal-width connection.
    const auto &nets = module_item.operands();
    statet state;
    const auto first = decompose_lhs(nets.front(), state);
    if(
      !first || first->slice.lower < 0 ||
      first->slice.higher >= verilog_bits(first->symbol.type()))
      throw errort{}.with_location(module_item.source_location())
        << "invalid net alias slice";
    for(std::size_t i = 1; i < nets.size(); ++i)
    {
      if(verilog_bits(nets[i].type()) != first->slice.width())
        throw errort{}.with_location(module_item.source_location())
          << "net alias width mismatch";
      auto offset = numeric_cast_v<std::size_t>(first->slice.lower);
      connect_inout(
        first->symbol, nets[i], offset, module_item.source_location());
    }
  }
  else if(module_item.id() == ID_continuous_assign)
  {
    build_continuous_assign(to_verilog_continuous_assign(module_item));
  }
  else if(module_item.id() == ID_decl)
  {
    build_module_item_decl(to_verilog_decl(module_item));
  }
  else if(
    module_item.id() == ID_verilog_assert_property ||
    module_item.id() == ID_verilog_assume_property ||
    module_item.id() == ID_verilog_restrict_property ||
    module_item.id() == ID_verilog_cover_property ||
    module_item.id() == ID_verilog_cover_sequence)
  {
    build_property(to_verilog_assert_assume_cover_module_item(module_item));
  }
  else if(module_item.id() == ID_verilog_assertion_item)
  {
    // A deferred immediate assertion outside procedural code,
    // e.g. a1: assert final (a == b); these behave like checks
    // in an always_comb process (1800-2017 16.4.3).
    auto old_context = property_context;
    property_context = verilog_rtl_propertyt::contextt::ALWAYS;

    statet state;
    const auto first = rtl.properties.size();
    build_statement(
      to_verilog_assertion_item(module_item).statement(), state, framest{});
    if(rtl.events && first != rtl.properties.size())
      rtl.events->combinational.emplace_back(first, rtl.properties.size());

    property_context = old_context;
  }
  else if(module_item.id() == ID_initial)
  {
    initial_processes.emplace_back(
      to_verilog_initial(module_item), default_disable_iff);
  }
  else if(module_item.id() == ID_inst)
  {
    build_instances(to_verilog_inst(module_item));
  }
  else if(module_item.id() == ID_inst_builtin)
  {
    build_gate_instances(to_verilog_inst_builtin(module_item));
  }
  else if(module_item.id() == ID_generate_block)
  {
    // These have their own 'default disable iff'.
    auto old_default_disable_iff = std::move(default_disable_iff);
    default_disable_iff = {};

    auto &block = to_verilog_generate_block(module_item);

    for(auto &block_item : block.module_items())
      if(block_item.id() == ID_verilog_default_disable)
        default_disable_iff = to_verilog_default_disable(block_item).cond();

    for(auto &block_item : block.module_items())
      build_module_item(block_item);

    default_disable_iff = std::move(old_default_disable_iff);
  }
  else
  {
    // Parameter declarations, default clocking/disable,
    // and other module items do not contribute to the RTL
    // representation.
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::build

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

verilog_rtlt verilog_rtl_buildert::build(
  verilog_undriven_modet undriven,
  const verilog_undriven_reportert &report_undriven,
  const verilog_undriven_overridest &overrides)
{
  const symbolt &module_symbol = ns.lookup(module);

  build_module(module_symbol);

  // Static declaration assignments precede every initial process (1800-2017
  // 6.8, 10.5). Keep their values separate until all processes have read
  // the same starting state, irrespective of module item order.
  statet::value_mapt writes;
  std::set<irep_idt> reads_from_image;
  if(semantics.four_state)
    initial_reads = &reads_from_image;
  for(auto &process : initial_processes)
  {
    default_disable_iff = std::move(process.second);
    build_initial(process.first, writes);
  }
  initial_reads = nullptr;
  default_disable_iff.reset();
  for(auto &entry : writes)
    for(auto &part : entry.second)
      write_slice(
        rtl.initial_values[entry.first], part.first, std::move(part.second));
  if(!semantics.four_state)
    for(auto &[id, slices] : rtl.initial_values)
      for(auto &[slice, value] : slices)
        value = sample_committed_unknowns(id, ns.lookup(id).type, slice, value);

  // Detect floating slices before finalizing the physical net drivers.
  auto reads =
    report_undriven ? find_undriven(true) : verilog_rtlt::undriven_mapt{};
  // Yosys's (* anyconst *) and (* anyseq *), whatever the undriven policy:
  // a net through the undriven overrides; an anyseq variable holds no state
  // (free in every cycle), an anyconst one holds like any unassigned one
  auto all_overrides = overrides;
  std::set<irep_idt> aliased; // ref and interface port bindings
  for(const auto &[a, b] : interface_port_connections)
    aliased.insert({a, b});
  std::set<irep_idt> marked(declared_nets.begin(), declared_nets.end());
  marked.insert(rtl.variables.begin(), rtl.variables.end());
  for(const auto &id : marked)
  {
    const auto &symbol = ns.lookup(id);
    const irep_idt any = formal_choice(symbol.type);
    if(any.empty())
      continue;
    const auto &type = symbol.type;
    // its value must come from nowhere else: no assignment, initial value,
    // continuous or port driver
    if(
      symbol.is_input ||
      !(can_cast_type<bitvector_typet>(type) || type.id() == ID_bool) ||
      rtl.identifier_map.count(id) || rtl.initial_values.count(id) ||
      net_drivers.count(id) || rtl.forced.count(id) || aliased.count(id))
      throw ebmc_errort{}.with_location(symbol.location)
        << "unsupported (* " << any << " *) on " << symbol.display_name()
        << ": only on an undriven, unassigned, uninitialized, non-input "
           "bit-vector";
    if(!rtl.variables.count(id))
      all_overrides[id2string(id).substr(id2string(module).size() + 1)] =
        any == "anyconst" ? verilog_undriven_modet::CONST
                          : verilog_undriven_modet::SEQ;
    else if(any == "anyseq")
      rtl.variables.erase(id);
  }
  if(
    !semantics.four_state &&
    (undriven == verilog_undriven_modet::CONST || !all_overrides.empty()))
  {
    std::set<irep_idt> inout_nets;
    if(!all_overrides.empty())
      for(std::size_t i = 0; i < inout_bits.size(); ++i)
        inout_nets.insert(inout_bits[i].first);

    auto ranges = find_undriven(false);
    for(const auto &[name, mode] : all_overrides)
    {
      const irep_idt id = id2string(module) + "." + name;
      if(inout_nets.count(id))
        throw ebmc_errort{}.with_exit_code(2)
          << "undriven override '" << name
          << "' does not support aliases connected through an inout port";
      auto it = ranges.find(id);
      if(
        it == ranges.end() || it->second.size() != 1 ||
        it->second.front().width() != verilog_bits(ns.lookup(it->first).type))
        throw ebmc_errort{}.with_exit_code(2)
          << "undriven override '" << name
          << "' does not name a wholly undriven net";
      reads.erase(it->first);
      if(mode == verilog_undriven_modet::SEQ)
        ranges.erase(it);
      else if(undriven == verilog_undriven_modet::SEQ)
        rtl.undriven.insert(ranges.extract(it));
    }
    if(undriven == verilog_undriven_modet::CONST)
      rtl.undriven = std::move(ranges);
  }

  keep_exact_nets();
  finish_net_drivers();
  // now that all drivers are known
  force_interface_port_connections();
  drop_unneeded_choices();
  mark_self_dependent_wires();
  if(rtl.events || semantics.four_state)
    check_feedback_and_lower_events();

  if(report_undriven)
    report_undriven(describe_undriven(ns, reads));

  return std::move(rtl);
}

std::vector<verilog_rtl_propertyt>
verilog_rtl_buildert::build_appended_properties(
  const symbolt &module_symbol,
  const std::vector<verilog_assert_assume_cover_module_itemt> &items)
{
  // the module's own 'default disable iff', as in build_module
  default_disable_iff = {};

  for(auto &module_item :
      to_verilog_module_expr(module_symbol.value).module_items())
  {
    if(module_item.id() == ID_verilog_default_disable)
      default_disable_iff = to_verilog_default_disable(module_item).cond();
  }

  for(auto &item : items)
    build_property(item);

  if(read_unknowns)
    throw verilog_rtl_appended_unsupportedt{
      "the property needs fresh X values"};

  default_disable_iff = {};

  return std::move(rtl.properties);
}

/*******************************************************************\

Function: verilog_rtlt::output

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtlt::output(const namespacet &ns, std::ostream &out) const
{
  for(auto &identifier_entry : identifier_map)
  {
    for(auto &slice_entry : identifier_entry.second)
    {
      auto &slice = slice_entry.first;
      auto &definition = slice_entry.second;

      out << strip_verilog_prefix(identifier_entry.first) << '[' << slice.higher
          << ':' << slice.lower << "] ";

      if(definition.is_state_holding())
        out << "register, next-state value: ";
      else
        out << "wire, value: ";

      out << expr2verilog(definition.value, ns) << '\n';
    }
  }

  for(const auto &entry : resolved_nets)
  {
    const auto &symbol = ns.lookup(entry.first);
    out << strip_verilog_prefix(entry.first) << " resolved "
        << (net_kind(symbol.type).empty() ? ID_wire : net_kind(symbol.type))
        << '\n';
    for(const auto &driver : entry.second)
    {
      out << "  [" << driver.slice.higher << ':' << driver.slice.lower << "] ";
      if(is_tristate_switch(driver.value.id()))
      {
        out << driver.value.id() << '(';
        for(std::size_t i = 0; i < driver.value.operands().size(); ++i)
        {
          if(i != 0)
            out << ", ";
          out << expr2verilog(driver.value.operands()[i], ns);
        }
        out << ')';
      }
      else
        out << expr2verilog(driver.value, ns);
      out << '\n';
    }
  }

  for(const auto &group : inout_groups)
  {
    out << "inout:";
    for(const auto &bit : group.second)
      out << ' ' << strip_verilog_prefix(bit.first) << '[' << bit.second << ']';
    out << '\n';
  }

  for(auto &initial_entry : initial_values)
  {
    for(auto &slice_entry : initial_entry.second)
    {
      auto &slice = slice_entry.first;

      out << strip_verilog_prefix(initial_entry.first) << '[' << slice.higher
          << ':' << slice.lower
          << "] initial value: " << expr2verilog(slice_entry.second, ns)
          << '\n';
    }
  }

  for(auto &constraint : constraints)
    out << "constraint: " << expr2verilog(constraint, ns) << '\n';

  for(auto &property : properties)
  {
    switch(property.kind)
    {
    case verilog_rtl_propertyt::kindt::ASSERT:
      out << "assert";
      break;
    case verilog_rtl_propertyt::kindt::ASSUME:
      out << "assume";
      break;
    case verilog_rtl_propertyt::kindt::COVER:
      out << "cover";
      break;
    }

    if(property.report == verilog_rtl_propertyt::reportt::OBSERVED)
      out << " #0";
    else if(property.report == verilog_rtl_propertyt::reportt::FINAL)
      out << " final";

    if(!property.label.empty())
      out << ' ' << property.label;

    if(property.condition.id() == ID_verilog_clocked)
      out << ": " << property_source(property.source_condition) << '\n';
    else
      out << ": " << expr2verilog(property.condition, ns) << '\n';
  }
}

/*******************************************************************\

Function: verilog_rtlt::as_string

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::string verilog_rtlt::as_string(const namespacet &ns) const
{
  std::ostringstream buffer;
  output(ns, buffer);
  return buffer.str();
}

/*******************************************************************\

Function: verilog_rtl

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

verilog_rtlt verilog_rtl(
  const symbol_table_baset &symbol_table,
  const irep_idt &module_identifier,
  verilog_standardt standard,
  message_handlert &message_handler,
  verilog_undriven_modet undriven,
  const verilog_undriven_reportert &report_undriven,
  const verilog_undriven_overridest &overrides,
  verilog_semanticst semantics)
{
  // the auxiliary wires introduced by the builder
  symbol_tablet auxiliary_symbol_table;
  const namespacet ns(symbol_table, auxiliary_symbol_table);

  verilog_rtl_buildert builder(
    standard,
    symbol_table,
    auxiliary_symbol_table,
    ns,
    module_identifier,
    message_handler,
    semantics);

  try
  {
    auto rtl = builder.build(undriven, report_undriven, overrides);

    for(auto &identifier : rtl.auxiliary_wires)
      rtl.auxiliary_symbols.push_back(
        auxiliary_symbol_table.lookup_ref(identifier));

    return rtl;
  }
  catch(verilog_rtl_buildert::errort error)
  {
    messaget message{message_handler};

    if(error.what().empty())
      message.error();
    else
    {
      message.error().source_location = error.source_location();
      message.error() << error.what() << messaget::eom;
    }

    throw ebmc_errort{}.with_exit_code(2);
  }
}

std::vector<verilog_rtl_propertyt> verilog_rtl_appended_properties(
  const symbol_table_baset &symbol_table,
  const irep_idt &root_module_identifier,
  const symbolt &module_symbol,
  const std::vector<verilog_assert_assume_cover_module_itemt> &items,
  verilog_standardt standard,
  message_handlert &message_handler)
{
  symbol_tablet auxiliary_symbol_table;
  const namespacet ns(symbol_table, auxiliary_symbol_table);

  verilog_rtl_buildert builder(
    standard,
    symbol_table,
    auxiliary_symbol_table,
    ns,
    root_module_identifier,
    message_handler);

  try
  {
    auto properties = builder.build_appended_properties(module_symbol, items);

    // Auxiliary wires would add definitions to the transition relation.
    if(!auxiliary_symbol_table.symbols.empty())
      throw verilog_rtl_appended_unsupportedt{
        "the property needs auxiliary wires"};

    return properties;
  }
  catch(verilog_rtl_buildert::errort error)
  {
    messaget message{message_handler};

    if(error.what().empty())
      message.error();
    else
    {
      message.error().source_location = error.source_location();
      message.error() << error.what() << messaget::eom;
    }

    throw ebmc_errort{}.with_exit_code(2);
  }
}
