/*******************************************************************\

Module: Verilog Transition Relation

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "verilog_transition_relation.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/expr_iterator.h>
#include <util/expr_util.h>
#include <util/mathematical_expr.h>
#include <util/mathematical_types.h>
#include <util/namespace.h>
#include <util/replace_symbol.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table_base.h>

#include <ebmc/ebmc_error.h>
#include <temporal-logic/trivial_sva.h>
#include <trans-netlist/trans_trace.h>

#include "aval_bval_encoding.h"
#include "expr2verilog.h"
#include "sva_expr.h"
#include "verilog_bits.h"
#include "verilog_expr.h"
#include "verilog_frontend_attrs.h"
#include "verilog_initializer.h"
#include "verilog_lowering.h"
#include "verilog_rtl.h"
#include "verilog_tristate.h"
#include "verilog_typecheck_base.h"
#include "verilog_typecheck_expr.h"

#include <algorithm>
#include <unordered_map>

/*******************************************************************\

   Class: verilog_transition_relationt

 Purpose: Creates the transition relation for a module from its
          RTL representation.

\*******************************************************************/

class verilog_transition_relationt : public verilog_typecheck_baset
{
public:
  verilog_transition_relationt(
    verilog_standardt _standard,
    symbol_table_baset &_symbol_table,
    const namespacet &_ns,
    const irep_idt &_module,
    bool _ignore_initial,
    bool _initial_zero,
    message_handlert &_message_handler,
    verilog_semanticst _semantics = {})
    : verilog_typecheck_baset(_standard, _ns, _message_handler),
      semantics(_semantics),
      module(_module),
      symbol_table(_symbol_table),
      ignore_initial(_ignore_initial),
      initial_zero(_initial_zero),
      message_handler(_message_handler)
  {
  }

  void typecheck() override
  {
  }

  // throws errort on error
  transt convert(
    bool undriven_const,
    const verilog_undriven_reportert &,
    std::set<irep_idt> *bound_input_ports,
    const verilog_undriven_overridest &,
    slot_trace_handlest *);

  /// Set the values of the given property symbols as convert() does.
  /// Returns false when the conditions need nondeterministic choices.
  bool convert_appended_properties(const std::vector<verilog_rtl_propertyt> &);

protected:
  const verilog_semanticst semantics;
  const irep_idt module;
  symbol_table_baset &symbol_table;
  bool ignore_initial, initial_zero;
  message_handlert &message_handler;

  std::size_t nondet_count = 0;
  /// A call of $isunknown that has no certain answer was lowered.
  bool undecided_isunknown = false;
  struct history_staget
  {
    symbolt symbol;
    exprt update, initial;
  };
  std::vector<history_staget> gated_history;
  exprt hold_sample(const exprt &, const exprt &, exprt);
  exprt compile_attempt(const verilog_rtl_propertyt &);
  void lower_clocked_predicates(verilog_rtlt &);
  void add_slot_trace(const verilog_rtlt &, transt &, slot_trace_handlest &);

  using kindt = verilog_rtl_definitiont::kindt;

  struct mixed_arrayt
  {
    symbol_exprt storage;
    exprt initial_read;
  };
  std::map<irep_idt, mixed_arrayt> mixed_arrays;
  void split_mixed_arrays(verilog_rtlt &);
  void convert_definitions(const verilog_rtlt &, transt &);
  void convert_initial_values(const verilog_rtlt &, transt &);

  /// Constrains the given slices of the given variable in the initial
  /// state, one by one. Returns false, without adding any constraint,
  /// when this is not possible, e.g., when the values read the
  /// variable's own pre-initial value.
  bool convert_initial_slices(
    const symbolt &,
    const verilog_rtlt::slice_value_mapt &,
    transt &);

  /// The given slice of the given value of the given Verilog type.
  /// Selects the element of an unpacked array that contains the slice,
  /// where possible. Returns nullopt when the slice cannot be selected.
  std::optional<exprt> select_slice(
    const exprt &,
    const typet &verilog_type,
    const verilog_rtl_slicet &);
  void convert_constraints(const verilog_rtlt &, transt &);
  void convert_properties(const verilog_rtlt &);

  /// compose the value of the given symbol from the given slices;
  /// slices that are not defined get the given default value
  exprt compose(
    const verilog_rtlt::slice_mapt &,
    const symbol_exprt &,
    const std::function<exprt(const verilog_rtl_slicet &)> &default_value);

  exprt compose_values(
    const std::map<verilog_rtl_slicet, exprt> &,
    const symbol_exprt &,
    const std::function<exprt(const verilog_rtl_slicet &)> &default_value);

  /// the value of the sub-slice of a slice value
  exprt extract_range(
    const exprt &value,
    const verilog_rtl_slicet &from,
    const verilog_rtl_slicet &sub);

  /// rewrite system function calls, e.g. $past, and then
  /// lower Verilog-specific expressions
  exprt lower(exprt);

  /// lower the given expression, and convert it to the given lowered
  /// type; a four-valued value is converted to a two-valued type as an
  /// assignment would (1800-2017 10.7)
  exprt lower_to(exprt, const typet &lowered_type);

  /// the lowered type of a variable or net
  typet lower_type(const typet &) const;

  exprt lower_system_functions(exprt);

  /// Whether a function call occurs in the operands of \p expr,
  /// memoized per shared node of one lowering
  using call_memot = std::unordered_map<const void *, bool>;
  static bool has_function_call(const exprt &expr, call_memot &);
  exprt lower_system_functions(exprt, call_memot &);

  /// the symbol, with lowered type
  exprt symbol_expr(const symbolt &, bool next) const;

  /// The width of the entire identifier as a slice. Types without
  /// a fixed number of bits, e.g. chandles, are a single slice.
  static verilog_rtl_slicet whole_slice(const typet &type)
  {
    auto bits_opt = verilog_bits_opt(type);
    if(bits_opt.has_value())
      return verilog_rtl_slicet{0, *bits_opt - 1};
    else
      return verilog_rtl_slicet{0, 0};
  }

  /// replace reads of state-holding variables by their
  /// non-deterministic pre-initial value
  void initial_nondet(exprt &);

  /// remove initial-state constraints that are unused
  /// non-determinism
  static void post_process_initial(exprt &constraints);

  /// replace reads of the given wire in its own definition
  /// by non-determinism
  /// replace the reads of the given symbol in the given expression
  /// by the given replacement
  static void
  replace_symbol(const irep_idt &identifier, const exprt &replacement, exprt &);

  /// The copies of the auxiliary wires of the RTL representation with
  /// the reads of a wire replaced: per auxiliary wire, the copy, or {}
  /// if the auxiliary wire does not read the wire; and per auxiliary
  /// wire, whether it reads the wire.
  struct auxiliary_copiest
  {
    std::map<irep_idt, std::optional<exprt>> copies;
    std::map<irep_idt, bool> reads;
  };

  /// the number of copies of auxiliary wires, for their names
  std::size_t auxiliary_copy_count = 0;

  /// Replace the reads of the given wire in the given expression by the
  /// given replacement, as \ref replace_symbol does, and do the same in
  /// the auxiliary wires that the expression reads. An auxiliary wire
  /// stands for its definition (see verilog_rtlt::auxiliary_wires);
  /// one that reads the wire, directly or via other auxiliary wires, is
  /// replaced by a copy whose definition has the reads replaced. The
  /// copies are added to the symbol table and to the invariant.
  void replace_symbol_through_auxiliary(
    const verilog_rtlt &,
    const irep_idt &identifier,
    const exprt &replacement,
    exprt &,
    auxiliary_copiest &,
    transt &);

  /// does the given expression read the given identifier, directly or
  /// via auxiliary wires?
  static bool reads_through_auxiliary(
    const verilog_rtlt &,
    const irep_idt &identifier,
    const exprt &,
    std::map<irep_idt, bool> &auxiliary_reads);

  /// add the invariant that the given wire is equal to the given value
  void define_wire(const symbolt &, exprt value, transt &);

  static void set_default_sequence_semantics(exprt &, bool strong);
};

/*******************************************************************\

Function: verilog_transition_relationt::extract_range

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_transition_relationt::extract_range(
  const exprt &value,
  const verilog_rtl_slicet &from,
  const verilog_rtl_slicet &sub)
{
  PRECONDITION(from.lower <= sub.lower && sub.higher <= from.higher);

  if(sub == from)
    return value;
  if(semantics.four_state && ::is_four_valued(value))
    return extractbits_exprt{
      value,
      from_integer(sub.lower - from.lower, integer_typet{}),
      verilog_unsignedbv_typet{numeric_cast_v<std::size_t>(sub.width())}};

  // A packed struct/union/array does not have a bit-vector type; its
  // bit-level layout (1800-2017 7.2.1) is only realized by to_bitvector.
  // Convert to the bit-vector representation before extracting a range.
  exprt bv_value = to_bitvector(value);

  if(sub.width() == 1)
  {
    return extractbit_exprt{
      bv_value, from_integer(sub.lower - from.lower, integer_typet{})};
  }

  auto width = numeric_cast_v<std::size_t>(sub.width());

  return extractbits_exprt{
    bv_value,
    from_integer(sub.lower - from.lower, integer_typet{}),
    unsignedbv_typet{width}};
}

/*******************************************************************\

Function: verilog_transition_relationt::compose_values

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_transition_relationt::compose_values(
  const std::map<verilog_rtl_slicet, exprt> &slice_values,
  const symbol_exprt &symbol,
  const std::function<exprt(const verilog_rtl_slicet &)> &default_value)
{
  auto whole = whole_slice(symbol.type());
  auto width = whole.width();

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

    // look for a defined slice that contains the fragment
    exprt fragment_value = nil_exprt{};

    for(auto &entry : slice_values)
    {
      if(
        entry.first.lower <= fragment.lower &&
        fragment.higher <= entry.first.higher)
      {
        fragment_value = extract_range(entry.second, entry.first, fragment);
        break;
      }
    }

    if(fragment_value.is_nil())
      fragment_value = default_value(fragment);

    fragments.push_back(std::move(fragment_value));
  }

  DATA_INVARIANT(!fragments.empty(), "must have at least one fragment");

  if(fragments.size() == 1)
    return typecast_exprt::conditional_cast(fragments.front(), symbol.type());

  // concatenations take the most significant operand first
  std::reverse(fragments.begin(), fragments.end());

  if(semantics.four_state && ::is_four_valued(symbol))
    return concatenation_exprt{std::move(fragments), symbol.type()};

  // The fragments may have aggregate types, e.g., the elements of an
  // unpacked array of packed structs. The concatenation requires their
  // bit-level representation. A four-valued fragment, e.g., an x
  // assigned to an array element, is modelled by its aval, as the
  // typecast above does for an entire symbol: its aval/bval encoding
  // has twice the width of the fragment, and would shift the fragments
  // above it out of the concatenation.
  for(auto &fragment : fragments)
  {
    if(is_four_valued(fragment.type()))
      fragment = typecast_exprt{fragment, verilog_lowering(fragment.type())};
    fragment = to_bitvector(fragment);
  }

  auto width_int = numeric_cast_v<std::size_t>(width);

  return typecast_exprt::conditional_cast(
    concatenation_exprt{std::move(fragments), unsignedbv_typet{width_int}},
    symbol.type());
}

/*******************************************************************\

Function: verilog_transition_relationt::compose

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_transition_relationt::compose(
  const verilog_rtlt::slice_mapt &slice_map,
  const symbol_exprt &symbol,
  const std::function<exprt(const verilog_rtl_slicet &)> &default_value)
{
  std::map<verilog_rtl_slicet, exprt> slice_values;

  for(auto &entry : slice_map)
    slice_values.emplace(entry.first, entry.second.value);

  return compose_values(slice_values, symbol, default_value);
}

/*******************************************************************\

Function: verilog_transition_relationt::symbol_expr

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_transition_relationt::symbol_expr(
  const symbolt &symbol,
  bool next) const
{
  exprt result = exprt{next ? ID_next_symbol : ID_symbol, symbol.type};
  result.set(ID_identifier, symbol.name);

  // The type may need to be lowered
  result.type() = lower_type(result.type());

  return result;
}

/*******************************************************************\

Function: verilog_transition_relationt::lower_system_functions

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_transition_relationt::lower_system_functions(exprt expr)
{
  call_memot memo;
  return lower_system_functions(std::move(expr), memo);
}

bool verilog_transition_relationt::has_function_call(
  const exprt &expr,
  call_memot &memo)
{
  const void *node = &expr.read();
  auto entry = memo.find(node);
  if(entry != memo.end())
    return entry->second;
  bool result = expr.id() == ID_function_call;
  for(const auto &op : expr.operands())
    result = result || has_function_call(op, memo);
  memo.emplace(node, result);
  return result;
}

exprt verilog_transition_relationt::lower_system_functions(
  exprt expr,
  call_memot &memo)
{
  // Rewriting the operands of a node unshares (copies) it. Leave subtrees
  // without a function call untouched, so that a shared expression is only
  // copied along the paths to its calls. Each occurrence of a call is still
  // lowered separately and in the same order, e.g. for fresh $ND symbols.
  if(!has_function_call(expr, memo))
    return expr;

  for(auto &op : expr.operands())
    op = lower_system_functions(std::move(op), memo);

  if(expr.id() == ID_function_call)
  {
    auto &call = to_function_call_expr(expr);

    if(!call.is_system_function_call())
    {
      throw errort().with_location(expr.source_location())
        << "unexpected function call";
    }

    auto base_name = to_verilog_identifier_expr(call.function()).base_name();

    if(base_name == "$ND")
    {
      std::string identifier =
        id2string(module) + "::nondet::" + std::to_string(nondet_count++);

      auto arguments = call.arguments();
      // the lowered type of the arguments
      exprt select_one(
        ID_constraint_select_one,
        arguments.front().type(),
        std::move(arguments));
      select_one.set(ID_identifier, identifier);
      return select_one.with_source_location(call);
    }
    else if(base_name == "$past")
    {
      auto &what = call.arguments()[0];
      auto ticks = call.arguments().size() < 2
                     ? from_integer(1, integer_typet{})
                     : call.arguments()[1];
      if(call.arguments().size() == 3)
      {
        // A gated delay counts enabled samples, not elapsed frames
        // (1800-2017 16.9.3). Use ordinary state so word-level unwinding
        // and induction agree.
        const auto &gate = call.arguments()[2];
        const auto depth = numeric_cast_v<mp_integer>(to_constant_expr(ticks));
        if(depth < 0 || depth > 4096)
          throw errort().with_location(call.source_location())
            << "unsupported number of ticks for gated $past";
        exprt previous = what;
        for(mp_integer i = 0; i < depth; ++i)
          previous = hold_sample(gate, previous, nil_exprt{});
        return previous;
      }
      return verilog_past_exprt{what, ticks}.with_source_location(call);
    }
    else if(
      base_name == "$stable" || base_name == "$rose" || base_name == "$fell" ||
      base_name == "$changed")
    {
      DATA_INVARIANT(call.arguments().size() >= 1, "must have argument");
      auto &what = call.arguments()[0];
      auto past = verilog_past_exprt{what, from_integer(1, integer_typet{})}
                    .with_source_location(call);

      auto lsb = [](exprt expr) {
        return extractbit_exprt{
          std::move(expr), from_integer(0, integer_typet{})};
      };

      if(base_name == "$stable")
        return equal_exprt{what, past};
      else if(base_name == "$changed")
        return notequal_exprt{what, past};
      else if(base_name == "$rose")
        return and_exprt{not_exprt{lsb(past)}, lsb(what)};
      else // $fell
        return and_exprt{lsb(past), not_exprt{lsb(what)}};
    }
    else if(base_name == "$countones")
    {
      DATA_INVARIANT(
        call.arguments().size() == 1, "$countones must have one argument");
      auto result_type = verilog_lowering(call.type());
      auto &op = call.arguments()[0];

      // For four-valued operands, only known 1 bits count; x/z bits do
      // not (IEEE 1800-2017 20.9). The operand has already been lowered
      // to the aval/bval encoding at this point.
      if(is_aval_bval(op))
      {
        return popcount_exprt{known_ones(op), result_type};
      }
      else
        return popcount_exprt{
          op.type().id() == ID_bool ? typecast_exprt{op, unsignedbv_typet{1}}
                                    : op,
          result_type};
    }
    else if(base_name == "$isunknown")
    {
      // 1800-2017 20.9: returns 1 if any bit of the expression is x or z,
      // and 0 otherwise. The operand has already been lowered to the
      // aval/bval encoding at this point; has_xz tests the bval bits.
      DATA_INVARIANT(
        call.arguments().size() == 1, "$isunknown must have one argument");
      auto known_xz = has_xz(call.arguments()[0]);
      if(!is_undecided_isunknown(call))
        return known_xz;
      undecided_isunknown = true;
      return or_exprt{
        std::move(known_xz),
        nondet_symbol_exprt{
          id2string(module) + "::nondet::" + std::to_string(nondet_count++),
          bool_typet{}}};
    }
    else if(base_name == "$countbits")
    {
      // 1800-2017 20.9: count bits of the first argument that match any
      // of the control bits (the remaining arguments). The arguments
      // have already been lowered to the aval/bval encoding.
      DATA_INVARIANT(
        call.arguments().size() >= 2,
        "$countbits must have at least two arguments");
      auto result_type = verilog_lowering(call.type());
      auto &value = call.arguments()[0];
      exprt::operandst controls{
        call.arguments().begin() + 1, call.arguments().end()};
      return aval_bval_countbits(value, controls, result_type);
    }
    else if(base_name == "$value$plusargs" || base_name == "$test$plusargs")
    {
      // IEEE 1800-2017 section 21.6
      // Return 0, indicating plusarg not found.
      auto result_type = verilog_lowering(call.type());
      return from_integer(0, result_type).with_source_location(call);
    }
    else if(
      base_name == "$time" || base_name == "$stime" || base_name == "$realtime")
    {
      // IEEE 1800-2017 section 20.3, simulation time system functions.
      // EBMC has no notion of continuous simulation time, so we give a
      // nondeterministic result.
      std::string identifier =
        id2string(module) + "::nondet::" + std::to_string(nondet_count++);

      exprt result{ID_nondet_symbol, call.type()};
      result.set(ID_identifier, identifier);
      return result.with_source_location(call);
    }
    else
    {
      // Attempt to constant fold.
      verilog_typecheck_exprt verilog_typecheck_expr(
        standard, false, ns, message_handler);
      auto result =
        verilog_typecheck_expr.elaborate_constant_system_function_call(call);
      if(!result.is_constant())
      {
        throw errort().with_location(call.source_location())
          << "cannot convert system function " << to_string(call.function());
      }

      return result;
    }
  }

  return expr;
}

/*******************************************************************\

Function: verilog_transition_relationt::lower

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_transition_relationt::lower(exprt expr)
{
  // First lower any Verilog-specific expressions, then rewrite
  // the remaining system function calls, e.g. $past.
  if(semantics.four_state)
    return lower_system_functions(verilog_four_state_lowering(std::move(expr)));
  return lower_system_functions(verilog_lowering(std::move(expr)));
}

/// The lowered type of a variable or net
typet verilog_transition_relationt::lower_type(const typet &type) const
{
  return semantics.four_state ? verilog_four_state_lowering(type)
                              : verilog_lowering(type);
}

/*******************************************************************\

Function: verilog_transition_relationt::lower_to

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_transition_relationt::lower_to(
  exprt expr,
  const typet &lowered_type)
{
  auto lowered = lower(std::move(expr));

  // The variables and nets are modelled two-valued; a value that may
  // hold x/z, e.g. 1'bx, is converted as a cast to the two-valued type.
  if(
    is_aval_bval(lowered) &&
    (lowered_type.id() == ID_bool || lowered_type.id() == ID_unsignedbv ||
     lowered_type.id() == ID_signedbv))
  {
    return aval_bval(typecast_exprt{std::move(lowered), lowered_type});
  }

  return typecast_exprt::conditional_cast(std::move(lowered), lowered_type);
}

/*******************************************************************\

Function: verilog_transition_relationt::replace_symbol

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::replace_symbol(
  const irep_idt &identifier,
  const exprt &replacement,
  exprt &expr)
{
  if(expr.id() == ID_symbol && expr.get(ID_identifier) == identifier)
  {
    // preserve the type, including its attributes
    auto type = expr.type();
    expr = replacement;
    expr.type() = std::move(type);
    return;
  }

  for(auto &op : expr.operands())
    replace_symbol(identifier, replacement, op);
}

/*******************************************************************\

Function: verilog_transition_relationt::reads_through_auxiliary

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool verilog_transition_relationt::reads_through_auxiliary(
  const verilog_rtlt &rtl,
  const irep_idt &identifier,
  const exprt &expr,
  std::map<irep_idt, bool> &auxiliary_reads)
{
  if(expr.id() == ID_symbol)
  {
    auto &symbol_identifier = to_symbol_expr(expr).get_identifier();

    if(symbol_identifier == identifier)
      return true;

    if(rtl.auxiliary_wires.count(symbol_identifier) == 0)
      return false;

    auto entry = auxiliary_reads.find(symbol_identifier);
    if(entry != auxiliary_reads.end())
      return entry->second;

    bool result = false;
    for(auto &definition : rtl.identifier_map.at(symbol_identifier))
      if(reads_through_auxiliary(
           rtl, identifier, definition.second.value, auxiliary_reads))
      {
        result = true;
      }

    auxiliary_reads[symbol_identifier] = result;
    return result;
  }

  for(auto &op : expr.operands())
    if(reads_through_auxiliary(rtl, identifier, op, auxiliary_reads))
      return true;

  return false;
}

/*******************************************************************\

Function: verilog_transition_relationt::replace_symbol_through_auxiliary

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::replace_symbol_through_auxiliary(
  const verilog_rtlt &rtl,
  const irep_idt &identifier,
  const exprt &replacement,
  exprt &expr,
  auxiliary_copiest &copies,
  transt &trans)
{
  if(expr.id() == ID_symbol)
  {
    auto &symbol_identifier = to_symbol_expr(expr).get_identifier();

    if(symbol_identifier == identifier)
    {
      // preserve the type, including its attributes
      auto type = expr.type();
      expr = replacement;
      expr.type() = std::move(type);
    }
    else if(rtl.auxiliary_wires.count(symbol_identifier) != 0)
    {
      auto copy = copies.copies.find(symbol_identifier);

      if(copy == copies.copies.end())
      {
        // The auxiliary wires form no cycle, since each is defined by
        // a value computed before the wire was introduced.
        std::optional<exprt> copy_expr;

        if(reads_through_auxiliary(rtl, identifier, expr, copies.reads))
        {
          const symbolt &auxiliary = ns.lookup(symbol_identifier);
          const auto suffix =
            "copy" + std::to_string(++auxiliary_copy_count);

          symbolt copy_symbol = auxiliary;
          copy_symbol.name = id2string(auxiliary.name) + "::" + suffix;
          copy_symbol.base_name =
            id2string(auxiliary.base_name) + "::" + suffix;
          copy_symbol.pretty_name =
            id2string(auxiliary.display_name()) + "::" + suffix;

          auto &definitions = rtl.identifier_map.at(symbol_identifier);
          DATA_INVARIANT(
            definitions.size() == 1,
            "auxiliary wire has a single definition");
          exprt value = definitions.begin()->second.value;

          replace_symbol_through_auxiliary(
            rtl, identifier, replacement, value, copies, trans);

          if(symbol_table.add(copy_symbol))
          {
            throw errort().with_location(auxiliary.location)
              << "auxiliary wire `" << copy_symbol.name << "' exists already";
          }

          define_wire(copy_symbol, std::move(value), trans);
          copy_expr = copy_symbol.symbol_expr();
        }

        copy = copies.copies.emplace(symbol_identifier, std::move(copy_expr))
                 .first;
      }

      if(copy->second.has_value())
      {
        auto type = expr.type();
        expr = *copy->second;
        expr.type() = std::move(type);
      }
    }

    return;
  }

  for(auto &op : expr.operands())
    replace_symbol_through_auxiliary(
      rtl, identifier, replacement, op, copies, trans);
}

/*******************************************************************\

Function: verilog_transition_relationt::define_wire

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::define_wire(
  const symbolt &symbol,
  exprt value,
  transt &trans)
{
  const auto lowered_type = lower_type(symbol.type);

  auto lowered_value = lower_to(std::move(value), lowered_type);

  trans.invar().add_to_operands(
    equal_exprt{symbol_expr(symbol, false), std::move(lowered_value)});
}

/*******************************************************************\

Function: verilog_transition_relationt::initial_nondet

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::initial_nondet(exprt &expr)
{
  for(auto &op : expr.operands())
    initial_nondet(op);

  if(expr.id() == ID_symbol)
  {
    const auto &id = to_symbol_expr(expr).get_identifier();
    auto mixed = mixed_arrays.find(id);
    if(mixed != mixed_arrays.end())
    {
      expr = mixed->second.initial_read;
      return;
    }
    const symbolt *symbol;
    if(!ns.lookup(id, symbol))
    {
      if(symbol->is_lvalue)
      {
        // This is a value _before_ the initial state --
        // make it non-deterministic.
        expr.id(ID_nondet_symbol);
        expr.set("initial_value", true);
      }
    }
  }
}

/*******************************************************************\

Function: subexpressions

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static void subexpressions(const exprt &expr, std::multiset<exprt> &counters)
{
  counters.insert(expr);

  for(auto &op : expr.operands())
    subexpressions(op, counters);
}

/*******************************************************************\

Function: verilog_transition_relationt::post_process_initial

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::post_process_initial(exprt &constraints)
{
  // look for unused non-determinism constraints

  std::multiset<exprt> counters;

  for(auto &op : constraints.operands())
    subexpressions(op, counters);

  for(auto &op : constraints.operands())
  {
    if(op.id() == ID_equal && op.operands().size() == 2)
    {
      exprt &lhs = to_equal_expr(op).lhs(), &rhs = to_equal_expr(op).rhs();

      if(lhs.id() == ID_symbol && rhs.id() == ID_nondet_symbol)
      {
        if(counters.count(rhs) == 1)
        {
          // not used elsewhere
          op.set(ID_value, ID_true);
        }
      }
    }
  }
}

// IEEE 1800-2017 6.5: disjoint static elements of an unpacked variable
// can have independent continuous and procedural drivers. Keep the public
// array combinational and put its registered elements in a private state
// array. References on every RHS still denote the public, current value.
void verilog_transition_relationt::split_mixed_arrays(verilog_rtlt &rtl)
{
  for(auto &[id, definitions] : rtl.identifier_map)
  {
    const auto &array = ns.lookup(id);
    if(
      array.type.id() != ID_array ||
      !to_verilog_array_type(array.type).is_unpacked())
      continue;
    const auto is_wire = [](const auto &entry)
    { return entry.second.is_wire(); };
    if(
      std::none_of(definitions.begin(), definitions.end(), is_wire) ||
      std::all_of(definitions.begin(), definitions.end(), is_wire))
      continue;
    if(!array.is_lvalue)
      throw errort().with_location(array.location)
        << "clocked assignment to non-variable `" << array.display_name()
        << "'";

    const auto prefix = id2string(id) + "::clocked";
    const auto suffix =
      std::to_string(symbol_table.next_unused_suffix(prefix, 0));
    symbolt storage{prefix + suffix, array.type, array.mode};
    storage.module = module;
    storage.base_name = id2string(array.base_name) + "::clocked" + suffix;
    storage.pretty_name =
      id2string(array.display_name()) + "::clocked" + suffix;
    storage.location = array.location;
    storage.is_lvalue = true;
    storage.is_auxiliary = true;
    CHECK_RETURN(!symbol_table.add(storage));

    auto &registered = rtl.identifier_map[storage.name];
    verilog_rtlt::slice_value_mapt wire_reads;
    const auto whole = whole_slice(array.type);
    const auto visible = array.symbol_expr();
    for(auto it = definitions.begin(); it != definitions.end();)
    {
      if(it->second.is_state_holding())
        registered.insert(definitions.extract(it++));
      else
      {
        wire_reads.emplace(it->first, extract_range(visible, whole, it->first));
        ++it;
      }
    }
    rtl.variables.insert(storage.name);
    auto initial = rtl.initial_values.extract(id);
    if(!initial.empty())
    {
      initial.key() = storage.name;
      rtl.initial_values.insert(std::move(initial));
    }
    // An initial RHS sees the pre-initial value of the registered elements.
    // Combinational elements still read their invariant in the initial frame.
    exprt before = storage.symbol_expr();
    before.id(ID_nondet_symbol);
    before.set("initial_value", true);
    auto initial_read = compose_values(
      wire_reads,
      visible,
      [&](const verilog_rtl_slicet &s)
      { return extract_range(before, whole, s); });
    mixed_arrays.emplace(
      id, mixed_arrayt{storage.symbol_expr(), lower(std::move(initial_read))});
  }
}

/*******************************************************************\

Function: verilog_transition_relationt::convert_definitions

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::convert_definitions(
  const verilog_rtlt &rtl,
  transt &trans)
{
  for(auto &identifier_entry : rtl.identifier_map)
  {
    auto &identifier = identifier_entry.first;
    auto &slice_map = identifier_entry.second;

    symbolt &symbol = symbol_table.get_writeable_ref(identifier);
    const auto lowered_type = lower_type(symbol.type);
    const symbol_exprt symbol_expr_raw{identifier, symbol.type};

    // all slices must have the same kind
    bool state_holding = slice_map.begin()->second.is_state_holding();

    for(auto &slice_entry : slice_map)
    {
      if(slice_entry.second.is_state_holding() != state_holding)
      {
        throw errort().with_location(symbol.location)
          << "conflicting assignment types for `" << symbol.display_name()
          << "'";
      }
    }

    if(semantics.four_state && !state_holding)
    {
      mp_integer driven = 0;
      for(const auto &entry : slice_map)
        driven += entry.first.width();
      if(
        driven != verilog_bits(symbol.type) ||
        rtl.initial_values.count(identifier))
        throw errort{}.with_location(symbol.location)
          << "partial or initialized combinational driver with --four-state";
    }
    if(!state_holding && symbol.is_lvalue)
    {
      // only assigned combinationally -- make it a wire
      warning().source_location = symbol.location;
      warning() << "Making " << symbol.display_name() << " a wire" << eom;
      symbol.is_lvalue = false;
    }

    if(state_holding && !symbol.is_lvalue)
    {
      throw errort().with_location(symbol.location)
        << "clocked assignment to non-variable `" << symbol.display_name()
        << "'";
    }

    auto whole = whole_slice(symbol.type);

    if(state_holding)
    {
      // Slices that are not assigned hold their value.
      auto value = compose(
        slice_map,
        symbol_expr_raw,
        [this, &symbol_expr_raw, &whole](const verilog_rtl_slicet &fragment)
        { return extract_range(symbol_expr_raw, whole, fragment); });

      auto lowered_value = lower_to(std::move(value), lowered_type);

      exprt lhs = symbol_expr(symbol, true); // next state

      trans.trans().add_to_operands(
        equal_exprt{std::move(lhs), std::move(lowered_value)});

      // This is a proper state variable.
      symbol.is_state_var = true;
    }
    else
    {
      // Slices that are not assigned are unconstrained.
      exprt nondet = symbol_expr_raw;
      nondet.id(ID_nondet_symbol);

      // Reads of a slice in its own definition, directly or via a cycle
      // through other slices, are non-determinism. Reads of the other
      // slices of the wire are kept, since these are defined separately
      // and do not lead back to the slice.
      std::map<verilog_rtl_slicet, exprt> slice_values;

      for(auto &slice_entry : slice_map)
      {
        exprt slice_value = slice_entry.second.value;
        auto &cyclic_slices = slice_entry.second.cyclic_slices;

        if(!cyclic_slices.empty())
        {
          if(semantics.four_state)
            throw errort{}.with_location(symbol.location)
              << "cyclic wire with --four-state";
          // the wire, with the bits of the cyclic slices replaced
          // by non-determinism
          std::map<verilog_rtl_slicet, exprt> cyclic_values;

          for(auto &cyclic_slice : cyclic_slices)
            cyclic_values.emplace(
              cyclic_slice, extract_range(nondet, whole, cyclic_slice));

          auto replacement = compose_values(
            cyclic_values,
            symbol_expr_raw,
            [this, &symbol_expr_raw, &whole](const verilog_rtl_slicet &fragment)
            { return extract_range(symbol_expr_raw, whole, fragment); });

          // Auxiliary wires stand for their definitions; the reads in
          // them are replaced as well.
          auxiliary_copiest copies;
          replace_symbol_through_auxiliary(
            rtl, identifier, replacement, slice_value, copies, trans);
        }

        slice_values.emplace(slice_entry.first, std::move(slice_value));
      }

      // Registered and untouched elements of a mixed variable read storage.
      auto mixed = mixed_arrays.find(identifier);
      const exprt &fallback =
        mixed == mixed_arrays.end() ? nondet : mixed->second.storage;
      auto value = compose_values(
        slice_values,
        symbol_expr_raw,
        [this, &fallback, &whole](const verilog_rtl_slicet &fragment)
        { return extract_range(fallback, whole, fragment); });

      auto lowered_value = lower_to(std::move(value), lowered_type);

      exprt lhs = symbol_expr(symbol, false);

      trans.invar().add_to_operands(
        equal_exprt{std::move(lhs), std::move(lowered_value)});
    }
  }
}

/*******************************************************************\

Function: verilog_transition_relationt::select_slice

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<exprt> verilog_transition_relationt::select_slice(
  const exprt &value,
  const typet &verilog_type,
  const verilog_rtl_slicet &slice)
{
  // The elements of an unpacked array are stored starting from the left
  // index of the declared range, i.e., the element with internal index i
  // occupies bits [i*w, i*w+w-1] (verilog_rtl.h). The element is selected
  // by its declared index, as the lowering expects.
  if(
    verilog_type.id() == ID_array &&
    verilog_type.get(ID_C_verilog_type) == ID_verilog_unpacked_array)
  {
    auto &array_type = to_verilog_array_type(verilog_type);
    auto element_width = verilog_bits(array_type.element_type());

    if(element_width > 0)
    {
      auto internal = slice.lower / element_width;
      auto element_lower = internal * element_width;

      if(slice.higher < element_lower + element_width)
      {
        auto declared =
          array_type.increasing()
            ? array_type.offset() + internal
            : array_type.offset() + array_type.size_int() - 1 - internal;

        exprt element = verilog_bit_select_exprt{
          value,
          from_integer(declared, integer_typet{}),
          array_type.element_type()};

        verilog_rtl_slicet sub{
          slice.lower - element_lower, slice.higher - element_lower};

        return select_slice(element, array_type.element_type(), sub);
      }
    }
  }

  auto whole = whole_slice(verilog_type);

  if(slice == whole)
    return value;

  // The bit-level representation of an unpacked union is that of its
  // first member, which may be narrower than the union.
  if(verilog_type.id() == ID_union && !verilog_type.get_bool(ID_packed))
    return {};

  return extract_range(value, whole, slice);
}

/*******************************************************************\

Function: verilog_transition_relationt::convert_initial_slices

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool verilog_transition_relationt::convert_initial_slices(
  const symbolt &symbol,
  const verilog_rtlt::slice_value_mapt &slice_values,
  transt &trans)
{
  // Only arrays benefit, since only their size can be large.
  if(
    symbol.type.id() != ID_array ||
    symbol.type.get(ID_C_verilog_type) != ID_verilog_unpacked_array)
  {
    return false;
  }

  // the whole variable: the general case is as good
  auto whole = whole_slice(symbol.type);
  if(slice_values.size() == 1 && slice_values.begin()->first == whole)
    return false;

  // a value that is not a bit-vector, e.g., real
  if(!verilog_bits_opt(symbol.type).has_value())
    return false;

  exprt::operandst constraints;
  constraints.reserve(slice_values.size());

  for(auto &[slice, value] : slice_values)
  {
    // the slice of the variable, before lowering
    const symbol_exprt symbol_expr_raw{symbol.name, symbol.type};
    auto lhs_opt = select_slice(symbol_expr_raw, symbol.type, slice);
    if(!lhs_opt.has_value())
      return false;
    auto lhs_raw = std::move(*lhs_opt);
    auto rhs_raw = typecast_exprt::conditional_cast(value, lhs_raw.type());

    auto lhs = lower(std::move(lhs_raw));
    auto rhs = lower_to(std::move(rhs_raw), lhs.type());

    // reads of state-holding variables yield their
    // non-deterministic pre-initial value
    initial_nondet(rhs);

    // A read of the variable's own pre-initial value refers to the same
    // non-deterministic value as the slices that are not assigned, which
    // separate constraints cannot express.
    for(auto it = rhs.depth_begin(); it != rhs.depth_end(); ++it)
    {
      if(it->id() == ID_nondet_symbol && it->get(ID_identifier) == symbol.name)
      {
        return false;
      }
    }

    constraints.push_back(equal_exprt{std::move(lhs), std::move(rhs)});
  }

  for(auto &constraint : constraints)
    trans.init().add_to_operands(std::move(constraint));

  return true;
}

/*******************************************************************\

Function: verilog_transition_relationt::convert_initial_values

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::convert_initial_values(
  const verilog_rtlt &rtl,
  transt &trans)
{
  // Declared variables without a next-state definition
  // hold their value.
  for(auto &identifier : rtl.variables)
  {
    if(rtl.identifier_map.find(identifier) != rtl.identifier_map.end())
      continue;

    symbolt &symbol = symbol_table.get_writeable_ref(identifier);

    if(!symbol.is_lvalue)
      continue; // demoted to a wire

    // Dynamic arrays, queues and associative arrays have no fixed number
    // of bits, and are not supported. Their operations are rejected by the
    // type checker; a variable that is merely declared is not part of the
    // state.
    if(is_unbounded_array_type(symbol.type))
      continue;

    symbol.is_state_var = true;

    trans.trans().add_to_operands(
      equal_exprt{symbol_expr(symbol, true), symbol_expr(symbol, false)});
  }

  if(semantics.four_state)
  {
    for(const auto &id : rtl.variables)
    {
      const auto &symbol = ns.lookup(id);
      if(!symbol.is_state_var)
        continue;
      auto image = verilog_default_initializer(symbol.type, true);
      if(!image)
        throw errort{}.with_location(symbol.location)
          << "no four-state default for " << symbol.display_name();
      const auto assigned = rtl.initial_values.find(id);
      if(assigned != rtl.initial_values.end())
      {
        const auto whole = whole_slice(symbol.type);
        *image = compose_values(
          assigned->second,
          symbol.symbol_expr(),
          [&](const verilog_rtl_slicet &slice)
          { return extract_range(*image, whole, slice); });
      }
      trans.init().add_to_operands(
        equal_exprt{symbol_expr(symbol, false), lower(std::move(*image))});
    }
    return;
  }

  if(ignore_initial)
    return;

  for(auto &initial_entry : rtl.initial_values)
  {
    auto &identifier = initial_entry.first;

    const symbolt &symbol = ns.lookup(identifier);

    // wires do not have an initial value; their invariant
    // definition applies in the initial state
    if(!symbol.is_lvalue)
      continue;

    const symbol_exprt symbol_expr_raw{identifier, symbol.type};
    const auto lowered_type = lower_type(symbol.type);

    auto whole = whole_slice(symbol.type);

    // Slices that are not assigned are non-deterministic. When only some
    // slices are assigned, it suffices to constrain those, one by one;
    // this avoids composing the value of the entire variable, which, for
    // a large array, is repeated for every assigned slice.
    if(convert_initial_slices(symbol, initial_entry.second, trans))
      continue;

    exprt nondet = symbol_expr_raw;
    nondet.id(ID_nondet_symbol);
    nondet.set("initial_value", true);

    auto value = compose_values(
      initial_entry.second,
      symbol_expr_raw,
      [this, &nondet, &whole](const verilog_rtl_slicet &fragment)
      { return extract_range(nondet, whole, fragment); });

    auto lowered_value = lower_to(std::move(value), lowered_type);

    // reads of state-holding variables yield their
    // non-deterministic pre-initial value
    initial_nondet(lowered_value);

    exprt lhs = symbol_expr(symbol, false);

    trans.init().add_to_operands(
      equal_exprt{std::move(lhs), std::move(lowered_value)});
  }

  // --initial-zero: default-initialize all state variables
  // that do not have an initial value
  if(initial_zero)
  {
    for(auto &identifier : rtl.variables)
    {
      const symbolt &symbol = ns.lookup(identifier);

      if(!symbol.is_lvalue)
        continue;

      if(rtl.initial_values.find(identifier) != rtl.initial_values.end())
        continue;

      // an explicit (* anyconst *) keeps its free initial value
      if(!formal_choice(symbol.type).empty())
        continue;

      auto initializer_opt = verilog_default_initializer(symbol.type);

      if(!initializer_opt.has_value())
        continue;

      exprt lhs = symbol_expr(symbol, false);

      trans.init().add_to_operands(equal_exprt{
        std::move(lhs),
        lower_to(std::move(*initializer_opt), lower_type(symbol.type))});
    }
  }

  post_process_initial(trans.init());
}

/*******************************************************************\

Function: verilog_transition_relationt::convert_constraints

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::convert_constraints(
  const verilog_rtlt &rtl,
  transt &trans)
{
  for(auto &constraint : rtl.constraints)
  {
    if(constraint.id() == "verilog-primitive-module")
    {
      // passed through as is
      trans.invar().add_to_operands(constraint);
    }
    else
    {
      auto lowered = lower(constraint);
      trans.invar().add_to_operands(
        typecast_exprt::conditional_cast(std::move(lowered), bool_typet{}));
    }
  }
}

/*******************************************************************\

Function: verilog_transition_relationt::set_default_sequence_semantics

  Inputs:

 Outputs:

 Purpose: 1800-2017 16.12.2 Sequence property

\*******************************************************************/

void verilog_transition_relationt::set_default_sequence_semantics(
  exprt &expr,
  bool strong)
{
  if(expr.id() == ID_sva_sequence_property)
  {
    // The directive determines the default strength, even under "not".
    // Negation applies to the resulting property (1800-2017 16.12.3).
    expr.id(strong ? ID_sva_implicit_strong : ID_sva_implicit_weak);
  }
  else
  {
    for(auto &op : expr.operands())
      set_default_sequence_semantics(op, strong);
  }
}

exprt verilog_transition_relationt::hold_sample(
  const exprt &enable,
  const exprt &previous,
  exprt initial)
{
  const auto id =
    id2string(module) + "::$gated_past@" + std::to_string(gated_history.size());
  symbolt stage{id, previous.type(), ID_Verilog};
  stage.module = module;
  stage.is_state_var = true;
  if(initial.is_not_nil())
  {
    stage.is_auxiliary = true;
    stage.location = previous.source_location();
    if(symbol_table.has_symbol(id))
      throw errort().with_location(stage.location)
        << "duplicate history symbol " << id;
  }
  auto value = stage.symbol_expr();
  gated_history.push_back(
    {std::move(stage), if_exprt{enable, previous, value}, std::move(initial)});
  return value;
}

// Visit a linear sequence in endpoint order. All attempts at a given
// suffix have the same future test and disposition, and carry no data.
exprt verilog_transition_relationt::compile_attempt(
  const verilog_rtl_propertyt &property)
{
  const auto &condition = property.condition;
  const auto &ops = condition.operands();
  exprt start = ops[0]; // Including the site guard and Observed disable.
  exprt event = nil_exprt{};
  exprt abort = nil_exprt{};
  bool entering = false, accept = false;
  exprt::operandst decisions;
  const auto cancel = [&](exprt live) -> exprt
  {
    if(abort.is_nil())
      return live;
    if(property.is_cover() == accept)
      decisions.push_back(and_exprt{live, abort});
    return and_exprt{live, not_exprt{abort}};
  };

  const auto wait = [&](bool inclusive)
  {
    const auto name =
      id2string(module) + "::$wait@" + std::to_string(gated_history.size());
    symbolt stage{name, bool_typet{}, ID_Verilog};
    stage.module = module;
    stage.is_auxiliary = stage.is_state_var = true;
    stage.location = condition.source_location();
    if(symbol_table.has_symbol(name))
      throw errort().with_location(stage.location)
        << "duplicate wait symbol " << name;

    // Kill older tokens before merging them with a fresh start. A
    // consequent-local abort does not apply while awaiting its first edge.
    exprt ready = stage.symbol_expr();
    if(ops.size() == 3)
      ready = and_exprt{ready, not_exprt{ops[2]}};
    if(!entering)
      ready = cancel(ready);
    if(inclusive)
      ready = or_exprt{ready, start};
    exprt next = and_exprt{ready, not_exprt{event}};
    if(!inclusive)
      next = or_exprt{next, start};
    gated_history.push_back({std::move(stage), lower(next), false_exprt{}});
    start = and_exprt{event, ready};
  };

  const auto visit =
    [&](auto &&self, const exprt &e, unsigned delay, bool antecedent) -> void
  {
    if(e.id() == ID_sva_cycle_delay)
    {
      const auto &link = to_sva_cycle_delay_expr(e);
      self(self, link.lhs(), delay, antecedent);
      self(self, link.rhs(), numeric_cast_v<unsigned>(link.from()), antecedent);
    }
    else if(
      e.id() == ID_sva_overlapped_implication ||
      e.id() == ID_sva_non_overlapped_implication)
    {
      const auto &link = to_sva_implication_base_expr(e);
      self(self, link.antecedent(), delay, true);
      self(
        self,
        link.consequent(),
        e.id() == ID_sva_non_overlapped_implication,
        false);
    }
    else if(e.id() == ID_verilog_clocked)
    {
      const auto &target = e.operands()[0];
      const bool switched = event.is_not_nil() && target != event;
      event = target;
      if(switched && delay == 0)
        wait(true);
      for(unsigned i = 0; i < delay; ++i)
        wait(false);
      if(entering)
      {
        start = cancel(start);
        entering = false;
      }
      const auto &test = e.operands()[1];
      if(!antecedent && !property.is_cover())
        decisions.push_back(and_exprt{start, not_exprt{test}});
      start = and_exprt{start, test};
    }
    else
    {
      const auto &scope = to_sva_abort_expr(e);
      entering = true;
      accept = e.id() == ID_sva_accept_on || e.id() == ID_sva_sync_accept_on;
      abort = scope.condition();
      if(abort.id() == ID_verilog_clocked)
        abort = conjunction(abort.operands());
      self(self, scope.property(), delay, antecedent);
    }
  };
  visit(visit, ops[1], 0, false);
  if(property.is_cover())
  {
    decisions.push_back(start);
    return disjunction(decisions);
  }
  return not_exprt{disjunction(decisions)};
}

void verilog_transition_relationt::lower_clocked_predicates(verilog_rtlt &rtl)
{
  // Full equality includes layout attributes. Source positions, query
  // kind and requested depth do not distinguish sampling streams.
  std::unordered_map<exprt, std::vector<exprt>, irep_full_hash, irep_full_eq>
    streams;
  for(auto &property : rtl.properties)
  {
    auto &condition = property.condition;
    const bool clocked = condition.id() == ID_verilog_clocked;
    if(!clocked && !semantics.four_state)
      continue;
    condition.visit_post(
      [&](exprt &sample)
      {
        if(sample.id() != ID_verilog_sample_history)
          return;
        const auto &args = sample.operands();
        const auto depth =
          numeric_cast_v<std::size_t>(to_constant_expr(args[2]));
        PRECONDITION(depth > 0 && depth <= 4096);
        exprt key{
          ID_verilog_sample_history,
          args[1].type(),
          {args[0], args[1], args[3], args[4]}};
        key.visit_pre([](exprt &e) { e.drop_source_location(); });
        auto &chain = streams[key];
        if(chain.size() < depth)
        {
          const auto take = lower(and_exprt{args[0], args[3]});
          const auto cold = lower(args[4]);
          exprt previous = chain.empty() ? lower(args[1]) : chain.back();
          while(chain.size() < depth)
          {
            previous = hold_sample(take, previous, cold);
            chain.push_back(previous);
          }
        }
        auto prior = chain[depth - 1];
        // The stage is encoded, but its use here still belongs to the
        // source expression, e.g. a select or cast applied to $past.
        if(semantics.four_state)
          prior.type() = args[1].type();
        const auto kind = sample.get(ID_function);
        if(kind == "$past")
          sample = prior;
        else
        {
          const auto value = args[1];
          // Equality after encoding compares both planes.
          if(kind == "$stable")
            sample = equal_exprt{value, prior};
          else if(kind == "$changed")
            sample = notequal_exprt{value, prior};
          else if(semantics.four_state && ::is_four_valued(value))
          {
            // Sampled edges require a definite current 1 (or 0).
            const auto match = [&](const exprt &v)
            {
              const verilog_unsignedbv_typet bit{1};
              return binary_predicate_exprt{
                extractbits_exprt{v, 0, bit},
                ID_verilog_case_equality,
                constant_exprt{kind == "$rose" ? "1" : "0", bit}};
            };
            sample = and_exprt{match(value), not_exprt{match(prior)}};
          }
          else
          {
            const auto lsb = [](const exprt &v) -> exprt
            { return v.type().id() == ID_bool ? v : extractbit_exprt{v, 0}; };
            sample = kind == "$rose"
                       ? and_exprt{not_exprt{lsb(prior)}, lsb(value)}
                       : and_exprt{lsb(prior), not_exprt{lsb(value)}};
          }
        }
      });
    if(clocked)
    {
      condition = compile_attempt(property);
      property.is_sequence = false; // Already a completed Boolean hit.
    }
  }
}

/*******************************************************************\

Function: verilog_transition_relationt::convert_properties

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::convert_properties(const verilog_rtlt &rtl)
{
  for(auto &property : rtl.properties)
  {
    symbolt &symbol = symbol_table.get_writeable_ref(property.identifier);

    using contextt = verilog_rtl_propertyt::contextt;

    // The comment shows the property in source-level form.
    if(
      property.source_condition.id() == ID_verilog_clocked ||
      (semantics.four_state &&
       !property_source(property.source_condition).empty()))
      symbol.location.set_comment(property_source(property.source_condition));
    else
    {
      exprt cond_for_comment = property.source_condition;

      if(property.context != contextt::INITIAL && !property.is_cover())
      {
        // assertions and assumptions have an implicit 'always'
        if(cond_for_comment.id() != ID_sva_always)
          cond_for_comment = sva_always_exprt{cond_for_comment};
      }

      // Module-level assumptions are not marked in the comment.
      if(property.is_assume() && property.context != contextt::MODULE_LEVEL)
        cond_for_comment = sva_assume_exprt{cond_for_comment};
      else if(property.is_cover())
        cond_for_comment = sva_cover_exprt{cond_for_comment};

      auto description = to_string(cond_for_comment);
      using reportt = verilog_rtl_propertyt::reportt;
      if(property.report == reportt::OBSERVED)
        description = "#0 " + description;
      else if(property.report == reportt::FINAL)
        description = "final " + description;
      symbol.location.set_comment(description);
    }

    // Observe each atom before property negation or implication. Keep
    // the original SVA above for the property description.
    undecided_isunknown = false;
    auto cond = semantics.four_state &&
                    property.condition.type().id() == ID_verilog_sva_property
                  ? lower(trivial_sva(property.condition))
                  : lower(property.condition);

    if(property.context != contextt::INITIAL && !property.is_cover())
    {
      // assertions and assumptions have an implicit 'always'
      if(cond.id() != ID_sva_always)
        cond = sva_always_exprt{cond};
    }

    if(property.is_assume())
    {
      cond = sva_assume_exprt{cond};
    }
    else if(property.is_cover())
    {
      if(property.is_sequence)
        cond = sva_cover_exprt{sva_sequence_property_exprt{cond}};
      else
        cond = sva_cover_exprt{cond};
    }

    if(undecided_isunknown)
    {
      set_unsupported_property(symbol.type, "four-state $isunknown argument");
      if(property.is_assume())
        set_unsupported_assumption(symbol.type);
    }

    // 1800-2017 16.12.2 Sequence property
    set_default_sequence_semantics(cond, property.is_cover());

    symbol.value = std::move(cond);
  }
}

// Bind trace handles before solving. In particular the final slot needs
// D and C(D,U) even though no subsequent property frame exists.
void verilog_transition_relationt::add_slot_trace(
  const verilog_rtlt &rtl,
  transt &trans,
  slot_trace_handlest &trace)
{
  auto wire = [&](const irep_idt &name, const typet &type)
  {
    symbolt symbol{name, type, ID_Verilog};
    symbol.module = module;
    symbol.base_name = name;
    symbol.is_auxiliary = true;
    if(symbol_table.add(symbol))
      throw errort().with_location(ns.lookup(name).location)
        << "duplicate trace symbol " << name;
    return symbol.symbol_expr();
  };

  // Reuse the lowered, composed D equations (including disjoint slices).
  // Rebind wire RHSs only, so NBA operands still see the Active image.
  replace_symbolt settled;
  exprt::operandst definitions;
  auto bind = [&](const exprt &eq, bool storage)
  {
    if(eq.id() != ID_equal)
      return;
    const auto &lhs = to_equal_expr(eq).lhs();
    if(lhs.id() != (storage ? ID_next_symbol : ID_symbol))
      return;
    const auto id = lhs.get(ID_identifier);
    if(settled.replaces_symbol(id))
      return;
    auto handle = wire(id2string(id) + "::$settled", lhs.type());
    settled.insert(symbol_exprt{id, lhs.type()}, handle);
    trace.settled.emplace(id, handle.identifier());
    definitions.push_back(equal_exprt{handle, to_equal_expr(eq).rhs()});
  };
  for(const auto &eq : trans.trans().operands())
    bind(eq, true);
  const auto storage_count = definitions.size();
  for(const auto &eq : trans.invar().operands())
    bind(eq, false);
  for(auto i = storage_count; i < definitions.size(); ++i)
    settled(to_equal_expr(definitions[i]).rhs());
  for(auto &eq : definitions)
    trans.invar().add_to_operands(std::move(eq));

  for(unsigned wave : {1u, 2u})
    for(const auto &[event, pair] : rtl.events->edges)
    {
      if(wave == 2 && !pair.generated)
        continue;
      const auto name = (event.id() == ID_posedge ? "posedge " : "negedge ") +
                        to_string(event.operands().front());
      const auto id =
        id2string(module) + "::$edge@" + std::to_string(trace.edges.size());
      auto handle = wire(id, bool_typet{});
      trace.edges.emplace(id, name + " wave " + std::to_string(wave));
      trans.invar().add_to_operands(
        equal_exprt{handle, lower(wave == 1 ? pair.first : pair.second)});
    }
}

bool verilog_transition_relationt::convert_appended_properties(
  const std::vector<verilog_rtl_propertyt> &properties)
{
  verilog_rtlt rtl;
  rtl.properties = properties;
  convert_properties(rtl);
  // Fresh choices and history state require a full conversion.
  return nondet_count == 0 && gated_history.empty();
}

/*******************************************************************\

Function: verilog_transition_relationt::convert

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

transt verilog_transition_relationt::convert(
  bool undriven_const,
  const verilog_undriven_reportert &report_undriven,
  std::set<irep_idt> *bound_input_ports,
  const verilog_undriven_overridest &overrides,
  slot_trace_handlest *trace)
{
  symbolt &module_symbol = symbol_table.get_writeable_ref(module);

  // done already?
  if(module_symbol.value.id() == ID_trans)
  {
    if(
      module_symbol.value.get_bool("#multi_clock") != semantics.multi_clock ||
      module_symbol.value.get_bool("#four_state") != semantics.four_state)
      throw errort().with_location(module_symbol.location)
        << "cached transition relation has different Verilog semantics";
    return to_trans_expr(module_symbol.value);
  }

  // construct the RTL representation, which includes
  // module instances recursively
  auto rtl = verilog_rtl(
    symbol_table,
    module,
    standard,
    message_handler,
    undriven_const ? verilog_undriven_modet::CONST
                   : verilog_undriven_modet::SEQ,
    report_undriven,
    overrides,
    semantics);

  if(bound_input_ports)
    *bound_input_ports = rtl.bound_input_ports;

  // the auxiliary wires that hold large values of procedural assignments
  for(auto &symbol : rtl.auxiliary_symbols)
  {
    if(symbol_table.add(symbol))
    {
      throw errort().with_location(symbol.location)
        << "auxiliary wire `" << symbol.name << "' exists already";
    }
  }

  // Variables that are forced to a value, e.g. by a port
  // connection, become wires.
  for(auto &identifier : rtl.forced)
  {
    symbolt &symbol = symbol_table.get_writeable_ref(identifier);

    if(symbol.is_lvalue)
    {
      warning().source_location = symbol.location;
      warning() << "Making " << symbol.display_name() << " a wire" << eom;
      symbol.is_lvalue = false;
    }
  }

  transt trans{
    ID_trans,
    conjunction({}),
    conjunction({}),
    conjunction({}),
    module_symbol.type};

  if(semantics.four_state)
  {
    for(auto &[id, value] : rtl.resolved_values)
      trans.invar().add_to_operands(
        equal_exprt{symbol_expr(ns.lookup(id), false), std::move(value)});
  }
  else
  {
    verilog_resolve_nets(
      rtl,
      symbol_table,
      module,
      trans,
      [this](exprt e) { return lower(std::move(e)); });
    split_mixed_arrays(rtl);
  }
  convert_definitions(rtl, trans);
  convert_initial_values(rtl, trans);
  convert_constraints(rtl, trans);
  if(trace)
    add_slot_trace(rtl, trans, *trace);
  if(semantics.multi_clock || semantics.four_state)
    lower_clocked_predicates(rtl);
  convert_properties(rtl);
  for(auto &[stage, update, initial] : gated_history)
  {
    if(initial.is_nil())
    {
      auto default_value = verilog_default_initializer(stage.type);
      CHECK_RETURN(default_value.has_value());
      initial = *default_value;
    }
    trans.init().add_to_operands(equal_exprt{stage.symbol_expr(), initial});
    trans.trans().add_to_operands(
      equal_exprt{symbol_expr(stage, true), update});
    CHECK_RETURN(!symbol_table.add(stage));
  }

  trans.invar() = conjunction(trans.invar().operands());
  trans.init() = conjunction(trans.init().operands());
  trans.trans() = conjunction(trans.trans().operands());

  if(semantics.multi_clock)
    trans.set("#multi_clock", true);
  if(semantics.four_state)
    trans.set("#four_state", true);
  module_symbol.value = trans;

  return trans;
}

/*******************************************************************\

Function: verilog_transition_relation

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

transt verilog_transition_relation(
  symbol_table_baset &symbol_table,
  const irep_idt &module_identifier,
  verilog_standardt standard,
  bool ignore_initial,
  bool initial_zero,
  message_handlert &message_handler,
  bool undriven_const,
  const verilog_undriven_reportert &report_undriven,
  std::set<irep_idt> *bound_input_ports,
  const verilog_undriven_overridest &overrides,
  verilog_semanticst semantics,
  slot_trace_handlest *trace)
{
  const namespacet ns(symbol_table);

  verilog_transition_relationt converter(
    standard,
    symbol_table,
    ns,
    module_identifier,
    ignore_initial,
    initial_zero,
    message_handler,
    semantics);

  try
  {
    return converter.convert(
      undriven_const, report_undriven, bound_input_ports, overrides, trace);
  }
  catch(verilog_transition_relationt::errort error)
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

bool verilog_transition_relation_appended_properties(
  symbol_table_baset &symbol_table,
  const irep_idt &module_identifier,
  verilog_standardt standard,
  const std::vector<verilog_rtl_propertyt> &properties,
  message_handlert &message_handler)
{
  const namespacet ns(symbol_table);

  verilog_transition_relationt converter(
    standard,
    symbol_table,
    ns,
    module_identifier,
    false,
    false,
    message_handler);

  try
  {
    return converter.convert_appended_properties(properties);
  }
  catch(verilog_transition_relationt::errort error)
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
