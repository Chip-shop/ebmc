#ifndef EBMC_SLANG_LOWERING_H
#define EBMC_SLANG_LOWERING_H

#include <util/message.h>
#include <util/symbol_table.h>

#include <slang/ast/ASTVisitor.h>
#include <slang/driver/Driver.h>
#include <slang/syntax/SyntaxFwd.h>
#include <slang/syntax/SyntaxNode.h>
#include <verilog/verilog_expr.h>
#include <verilog/verilog_typecheck_base.h>
#include <verilog/verilog_types.h>

#include "slang_frontend.h"

#include <filesystem>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

namespace slang_to_ebmc
{
using namespace slang;
using namespace slang::ast;

struct lowering_gapt
{
  source_locationt location;
  std::string construct;
};

source_locationt location(const SourceManager &sources, SourceLocation loc);
enum class assertion_checkt
{
  elaborated,
  incomplete,
  retry
};
const ConcurrentAssertionStatement *
module_assertion(const ProceduralBlockSymbol &);
const SimpleAssertionExpr *state_predicate(const AssertionExpr &);
bool declared_disable(const AssertionExpr &);
// Dominance order: none < cost < unsafe. Any unsafe hazard overrides a
// cost hazard during whole-design retry; do not reorder these enumerators.
enum class temporal_hazard_kindt
{
  none,
  cost,
  unsafe
};
static_assert(
  temporal_hazard_kindt::none < temporal_hazard_kindt::cost &&
  temporal_hazard_kindt::cost < temporal_hazard_kindt::unsafe);

struct temporal_hazardt
{
  temporal_hazard_kindt kind = temporal_hazard_kindt::none;
  const char *reason = nullptr;
  explicit operator bool() const
  {
    return kind != temporal_hazard_kindt::none;
  }
};

struct async_resett
{
  const Symbol *clock, *reset;
};

struct clock_auditt
{
  struct clockt
  {
    EdgeKind edge = EdgeKind::PosEdge;
    const Symbol *symbol = nullptr;
    std::string label;
    SourceLocation location;
  };
  std::vector<clockt> clocks;
  bool unrecognized = false;
  SourceLocation unrecognized_at;
  bool single_clock() const
  {
    return !unrecognized && clocks.size() <= 1;
  }
};

bool direct_input(const Symbol &signal);
const Symbol *process_edge(const TimingControl &timing);
std::optional<async_resett> async_reset(const TimedStatement &);
clock_auditt audit_clock_domains(Compilation &compilation);

// On a retry, native decides abort exactness; the other hazards stay.
temporal_hazardt temporal_hazard(
  const AssertionExpr &,
  bool disabled,
  bool cover,
  bool retry = false);
std::map<const Expression *, uint32_t> history_frames(const AssertionExpr &);
struct temporal_retryt
{
  std::set<const syntax::SyntaxNode *> checked;
  std::optional<std::pair<SourceLocation, const char *>> cost_warning;
  void bind(Compilation &, const SourceManager &, bool single_clock);
  // The reason a statement or node cannot be handed to native, or nullptr.
  const char *
  unsafe(const syntax::SyntaxNode &, const std::set<std::string_view> &) const;
};

void check_assertion_bindings(
  Compilation &compilation,
  const SourceManager &sources,
  assertion_checkt mode,
  messaget &message);
exprt node(irep_idt id, typet type, exprt::operandst operands);
exprt boolean(exprt value);

inline bool aggregate(const typet &type)
{
  return type.id() == ID_array || type.id() == ID_struct ||
         type.id() == ID_union;
}

class loweringt
{
  const SourceManager &sources;
  const Compilation &compilation;
  messaget message;
  const bool strict;
  slang_scopest *scopes = nullptr;
  const Scope *flat_scope = nullptr;
  struct clock_domaint
  {
    const Symbol *signal = nullptr;
    bool mixed = false;
    // Recognized async-reset processes: their clock, the clock of the plain
    // posedge processes, and whether every edge-triggered process is one of
    // the two. mixed stays set for an async-reset process.
    const Symbol *reset_clock = nullptr, *plain = nullptr;
    bool reset_only = true;
  };
  std::map<irep_idt, clock_domaint> process_clocks;
  std::map<const Symbol *, const Symbol *> input_origins;
  std::set<const Symbol *> top_inputs;
  std::set<const Symbol *> assertion_clocks;
  std::map<std::filesystem::path, std::string> input_paths;
  const irep_idt root = verilog_module_symbol(verilog_root_module_name());
  std::map<const Symbol *, irep_idt> identifiers;
  std::map<irep_idt, irept> declaration_attributes;
  std::map<SourceLocation, const syntax::DelayedSequenceElementSyntax *> delays;
  std::map<const syntax::SyntaxNode *, irep_idt> block_ids;
  std::set<const syntax::SyntaxNode *> redeclarations;
  std::map<const SubroutineSymbol *, bool> reaches_recursion;
  std::set<const SubroutineSymbol *> value_returns;
  symbol_tablet symbols;

  struct module_contextt
  {
    std::string prefix;
    size_t instance_prefix_length = 0;
    irep_idt module;
    const Scope *scope = nullptr;
    std::string lexical_prefix;
    const syntax::ModuleDeclarationSyntax *module_source = nullptr;
    const syntax::SyntaxNode *last_declaration = nullptr;
    verilog_module_exprt items;
    const Symbol *clock = nullptr;
    std::map<const Expression *, lowering_gapt> invalid_defaults;
    const Symbol *process_clock = nullptr;
    bool sampling = false;
    bool shared_sampling = false;
    // The earliest frame after an attempt's start at which each sampled call
    // in the current assertion is evaluated.
    std::map<const Expression *, uint32_t> sample_frames;
    bool top = false;
    bool generate_region = false;
    mutable const Expression *compound_lhs = nullptr;
    const SubroutineSymbol *subroutine = nullptr;
    std::set<const Symbol *> unwritten_locals;
    std::string assertion_scope;
    std::map<irep_idt, symbolt> pending_locals;
    std::map<const Symbol *, exprt> assertion_locals;
    std::size_t assertion_instance = 0;
    size_t assertion_counter = 0;
    unsigned loop_depth = 0;
    bool unevaluated_branch = false;
  } current;

  std::vector<lowering_gapt> property_gaps;
  // A construct that used to send the whole design to native and is now
  // lowered or ignored (a compilation-unit typedef, a sized enum initializer,
  // an attribute native ignores): its first location and name. Design-wide,
  // not per instance.
  mutable std::optional<std::pair<SourceLocation, std::string>> widened;
  // Inside property-local recovery (a named assertion declaration, an
  // assertion, a default disable): its gaps never send the design to native,
  // so nothing lowered there widens the design.
  std::size_t property_depth = 0;
  std::map<const Symbol *, lowering_gapt> invalid_declarations;
  // Enumerators by scope prefix and declarator, so a written initializer
  // takes slang's evaluated value for this elaboration: one declaration is
  // shared by every parameterization and generate iteration.
  std::map<
    std::pair<std::string, const syntax::SyntaxNode *>,
    const EnumValueSymbol *>
    enumerators;
  // Elaborated enum types by scope prefix and syntax, so a 1-D packed base
  // range whose written bounds cannot be expressed takes slang's evaluated
  // range for this elaboration.
  std::map<
    std::pair<std::string, const syntax::EnumTypeSyntax *>,
    const EnumType *>
    enum_bases;
  std::map<const Symbol *, const AssertionInstanceExpression *> local_examples;
  void assertion_declarations(
    const Symbol &,
    const syntax::SyntaxList<syntax::LocalVariableDeclarationSyntax> &,
    verilog_sequence_property_declaration_baset &);
  exprt match_items(exprt, std::span<const Expression *const>, SourceLocation)
    const;
  void index_assertion_locals(const InstanceSymbol &);
  // `#0 x = v;` statements of initial blocks that lower as the assignment.
  std::set<const Statement *> zero_delay;
  void index_zero_delay(const InstanceSymbol &);
  void index_top_inputs(const InstanceSymbol &);
  void named_declaration(const Symbol &symbol);
  exprt declaration_body(const syntax::SyntaxNode &node) const;
  exprt named_call(
    const AssertionInstanceExpression &call,
    AssertionKind kind,
    bool sequence) const;

  [[noreturn]] void gap(SourceLocation at, std::string what) const;

  typet type(
    const Type &t,
    SourceLocation at,
    const ValueSymbol *decl = nullptr,
    bool storage = true,
    const syntax::DataTypeSyntax *alias_target = nullptr) const;
  exprt literal(const SVInt &n, const typet &t, SourceLocation at) const;

  symbolt named_symbol(irep_idt base, const typet &t, SourceLocation at) const;
  void add(symbolt symbol);
  void check_attributes(const Symbol &s) const;
  void mark_any(const ValueSymbol &, symbolt &);
  void declare_enum(const EnumType &);
  void declare_typedef(const TypeAliasType &);
  void declare_unit_types(const InstanceSymbol &top);

  std::optional<int64_t>
  integer_constant(const Expression &e, bool conditional = false) const;
  int64_t part_select_bound(const Expression &e) const;
  void check_index(const Expression &selected, int64_t index, SourceLocation at)
    const;
  std::string spelling(const Expression &expr) const;
  exprt expression(const Expression &e, bool as_lvalue = false) const;
  verilog_function_callt sampled_call(const CallExpression &) const;
  static bool same_layout(const typet &, const typet &);
  std::optional<irep_idt>
  aggregate_kind(const Expression &, const exprt &) const;
  exprt aggregate_conversion(
    exprt value,
    const typet &target,
    SourceLocation at) const;
  exprt assignment_value(const Expression &source, const typet &target) const;
  exprt assertion_value(const Expression &source, const typet &target) const;

  bool plain_nonansi_output(std::string_view name) const;
  void declare(const ValueSymbol &s, const PortSymbol *port, module_typet &mt);
  void declare_subroutine(const SubroutineSymbol &sub);
  bool index_calls(const SubroutineSymbol &sub);
  void check_recursion(const SubroutineSymbol &sub) const;
  void check_subroutine_exit(SourceLocation at) const;
  static irep_idt local_lifetime(const VariableSymbol &var);
  void subroutine_item(const SubroutineSymbol &sub);
  std::string frame_suffix(const SubroutineSymbol &sub) const;
  void constant_call_spelling(const CallExpression &call, exprt &value) const;
  verilog_function_callt
  call(const CallExpression &expr, bool as_statement) const;

  symbolt
  new_property(AssertionKind kind, std::string label, SourceLocation at);
  void
  unsupported_property(symbolt &symbol, AssertionKind kind, lowering_gapt gap);
  constant_exprt delay_bound(const syntax::ExpressionSyntax &, uint32_t) const;
  exprt repeat_sequence(
    const SequenceRepetition &,
    const syntax::SyntaxNode *,
    exprt,
    SourceLocation) const;
  void check_sequence(const exprt &, SourceLocation) const;
  exprt
  assertion_expr(const AssertionExpr &, AssertionKind, bool sequence) const;
  exprt
  property_condition(const ConcurrentAssertionStatement &, bool module_level);
  verilog_statementt
  assertion(const Statement &, const std::string &label, bool module_level);
  void assertion_item(const Statement &body, SourceLocation at);

  void index_blocks();
  verilog_statementt assignment(const Expression &e);
  verilog_statementt local_variable(const VariableSymbol &var, bool loop);
  verilog_statementt for_loop(const ForLoopStatement &loop);
  verilog_statementt
  statement(const Statement &s, bool interface_scope = false);
  const SignalEventControl &posedge(const TimingControl &timing);
  const Symbol *clocking_block(const ClockingBlockSymbol &, bool implicit);
  const Symbol *assertion_clock(const TimingControl &timing);
  bool shared_clock(const Symbol *) const;
  exprt disable_condition(const Expression &, bool bound_input = false) const;
  std::vector<CaseAssertionExpr::ItemGroup>
  ordered_case(const CaseAssertionExpr &, SourceLocation) const;
  std::optional<exprt>
  temporal_property(const AssertionExpr &, AssertionKind, SourceLocation) const;
  exprt event_term(const TimingControl &timing) const;
  exprt legacy_event(const TimingControl &timing) const;
  bool reset_domain(const Symbol *clock) const;
  bool same_tick(
    const AssertionExpr &,
    const Symbol *clock,
    std::vector<const Expression *> &disables) const;
  void process(const ProceduralBlockSymbol &p);

  std::optional<exprt> written_identifier(
    const syntax::ExpressionSyntax &,
    bool function,
    bool assertion = false) const;
  std::optional<exprt>
  written_constant(const syntax::ExpressionSyntax &expr) const;
  std::optional<typet> declaration_type(
    const syntax::DataTypeSyntax *written,
    bool wire_port = false) const;
  std::optional<typet>
  evaluated_enum_base(const syntax::EnumTypeSyntax &spec) const;
  void parameter_item(const ParameterSymbol &parameter);
  void declaration(
    const symbolt &symbol,
    const irep_idt &kind,
    const Expression *initializer,
    const syntax::SyntaxNode *parent,
    const syntax::DataTypeSyntax *written,
    bool redeclared = false,
    bool wire_port = false);
  void declaration_item(const ValueSymbol &s);
  void nonansi_port_declarations(const syntax::ModuleDeclarationSyntax &module);

  std::string instance_name(const InstanceSymbol &instance) const;
  irep_idt module_name(const InstanceSymbol &instance) const;
  void select_module(const InstanceSymbol &instance);

  using modulet = std::pair<const InstanceSymbol *, module_typet>;

  struct declaration_passt
  {
    module_typet &type;
    std::vector<const InstanceSymbol *> children;
  };

  void check_generate_loop(const GenerateBlockArraySymbol &loop) const;
  void members(const Scope &scope, declaration_passt *declarations);
  void generate_block(
    const GenerateBlockSymbol &block,
    const std::string &name,
    declaration_passt *declarations);
  void declare_modules(
    const InstanceSymbol &instance,
    std::vector<modulet> &modules);
  void instance_parameters(
    const syntax::HierarchyInstantiationSyntax &syntax,
    const InstanceSymbol &instance,
    verilog_instt &inst);
  void instance_item(
    const InstanceSymbol &child,
    std::map<const syntax::SyntaxNode *, std::size_t> &groups);
  void switch_item(
    const PrimitiveInstanceSymbol &gate,
    std::map<const syntax::SyntaxNode *, std::size_t> &groups);
  void lower_module(const InstanceSymbol &instance, module_typet mt);

public:
  // Also the default clock injection (--slang-default-clock).
  void widen(SourceLocation at, std::string what) const;
  loweringt(
    const driver::Driver &driver,
    const Compilation &c,
    message_handlert &m,
    bool strict);
  symbol_tablet run(
    const InstanceSymbol &top,
    const std::vector<std::string> &files,
    slang_scopest * = nullptr);
  void snapshot(const InstanceSymbol &);
  std::vector<verilog_assert_assume_cover_module_itemt> inject(
    const InstanceSymbol &,
    const irep_idt &,
    const irep_idt &,
    bool,
    symbol_tablet &,
    std::vector<irep_idt> &);
};

// Whether an expression has an executable effect (a call or an update);
// with match, the expression itself may be an assignment or increment.
bool has_effect(const Expression &, bool match);
} // namespace slang_to_ebmc

#endif
