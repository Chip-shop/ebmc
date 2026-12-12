#ifndef EBMC_SLANG_LOWERING_H
#define EBMC_SLANG_LOWERING_H

#include <util/message.h>
#include <util/symbol_table.h>

#include <slang/ast/ASTVisitor.h>
#include <slang/driver/Driver.h>
#include <slang/syntax/SyntaxFwd.h>
#include <verilog/verilog_expr.h>
#include <verilog/verilog_typecheck_base.h>
#include <verilog/verilog_types.h>

#include <map>
#include <optional>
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
exprt node(irep_idt id, typet type, exprt::operandst operands);
exprt boolean(exprt value);

class loweringt
{
  const SourceManager &sources;
  const Compilation &compilation;
  messaget message;
  const bool strict;
  const irep_idt root = verilog_module_symbol(verilog_root_module_name());
  std::map<const Symbol *, irep_idt> identifiers;
  std::map<const syntax::SyntaxNode *, irep_idt> block_ids;
  symbol_tablet symbols;

  struct module_contextt
  {
    std::string prefix;
    const InstanceBodySymbol *scope = nullptr;
    const syntax::ModuleDeclarationSyntax *module_source = nullptr;
    const syntax::SyntaxNode *last_declaration = nullptr;
    verilog_module_exprt items;
    const Symbol *clock = nullptr;
    size_t assertion_counter = 0;
    bool unevaluated_branch = false;
  } current;

  std::vector<lowering_gapt> property_gaps;

  [[noreturn]] void gap(SourceLocation at, std::string what) const;

  typet type(
    const Type &t,
    SourceLocation at,
    const ValueSymbol *decl = nullptr,
    bool port = false) const;
  exprt literal(const SVInt &n, const typet &t, SourceLocation at) const;

  symbolt named_symbol(irep_idt base, const typet &t, SourceLocation at) const;
  void add(symbolt symbol);
  void check_attributes(const Symbol &s) const;

  std::optional<int64_t> integer_constant(const Expression &e) const;
  int64_t part_select_bound(const Expression &e) const;
  void check_index(const Expression &selected, int64_t index, SourceLocation at)
    const;
  std::string spelling(const Expression &expr) const;
  exprt expression(const Expression &e, bool as_lvalue = false) const;
  exprt assignment_value(const Expression &source, const typet &target) const;

  bool plain_nonansi_output(std::string_view name) const;
  void declare(const ValueSymbol &s, const PortSymbol *port, module_typet &mt);

  symbolt
  new_property(AssertionKind kind, std::string label, SourceLocation at);
  void
  unsupported_property(symbolt &symbol, AssertionKind kind, lowering_gapt gap);
  bool has_action(const Statement *s) const;
  verilog_statementt
  immediate(const ImmediateAssertionStatement &a, std::string label);

  void index_blocks();
  verilog_statementt statement(const Statement &s);
  const SignalEventControl &posedge(const TimingControl &timing);
  exprt event_term(const TimingControl &timing) const;
  exprt legacy_event(const TimingControl &timing) const;
  void property(const ConcurrentAssertionStatement &a, std::string label);
  void process(const ProceduralBlockSymbol &p);

  static std::optional<typet> declaration_type(
    const syntax::DataTypeSyntax *written,
    bool wire_port = false);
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
  void lower_module(const InstanceSymbol &instance, module_typet mt);

public:
  loweringt(
    const driver::Driver &driver,
    const Compilation &c,
    message_handlert &m,
    bool strict);
  symbol_tablet run(const InstanceSymbol &top);
};
} // namespace slang_to_ebmc

#endif
