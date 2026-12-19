#include <slang/analysis/AnalysisManager.h>
#include <slang/diagnostics/TextDiagnosticClient.h>
#include <slang/syntax/AllSyntax.h>
#include <slang/syntax/SyntaxTree.h>
#include <verilog/verilog_rtl.h>
#include <verilog/verilog_transition_relation.h>

#include "slang_lowering.h"

using namespace slang_to_ebmc;
using namespace slang::syntax;

namespace
{
[[noreturn]] void refuse(std::string reason)
{
  throw verilog_injection_unsupportedt{std::move(reason)};
}

// Parse each item separately before combining it with any other text.
// Only ordinary integral names may cross the frozen instance boundary.
struct itemt
{
  std::set<std::string> names;
  std::string label, clock;
  bool temporal = false, disable = false, cover = false, call = false;

  void visit(const SyntaxNode &node)
  {
    using K = SyntaxKind;
    if(node.kind == K::IdentifierName)
    {
      auto token = node.getFirstToken();
      if(token.kind != parsing::TokenKind::Identifier)
        refuse("expected a simple signal name");
      names.emplace(token.valueText());
    }
    else if(
      node.kind == K::ImplicationPropertyExpr ||
      node.kind == K::UnaryPropertyExpr ||
      node.kind == K::UnarySelectPropertyExpr)
      temporal = true;
    else if(node.kind == K::SystemName)
    {
      if(node.getFirstToken().rawText() != "$onehot0")
        refuse("system call in injected property");
      call = true;
    }
    else if(auto *expr = node.as_if<ExpressionSyntax>())
    {
      static const std::set<K> allowed{
        K::IntegerLiteralExpression,
        K::IntegerVectorExpression,
        K::ParenthesizedExpression,
        K::UnaryLogicalNotExpression,
        K::LogicalAndExpression,
        K::LogicalOrExpression,
        K::EqualityExpression,
        K::InequalityExpression,
        K::LessThanExpression,
        K::GreaterThanExpression,
        K::LessThanEqualExpression,
        K::GreaterThanEqualExpression,
        K::ConcatenationExpression,
        K::InvocationExpression};
      if(!allowed.count(expr->kind))
        refuse(
          "unsupported injected expression " +
          std::string(toString(node.kind)));
    }
    else if(
      (node.as_if<PropertyExprSyntax>() && node.kind != K::SimplePropertyExpr &&
       node.kind != K::ParenthesizedPropertyExpr) ||
      (node.as_if<SequenceExprSyntax>() && node.kind != K::SimpleSequenceExpr &&
       node.kind != K::ParenthesizedSequenceExpr) ||
      node.kind == K::SequenceMatchList || node.kind == K::SequenceRepetition ||
      node.kind == K::AttributeInstance)
      refuse(
        "unsupported injected property " + std::string(toString(node.kind)));
    for(uint32_t i = 0; i < node.getChildCount(); ++i)
      if(const auto *child = node.childNode(i))
        visit(*child);
  }

  explicit itemt(const std::string &text)
  {
    if(text.find('`') != std::string::npos)
      refuse("compiler directive or macro in injection");
    SourceManager sources;
    auto tree = SyntaxTree::fromFileInMemory(
      "module __item;\n" + text + "\nendmodule\n", sources);
    auto &units = tree->root().as<CompilationUnitSyntax>().members;
    auto *m =
      units.size() == 1 ? units[0]->as_if<ModuleDeclarationSyntax>() : nullptr;
    auto *member = m && m->members.size() == 1
                     ? m->members[0]->as_if<ConcurrentAssertionMemberSyntax>()
                     : nullptr;
    if(!member || !tree->diagnostics().empty() || !member->attributes.empty())
      refuse("expected a single labeled concurrent property");
    const auto &stmt = *member->statement;
    cover = stmt.kind == SyntaxKind::CoverPropertyStatement;
    if(
      !stmt.label ||
      (!cover && stmt.kind != SyntaxKind::AssertPropertyStatement &&
       stmt.kind != SyntaxKind::AssumePropertyStatement) ||
      !stmt.attributes.empty() || stmt.action->elseClause ||
      !stmt.action->statement ||
      stmt.action->statement->kind != SyntaxKind::EmptyStatement)
      refuse("expected a labeled property without actions");
    label = stmt.label->name.valueText();
    const auto &spec = *stmt.propertySpec;
    disable = spec.disable != nullptr;
    auto *timing = spec.clocking
                     ? spec.clocking->as_if<EventControlWithExpressionSyntax>()
                     : nullptr;
    const auto *event = timing ? timing->expr.get() : nullptr;
    while(event && event->kind == SyntaxKind::ParenthesizedEventExpression)
      event = event->as<ParenthesizedEventExpressionSyntax>().expr.get();
    auto *edge = event ? event->as_if<SignalEventExpressionSyntax>() : nullptr;
    if(
      !edge || edge->edge.rawText() != "posedge" || edge->iffClause ||
      edge->expr->kind != SyntaxKind::IdentifierName)
      refuse("expected a single posedge signal");
    clock = edge->expr->getFirstToken().valueText();
    visit(*edge->expr);
    if(spec.disable)
      visit(*spec.disable);
    visit(*spec.expr);
  }
};
} // namespace

// Capture the declared types before storage lowering erases the distinction
// between logic and bit. No source files or compiler objects survive open.
void loweringt::snapshot(const InstanceSymbol &instance)
{
  auto &s = (*scopes)[current.names.module];
  s.invalid_default = !assertions.invalid_defaults.empty();
  s.disabled = ctx.compilation.getDefaultDisable(instance.body) != nullptr;
  const auto it = ctx.design.process_clocks.find(current.names.module);
  const auto domain = it == ctx.design.process_clocks.end()
                        ? design_indext::clock_domaint{}
                        : it->second;
  s.mixed = domain.mixed ||
            (domain.signal && current.clock && domain.signal != current.clock);
  if(auto *clock = current.clock ? current.clock : domain.signal)
  {
    s.clock = clock->name;
    s.mixed |= instance.body.find(clock->name) != clock;
  }
  for(const auto &member : instance.body.members())
  {
    // Even members with no RTL symbol (e.g. an empty clocking block)
    // occupy a name in the scope where the label would be declared.
    if(member.name.empty())
      continue;
    auto &declaration = s.declarations[std::string(member.name)];
    if(
      member.kind == SymbolKind::Variable || member.kind == SymbolKind::Net ||
      member.kind == SymbolKind::Parameter)
    {
      const auto &type = member.as<ValueSymbol>().getType().getCanonicalType();
      if(!type.isSimpleBitVector() || !ctx.identifiers.count(&member))
        continue;
      auto decl = type.toString() + " " + std::string(member.name);
      if(auto *param = member.as_if<ParameterSymbol>())
        decl = "localparam " + decl + " = " +
               param->getValue().integer().toString(LiteralBase::Binary);
      declaration = decl + ";\n";
    }
  }
}

std::vector<verilog_assert_assume_cover_module_itemt> loweringt::inject(
  const InstanceSymbol &proxy,
  const irep_idt &instance,
  const irep_idt &module,
  bool flat,
  symbol_tablet &table,
  std::vector<irep_idt> &ids)
{
  select_module(proxy);
  current.names.module = module;
  current.names.prefix = id2string(instance) + ".";
  current.names.top = flat;
  if(flat)
    sva.flat_scope = &proxy.body;
  ctx.symbols = std::move(table);
  for(const auto &var : proxy.body.members())
  {
    if(var.kind != SymbolKind::Parameter && var.kind != SymbolKind::Variable)
      continue;
    const auto name = current.names.prefix + std::string(var.name);
    if(!ctx.symbols.lookup(name))
      refuse("missing frozen signal " + name);
    ctx.identifiers.emplace(&var, name);
  }
  for(const auto &p : proxy.body.membersOfType<ProceduralBlockSymbol>())
  {
    rtl.process(p);
    const auto *block = p.getBody().as_if<BlockStatement>();
    if(!block || !block->blockSymbol)
      refuse("missing injected property label");
    ids.emplace_back(
      current.names.prefix + std::string(block->blockSymbol->name));
  }
  for(const auto &g : ctx.recovery.property_gaps)
    message.warning() << "slang frontend: unsupported " << g.construct
                      << messaget::eom;
  table = std::move(ctx.symbols);
  std::vector<verilog_assert_assume_cover_module_itemt> checked;
  for(auto &item : current.items.module_items())
    checked.push_back(to_verilog_assert_assume_cover_module_item(item));
  return checked;
}

verilog_injectiont slang_inject_properties(
  const verilog_elaborationt &design,
  const verilog_instance_ordert &order,
  const std::vector<verilog_injected_itemt> &items,
  const slang_scopest &scopes,
  bool strict,
  message_handlert &handler)
try
{
  std::vector<itemt> parsed;
  for(const auto &item : items)
    parsed.emplace_back(item.text);
  if(design.transition_standard != verilog_standardt::SV2023)
    refuse("property injection requires SystemVerilog");
  if(scopes.empty())
    refuse("design required whole-design native fallback");
  const bool flat = order.instances.size() == 1;
  symbol_tablet table = design.symbol_table;
  verilog_injectiont result;
  std::vector<bool> found(items.size());
  for(size_t i = 0; i < order.instances.size(); ++i)
  {
    const auto &[instance, module] = order.instances[i];
    const auto &scope = scopes.at(module);
    std::set<std::string> names;
    std::string text;
    for(size_t j = 0; j < items.size(); ++j)
    {
      if(table.lookup_ref(module).base_name != items[j].module)
        continue;
      found[j] = true;
      const auto &item = parsed[j];
      if(scope.declarations.count(item.label))
        refuse("injected property label already declared: " + item.label);
      if(scope.mixed || (!scope.clock.empty() && item.clock != scope.clock))
        refuse("conflicting injection clock");
      if(
        (scope.invalid_default && !item.disable) ||
        (scope.disabled && (!flat || item.temporal || item.cover || item.call)))
        refuse("unsupported inherited disable iff");
      if(!flat && item.disable)
        refuse("disable iff across instance clocks");
      names.insert(item.names.begin(), item.names.end());
      text += items[j].text + "\n";
      result.owners.push_back(i);
    }
    if(text.empty())
      continue;

    // Bind just the new items in a request-local compilation. Lower the
    // references to the actual frozen symbols, including parameter values.
    std::string source = "module __inject;\n";
    for(const auto &name : names)
    {
      auto decl = scope.declarations.find(name);
      if(decl == scope.declarations.end() || decl->second.empty())
        refuse("unsupported or unknown signal " + name);
      source += decl->second;
    }
    driver::Driver driver;
    driver.addStandardArgs();
    driver.sourceLoader.addBuffer(driver.sourceManager.assignText(
      "injected.sv", source + text + "endmodule\n"));
    const char *args[] = {
      "ebmc",
      "--single-unit",
      "--color-diagnostics=false",
      "--std=1800-2023",
      "-Werror"};
    if(
      !driver.parseCommandLine(strict ? 5 : 4, args) ||
      !driver.processOptions())
      refuse("cannot parse injected property");
    // One thread, as in the main driver: no pool under a caller's RLIMIT_AS.
    driver.options.numThreads = 1;
    if(!driver.parseAllSources())
      refuse("cannot parse injected property");
    auto compilation = driver.createCompilation();
    driver.reportCompilation(*compilation, true);
    if(!driver.diagEngine.getNumErrors() && !compilation->hasFatalErrors())
      driver.runAnalysis(*compilation);
    const auto diagnostics = driver.textDiagClient->getString();
    if(driver.diagEngine.getNumErrors() || compilation->hasFatalErrors())
      refuse("injected property diagnostic " + diagnostics);
    if(!diagnostics.empty())
      messaget(handler).warning() << diagnostics << messaget::eom;
    const auto tops = compilation->getRoot().topInstances;
    if(tops.size() != 1)
      refuse("cannot bind injected properties");
    std::vector<irep_idt> ids;
    const design_indext index;
    const auto checked =
      loweringt{driver, *compilation, handler, strict, index}.inject(
        *tops.front(), instance, module, flat, table, ids);
    const auto root = verilog_root_module_identifier();
    auto rtl = verilog_rtl_appended_properties(
      table,
      root,
      table.lookup_ref(module),
      checked,
      design.transition_standard,
      handler);
    if(!verilog_transition_relation_appended_properties(
         table, root, design.transition_standard, rtl, handler))
      refuse("the item uses $ND");
    for(const auto &id : ids)
      result.properties.push_back(table.lookup_ref(id));
    if(result.properties.size() != result.owners.size())
      refuse("missing injected property");
  }
  if(std::find(found.begin(), found.end(), false) != found.end())
    refuse("injection module has no instance");
  return result;
}
catch(const lowering_gapt &e)
{
  refuse(e.construct);
}
catch(const verilog_rtl_appended_unsupportedt &e)
{
  refuse(e.reason);
}
