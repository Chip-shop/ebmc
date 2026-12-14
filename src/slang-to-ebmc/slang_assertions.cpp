#include <ebmc/ebmc_error.h>
#include <slang/syntax/AllSyntax.h>
#include <slang/syntax/SyntaxTree.h>
#include <verilog/sva_expr.h>

#include "slang_lowering.h"

namespace slang_to_ebmc
{
// A native retry can encounter a nil declaration on a forward reference
// or try to assign a bit width to a declaration-only formal. Check the
// selected hierarchy before even an unrelated RTL gap can request a retry.
void check_assertion_bindings(
  Compilation &compilation,
  const SourceManager &sources,
  assertion_checkt mode)
{
  const auto reject = [&](SourceLocation at, const char *what)
  {
    throw ebmc_errort{}.with_exit_code(2).with_location(location(sources, at))
      << "slang frontend: " << what << " not supported";
  };
  const auto tops = compilation.getRoot().topInstances;
  if(mode != assertion_checkt::elaborated)
  {
    // A generate limit may leave entire iterations (including child
    // instances) absent from the AST. Follow the parsed instantiations.
    using namespace syntax;
    std::multimap<std::string_view, const ModuleDeclarationSyntax *>
      definitions;
    std::vector<const SyntaxNode *> pending;
    for(const auto &tree : compilation.getSyntaxTrees())
      for(const auto *member : tree->root().as<CompilationUnitSyntax>().members)
        if(auto *mod = member->as_if<ModuleDeclarationSyntax>();
           mod && member->kind != SyntaxKind::PackageDeclaration)
          definitions.emplace(mod->header->name.valueText(), mod);
        else
          pending.push_back(member);
    for(const auto *top : tops)
      if(const auto *definition = top->getDefinition().getSyntax())
        pending.push_back(definition);

    // Resolve even bind targets against the complete definition index.
    // Native generation can select a different arm, so include possible
    // children from all arms when auditing a whole-design retry.
    std::set<const SyntaxNode *> seen;
    while(!pending.empty())
    {
      const auto *root = pending.back();
      pending.pop_back();
      if(!seen.insert(root).second)
        continue;
      std::set<std::string_view> references, declarations;
      const auto walk = [&](auto &&self, const SyntaxNode &n) -> void
      {
        const auto declaration = [&](const auto &decl)
        {
          const auto at = decl.name.location();
          if(mode == assertion_checkt::incomplete)
            reject(at, "named assertion in incomplete hierarchy");
          if(decl.portList && !decl.portList->ports.empty())
            reject(at, "named assertion formal ports");
          if(
            root->kind == SyntaxKind::PropertyDeclaration ||
            root->kind == SyntaxKind::SequenceDeclaration ||
            root->kind == SyntaxKind::PackageDeclaration)
            reject(at, "compilation-unit assertion on retry");
          auto name = decl.name.valueText();
          if(references.count(name) || !declarations.insert(name).second)
            reject(at, "forward or shadowed named assertion on retry");
        };
        if(const auto *prop = n.as_if<PropertyDeclarationSyntax>())
          declaration(*prop);
        if(const auto *seq = n.as_if<SequenceDeclarationSyntax>())
          declaration(*seq);
        if(const auto *id = n.as_if<IdentifierNameSyntax>())
          references.insert(id->identifier.valueText());
        if(auto *inst = n.as_if<HierarchyInstantiationSyntax>())
        {
          auto [first, last] = definitions.equal_range(inst->type.valueText());
          for(; first != last; ++first)
            pending.push_back(first->second);
        }
        for(uint32_t i = 0; i < n.getChildCount(); ++i)
          if(auto child = n.childNode(i))
            self(self, *child);
      };
      walk(walk, *root);
    }
    return;
  }
  const auto ports = [&](const Symbol &s)
  {
    if(
      (s.kind == SymbolKind::Property &&
       !s.as<PropertySymbol>().ports.empty()) ||
      (s.kind == SymbolKind::Sequence && !s.as<SequenceSymbol>().ports.empty()))
      reject(s.location, "named assertion formal ports");
  };
  // Native elaborates packages and compilation-unit declarations even
  // when the selected module does not refer to them.
  for(const auto *unit : compilation.getCompilationUnits())
    for(const auto &s : unit->members())
    {
      ports(s);
      if(auto *package = s.as_if<PackageSymbol>())
        for(const auto &member : package->members())
          ports(member);
    }

  auto visitor = makeVisitor(
    [&](auto &, const PropertySymbol &s) { ports(s); },
    [&](auto &, const SequenceSymbol &s) { ports(s); },
    [&](auto &v, const GenerateBlockSymbol &s)
    {
      if(!s.isUninstantiated)
        v.visitDefault(s);
    },
    [&](auto &v, const AssertionInstanceExpression &instance)
    {
      ports(instance.symbol);
      const auto at = instance.sourceRange.start();
      if(
        instance.isRecursiveProperty ||
        !sources.isBeforeInCompilationUnit(instance.symbol.location, at)
           .value_or(false))
        reject(at, "recursive or forward named assertion");
      v.visitDefault(instance);
    });
  for(const auto *top : tops)
    top->visit(visitor);
}

// The declaration retains the unconverted expression with identifiers
// resolved in its lexical scope. The typed body is specific to each use.
exprt loweringt::declaration_body(const syntax::SyntaxNode &n) const
{
  using namespace syntax;
  using K = SyntaxKind;
  const auto at = n.sourceRange().start();
  const auto op = [&](irep_idt id, exprt::operandst operands)
  {
    exprt result{id};
    result.operands() = std::move(operands);
    result.add_source_location() = location(sources, at);
    return result;
  };
  if(auto *s = n.as_if<SimplePropertyExprSyntax>())
    return declaration_body(*s->expr);
  if(auto *s = n.as_if<SimpleSequenceExprSyntax>(); s && !s->repetition)
    return declaration_body(*s->expr);
  if(auto *s = n.as_if<ParenthesizedExpressionSyntax>())
    return declaration_body(*s->expression);
  if(auto *s = n.as_if<ParenthesizedPropertyExprSyntax>(); s && !s->matchList)
    return declaration_body(*s->expr);
  if(auto *s = n.as_if<ParenthesizedSequenceExprSyntax>();
     s && !s->matchList && !s->repetition)
    return declaration_body(*s->expr);
  if(n.kind == K::IdentifierName || n.kind == K::IdentifierSelectName)
  {
    auto ref = written_identifier(n.as<ExpressionSyntax>(), false, true);
    if(!ref)
      gap(at, "unresolved assertion identifier");
    const auto *source = n.as_if<IdentifierSelectNameSyntax>();
    if(source)
      for(auto *sel : source->selectors)
      {
        const auto *bit =
          sel->selector ? sel->selector->as_if<BitSelectSyntax>() : nullptr;
        if(!bit)
          gap(at, "assertion range select");
        ref = op(
          ID_verilog_bit_select,
          {std::move(*ref), declaration_body(*bit->expr)});
      }
    return std::move(*ref);
  }
  if(
    n.kind == K::IntegerLiteralExpression ||
    n.as_if<IntegerVectorExpressionSyntax>())
  {
    exprt c{ID_constant};
    if(const auto *v = n.as_if<IntegerVectorExpressionSyntax>())
      c.set(
        ID_value,
        std::string(v->size.rawText()) + std::string(v->base.rawText()) +
          std::string(v->value.rawText()));
    else
      c.set(ID_value, std::string(n.getFirstToken().rawText()));
    return c;
  }
  if(auto *s = n.as_if<PrefixUnaryExpressionSyntax>();
     s && s->operatorToken.rawText() == "!" && s->attributes.empty())
    return op(ID_not, {declaration_body(*s->operand)});
  if(auto *s = n.as_if<UnaryPropertyExprSyntax>();
     s && s->op.rawText() == "not")
    return op(ID_sva_not, {declaration_body(*s->expr)});
  if(auto *s = n.as_if<BinaryExpressionSyntax>(); s && s->attributes.empty())
  {
    const auto text = s->operatorToken.rawText();
    const auto id = text == "=="   ? ID_verilog_logical_equality
                    : text == "!=" ? ID_verilog_logical_inequality
                    : text == "||" ? ID_or
                    : text == "&&" ? ID_and
                                   : ID_nil;
    if(id != ID_nil)
      return op(id, {declaration_body(*s->left), declaration_body(*s->right)});
  }
  if(auto *s = n.as_if<BinaryPropertyExprSyntax>())
  {
    auto text = s->op.rawText();
    if(text == "|->" || text == "|=>")
      return op(
        text == "|->" ? ID_sva_overlapped_implication
                      : ID_sva_non_overlapped_implication,
        {declaration_body(*s->left), declaration_body(*s->right)});
  }
  if(auto *s = n.as_if<DelayedSequenceExprSyntax>())
  {
    auto lhs = s->first ? declaration_body(*s->first) : exprt{nil_exprt{}};
    for(const auto *part : s->elements)
    {
      if(!part->delayVal)
        gap(at, "named sequence delay range");
      lhs = op(
        ID_sva_cycle_delay,
        {std::move(lhs),
         declaration_body(*part->delayVal),
         nil_exprt{},
         declaration_body(*part->expr)});
    }
    return lhs;
  }
  if(auto *s = n.as_if<InvocationExpressionSyntax>();
     s && s->attributes.empty() && s->left->kind == K::IdentifierName &&
     s->arguments && s->arguments->parameters.empty())
    return op(ID_function_call, {declaration_body(*s->left), exprt{}});
  gap(at, "named assertion body");
}

void loweringt::named_declaration(const Symbol &symbol)
{
  try
  {
    const auto *syntax = symbol.getSyntax();
    if(!syntax)
      gap(symbol.location, "named assertion syntax");
    const bool prop = symbol.kind == SymbolKind::Property;
    verilog_sequence_property_declaration_baset declaration{
      prop ? ID_verilog_property_declaration : ID_verilog_sequence_declaration,
      {},
      nil_exprt{}};
    if(prop)
    {
      const auto &s = syntax->as<syntax::PropertyDeclarationSyntax>();
      if(!s.variables.empty() || s.propertySpec->disable)
        gap(symbol.location, "property locals or declaration disable");
      declaration.type() = verilog_sva_named_property_typet{};
      declaration.cond() = declaration_body(*s.propertySpec->expr);
    }
    else
    {
      const auto &s = syntax->as<syntax::SequenceDeclarationSyntax>();
      if(!s.variables.empty())
        gap(symbol.location, "sequence locals");
      declaration.type() = verilog_sva_named_sequence_typet{};
      declaration.cond() = declaration_body(*s.seqExpr);
    }
    auto entry = named_symbol(
      std::string(symbol.name), declaration.type(), symbol.location);
    declaration.set(ID_base_name, entry.base_name);
    declaration.add(ID_variables);
    declaration.add_source_location() = entry.location;
    identifiers.emplace(&symbol, entry.name);
    entry.value = declaration;
    add(std::move(entry));
    current.items.module_items().push_back(std::move(declaration));
  }
  catch(const lowering_gapt &error)
  {
    if(strict)
      throw;
    invalid_declarations.emplace(&symbol, error);
  }
}

exprt loweringt::named_call(
  const AssertionInstanceExpression &call,
  AssertionKind kind,
  bool sequence) const
{
  const auto at = call.sourceRange.start();
  if(
    call.symbol.getParentScope() != current.scope || !call.localVars.empty() ||
    !call.arguments.empty() || call.isRecursiveProperty)
    gap(at, "named assertion scope or arguments");
  if(auto bad = invalid_declarations.find(&call.symbol);
     bad != invalid_declarations.end())
    throw bad->second;
  const auto it = identifiers.find(&call.symbol);
  if(it == identifiers.end())
    throw ebmc_errort{}.with_exit_code(2).with_location(location(sources, at))
      << "slang frontend: unresolved named assertion";
  const auto &entry = symbols.lookup_ref(it->second);
  const bool is_sequence = entry.type.id() == ID_verilog_sva_named_sequence;
  if(
    !is_sequence &&
    (sequence || entry.type.id() != ID_verilog_sva_named_property))
    gap(at, "property in sequence position");
  const auto *clock = call.body.as_if<ClockingAssertionExpr>();
  const auto &body = clock ? clock->expr : call.body;
  if(
    (clock || !body.as_if<SimpleAssertionExpr>()) &&
    (!current.sampling || !flat_scope))
    gap(at, "unverified named assertion clock");
  sva_sequence_property_instance_exprt instance{
    entry.symbol_expr(),
    {},
    to_verilog_sequence_property_declaration_base(entry.value)};
  instance.type() = is_sequence ? typet{verilog_sva_sequence_typet{}}
                                : typet{verilog_sva_property_typet{}};
  instance.declaration().cond() = assertion_expr(body, kind, is_sequence);
  instance.add_source_location() = location(sources, at);
  if(is_sequence && !sequence)
    return sva_sequence_property_exprt{std::move(instance)};
  return instance;
}
} // namespace slang_to_ebmc
