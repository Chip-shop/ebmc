#include <slang/syntax/AllSyntax.h>
#include <slang/syntax/SyntaxTree.h>

#include "slang_lowering.h"

namespace slang_to_ebmc
{
symbolt loweringt::new_property(
  AssertionKind kind,
  std::string label,
  SourceLocation at)
{
  const auto *base =
    kind == AssertionKind::Assume || kind == AssertionKind::Restrict ? "assume"
    : kind == AssertionKind::CoverProperty ||
        kind == AssertionKind::CoverSequence
      ? "cover"
      : "assert";
  if(label.empty())
    label =
      std::string(base) + "." + std::to_string(++current.assertion_counter);
  auto symbol = named_symbol(label, bool_typet{}, at);
  symbol.is_property = true;
  return symbol;
}

void loweringt::unsupported_property(
  symbolt &symbol,
  AssertionKind kind,
  lowering_gapt gap)
{
  if(strict)
    throw gap;
  symbol.type.set("#slang_unsupported", gap.construct);
  if(kind == AssertionKind::Assume || kind == AssertionKind::Restrict)
    symbol.type.set("#slang_assumption", true);
  property_gaps.push_back(std::move(gap));
}

bool loweringt::has_action(const Statement *s) const
{
  return s && s->kind != StatementKind::Empty;
}

verilog_statementt
loweringt::immediate(const ImmediateAssertionStatement &a, std::string label)
{
  const auto at = a.sourceRange.start();
  if(has_action(a.ifTrue) || has_action(a.ifFalse))
    gap(at, "assertion action");
  auto symbol = new_property(a.assertionKind, std::move(label), at);
  unsupported_property(
    symbol, a.assertionKind, {symbol.location, "immediate assertion"});
  add(std::move(symbol));
  return verilog_statementt{ID_skip};
}

void loweringt::index_blocks()
{
  // Native syntax IDs count per input file, including its includes.
  // Unselected definitions still contribute IDs before type checking.
  std::map<BufferID, std::size_t> next_id;
  const auto id = [&](const syntax::SyntaxNode &node)
  {
    auto loc = sources.getFullyExpandedLoc(node.sourceRange().start());
    while(const auto parent = sources.getIncludedFrom(loc.buffer()))
      loc = sources.getFullyExpandedLoc(parent);
    return std::to_string(next_id[loc.buffer()]++);
  };
  const auto visit = [&](auto &&self, const syntax::SyntaxNode &node) -> void
  {
    using syntax::SyntaxKind;
    if(node.kind == SyntaxKind::BindDirective)
      gap(node.sourceRange().start(), "bind directive");
    if(
      node.kind == SyntaxKind::SequentialBlockStatement &&
      !node.as<syntax::BlockStatementSyntax>().blockName)
      block_ids.emplace(&node, id(node));

    if(
      node.kind == SyntaxKind::HierarchicalInstance &&
      !node.as<syntax::HierarchicalInstanceSyntax>().decl)
      (void)id(node);

    for(std::uint32_t child = 0; child < node.getChildCount(); ++child)
      if(const auto *sub = node.childNode(child))
        self(self, *sub);

    if(
      node.kind == SyntaxKind::ForLoopStatement ||
      node.kind == SyntaxKind::EnumType)
      (void)id(node);
  };
  for(const auto &tree : compilation.getSyntaxTrees())
    visit(visit, tree->root());
}

verilog_statementt loweringt::statement(const Statement &s)
{
  const auto at = s.sourceRange.start();
  verilog_statementt result;
  if(const auto *b = s.as_if<BlockStatement>())
  {
    if(const auto *a = b->body.as_if<ImmediateAssertionStatement>())
      return immediate(
        *a, b->blockSymbol ? std::string(b->blockSymbol->name) : "");
    if(b->blockKind != StatementBlockKind::Sequential)
      gap(at, "parallel block");
    const auto *syntax =
      b->syntax ? b->syntax->as_if<syntax::BlockStatementSyntax>() : nullptr;
    if(!syntax)
    {
      if(b->blockSymbol)
        gap(at, "implicit named block");
      return statement(b->body);
    }
    result.id(ID_block);
    if(syntax->blockName)
      result.set(
        ID_base_name, std::string(syntax->blockName->name.valueText()));
    else if(const auto id = block_ids.find(syntax); id != block_ids.end())
      result.set(ID_block_id, id->second);
    else
      gap(at, "unindexed sequential block");

    if(const auto *list = b->body.as_if<StatementList>())
    {
      for(const auto *stmt : list->list)
        result.operands().push_back(statement(*stmt));
    }
    else if(!syntax->items.empty())
      result.operands().push_back(statement(b->body));

    result.add_source_location() = location(sources, at);
    return result;
  }
  if(const auto *a = s.as_if<ImmediateAssertionStatement>())
    return immediate(*a, "");
  if(const auto *stmts = s.as_if<StatementList>())
  {
    result.id(ID_block);
    for(const auto *stmt : stmts->list)
      result.operands().push_back(statement(*stmt));
  }
  else if(const auto *cond = s.as_if<ConditionalStatement>())
  {
    if(
      cond->check != UniquePriorityCheck::None ||
      cond->conditions.size() != 1 || cond->conditions.front().pattern)
      gap(at, "qualified or pattern if statement");
    const auto &test = *cond->conditions.front().expr;
    const auto constant = integer_constant(test);
    const auto branch = [&](const Statement &body, bool selected)
    {
      const bool saved = current.unevaluated_branch;
      current.unevaluated_branch |= !selected;
      auto result = statement(body);
      current.unevaluated_branch = saved;
      return result;
    };

    result.id(ID_if);
    result.operands() = {
      boolean(expression(test)),
      branch(cond->ifTrue, !constant || *constant != 0)};
    if(cond->ifFalse)
      result.operands().push_back(
        branch(*cond->ifFalse, !constant || *constant == 0));
  }
  else if(const auto *cases = s.as_if<CaseStatement>())
  {
    if(
      cases->condition != CaseStatementCondition::Normal ||
      cases->check != UniquePriorityCheck::None)
      gap(at, "qualified or wildcard case statement");
    result.id(ID_verilog_case);
    result.operands().push_back(expression(cases->expr));

    // Slang keeps the default separately. Keep its source position in the
    // typed module items, including when it precedes a matching group.
    const auto *syntax =
      s.syntax ? s.syntax->as_if<syntax::CaseStatementSyntax>() : nullptr;
    if(!syntax)
      gap(at, "case statement without source items");
    auto group = cases->items.begin();
    const auto add_item = [&](exprt values, const Statement &body)
    {
      exprt item{ID_case_item};
      item.operands() = {std::move(values), statement(body)};
      result.operands().push_back(std::move(item));
    };
    for(const auto *item : syntax->items)
    {
      if(
        item->kind == syntax::SyntaxKind::DefaultCaseItem && cases->defaultCase)
        add_item(exprt{ID_default}, *cases->defaultCase);
      else if(
        item->kind == syntax::SyntaxKind::StandardCaseItem &&
        group != cases->items.end())
      {
        exprt values;
        for(const auto *label : group->expressions)
          values.operands().push_back(expression(*label));
        add_item(std::move(values), *group->stmt);
        ++group;
      }
      else
        gap(at, "mismatched case items");
    }
    if(group != cases->items.end())
      gap(at, "mismatched case items");
  }
  else if(const auto *st = s.as_if<ExpressionStatement>())
  {
    const auto *a = st->expr.as_if<AssignmentExpression>();
    if(!a || a->op || a->timingControl)
      gap(at, "procedural assignment");
    auto lhs = expression(a->left(), true);
    auto rhs = assignment_value(a->right(), lhs.type());
    result.id(
      a->isNonBlocking() ? ID_verilog_non_blocking_assign
                         : ID_verilog_blocking_assign);
    result.operands() = {std::move(lhs), std::move(rhs)};
  }
  else if(s.kind == StatementKind::Empty)
    result.id(ID_skip);
  else
    gap(at, "statement " + std::string(toString(s.kind)));
  result.add_source_location() = location(sources, at);
  return result;
}

const SignalEventControl &loweringt::posedge(const TimingControl &timing)
{
  const auto *event = timing.as_if<SignalEventControl>();
  const auto *named =
    event ? event->expr.as_if<NamedValueExpression>() : nullptr;
  const auto *signal = named ? &named->symbol : nullptr;
  if(
    !event || event->edge != EdgeKind::PosEdge || event->iffCondition ||
    !signal || signal->kind == SymbolKind::Parameter ||
    event->expr.type->getBitWidth() != 1 ||
    (current.clock && current.clock != signal))
    gap(timing.sourceRange.start(), "non-single-clock posedge");
  return *event;
}

exprt loweringt::event_term(const TimingControl &timing) const
{
  const auto *event = timing.as_if<SignalEventControl>();
  if(!event)
    gap(
      timing.sourceRange.start(),
      "timing control " + std::string(toString(timing.kind)));
  if(event->iffCondition || event->edge == EdgeKind::BothEdges)
    gap(timing.sourceRange.start(), "qualified sensitivity event");

  auto signal = expression(event->expr);
  if(event->edge == EdgeKind::None)
    return signal;
  return node(
    event->edge == EdgeKind::PosEdge ? ID_posedge : ID_negedge,
    bool_typet{},
    {std::move(signal)});
}

exprt loweringt::legacy_event(const TimingControl &timing) const
{
  if(timing.kind == TimingControlKind::ImplicitEvent)
    return typecast_exprt{exprt{ID_verilog_star_event, typet{}}, bool_typet{}};
  if(timing.syntax && timing.syntax->kind == syntax::SyntaxKind::EventControl)
    return boolean(event_term(timing));

  exprt::operandst terms;
  if(const auto *list = timing.as_if<EventListControl>())
  {
    for(const auto *event : list->events)
      terms.push_back(event_term(*event));
  }
  else
    terms.push_back(event_term(timing));
  return node(ID_verilog_event, bool_typet{}, std::move(terms));
}

void loweringt::property(
  const ConcurrentAssertionStatement &a,
  std::string label)
{
  const auto at = a.sourceRange.start();
  auto symbol = new_property(a.assertionKind, label, at);
  try
  {
    if(compilation.getDefaultDisable(*current.scope))
      gap(at, "default disable iff");
    const auto *timing = a.propertySpec.as_if<ClockingAssertionExpr>();
    const auto *body =
      timing ? timing->expr.as_if<SimpleAssertionExpr>() : nullptr;
    if(a.assertionKind != AssertionKind::Assert || !body || body->repetition)
      gap(at, "property " + std::string(toString(a.assertionKind)));
    const auto &event = posedge(timing->clocking);
    auto item = verilog_assert_assume_cover_module_itemt{
      ID_verilog_assert_property,
      boolean(expression(body->expr)),
      verilog_statementt{ID_verilog_action_then}};
    item.action().operands().push_back(verilog_statementt{ID_skip});
    item.identifier(symbol.name);
    if(!label.empty())
      item.set(ID_base_name, label);
    item.add_source_location() = symbol.location;
    current.items.module_items().push_back(std::move(item));
    current.clock = event.expr.getSymbolReference();
  }
  catch(const lowering_gapt &e)
  {
    unsupported_property(symbol, a.assertionKind, e);
  }
  add(std::move(symbol));
}

void loweringt::process(const ProceduralBlockSymbol &p)
{
  auto at = p.location;
  const auto *body = &p.getBody();
  const auto *block = body->as_if<BlockStatement>();
  const auto *assertion =
    (block ? block->body : *body).as_if<ConcurrentAssertionStatement>();
  if(p.isFromAssertion && assertion)
  {
    if(has_action(assertion->ifTrue) || has_action(assertion->ifFalse))
      gap(at, "assertion action");
    property(
      *assertion,
      block && block->blockSymbol ? std::string(block->blockSymbol->name) : "");
    return;
  }
  const bool ff = p.procedureKind == ProceduralBlockKind::AlwaysFF;
  const bool legacy = p.procedureKind == ProceduralBlockKind::Always;
  if(!ff && !legacy && p.procedureKind != ProceduralBlockKind::AlwaysComb)
    gap(at, "procedure " + std::string(toString(p.procedureKind)));
  verilog_module_itemt item{
    ff       ? ID_verilog_always_ff
    : legacy ? ID_verilog_always
             : ID_verilog_always_comb};
  if(ff || legacy)
  {
    const auto *timed = body->as_if<TimedStatement>();
    if(!timed)
      gap(
        at,
        ff ? "always_ff without event control"
           : "always without event control");
    exprt guard;
    if(ff)
    {
      const auto &event = posedge(timed->timing);
      current.clock = event.expr.getSymbolReference();
      auto edge = node(ID_posedge, bool_typet{}, {expression(event.expr)});
      guard = node(ID_verilog_event, bool_typet{}, {std::move(edge)});
    }
    else
      guard = legacy_event(timed->timing);
    verilog_statementt event_guard{ID_event_guard};
    event_guard.operands() = {std::move(guard), statement(timed->stmt)};
    item.operands().push_back(std::move(event_guard));
  }
  else
    item.operands().push_back(statement(*body));
  item.add_source_location() = location(sources, at);
  current.items.module_items().push_back(std::move(item));
}
} // namespace slang_to_ebmc
