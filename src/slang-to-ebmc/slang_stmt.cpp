#include <util/arith_tools.h>
#include <util/mathematical_types.h>

#include <slang/ast/EvalContext.h>
#include <slang/syntax/AllSyntax.h>
#include <slang/syntax/SyntaxTree.h>
#include <slang/util/ScopeGuard.h>
#include <verilog/aval_bval_encoding.h>
#include <verilog/convert_literals.h>
#include <verilog/sva_expr.h>

#include "slang_lowering.h"

#include <algorithm>

namespace slang_to_ebmc
{
symbolt loweringt::new_property(
  AssertionKind kind,
  std::string label,
  SourceLocation at)
{
  const auto *base =
    // Native has no kind prefix for an unlabeled restrict property.
    kind == AssertionKind::Restrict ? ""
    : kind == AssertionKind::Assume ? "assume"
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

void loweringt::index_blocks()
{
  // Native syntax IDs count per input file, including its includes.
  // Unselected definitions still contribute IDs before type checking.
  std::map<BufferID, std::size_t> next_id;
  std::set<std::pair<const syntax::SyntaxNode *, std::string_view>> declared;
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
    if(const auto *element = node.as_if<syntax::DelayedSequenceElementSyntax>())
    {
      if(element->delayVal)
        delays.emplace(element->delayVal->sourceRange().start(), element);
      else if(element->range)
        delays.emplace(element->range->sourceRange().start(), element);
    }
    if(node.kind == SyntaxKind::BindDirective)
      gap(node.sourceRange().start(), "bind directive");
    // Parser scopes precede genblk numbering. Anonymous siblings share the
    // enclosing lexical scope, and each declarator is scanned only once,
    // regardless of how many generate iterations contain it.
    if(const auto *d = node.as_if<syntax::DeclaratorSyntax>();
       d && node.parent &&
       (node.parent->kind == SyntaxKind::NetDeclaration ||
        node.parent->kind == SyntaxKind::DataDeclaration))
    {
      const auto *scope = node.parent.get();
      while(scope && !scope->as_if<syntax::ModuleDeclarationSyntax>() &&
            !scope->as_if<syntax::FunctionDeclarationSyntax>() &&
            !scope->as_if<syntax::BlockStatementSyntax>())
      {
        if(const auto *block = scope->as_if<syntax::GenerateBlockSyntax>();
           block && block->beginName)
          break;
        scope = scope->parent.get();
      }
      if(scope && !declared.emplace(scope, d->name.valueText()).second)
        redeclarations.insert(d);
    }
    if(
      node.kind == SyntaxKind::SequentialBlockStatement &&
      !node.as<syntax::BlockStatementSyntax>().blockName)
      block_ids.emplace(&node, id(node));

    if(
      node.kind == SyntaxKind::HierarchicalInstance &&
      !node.as<syntax::HierarchicalInstanceSyntax>().decl)
      block_ids.emplace(&node, "$_&#ANON" + id(node));

    for(std::uint32_t child = 0; child < node.getChildCount(); ++child)
      if(const auto *sub = node.childNode(child))
        self(self, *sub);

    if(node.kind == SyntaxKind::ForLoopStatement)
      block_ids.emplace(&node, id(node));
    else if(node.kind == SyntaxKind::EnumType)
      block_ids.emplace(&node, "enum-" + id(node));
  };
  for(const auto &tree : compilation.getSyntaxTrees())
    visit(visit, tree->root());
}

verilog_statementt loweringt::assignment(const Expression &e)
{
  const auto at = e.sourceRange.start();
  const auto loc = location(sources, at);
  if(const auto *unary = e.as_if<UnaryExpression>())
  {
    using U = UnaryOperator;
    const auto id = unary->op == U::Preincrement    ? ID_preincrement
                    : unary->op == U::Predecrement  ? ID_predecrement
                    : unary->op == U::Postincrement ? ID_postincrement
                    : unary->op == U::Postdecrement ? ID_postdecrement
                                                    : ID_nil;
    if(id != ID_nil)
      return verilog_statementt{id, {expression(unary->operand())}, loc};
  }
  const auto *a = e.as_if<AssignmentExpression>();
  if(!a || a->timingControl)
    gap(at, "procedural assignment");
  auto lhs = expression(a->left(), true);
  // Slang already sized the binary operation in a compound step. Its
  // LValueReference reads the old value of the loop variable.
  if(a->op)
  {
    if(!a->left().as_if<NamedValueExpression>())
      gap(at, "compound assignment target");
    current.compound_lhs = &a->left();
  }
  auto rhs = assignment_value(a->right(), lhs.type());
  current.compound_lhs = nullptr;
  // Check the RHS before marking a local written. Neither a partial
  // update nor a scheduled write initializes the whole variable here.
  if(current.subroutine && !a->isNonBlocking() && !a->op)
    if(const auto *target = a->left().as_if<NamedValueExpression>())
      current.unwritten_locals.erase(&target->symbol);
  return verilog_statementt{
    a->isNonBlocking() ? ID_verilog_non_blocking_assign
                       : ID_verilog_blocking_assign,
    {std::move(lhs), std::move(rhs)},
    loc};
}

verilog_statementt
loweringt::local_variable(const VariableSymbol &var, bool loop)
{
  check_attributes(var);
  const auto *init = var.getInitializer();
  if(!loop && current.subroutine)
  {
    // Only lower locals assigned explicitly in the body.
    if(init)
      gap(var.location, "initialized subroutine local");
    current.unwritten_locals.insert(&var);
  }
  else if(!loop && var.lifetime == VariableLifetime::Automatic)
    gap(var.location, "automatic local variable");
  if(loop && !init)
    gap(var.location, "uninitialized for variable");
  auto symbol = named_symbol(
    std::string(var.name),
    type(var.getType(), var.location, &var),
    var.location);
  symbol.is_lvalue = true;
  const auto *written = var.getDeclaredType()->getTypeSyntax();
  auto raw = declaration_type(written);
  if(!raw)
    gap(var.location, "local declaration type");
  verilog_statementt result{ID_decl};
  auto &decl = to_verilog_decl(result);
  decl.set_class(loop ? ID_var : ID_reg);
  if(!loop && current.subroutine)
    if(const auto lifetime = local_lifetime(var); !lifetime.empty())
      decl.add(ID_verilog_lifetime).id(lifetime);
  decl.type() = std::move(*raw);
  verilog_declaratort d;
  d.id(ID_declarator);
  d.set(ID_base_name, symbol.base_name);
  d.set(ID_scope, current.lexical_prefix);
  d.identifier(symbol.name);
  d.type() = symbol.type;
  d.add_source_location() = symbol.location;
  identifiers.emplace(&var, symbol.name);
  add(std::move(symbol));
  if(init)
    d.value() = assignment_value(*init, d.type());
  decl.declarators().push_back(std::move(d));
  result.add_source_location() = location(sources, var.location);
  return result;
}

verilog_statementt loweringt::for_loop(const ForLoopStatement &loop)
{
  const auto at = loop.sourceRange.start();
  const auto id = block_ids.find(loop.syntax);
  if(
    id == block_ids.end() || !loop.stopExpr || loop.steps.size() != 1 ||
    (loop.loopVars.empty() && loop.initializers.empty()))
    gap(at, "for loop header");
  verilog_fort result;
  result.set(ID_block_id, id->second);
  const auto length = current.prefix.size();
  if(!loop.loopVars.empty())
    current.prefix += id2string(id->second) + ".";
  for(const auto *var : loop.loopVars)
    result.initialization().push_back(local_variable(*var, true));
  for(const auto *init : loop.initializers)
    result.initialization().push_back(assignment(*init));
  result.condition() = boolean(expression(*loop.stopExpr));
  // There may be zero iterations. The step cannot define a local on
  // entry to the first iteration either.
  const auto entry = current.unwritten_locals;
  result.inc_statement() = assignment(*loop.steps.front());
  current.unwritten_locals = entry;
  ++current.loop_depth;
  result.body() = statement(loop.body);
  --current.loop_depth;
  current.unwritten_locals = entry;
  result.add_source_location() = location(sources, at);
  current.prefix.resize(length);
  return result;
}

// A trailing else can bind to the last unbraced assertion in a chain of
// if statements. The native parser and slang need not choose the same owner.
static bool open_assertion(const Statement &s)
{
  if(const auto *block = s.as_if<BlockStatement>())
    return (!block->syntax ||
            !block->syntax->as_if<syntax::BlockStatementSyntax>()) &&
           open_assertion(block->body);
  if(const auto *cond = s.as_if<ConditionalStatement>())
    return open_assertion(cond->ifFalse ? *cond->ifFalse : cond->ifTrue);
  if(const auto *loop = s.as_if<ForLoopStatement>())
    return open_assertion(loop->body);
  return s.as_if<ImmediateAssertionStatement>() ||
         s.as_if<ConcurrentAssertionStatement>();
}

verilog_statementt
loweringt::statement(const Statement &s, bool interface_scope)
{
  const auto at = s.sourceRange.start();
  verilog_statementt result;
  if(const auto *b = s.as_if<BlockStatement>())
  {
    if(b->blockKind != StatementBlockKind::Sequential)
      gap(at, "parallel block");
    const auto *syntax =
      b->syntax ? b->syntax->as_if<syntax::BlockStatementSyntax>() : nullptr;
    if(!syntax)
    {
      // A label on a check creates a synthetic block in slang. A real
      // begin/end enclosing just one check still introduces a scope.
      if(
        b->blockSymbol && (b->body.as_if<ImmediateAssertionStatement>() ||
                           b->body.as_if<ConcurrentAssertionStatement>()))
        return assertion(b->body, std::string(b->blockSymbol->name), false);
      // Slang binds a for declaration as a synthetic block containing
      // variable initializers followed by the loop. Native owns them in op0.
      if(b->syntax && b->syntax->kind == syntax::SyntaxKind::ForLoopStatement)
      {
        if(const auto *list = b->body.as_if<StatementList>();
           list && !list->list.empty())
        {
          const auto *loop = list->list.back()->as_if<ForLoopStatement>();
          if(loop && list->list.size() == loop->loopVars.size() + 1)
          {
            for(std::size_t i = 0; i < loop->loopVars.size(); ++i)
            {
              const auto *decl = list->list[i]->as_if<VariableDeclStatement>();
              if(!decl || &decl->symbol != loop->loopVars[i])
                gap(at, "for initialization");
            }
            return for_loop(*loop);
          }
        }
      }
      if(b->blockSymbol)
        gap(at, "implicit named block");
      return statement(b->body, interface_scope);
    }
    result.id(ID_block);
    if(syntax->blockName)
    {
      result.set(
        ID_base_name, std::string(syntax->blockName->name.valueText()));
      // Native interface_statement visits event guards and sequential
      // blocks. An if, case or loop still scopes names but stops this walk.
      if(interface_scope)
        add(named_symbol(result.get(ID_base_name), typet{ID_named_block}, at));
    }
    else if(const auto id = block_ids.find(syntax); id != block_ids.end())
      result.set(ID_block_id, id->second);
    else
      gap(at, "unindexed sequential block");

    const auto prefix = current.prefix.size();
    const auto lexical = current.lexical_prefix.size();
    auto name = result.get(syntax->blockName ? ID_base_name : ID_block_id);
    current.prefix += id2string(name) + ".";
    current.lexical_prefix += id2string(name) + ".";
    if(const auto *list = b->body.as_if<StatementList>())
    {
      for(const auto *stmt : list->list)
        result.operands().push_back(statement(*stmt, interface_scope));
    }
    else if(!syntax->items.empty())
      result.operands().push_back(statement(b->body, interface_scope));

    current.prefix.resize(prefix);
    current.lexical_prefix.resize(lexical);
    result.add_source_location() = location(sources, at);
    return result;
  }
  if(const auto *loop = s.as_if<ForLoopStatement>())
    return for_loop(*loop);
  if(const auto *var = s.as_if<VariableDeclStatement>())
    return local_variable(var->symbol, false);
  if(
    s.as_if<ImmediateAssertionStatement>() ||
    s.as_if<ConcurrentAssertionStatement>())
    return assertion(s, "", false);
  if(const auto *stmts = s.as_if<StatementList>())
  {
    result.id(ID_block);
    for(const auto *stmt : stmts->list)
      result.operands().push_back(statement(*stmt, interface_scope));
  }
  else if(const auto *cond = s.as_if<ConditionalStatement>())
  {
    if(
      cond->check != UniquePriorityCheck::None ||
      cond->conditions.size() != 1 || cond->conditions.front().pattern)
      gap(at, "qualified or pattern if statement");
    if(cond->ifFalse && open_assertion(cond->ifTrue))
      gap(at, "ambiguous assertion else");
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

    const auto entry = current.unwritten_locals;
    result.id(ID_if);
    result.operands() = {
      boolean(expression(test)),
      branch(cond->ifTrue, !constant || *constant != 0)};
    auto then_unwritten = std::move(current.unwritten_locals);
    current.unwritten_locals = entry;
    if(cond->ifFalse)
      result.operands().push_back(
        branch(*cond->ifFalse, !constant || *constant == 0));
    current.unwritten_locals.merge(then_unwritten);
  }
  else if(const auto *cases = s.as_if<CaseStatement>())
  {
    if(
      cases->condition != CaseStatementCondition::Normal ||
      cases->check != UniquePriorityCheck::None)
      gap(at, "qualified or wildcard case statement");
    result.id(ID_verilog_case);
    result.operands().push_back(expression(cases->expr));
    if(is_four_valued(result.operands().front()))
      gap(at, "four-state case selector");
    if(const auto kind = aggregate_kind(cases->expr, result.operands().front()))
      gap(at, id2string(*kind) + " case selector");

    // Slang keeps the default separately. Keep its source position in the
    // typed module items, including when it precedes a matching group.
    const auto *syntax =
      s.syntax ? s.syntax->as_if<syntax::CaseStatementSyntax>() : nullptr;
    if(!syntax)
      gap(at, "case statement without source items");
    auto group = cases->items.begin();
    bool vector_label = false;
    const auto entry = current.unwritten_locals;
    auto unwritten = cases->defaultCase ? decltype(entry){} : entry;
    const auto add_item = [&](exprt values, const Statement &body)
    {
      exprt item{ID_case_item};
      item.operands() = {std::move(values), statement(body)};
      unwritten.merge(current.unwritten_locals);
      current.unwritten_locals = entry;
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
        {
          auto value = expression(*label);
          if(is_four_valued(value))
            gap(label->sourceRange.start(), "four-state case label");
          if(const auto kind = aggregate_kind(*label, value))
            gap(label->sourceRange.start(), id2string(*kind) + " case label");
          // A one-bit vector label can cause slang to cast the label to
          // the scalar selector. Native instead widens the selector.
          if(
            result.operands().front().type().id() == ID_bool &&
            value.id() == ID_typecast && value.type().id() == ID_bool &&
            value.operands().front().type() == unsignedbv_typet{1})
          {
            value = exprt{value.operands().front()};
            vector_label = true;
          }
          values.operands().push_back(std::move(value));
        }
        add_item(std::move(values), *group->stmt);
        ++group;
      }
      else
        gap(at, "mismatched case items");
    }
    if(group != cases->items.end())
      gap(at, "mismatched case items");
    if(vector_label)
    {
      const unsignedbv_typet one{1};
      auto &selector = result.operands().front();
      selector = typecast_exprt{selector, one};
      for(std::size_t i = 1; i < result.operands().size(); ++i)
        for(auto &label : result.operands()[i].operands().front().operands())
          label = typecast_exprt::conditional_cast(label, one);
    }
    current.unwritten_locals = std::move(unwritten);
  }
  else if(const auto *st = s.as_if<ExpressionStatement>())
  {
    if(const auto *invocation = st->expr.as_if<CallExpression>())
      return call(*invocation, true);
    return assignment(st->expr);
  }
  else if(const auto *ret = s.as_if<ReturnStatement>())
  {
    if(!current.subroutine)
      gap(at, "return outside subroutine");
    result.id(ID_return);
    if(ret->expr)
    {
      const auto *slot = current.subroutine->returnValVar;
      if(!slot)
        gap(at, "return value without function result");
      const auto &type = symbols.lookup_ref(identifiers.at(slot)).type;
      result.add_to_operands(assignment_value(*ret->expr, type));
      current.unwritten_locals.erase(slot);
    }
    check_subroutine_exit(at);
  }
  else if(s.kind == StatementKind::Break)
    result.id(ID_break);
  else if(s.kind == StatementKind::Continue)
    result.id(ID_continue);
  else if(s.kind == StatementKind::Empty)
    result.id(ID_skip);
  else if(const auto *timed = s.as_if<TimedStatement>();
          timed && zero_delay.count(timed))
  {
    // Used to send the whole design to native ("statement Timed").
    widen(at, "zero-delay initial assignment");
    return statement(timed->stmt, interface_scope);
  }
  else
    gap(at, "statement " + std::string(toString(s.kind)));
  result.add_source_location() = location(sources, at);
  return result;
}

// `#0 v = CONST;` statements, from initial blocks made only of such
// statements, run in the inactive region of time 0. They lower as plain
// initial assignments only where no time-0 code can tell the difference:
// each v is a module variable (or its module's output port) without
// declaration initializer, referenced elsewhere only inside edge-only
// processes or read by continuous assigns and always_comb / always_latch /
// always @*. A plain port connection is a continuous alias: the child input
// port v drives, and the parent net v drives as an output port, obey the
// same rules and are never written otherwise. Every other initial block and
// variable initializer reads no variable and calls nothing; and every event
// control in the design is a plain edge of a top-level input port that no
// gate, continuous assign or port actual drives inside the design. A
// primitive terminal or an unconnected child output rejects what it names.
void loweringt::index_zero_delay(const InstanceSymbol &top)
{
  // Symbols a node names: read and written are tracked separately, so a write
  // never hides a read. Names in an assignment target (indices included)
  // count as both.
  struct uset
  {
    bool read = false, written = false;
  };
  using Refs = std::map<const Symbol *, uset>;
  const auto refs = [](const auto &node)
  {
    Refs out;
    const auto target = [&](const Expression &lhs)
    {
      lhs.visit(makeVisitor(
        [&](auto &, const NamedValueExpression &n)
        { out[&n.symbol].read = out[&n.symbol].written = true; },
        [&](auto &, const HierarchicalValueExpression &h)
        { out[&h.symbol].read = out[&h.symbol].written = true; }));
    };
    node.visit(makeVisitor(
      [&](auto &v, const AssignmentExpression &a)
      {
        target(a.left());
        a.right().visit(v);
      },
      [&](auto &v, const UnaryExpression &u)
      {
        using U = UnaryOperator;
        if(
          u.op == U::Preincrement || u.op == U::Postincrement ||
          u.op == U::Predecrement || u.op == U::Postdecrement)
          target(u.operand());
        v.visitDefault(u);
      },
      [&](auto &v, const ProceduralAssignStatement &f)
      {
        target(f.assignment);
        v.visitDefault(f);
      },
      [&](auto &, const NamedValueExpression &n) { out[&n.symbol].read = true; },
      [&](auto &, const HierarchicalValueExpression &h)
      { out[&h.symbol].read = out[&h.symbol].written = true; }));
    return out;
  };
  const auto is_variable = [](const Symbol &x)
  {
    return x.kind == SymbolKind::Variable || x.kind == SymbolKind::Net ||
           x.kind == SymbolKind::Port;
  };
  bool design_ok = true;
  std::set<const Symbol *> rejected;
  std::vector<std::pair<const ProceduralBlockSymbol *,
                        std::vector<const TimedStatement *>>>
    blocks;
  // Child input port symbol -> the connected symbol in the parent.
  std::map<const Symbol *, const Symbol *> connected;
  // Plain port connections, each a continuous alias (IEEE 1800-2017
  // 23.3.3): a parent symbol -> the child input ports it drives, and a child
  // output port -> the parent symbols it drives.
  std::map<const Symbol *, std::vector<const Symbol *>> drives_input,
    drives_parent;
  // Port drivers of each parent symbol, and symbols an edge-only process
  // writes: an alias may have neither a second driver nor such a write.
  std::map<const Symbol *, std::size_t> port_drivers;
  std::set<const Symbol *> edge_written;
  // Symbols with a driver inside the design other than a plain input
  // connection (continuous assign, gate or switch terminal, output or inout
  // actual): never an event origin.
  std::set<const Symbol *> driven;
  const auto edge_only = [](const ProceduralBlockSymbol &p)
  {
    const auto *timed = p.getBody().as_if<TimedStatement>();
    if(!timed)
      return false;
    const auto edge = [](const TimingControl &t)
    {
      const auto *e = t.as_if<SignalEventControl>();
      return e && e->edge != EdgeKind::None;
    };
    if(const auto *list = timed->timing.as_if<EventListControl>())
      return std::all_of(
        list->events.begin(), list->events.end(),
        [&](const TimingControl *t) { return edge(*t); });
    return edge(timed->timing);
  };
  // `#0 v = CONST;` with CONST reading no variable and calling nothing.
  const auto zero_init = [&](const Statement &s) -> const TimedStatement *
  {
    const auto *timed = s.as_if<TimedStatement>();
    const auto *delay = timed ? timed->timing.as_if<DelayControl>() : nullptr;
    if(!delay)
      return nullptr;
    const auto *zero =
      delay->expr.unwrapImplicitConversions().as_if<IntegerLiteral>();
    if(!zero)
      return nullptr;
    const SVInt value = zero->getValue();
    if(value.hasUnknown() || value.getActiveBits() != 0)
      return nullptr;
    const auto *expr = timed->stmt.as_if<ExpressionStatement>();
    const auto *assign =
      expr ? expr->expr.as_if<AssignmentExpression>() : nullptr;
    if(!assign || assign->isCompound() || assign->timingControl)
      return nullptr;
    const auto *target = assign->left().as_if<NamedValueExpression>();
    if(!target || target->symbol.kind != SymbolKind::Variable)
      return nullptr;
    bool constant = true;
    assign->right().visit(makeVisitor(
      [&](auto &, const NamedValueExpression &n)
      {
        constant &= n.symbol.kind == SymbolKind::Parameter ||
                     n.symbol.kind == SymbolKind::EnumValue;
      },
      [&](auto &, const HierarchicalValueExpression &) { constant = false; },
      [&](auto &, const CallExpression &) { constant = false; }));
    return constant ? timed : nullptr;
  };
  // A time-0 one-shot (another initial block, a variable initializer) may
  // only write whole variables with values that read no variable: a plain
  // destination is skipped, any other named variable (an index included),
  // update, force or call rejects.
  const auto constant_only = [&](const auto &node)
  {
    bool ok = true;
    node.visit(makeVisitor(
      [&](auto &v, const AssignmentExpression &a)
      {
        if(a.isCompound() || !a.left().as_if<NamedValueExpression>())
          ok = false;
        a.right().visit(v);
      },
      [&](auto &v, const UnaryExpression &u)
      {
        using U = UnaryOperator;
        if(
          u.op == U::Preincrement || u.op == U::Postincrement ||
          u.op == U::Predecrement || u.op == U::Postdecrement)
          ok = false;
        v.visitDefault(u);
      },
      [&](auto &, const ProceduralAssignStatement &) { ok = false; },
      [&](auto &, const NamedValueExpression &n)
      { ok &= !is_variable(n.symbol); },
      [&](auto &, const HierarchicalValueExpression &) { ok = false; },
      [&](auto &, const CallExpression &) { ok = false; }));
    return ok;
  };
  std::vector<const TimingControl *> events;
  const std::function<void(const TimingControl &)> event =
    [&](const TimingControl &t)
  {
    if(const auto *list = t.as_if<EventListControl>())
      for(const auto *e : list->events)
        event(*e);
    else if(!t.as_if<DelayControl>() && !t.as_if<ImplicitEventControl>())
      events.push_back(&t);
  };
  top.visit(makeVisitor(
    [&](auto &v, const GenerateBlockSymbol &block)
    {
      if(!block.isUninstantiated)
        v.visitDefault(block);
    },
    [&](auto &v, const InstanceSymbol &instance)
    {
      for(const auto *c : instance.getPortConnections())
      {
        const auto *e = c->getExpression();
        const auto *port = c->port.as_if<PortSymbol>();
        const bool in = port && port->direction == ArgumentDirection::In;
        const bool out = port && port->direction == ArgumentDirection::Out;
        if(!e)
        {
          // An unconnected child output has no plain parent actual.
          if(&instance != &top && out && port->internalSymbol)
            rejected.insert(port->internalSymbol);
          continue;
        }
        const Expression *actual = e;
        if(const auto *a = e->as_if<AssignmentExpression>(); a && out)
          actual = &a->left();
        const auto *n =
          actual->unwrapImplicitConversions().as_if<NamedValueExpression>();
        if(n && port && port->internalSymbol && (in || out))
        {
          if(in)
          {
            connected[port->internalSymbol] = &n->symbol;
            drives_input[&n->symbol].push_back(port->internalSymbol);
          }
          else
          {
            drives_parent[port->internalSymbol].push_back(&n->symbol);
            ++port_drivers[&n->symbol];
          }
          continue;
        }
        // Any other connection (an expression, inout, ref, interface)
        // rejects everything it names, and the port itself.
        for(const auto &[x, use] : refs(*e))
        {
          rejected.insert(x);
          if(!in)
            driven.insert(x);
        }
        if(port && port->internalSymbol)
          rejected.insert(port->internalSymbol);
      }
      v.visitDefault(instance);
    },
    [&](auto &v, const PrimitiveInstanceSymbol &primitive)
    {
      // A gate or switch terminal is a further driver or reader.
      for(const auto *e : primitive.getPortConnections())
        if(e)
          for(const auto &[x, use] : refs(*e))
          {
            rejected.insert(x);
            driven.insert(x);
          }
      v.visitDefault(primitive);
    },
    [&](auto &v, const TimedStatement &t)
    {
      event(t.timing);
      v.visitDefault(t);
    },
    [&](auto &v, const ClockingAssertionExpr &c)
    {
      event(c.clocking);
      v.visitDefault(c);
    },
    [&](auto &v, const ClockingEventExpression &c)
    {
      event(c.timingControl);
      v.visitDefault(c);
    },
    [&](auto &v, const ClockingBlockSymbol &c)
    {
      event(c.getEvent());
      v.visitDefault(c);
    },
    [&](auto &v, const CallExpression &call)
    {
      if(!call.isSystemCall())
        for(const auto *arg : call.arguments())
          for(const auto &[x, use] : refs(*arg))
            rejected.insert(x);
      v.visitDefault(call);
    },
    [&](auto &v, const HierarchicalValueExpression &h)
    {
      rejected.insert(&h.symbol);
      v.visitDefault(h);
    },
    [&](auto &, const SubroutineSymbol &sub)
    {
      for(const auto &[x, use] : refs(sub.getBody()))
        rejected.insert(x);
    },
    [&](auto &v, const VariableSymbol &var)
    {
      if(const auto *init = var.getInitializer())
      {
        for(const auto &[x, use] : refs(*init))
          rejected.insert(x);
        design_ok &= constant_only(*init);
      }
      v.visitDefault(var);
    },
    [&](auto &v, const NetSymbol &net)
    {
      // A net initializer is a continuous assignment: reads are allowed.
      if(const auto *init = net.getInitializer())
        for(const auto &[x, use] : refs(*init))
          if(use.written)
            rejected.insert(x);
      v.visitDefault(net);
    },
    [&](auto &v, const ContinuousAssignSymbol &c)
    {
      if(const auto *a = c.getAssignment().as_if<AssignmentExpression>())
        for(const auto &[x, use] : refs(*a))
          if(use.written)
          {
            rejected.insert(x);
            driven.insert(x);
          }
      v.visitDefault(c);
    },
    [&](auto &v, const ProceduralBlockSymbol &p)
    {
      const auto &body = p.getBody();
      const auto kind = p.procedureKind;
      if(kind == ProceduralBlockKind::Initial)
      {
        std::vector<const Statement *> list{&body};
        if(const auto *block = body.as_if<BlockStatement>();
           block && !block->blockSymbol &&
           block->blockKind == StatementBlockKind::Sequential)
        {
          list = {&block->body};
          if(const auto *items = block->body.as_if<StatementList>())
            list.assign(items->list.begin(), items->list.end());
        }
        std::vector<const TimedStatement *> inits;
        for(const auto *statement : list)
          if(const auto *init = zero_init(*statement))
            inits.push_back(init);
        if(!inits.empty() && inits.size() == list.size())
          blocks.emplace_back(&p, std::move(inits));
        else
        {
          for(const auto &[x, use] : refs(body))
            rejected.insert(x);
          design_ok &= constant_only(body);
        }
      }
      else if(
        !p.isFromAssertion &&
        (edge_only(p) && (kind == ProceduralBlockKind::Always ||
                          kind == ProceduralBlockKind::AlwaysFF)))
      {
        // Edge-only processes act on transitions: any use is allowed.
        for(const auto &[x, use] : refs(body))
          if(use.written)
            edge_written.insert(x);
      }
      else if(
        !p.isFromAssertion &&
        (kind == ProceduralBlockKind::AlwaysComb ||
         kind == ProceduralBlockKind::AlwaysLatch ||
         (kind == ProceduralBlockKind::Always &&
          body.as_if<TimedStatement>() &&
          body.as<TimedStatement>().timing.as_if<ImplicitEventControl>())))
      {
        for(const auto &[x, use] : refs(body))
          if(use.written)
            rejected.insert(x);
      }
      else
        for(const auto &[x, use] : refs(body))
          rejected.insert(x);
      v.visitDefault(p);
    }));
  // Slang keeps a default disable only on the compilation, not as a member.
  for(const auto &[scope, condition] : compilation.getDefaultDisableMap())
    if(condition)
      for(const auto &[x, use] : refs(*condition))
        rejected.insert(x);
  // Every event control: a plain edge of a top-level input port.
  const auto top_input = [&](const Symbol *x)
  {
    for(std::size_t depth = 0; x && depth < 64; ++depth)
    {
      // No hop may be driven inside the design (a coerced input port).
      if(driven.count(x) || port_drivers.count(x))
        return false;
      for(const auto *port : top.body.getPortList())
        if(const auto *p = port->as_if<PortSymbol>();
           p && p->internalSymbol == x && p->direction == ArgumentDirection::In)
          return true;
      const auto it = connected.find(x);
      x = it == connected.end() ? nullptr : it->second;
    }
    return false;
  };
  for(const auto *t : events)
  {
    const auto *e = t->as_if<SignalEventControl>();
    const auto *n = e ? e->expr.unwrapImplicitConversions()
                          .as_if<NamedValueExpression>()
                      : nullptr;
    design_ok &= e && !e->iffCondition &&
                 (e->edge == EdgeKind::PosEdge ||
                  e->edge == EdgeKind::NegEdge) &&
                 n && top_input(&n->symbol);
  }
  if(!design_ok)
    return;
  // An input, inout or ref port: driven from outside its module.
  const auto external = [](const Symbol &a)
  {
    const auto *scope = a.getParentScope();
    const auto *body =
      scope ? scope->asSymbol().as_if<InstanceBodySymbol>() : nullptr;
    if(body)
      for(const auto *q : body->getPortList())
        if(const auto *port = q->as_if<PortSymbol>();
           port && port->internalSymbol == &a &&
           port->direction != ArgumentDirection::Out)
          return true;
    return false;
  };
  // Each v is written by one `#0` statement in the whole design.
  std::map<const Symbol *, std::size_t> writes;
  for(const auto &[block, inits] : blocks)
    for(const auto *timed : inits)
      ++writes[&timed->stmt.as<ExpressionStatement>()
                  .expr.as<AssignmentExpression>()
                  .left()
                  .as<NamedValueExpression>()
                  .symbol];
  for(const auto &[block, inits] : blocks)
  {
    bool ok = true;
    for(const auto *timed : inits)
    {
      const auto &x = timed->stmt.as<ExpressionStatement>()
                        .expr.as<AssignmentExpression>()
                        .left()
                        .as<NamedValueExpression>()
                        .symbol;
      const auto *scope = x.getParentScope();
      const auto *body =
        scope ? scope->asSymbol().as_if<InstanceBodySymbol>() : nullptr;
      // v itself may be an output port (not input, inout or ref).
      ok &= body &&
            body->getDefinition().definitionKind == DefinitionKind::Module &&
            !external(x) && writes[&x] == 1 && !port_drivers.count(&x) &&
            !x.as<VariableSymbol>().getInitializer();
      // The alias closure through plain port connections: every symbol in it
      // obeys the same rules as v (no write but v's own #0, no initializer).
      std::set<const Symbol *> seen{&x};
      std::vector<const Symbol *> work{&x};
      while(!work.empty())
      {
        const auto *a = work.back();
        work.pop_back();
        ok &= !rejected.count(a);
        if(a != &x)
        {
          const auto *var = a->as_if<VariableSymbol>();
          const auto *net = a->as_if<NetSymbol>();
          ok &= (var && !var->getInitializer()) ||
                (net && !net->getInitializer());
          // Exactly one driver: the port connection that made it an alias.
          ok &= !writes.count(a) && !edge_written.count(a) &&
                port_drivers[a] + external(*a) == 1;
        }
        for(const auto *next : drives_input[a])
          if(seen.insert(next).second)
            work.push_back(next);
        for(const auto *next : drives_parent[a])
          if(seen.insert(next).second)
            work.push_back(next);
      }
    }
    if(ok)
      zero_delay.insert(inits.begin(), inits.end());
  }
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

namespace
{
const Symbol *edge_signal(const TimingControl &timing)
{
  const auto *event = timing.as_if<SignalEventControl>();
  if(
    !event || event->iffCondition || event->edge == EdgeKind::None ||
    event->edge == EdgeKind::BothEdges ||
    event->expr.kind != ExpressionKind::NamedValue ||
    event->expr.type->getBitWidth() != 1)
    return nullptr;
  const auto *signal = event->expr.getSymbolReference();
  return signal && signal->kind != SymbolKind::Parameter ? signal : nullptr;
}

// The signal a reset test reads: `r` (active high), or `!r`, `~r`, `r == 0`
// (active low).
const Symbol *reset_test(const Expression &e, bool active_high)
{
  if(active_high)
    return e.kind == ExpressionKind::NamedValue ? e.getSymbolReference()
                                                : nullptr;
  if(const auto *u = e.as_if<UnaryExpression>();
     u && (u->op == UnaryOperator::LogicalNot ||
           u->op == UnaryOperator::BitwiseNot))
    return reset_test(u->operand(), true);
  if(const auto *b = e.as_if<BinaryExpression>();
     b && b->op == BinaryOperator::Equality)
  {
    // `r == 0` or `r == 1'b0`: a known zero literal, both sides compared
    // after implicit widening only (an explicit cast is not a reset test).
    const auto *zero =
      b->right().unwrapImplicitConversions().as_if<IntegerLiteral>();
    if(!zero)
      return nullptr;
    const SVInt value = zero->getValue();
    if(value.hasUnknown() || value.getActiveBits() != 0)
      return nullptr;
    return reset_test(b->left().unwrapImplicitConversions(), true);
  }
  return nullptr;
}

// A signal declared by an input port of its module, without an expression.
bool direct_input(const Symbol &signal)
{
  const auto *scope = signal.getParentScope();
  const auto *body =
    scope ? scope->asSymbol().as_if<InstanceBodySymbol>() : nullptr;
  if(body)
    for(const auto *p : body->getPortList())
      if(const auto *port = p->as_if<PortSymbol>();
         port && port->internalSymbol == &signal &&
         port->direction == ArgumentDirection::In && !port->getInternalExpr())
        return true;
  return false;
}
} // namespace

// An edge-triggered process with an asynchronous reset: exactly two plain
// edges, the reset being the direct input that the leading if tests with the
// edge's polarity, the other a posedge clock. The body is lowered unchanged
// under both edge terms, as native's RTL builder does.
std::optional<loweringt::async_resett>
loweringt::async_reset(const TimedStatement &timed)
{
  const auto *list = timed.timing.as_if<EventListControl>();
  if(!list || list->events.size() != 2)
    return {};
  const Statement *first = &timed.stmt;
  while(const auto *block = first->as_if<BlockStatement>())
  {
    first = &block->body;
    if(const auto *items = first->as_if<StatementList>())
    {
      if(items->list.empty())
        return {};
      first = items->list.front();
    }
  }
  const auto *test = first->as_if<ConditionalStatement>();
  if(!test || test->conditions.size() != 1 || test->conditions[0].pattern)
    return {};
  for(std::size_t r = 0; r < 2; ++r)
  {
    const auto *reset = list->events[r]->as_if<SignalEventControl>();
    const auto *clock = list->events[1 - r]->as_if<SignalEventControl>();
    if(!reset || !clock)
      return {};
    const auto *rst = edge_signal(*reset), *clk = edge_signal(*clock);
    if(!rst || !clk || rst == clk || clock->edge != EdgeKind::PosEdge)
      continue;
    if(
      reset_test(*test->conditions[0].expr, reset->edge == EdgeKind::PosEdge) !=
      rst)
      continue;
    if(direct_input(*rst))
      return async_resett{clk, rst};
    return {};
  }
  return {};
}

bool loweringt::reset_domain(const Symbol *clock) const
{
  const auto it = process_clocks.find(current.module);
  if(it == process_clocks.end())
    return false;
  const auto &d = it->second;
  return d.reset_clock && d.reset_only &&
         (!d.plain || d.plain == d.reset_clock) &&
         (!clock || clock == d.reset_clock);
}

// The same-tick body after following named properties, their clocks and
// their disables: a state predicate or an overlapped implication between two,
// on the given clock. Each disable condition is collected for the caller.
bool loweringt::same_tick(
  const AssertionExpr &body,
  const Symbol *clock,
  std::vector<const Expression *> &disables) const
{
  const AssertionExpr *e = &body;
  for(;;)
  {
    if(const auto *timed = e->as_if<ClockingAssertionExpr>())
    {
      if(process_edge(timed->clocking) != clock)
        return false;
      e = &timed->expr;
      continue;
    }
    if(const auto *guard = e->as_if<DisableIffAssertionExpr>())
    {
      disables.push_back(&guard->condition);
      e = &guard->expr;
      continue;
    }
    const auto *s = e->as_if<SimpleAssertionExpr>();
    const auto *call =
      s && !s->repetition ? s->expr.as_if<AssertionInstanceExpression>()
                          : nullptr;
    if(!call)
      break;
    if(!call->localVars.empty() || !call->arguments.empty())
      return false;
    e = &call->body;
  }
  if(state_predicate(*e))
    return true;
  const auto *b = e->as_if<BinaryAssertionExpr>();
  return b && b->op == BinaryAssertionOperator::OverlappedImplication &&
         state_predicate(b->left) && state_predicate(b->right);
}

const Symbol *loweringt::process_edge(const TimingControl &timing)
{
  const auto *event = timing.as_if<SignalEventControl>();
  if(
    event && event->edge == EdgeKind::PosEdge && !event->iffCondition &&
    event->expr.kind == ExpressionKind::NamedValue &&
    event->expr.type->getBitWidth() == 1)
    return event->expr.getSymbolReference();
  return nullptr;
}

const Symbol *
loweringt::clocking_block(const ClockingBlockSymbol &block, bool implicit)
{
  const auto *node = block.getSyntax();
  const auto *decl =
    node ? node->as_if<syntax::ClockingDeclarationSyntax>() : nullptr;
  if(
    !flat_scope || !decl || !decl->items.empty() ||
    decl->globalOrDefault.kind == parsing::TokenKind::GlobalKeyword ||
    !decl->parent ||
    decl->parent->kind != syntax::SyntaxKind::ModuleDeclaration ||
    block.getParentScope() != flat_scope)
    gap(block.location, "unsupported clocking block");
  if(
    (implicit ||
     (strict && compilation.getDefaultClocking(*flat_scope) == &block)) &&
    decl->globalOrDefault.kind != parsing::TokenKind::DefaultKeyword)
    gap(block.location, "default clocking reference");
  return posedge(block.getEvent()).expr.getSymbolReference();
}

const Symbol *loweringt::assertion_clock(const TimingControl &timing)
{
  if(const auto *event = timing.as_if<SignalEventControl>();
     event && event->edge == EdgeKind::None && !event->iffCondition)
  {
    const auto *ref = event->expr.getSymbolReference();
    if(ref && ref->kind == SymbolKind::ClockingBlock)
      return clocking_block(ref->as<ClockingBlockSymbol>(), false);
  }
  return posedge(timing).expr.getSymbolReference();
}

const ConcurrentAssertionStatement *
module_assertion(const ProceduralBlockSymbol &p)
{
  if(!p.isFromAssertion)
    return nullptr;
  const auto &body = p.getBody();
  const auto *block = body.as_if<BlockStatement>();
  return (block ? block->body : body).as_if<ConcurrentAssertionStatement>();
}

bool loweringt::shared_clock(const Symbol *clock) const
{
  auto source = input_origins.find(clock);
  if(source == input_origins.end())
    return false;
  const auto matches = [&](const Symbol *signal)
  {
    auto edge = input_origins.find(signal);
    return edge != input_origins.end() && edge->second == source->second;
  };
  for(const auto &[module, domain] : process_clocks)
    if(domain.mixed || !matches(domain.signal))
      return false;
  return std::all_of(assertion_clocks.begin(), assertion_clocks.end(), matches);
}

exprt loweringt::disable_condition(const Expression &e, bool bound_input) const
{
  // The RTL builder evaluates disable and the property in the same state.
  // A register written in the NBA region can change before disable is tested.
  e.visit(makeVisitor(
    [&](auto &, const NamedValueExpression &ref)
    {
      if(ref.symbol.kind == SymbolKind::Parameter)
        return;
      auto it = identifiers.find(&ref.symbol);
      if(
        (!current.top && !bound_input) ||
        (bound_input && !input_origins.count(&ref.symbol)) ||
        it == identifiers.end() || !symbols.lookup_ref(it->second).is_input ||
        symbols.lookup_ref(it->second).is_output)
        gap(ref.sourceRange.start(), "state-dependent disable iff");
    },
    [&](auto &, const HierarchicalValueExpression &ref)
    { gap(ref.sourceRange.start(), "hierarchical disable iff"); },
    [&](auto &visitor, const CallExpression &expr)
    {
      if(!expr.isSystemCall())
        gap(expr.sourceRange.start(), "call in disable iff");
      visitor.visitDefault(expr);
    }));
  return boolean(expression(e));
}

// Slang keeps evaluated bounds, but ##n and ##[n:n] have different native
// records. Recover the written constant's type and spelling independently.
constant_exprt loweringt::delay_bound(
  const syntax::ExpressionSyntax &syntax,
  uint32_t ticks) const
{
  using K = syntax::SyntaxKind;
  const auto at = syntax.sourceRange().start();
  if(const auto *parens = syntax.as_if<syntax::ParenthesizedExpressionSyntax>())
    return delay_bound(*parens->expression, ticks);
  exprt value;
  if(syntax.kind == K::IntegerLiteralExpression)
  {
    const std::string text{syntax.getFirstToken().rawText()};
    value = convert_integral_literal(text);
    value.set("#verilog_value", text);
  }
  else if(syntax.kind == K::IdentifierName)
  {
    const auto *param = current.scope->find(syntax.getFirstToken().valueText());
    auto it = identifiers.find(param);
    if(
      !param || param->kind != SymbolKind::Parameter || it == identifiers.end())
      gap(at, "delay parameter");
    value = symbols.lookup_ref(it->second).value;
  }
  else if(
    syntax.kind == K::AddExpression || syntax.kind == K::SubtractExpression ||
    syntax.kind == K::MultiplyExpression)
  {
    // Use the elaborated result for arithmetic on signed integer constants.
    // Propagate the left operand's integer annotation as native folding does.
    const auto &bin = syntax.as<syntax::BinaryExpressionSyntax>();
    auto operand_type = [&](const syntax::ExpressionSyntax &operand) -> typet
    {
      if(operand.kind == K::IntegerLiteralExpression)
        return convert_integral_literal(
                 std::string(operand.getFirstToken().rawText()))
          .type();
      if(operand.kind == K::IdentifierName)
      {
        auto it = identifiers.find(
          current.scope->find(operand.getFirstToken().valueText()));
        if(it != identifiers.end() && symbols.lookup_ref(it->second).is_macro)
          return symbols.lookup_ref(it->second).type;
      }
      gap(at, "delay arithmetic operand");
    };
    const auto type = operand_type(*bin.left);
    if(
      type.id() != ID_signedbv || to_signedbv_type(type).get_width() != 32 ||
      operand_type(*bin.right) != type)
      gap(at, "delay arithmetic type");
    value = from_integer(ticks, type);
  }
  else
    gap(at, "delay expression");
  if(!value.is_constant() || numeric_cast<mp_integer>(value) != ticks)
    gap(at, "delay constant conversion");
  value.add_source_location() = location(sources, at);
  return to_constant_expr(value);
}

// Slang normalizes [*n] and [*n:n] to the same range. Keep the original
// selector so the typed module still distinguishes the two spellings.
exprt loweringt::repeat_sequence(
  const SequenceRepetition &rep,
  const syntax::SyntaxNode *node,
  exprt operand,
  SourceLocation at) const
{
  const syntax::SequenceRepetitionSyntax *written = nullptr;
  for(; node && !written; node = node->parent)
  {
    if(const auto *s = node->as_if<syntax::SimpleSequenceExprSyntax>())
      written = s->repetition;
    else if(
      const auto *p = node->as_if<syntax::ParenthesizedSequenceExprSyntax>())
      written = p->repetition;
  }
  const auto &range = rep.range;
  if(!range.max || !written || !written->selector || *range.max < range.min)
    gap(at, "unbounded or invalid repetition");

  // The native star keeps the written bounds. It does not fold arbitrary
  // expressions before expanding them into copies of the operand.
  auto count = [&](const syntax::ExpressionSyntax &expr, uint32_t n)
  {
    if(expr.kind != syntax::SyntaxKind::IntegerLiteralExpression)
      gap(at, "nonliteral repetition count");
    return delay_bound(expr, n);
  };
  if(rep.kind != SequenceRepetition::Consecutive)
  {
    if(
      !written->selector->as_if<syntax::BitSelectSyntax>() || !range.min ||
      range.min != *range.max || operand.type().id() != ID_bool)
      gap(at, "nonconsecutive repetition count or operand");
    auto n = from_integer(range.min, integer_typet{});
    if(rep.kind == SequenceRepetition::GoTo)
      return sva_sequence_goto_repetition_exprt{
        std::move(operand), std::move(n)};
    return sva_sequence_non_consecutive_repetition_exprt{
      std::move(operand), std::move(n)};
  }
  if(const auto *single = written->selector->as_if<syntax::BitSelectSyntax>())
    return sva_sequence_repetition_star_exprt{
      std::move(operand), count(*single->expr, range.min)};
  const auto *bounds = written->selector->as_if<syntax::RangeSelectSyntax>();
  if(!bounds || *range.max == 0)
    gap(at, "invalid or all-empty repetition range");
  return sva_sequence_repetition_star_exprt{
    std::move(operand),
    count(*bounds->left, range.min),
    count(*bounds->right, *range.max)};
}

// The shared rewriter cannot safely handle empty matches in these
// contexts. Bound both copied operands and the number of ways the
// sequence matcher can combine alternatives before handing it the tree.
void loweringt::check_sequence(const exprt &property, SourceLocation at) const
{
  constexpr std::size_t limit = 4096;
  const auto excessive = [&]()
  { gap(at, "repetition expansion exceeds 4096 terms"); };
  const auto product = [&](std::size_t a, std::size_t b)
  {
    if(b && a > limit / b)
      excessive();
    return a * b;
  };
  struct sizet
  {
    std::size_t terms = 0;
    std::size_t matches = 1;
    bool has_empty = false;
    std::size_t span = 0;
  };
  const auto visit = [&](auto &&self, const exprt &e) -> sizet
  {
    if(e.id() == ID_sva_sequence_property_instance)
      return self(
        self, to_sva_sequence_property_instance_expr(e).declaration().cond());
    if(e.id() == ID_sva_case)
    {
      // Case items live in an untyped list, outside the ordinary operand walk.
      sizet total{0, 0, false, 0};
      for(const auto &item : to_sva_case_expr(e).case_items())
      {
        const auto arm = self(self, item.result());
        total.terms += std::max<std::size_t>(1, arm.terms);
        total.matches += arm.matches;
        total.has_empty |= arm.has_empty;
        total.span = std::max(total.span, arm.span);
        if(total.terms > limit || total.matches > limit)
          excessive();
      }
      return total;
    }
    if(e.id() == ID_sva_boolean)
      return {1, 1, false, 1};
    if(
      e.id() == ID_sva_sequence_goto_repetition ||
      e.id() == ID_sva_sequence_non_consecutive_repetition)
    {
      const auto count = numeric_cast_v<std::size_t>(
        to_sva_sequence_repetition_expr(e).repetitions());
      if(count > limit)
        excessive();
      // Iteration may inspect every remaining tick. Do not multiply
      // these histories by another set of possible match points.
      return {count, limit, false, limit};
    }
    if(e.id() == ID_sva_sequence_repetition_star)
    {
      const auto &rep = to_sva_sequence_repetition_star_expr(e);
      const auto lo = numeric_cast_v<std::size_t>(
        rep.is_range() ? rep.from() : rep.repetitions());
      const auto hi =
        rep.is_range() ? numeric_cast_v<std::size_t>(rep.to()) : lo;
      if(hi > limit)
        excessive();
      const auto child = self(self, rep.op());
      if(child.has_empty)
        gap(at, "repeated sequence with empty match");
      // Sum n copies and m^n match paths for each allowed length n.
      sizet result{0, 0, lo == 0, std::min(limit + 1, hi * child.span)};
      std::size_t paths = 1;
      for(std::size_t n = 0; n <= hi; ++n)
      {
        if(n)
          paths = product(paths, child.matches);
        if(n >= lo)
        {
          result.terms += n ? product(n, child.terms) : 1;
          result.matches += paths;
          if(result.terms > limit || result.matches > limit)
            excessive();
        }
      }
      return result;
    }
    sizet result;
    const bool choice = e.id() == ID_sva_or;
    if(choice)
      result.matches = 0;
    for(const auto &op : e.operands())
      if(
        op.type().id() == ID_verilog_sva_sequence ||
        op.type().id() == ID_verilog_sva_property)
      {
        const auto child = self(self, op);
        result.has_empty |= child.has_empty;
        result.terms += child.terms;
        result.span = e.id() == ID_sva_cycle_delay
                        ? result.span + child.span
                        : std::max(result.span, child.span);
        result.matches = choice ? result.matches + child.matches
                                : product(result.matches, child.matches);
        if(result.terms > limit || result.matches > limit)
          excessive();
      }
    if(e.id() == ID_sva_cycle_delay)
    {
      const auto &delay = to_sva_cycle_delay_expr(e);
      const auto lo = numeric_cast_v<std::size_t>(delay.from());
      auto hi = lo;
      if(delay.is_range())
      {
        if(result.has_empty)
          gap(at, "empty sequence in ranged delay");
        hi = numeric_cast_v<std::size_t>(delay.to());
        result.matches = product(result.matches, hi - lo + 1);
      }
      result.span += hi;
      if(delay.lhs().is_not_nil() && result.span)
        --result.span;
      result.span = std::min(result.span, limit + 1);
    }
    if(e.id() == ID_sva_sequence_within)
    {
      // Each endpoint of the containing sequence permits a fresh start
      // of the inner sequence at every tick through that endpoint.
      result.matches =
        product(result.matches, std::max<std::size_t>(1, result.span));
    }
    if(e.id() == ID_sva_sequence_first_match && result.has_empty)
      gap(at, "empty sequence in first_match");
    return result;
  };
  visit(visit, property);
}

exprt loweringt::assertion_expr(
  const AssertionExpr &a,
  AssertionKind kind,
  bool sequence) const
{
  const auto at = a.syntax ? a.syntax->sourceRange().start() : SourceLocation{};
  const auto finish = [&](exprt value) -> exprt
  {
    if(sequence)
      return value;
    return sva_sequence_property_exprt{std::move(value)};
  };
  if(!sequence)
    if(auto value = temporal_property(a, kind, at))
      return std::move(*value);
  if(const auto *simple = a.as_if<SimpleAssertionExpr>())
  {
    if(const auto *call = simple->expr.as_if<AssertionInstanceExpression>())
    {
      if(simple->repetition)
        gap(at, "repeated named sequence");
      return named_call(*call, kind, sequence);
    }
    auto value = boolean(expression(simple->expr));
    if(!simple->repetition)
    {
      if(!sequence)
        return value;
      return sva_boolean_exprt{std::move(value), verilog_sva_sequence_typet{}};
    }
    if(simple->repetition->kind == SequenceRepetition::Consecutive)
      value = sva_boolean_exprt{std::move(value), verilog_sva_sequence_typet{}};
    return finish(repeat_sequence(
      *simple->repetition,
      simple->expr.unwrapImplicitConversions().syntax,
      std::move(value),
      at));
  }
  if(const auto *group = a.as_if<SequenceWithMatchExpr>())
  {
    if(!group->matchItems.empty() && !group->repetition)
      return finish(match_items(
        assertion_expr(group->expr, kind, true), group->matchItems, at));
    if(
      !group->matchItems.empty() || !group->repetition ||
      group->repetition->kind != SequenceRepetition::Consecutive ||
      !group->expr.syntax)
      gap(at, "sequence match items or repetition");
    return finish(repeat_sequence(
      *group->repetition,
      group->expr.syntax->parent,
      assertion_expr(group->expr, kind, true),
      at));
  }
  if(const auto *first = a.as_if<FirstMatchAssertionExpr>())
  {
    auto matched = node(
      ID_sva_sequence_first_match,
      verilog_sva_sequence_typet{},
      {assertion_expr(first->seq, kind, true), nil_exprt{}});
    return finish(match_items(std::move(matched), first->matchItems, at));
  }
  if(const auto *sw = a.as_if<StrongWeakAssertionExpr>(); sw && !sequence)
  {
    auto s = assertion_expr(sw->expr, kind, true);
    if(sw->strength == StrongWeakAssertionExpr::Strong)
      return sva_strong_exprt{ID_sva_strong, std::move(s)};
    return sva_weak_exprt{ID_sva_weak, std::move(s)};
  }

  if(const auto *concat = a.as_if<SequenceConcatExpr>())
  {
    exprt lhs = nil_exprt{};
    for(const auto &element : concat->elements)
    {
      auto rhs = assertion_expr(*element.sequence, kind, true);
      const auto start = element.delayRange.start();
      if(!start)
      {
        if(lhs.is_not_nil())
          gap(at, "missing sequence delay");
        lhs = std::move(rhs);
        continue;
      }

      const auto &range = element.delay;
      auto it = delays.find(start);
      if(!range.max || *range.max < range.min || it == delays.end())
        gap(start, "unbounded or invalid sequence delay");
      const auto &written = *it->second;
      if(written.delayVal)
        lhs = sva_cycle_delay_exprt{
          std::move(lhs),
          delay_bound(*written.delayVal, range.min),
          std::move(rhs)};
      else if(
        const auto *bounds = written.range->as_if<syntax::RangeSelectSyntax>())
        lhs = sva_cycle_delay_exprt{
          std::move(lhs),
          delay_bound(*bounds->left, range.min),
          delay_bound(*bounds->right, *range.max),
          std::move(rhs)};
      else
        gap(start, "cycle delay selector");
      lhs.add_source_location() = location(sources, start);
    }
    if(lhs.id() != ID_sva_cycle_delay)
      gap(at, "missing delayed sequence");
    return finish(std::move(lhs));
  }

  if(const auto *binary = a.as_if<BinaryAssertionExpr>())
  {
    using B = BinaryAssertionOperator;
    if(
      binary->op == B::And || binary->op == B::Or ||
      binary->op == B::Intersect || binary->op == B::Within ||
      binary->op == B::Throughout)
    {
      // Property-level and/or are not sequence composition. Require a
      // sequence on each side, except for the Boolean guard of throughout.
      const bool throughout = binary->op == B::Throughout;
      auto lhs = assertion_expr(binary->left, kind, !throughout);
      if(throughout && lhs.type().id() != ID_bool)
        gap(at, "non-Boolean throughout guard");
      auto rhs = assertion_expr(binary->right, kind, true);
      const auto id = binary->op == B::And         ? ID_sva_and
                      : binary->op == B::Or        ? ID_sva_or
                      : binary->op == B::Intersect ? ID_sva_sequence_intersect
                      : binary->op == B::Within    ? ID_sva_sequence_within
                                                   : ID_sva_sequence_throughout;
      return finish(node(
        id, verilog_sva_sequence_typet{}, {std::move(lhs), std::move(rhs)}));
    }
    if(sequence)
      gap(at, "sequence operand required");
    // The shared followed-by evaluator can refute a still-pending alternative.
    if(
      binary->op == B::OverlappedFollowedBy ||
      binary->op == B::NonOverlappedFollowedBy)
      gap(at, "followed-by");
    if(
      binary->op == B::OverlappedImplication ||
      binary->op == B::NonOverlappedImplication)
    {
      auto lhs = assertion_expr(binary->left, kind, true);
      auto rhs = assertion_expr(binary->right, kind, false);
      if(binary->op == B::OverlappedImplication)
        return sva_overlapped_implication_exprt{std::move(lhs), std::move(rhs)};
      return sva_non_overlapped_implication_exprt{
        std::move(lhs), std::move(rhs)};
    }
  }
  gap(at, "property " + std::string(toString(kind)));
}

exprt loweringt::property_condition(
  const ConcurrentAssertionStatement &a,
  bool module_level)
{
  const auto at = a.sourceRange.start();
  const auto *timing = a.propertySpec.as_if<ClockingAssertionExpr>();
  const auto &spec = timing ? timing->expr : a.propertySpec;
  const auto *disable = spec.as_if<DisableIffAssertionExpr>();
  const auto *fallback = compilation.getDefaultDisable(*current.scope);
  const bool inherited = fallback && !disable && !declared_disable(spec);
  if(inherited)
  {
    auto rejected = current.invalid_defaults.find(fallback);
    if(rejected != current.invalid_defaults.end())
      throw rejected->second;
  }
  const auto &body = disable ? disable->expr : spec;
  const auto kind = a.assertionKind;
  const auto *event =
    timing ? timing->clocking.as_if<SignalEventControl>() : nullptr;
  const bool named_clock = event && event->edge == EdgeKind::None;
  const bool flat = module_level && timing && !named_clock &&
                    current.scope == flat_scope && !disable && !fallback;
  // A procedural guard becomes an implication in the RTL builder. A
  // disabled check would therefore satisfy a cover without a match.
  if(
    kind == AssertionKind::CoverSequence ||
    (kind == AssertionKind::CoverProperty && !flat))
    gap(at, "property " + std::string(toString(kind)));

  bool check_domain = named_clock || disable || fallback;
  bool sampled = false;
  const Symbol *clock = current.process_clock;
  if(timing)
  {
    if(!module_level)
      gap(at, "procedural clocking event");
    clock = assertion_clock(timing->clocking);
  }
  else if(!clock)
  {
    if(const auto *block = compilation.getDefaultClocking(*current.scope))
    {
      clock = clocking_block(block->as<ClockingBlockSymbol>(), true);
      check_domain = true;
    }
  }
  if(
    fallback && !disable &&
    (current.scope->asSymbol().kind == SymbolKind::GenerateBlock ||
     current.generate_region))
  {
    auto parent = current.scope->asSymbol().getParentScope();
    if(
      current.generate_region ||
      (parent && compilation.getDefaultDisable(*parent) == fallback))
      gap(at, "inherited generate disable iff");
  }
  const bool bound_input = !flat_scope && module_level && disable && timing &&
                           !fallback && state_predicate(body) &&
                           shared_clock(clock);
  if(
    !flat_scope && !process_clocks.empty() && (disable || fallback) &&
    !bound_input)
    gap(at, "disable iff across instance clocks");

  const auto *simple = body.as_if<SimpleAssertionExpr>();
  // In a multi-module design a clocked temporal property without any disable
  // iff takes the flat path's terms when every sampling event in it is the
  // recorded shared clock and every four-state operand is an undriven
  // top-level input port (free in both front ends), combined only through
  // allow-listed operators that cannot synthesize X from two-valued inputs.
  // Every unlisted node keeps E104's per-node four-state type veto.
  const auto widened = [&]
  {
    if(
      flat_scope || !clock || !module_level || disable || fallback ||
      (kind != AssertionKind::Assert && kind != AssertionKind::Assume) ||
      !shared_clock(clock))
      return false;
    bool ok = true;
    const auto folded_int = [&](const Expression &e) -> std::optional<int64_t>
    {
      EvalContext context(current.scope->asSymbol());
      const auto value = e.eval(context);
      if(!value.isInteger() || value.integer().hasUnknown())
        return {};
      const auto result = value.integer().as<int64_t>();
      if(!result || (!value.integer().isSigned() && *result < 0))
        return {};
      return result;
    };
    const auto event = [&](const TimingControl &t)
    {
      const auto *s = process_edge(t);
      ok &= s && assertion_clocks.count(s) != 0;
    };
    auto check = makeVisitor(
      [&](auto &v, const ClockingAssertionExpr &c)
      {
        event(c.clocking);
        c.expr.visit(v);
      },
      [&](auto &, const ClockingEventExpression &e) { event(e.timingControl); },
      // A declared disable keeps the property on the existing named rule.
      [&](auto &, const DisableIffAssertionExpr &) { ok = false; },
      // Backstop: every unlisted expression node keeps E104's type veto.
      [&]<typename T>(auto &v, const T &e)
        requires std::is_base_of_v<Expression, T>
      {
        ok &= !e.type->isFourState();
        v.visitDefault(e);
      },
      // Four-state symbols are admitted only for undriven top-level input
      // ports; child ports, variables, outputs, inouts and nets stay vetoed.
      [&](auto &, const NamedValueExpression &e)
      { ok &= !e.type->isFourState() || top_inputs.count(&e.symbol) != 0; },
      // Hierarchical and other symbol references stay on the old rules.
      [&](auto &, const HierarchicalValueExpression &) { ok = false; },
      [&](auto &, const ArbitrarySymbolExpression &) { ok = false; },
      [&](auto &, const IntegerLiteral &l)
      { ok &= !l.getValue().hasUnknown(); },
      [&](auto &, const UnbasedUnsizedIntegerLiteral &l)
      { ok &= !l.getLiteralValue().isUnknown(); },
      [&](auto &v, const UnaryExpression &u)
      {
        using U = UnaryOperator;
        switch(u.op)
        {
        case U::Plus:
        case U::Minus:
        case U::BitwiseNot:
        case U::BitwiseAnd:
        case U::BitwiseOr:
        case U::BitwiseXor:
        case U::BitwiseNand:
        case U::BitwiseNor:
        case U::BitwiseXnor:
        case U::LogicalNot:
          break;
        default:
          ok = false;
          break;
        }
        u.operand().visit(v);
      },
      [&](auto &v, const BinaryExpression &b)
      {
        using B = BinaryOperator;
        switch(b.op)
        {
        case B::Add:
        case B::Subtract:
        case B::Multiply:
        case B::BinaryAnd:
        case B::BinaryOr:
        case B::BinaryXor:
        case B::BinaryXnor:
        case B::LogicalAnd:
        case B::LogicalOr:
        case B::LogicalImplication:
        case B::LogicalEquivalence:
        case B::Equality:
        case B::Inequality:
        case B::LessThan:
        case B::LessThanEqual:
        case B::GreaterThan:
        case B::GreaterThanEqual:
        case B::LogicalShiftLeft:
        case B::LogicalShiftRight:
        case B::ArithmeticShiftLeft:
        case B::ArithmeticShiftRight:
          break;
        default:
          // Divide, Mod, Power, case/wildcard equalities stay rejected.
          ok = false;
          break;
        }
        b.left().visit(v);
        b.right().visit(v);
      },
      [&](auto &v, const ConversionExpression &c)
      {
        // Integral conversions (including logic'(x)) follow their operand.
        ok &= c.type->isIntegral();
        c.operand().visit(v);
      },
      [&](auto &v, const ConcatenationExpression &c)
      {
        for(const auto *op : c.operands())
          op->visit(v);
      },
      [&](auto &v, const ReplicationExpression &r)
      {
        const auto count = folded_int(r.count());
        ok &= count && *count > 0;
        r.count().visit(v);
        r.concat().visit(v);
      },
      [&](auto &v, const ConditionalExpression &c)
      {
        ok &= c.conditions.size() == 1 && !c.conditions.front().pattern;
        v.visitDefault(c);
      },
      [&](auto &v, const ElementSelectExpression &s)
      {
        if(s.type->isFourState())
        {
          const auto idx = folded_int(s.selector());
          const bool vec = s.value().type->isPackedArray() ||
                           s.value().type->isPredefinedInteger();
          if(!vec || !idx)
            ok = false;
          else
          {
            const auto range = s.value().type->getFixedRange();
            ok &= *idx >= range.lower() && *idx <= range.upper();
          }
        }
        s.value().visit(v);
        s.selector().visit(v);
      },
      [&](auto &v, const RangeSelectExpression &s)
      {
        if(s.type->isFourState())
        {
          const auto left = folded_int(s.left());
          const auto right = folded_int(s.right());
          const bool vec = s.value().type->isPackedArray() ||
                           s.value().type->isPredefinedInteger();
          if(!vec || !left || !right)
            ok = false;
          else
          {
            const auto range = s.value().type->getFixedRange();
            const auto in_bounds = [&](int64_t pt)
            { return pt >= range.lower() && pt <= range.upper(); };
            if(s.getSelectionKind() == RangeSelectionKind::Simple)
              ok &= in_bounds(*left) && in_bounds(*right);
            else
            {
              const bool up =
                s.getSelectionKind() == RangeSelectionKind::IndexedUp;
              ok &= *right > 0 && in_bounds(*left) &&
                    *right - 1 <=
                      (up ? range.upper() - *left : *left - range.lower());
            }
          }
        }
        s.value().visit(v);
        s.left().visit(v);
        s.right().visit(v);
      },
      [&](auto &v, const AssignmentExpression &a)
      {
        ok &= !a.isCompound() && !a.isNonBlocking();
        a.left().visit(v);
        a.right().visit(v);
      },
      [&](auto &v, const CallExpression &c)
      {
        // X-observing system functions ($isunknown, $countbits, $countones,
        // etc.) must stay rejected on the multi-module route even if a later
        // change admits non-sampled system calls in expression().
        const auto name =
          c.isSystemCall() ? c.getSubroutineName() : std::string_view{};
        const bool x_observing = name == "$isunknown" || name == "$countbits" ||
                                 name == "$countones" || name == "$onehot" ||
                                 name == "$onehot0";
        if(!c.isSystemCall() || x_observing)
        {
          ok = false;
          return;
        }
        const bool sampled_fn = name == "$past" || name == "$rose" ||
                                name == "$fell" || name == "$stable" ||
                                name == "$changed";
        if(sampled_fn)
        {
          for(const auto *arg : c.arguments())
          {
            if(arg->kind == ExpressionKind::EmptyArgument)
              ok = false;
            else
              arg->visit(v);
          }
          return;
        }
        // Preserve E104 for constant system calls folded by elaboration
        // (e.g. $clog2(N) in select bounds, $bits(x) in counts); SV types
        // $clog2 and $bits as four-state integer, so admit those two when
        // folded_int proves a known integer value.
        const bool const_query = name == "$clog2" || name == "$bits";
        ok &=
          (const_query || !c.type->isFourState()) && folded_int(c).has_value();
      },
      [&](auto &v, const AssertionInstanceExpression &call)
      {
        for(const auto *var : call.localVars)
          ok &= !var->getType().isFourState();
        v.visitDefault(call);
      });
    body.visit(check);
    return ok;
  };
  // Only the established flat Boolean cover twin uses this special path.
  bool dual = false;
  if(const auto *neg = body.as_if<UnaryAssertionExpr>();
     neg && neg->op == UnaryAssertionOperator::Not && !neg->range)
  {
    if(auto *strong = neg->expr.as_if<StrongWeakAssertionExpr>();
       strong && strong->strength == StrongWeakAssertionExpr::Strong)
    {
      simple = strong->expr.as_if<SimpleAssertionExpr>();
      if(
        !flat || kind != AssertionKind::Assert || !simple || simple->repetition)
        gap(at, "property " + std::string(toString(kind)));
      dual = true;
    }
  }
  if(!simple || simple->repetition)
  {
    if(kind == AssertionKind::CoverProperty)
      gap(at, "property " + std::string(toString(kind)));
    if((!clock || !flat_scope) && !widened())
    {
      const auto *u = body.as_if<UnaryAssertionExpr>();
      if(
        !module_level || !current.top || disable || fallback ||
        (kind != AssertionKind::Assert && kind != AssertionKind::Assume) ||
        !u || u->op != UnaryAssertionOperator::Always || u->range)
        gap(at, "property " + std::string(toString(kind)));
      // The generated wrapper can also carry a same-tick implication.
      if(!state_predicate(u->expr))
      {
        auto *b = u->expr.as_if<BinaryAssertionExpr>();
        if(
          !clock || !b ||
          b->op != BinaryAssertionOperator::OverlappedImplication ||
          !state_predicate(b->left) || !state_predicate(b->right))
          gap(at, "non-Boolean invariant");
      }
      if(
        clock ? !shared_clock(clock) : (!flat_scope || !process_clocks.empty()))
        gap(at, "unverified invariant clock");
    }
    check_domain = true;
  }
  // Count the elaborated call tree before copying any declaration bodies.
  std::size_t instances = 0;
  auto check_calls = makeVisitor(
    [&](auto &visitor, const CaseAssertionExpr &cases)
    {
      cases.expr.visit(visitor);
      for(const auto &arm : ordered_case(cases, at))
      {
        for(const auto *label : arm.expressions)
          label->visit(visitor);
        arm.body->visit(visitor);
      }
    },
    [&](auto &visitor, const AssertionInstanceExpression &call)
    {
      if(!module_level)
        gap(at, "procedural named assertion");
      if(++instances > 4096)
        gap(at, "named assertion expansion exceeds 4096 calls");
      // Native numbers all named property and sequence uses, including
      // those without locals. Keep declaration symbols out of the RTL.
      const auto number = ++current.assertion_instance;
      for(const auto *var : call.localVars)
      {
        exprt local{ID_sva_local, type(var->getType(), var->location, var)};
        local.set(ID_base_name, std::string(var->name));
        local.set(
          ID_identifier,
          current.prefix + std::string(call.symbol.name) + "." +
            std::string(var->name) + "::" + std::to_string(number));
        local.add_source_location() = location(sources, var->location);
        if(!current.assertion_locals.emplace(var, std::move(local)).second)
          gap(at, "shared assertion local");
      }
      if(dual || kind == AssertionKind::CoverProperty)
        gap(at, "named cover or dual");
      check_domain = true;
      const auto *timed = call.body.as_if<ClockingAssertionExpr>();
      if(timed)
      {
        const auto *signal = assertion_clock(timed->clocking);
        if(clock && clock != signal)
          gap(at, "conflicting named assertion clock");
        clock = signal;
      }
      if(
        !flat_scope && !call.body.as_if<SimpleAssertionExpr>() && !widened())
      {
        const auto *guard =
          (timed ? timed->expr : call.body).as_if<DisableIffAssertionExpr>();
        if(
          !current.top || !simple || &simple->expr != &call || !guard ||
          !call.localVars.empty() || !state_predicate(guard->expr) ||
          !shared_clock(clock))
          gap(at, "unverified named assertion clock");
      }
      visitor.visitDefault(call);
    },
    [&](auto &visitor, const CallExpression &call)
    {
      if(call.isSystemCall())
      {
        if(dual || kind == AssertionKind::CoverProperty)
          gap(at, "sampled cover or dual");
        check_domain = true;
        sampled = true;
      }
      visitor.visitDefault(call);
    });
  const ScopeGuard clear_locals([&] { current.assertion_locals.clear(); });
  body.visit(check_calls);
  if(
    auto *reason = temporal_hazard(
      body, disable || inherited, kind == AssertionKind::CoverProperty))
    gap(at, reason);
  if(check_domain)
  {
    auto domain = process_clocks.find(current.module);
    // A flat design whose only extra edges are recognized asynchronous
    // resets: a same-tick check on the clock sees the per-transition model
    // native builds for the same processes.
    std::vector<const Expression *> disables;
    if(disable)
      disables.push_back(&disable->condition);
    bool reset_exempt = module_level && !fallback && flat_scope &&
                        current.scope == flat_scope && clock &&
                        reset_domain(clock) && !sampled &&
                        same_tick(body, clock, disables);
    // Every disable condition, at the site or in a named body, reads
    // module inputs only and calls nothing.
    for(const auto *condition : disables)
      condition->visit(makeVisitor(
        [&](auto &, const NamedValueExpression &n)
        { reset_exempt &= direct_input(n.symbol); },
        [&](auto &, const HierarchicalValueExpression &)
        { reset_exempt = false; },
        [&](auto &, const ArbitrarySymbolExpression &)
        { reset_exempt = false; },
        [&](auto &, const CallExpression &) { reset_exempt = false; }));
    if(
      domain != process_clocks.end() && !reset_exempt &&
      (domain->second.mixed || (clock && domain->second.signal != clock)))
      gap(at, "conflicting sampling event");
  }
  current.sampling = clock != nullptr;
  const bool no_mixed = std::none_of(
    process_clocks.begin(),
    process_clocks.end(),
    [](const auto &entry) { return entry.second.mixed; });
  current.shared_sampling =
    current.sampling && (flat_scope || (shared_clock(clock) && no_mixed));
  current.sample_frames = history_frames(body);
  const ScopeGuard restore(
    [&]
    {
      current.sampling = false;
      current.shared_sampling = false;
      current.sample_frames.clear();
    });
  auto result = dual ? boolean(expression(simple->expr))
                     : assertion_expr(body, kind, false);
  if(disable)
    result = sva_disable_iff_exprt{
      disable_condition(disable->condition, bound_input), std::move(result)};
  if(dual)
    result = sva_not_exprt{sva_strong_exprt{
      ID_sva_strong,
      sva_boolean_exprt{std::move(result), verilog_sva_sequence_typet{}}}};
  check_sequence(result, at);
  if(clock && !current.process_clock)
    current.clock = clock;
  return result;
}

verilog_statementt loweringt::assertion(
  const Statement &s,
  const std::string &label,
  bool module_level)
{
  const auto *immediate = s.as_if<ImmediateAssertionStatement>();
  const auto *concurrent = s.as_if<ConcurrentAssertionStatement>();
  const auto at = s.sourceRange.start();
  if(!immediate && !concurrent)
    gap(at, "assertion statement");
  const auto kind =
    immediate ? immediate->assertionKind : concurrent->assertionKind;
  const auto *pass = immediate ? immediate->ifTrue : concurrent->ifTrue;
  const auto *fail = immediate ? immediate->ifFalse : concurrent->ifFalse;
  // Reject actions before any property-local recovery. They may write RTL
  // or contain another assertion, even when the outer check is unsupported.
  if((pass && pass->kind != StatementKind::Empty) || fail)
    gap(at, "assertion action");
  if(current.subroutine || current.loop_depth || kind == AssertionKind::Expect)
    gap(at, "assertion in an unsupported procedural context");
  if(immediate && immediate->isDeferred && !immediate->isFinal)
    gap(at, "deferred #0 assertion");
  if(immediate)
    immediate->cond.visit(makeVisitor(
      // The expression visitor sees arguments, not the called body.
      // Skipping a check must never discard a hidden write.
      [&](auto &, const CallExpression &)
      { gap(at, "call in immediate assertion"); },
      [&](auto &, const AssignmentExpression &)
      { gap(at, "assignment in immediate assertion"); },
      [&](auto &visitor, const UnaryExpression &op)
      {
        using U = UnaryOperator;
        if(
          op.op == U::Preincrement || op.op == U::Postincrement ||
          op.op == U::Predecrement || op.op == U::Postdecrement)
          gap(at, "side effect in immediate assertion");
        visitor.visitDefault(op);
      }));

  auto symbol = new_property(kind, label, at);
  exprt condition;
  ++property_depth;
  const ScopeGuard local([&] { --property_depth; });
  try
  {
    if(immediate)
    {
      if(kind != AssertionKind::Assert && kind != AssertionKind::Assume)
        gap(at, "immediate cover");
      condition = boolean(expression(immediate->cond));
    }
    else
    {
      if(kind == AssertionKind::CoverProperty && label.empty())
        gap(at, "unlabeled cover property");
      condition = property_condition(*concurrent, module_level);
    }
  }
  catch(const lowering_gapt &e)
  {
    unsupported_property(symbol, kind, e);
    add(std::move(symbol));
    return verilog_statementt{ID_skip};
  }
  const auto id =
    kind == AssertionKind::Restrict        ? ID_verilog_restrict_property
    : kind == AssertionKind::CoverProperty ? ID_verilog_cover_property
    : kind == AssertionKind::Assume
      ? (immediate ? ID_verilog_immediate_assume : ID_verilog_assume_property)
      : (immediate ? ID_verilog_immediate_assert : ID_verilog_assert_property);
  verilog_assert_assume_cover_statementt item{id};
  item.condition() = std::move(condition);
  if(kind != AssertionKind::Restrict)
    item.operands()[1] =
      verilog_statementt{ID_verilog_action_then, {verilog_statementt{ID_skip}}};
  item.identifier(symbol.name);
  if(!label.empty())
    item.base_name(label);
  item.add_source_location() = symbol.location;
  add(std::move(symbol));
  if(module_level || label.empty())
    return item;
  verilog_label_statementt wrapper;
  wrapper.set(ID_base_name, label);
  wrapper.statement() = std::move(item);
  wrapper.add_source_location() = location(sources, at);
  return wrapper;
}

void loweringt::process(const ProceduralBlockSymbol &p)
{
  auto at = p.location;
  const auto *body = &p.getBody();
  if(p.isFromAssertion)
  {
    const auto *block = body->as_if<BlockStatement>();
    const auto &check = block ? block->body : *body;
    const auto label =
      block && block->blockSymbol ? std::string(block->blockSymbol->name) : "";
    auto item = assertion(check, label, true);
    if(item.id() == ID_skip)
      return;
    if(check.as_if<ImmediateAssertionStatement>())
    {
      auto &wrapper =
        current.items.module_items().emplace_back(ID_verilog_assertion_item);
      wrapper.add_source_location() = location(sources, at);
      wrapper.add_to_operands(std::move(item));
    }
    else
      current.items.module_items().emplace_back().swap(item);
    return;
  }
  const bool ff = p.procedureKind == ProceduralBlockKind::AlwaysFF;
  const bool legacy = p.procedureKind == ProceduralBlockKind::Always;
  const bool initial = p.procedureKind == ProceduralBlockKind::Initial;
  if(
    !ff && !legacy && !initial &&
    p.procedureKind != ProceduralBlockKind::AlwaysComb)
    gap(at, "procedure " + std::string(toString(p.procedureKind)));
  verilog_module_itemt item{
    initial  ? ID_initial
    : ff     ? ID_verilog_always_ff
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
    if(const auto reset = ff ? async_reset(*timed) : std::nullopt;
       reset && reset_domain(reset->clock))
    {
      if(current.clock && current.clock != reset->clock)
        gap(timed->timing.sourceRange.start(), "non-single-clock posedge");
      current.clock = reset->clock;
      // Both edge terms; native commits the body once per transition.
      guard = legacy_event(timed->timing);
      widen(at, "async-reset always_ff");
    }
    else if(ff)
    {
      const auto &event = posedge(timed->timing);
      current.clock = event.expr.getSymbolReference();
      auto edge = node(ID_posedge, bool_typet{}, {expression(event.expr)});
      guard = node(ID_verilog_event, bool_typet{}, {std::move(edge)});
    }
    else
    {
      current.process_clock = process_edge(timed->timing);
      guard = legacy_event(timed->timing);
    }
    if(ff)
      current.process_clock = current.clock;
    verilog_statementt event_guard{ID_event_guard};
    event_guard.operands() = {std::move(guard), statement(timed->stmt, true)};
    item.operands().push_back(std::move(event_guard));
    current.process_clock = nullptr;
  }
  else
    item.operands().push_back(statement(*body, true));
  item.add_source_location() = location(sources, at);
  current.items.module_items().push_back(std::move(item));
}
} // namespace slang_to_ebmc
