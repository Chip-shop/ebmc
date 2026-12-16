#include <util/arith_tools.h>
#include <util/mathematical_types.h>

#include <ebmc/ebmc_error.h>
#include <slang/syntax/AllSyntax.h>
#include <verilog/sva_expr.h>

#include "slang_lowering.h"

namespace slang_to_ebmc
{
namespace
{
using U = UnaryAssertionOperator;
using B = BinaryAssertionOperator;
using namespace syntax;

// Slang can attach the enclosing property spec or parentheses to the
// elaborated operator. Only unwrap syntax with the same semantics.
template <typename T>
const T *written_operator(const AssertionExpr &a)
{
  auto *n = a.syntax;
  while(n)
  {
    if(auto *spec = n->as_if<PropertySpecSyntax>())
      n = spec->expr;
    else if(auto *parens = n->as_if<ParenthesizedPropertyExprSyntax>();
            parens && !parens->matchList)
      n = parens->expr;
    else
      return n->as_if<T>();
  }
  return nullptr;
}

// The native indexed nexttime path retains the expression rather than
// folding it. Check the written number before relying on slang's uint32_t.
std::optional<unsigned> small_tick(const ExpressionSyntax &n)
{
  if(n.kind != SyntaxKind::IntegerLiteralExpression)
    return {};
  unsigned value = 0;
  for(char c : n.getFirstToken().rawText())
  {
    if(c == '_')
      continue;
    if(c < '0' || c > '9')
      return {};
    value = value * 10 + (c - '0');
    if(value > 4096)
      return {};
  }
  return value;
}

bool safe_selector(const SelectorSyntax &sel)
{
  if(auto *bit = sel.as_if<BitSelectSyntax>())
    return small_tick(*bit->expr).has_value();
  auto *range = sel.as_if<RangeSelectSyntax>();
  if(!range || range->kind != SyntaxKind::SimpleRangeSelect)
    return false;
  const auto lo = small_tick(*range->left), hi = small_tick(*range->right);
  return lo && hi && *lo <= *hi;
}

// Charge the selector once, in addition to the combined cost of all
// arms. Use the same accounting before and after elaboration.
constexpr size_t case_cost = 1;

size_t interval_cost(size_t terms, size_t lo, size_t hi)
{
  // Each position copies the operand. Conversion adds lo leading next
  // operators and a triangular number inside the interval.
  const size_t n = hi - lo + 1;
  return n * terms + lo + n * (n - 1) / 2;
}

bool is_state(const AssertionExpr &a)
{
  auto *s = a.as_if<SimpleAssertionExpr>();
  if(!s || s->repetition)
    return false;
  if(auto *call = s->expr.as_if<AssertionInstanceExpression>())
    return !call->isRecursiveProperty && is_state(call->body);
  return true;
}

bool fixed_completion(const AssertionExpr &a)
{
  if(auto *clock = a.as_if<ClockingAssertionExpr>())
    return fixed_completion(clock->expr);
  if(auto *s = a.as_if<SimpleAssertionExpr>())
  {
    if(auto *call = s->expr.as_if<AssertionInstanceExpression>())
      return !s->repetition && !call->isRecursiveProperty &&
             fixed_completion(call->body);
    return !s->repetition;
  }
  auto *u = a.as_if<UnaryAssertionExpr>();
  return u &&
         (u->op == U::NextTime || u->op == U::SNextTime || u->op == U::Not) &&
         is_state(u->expr);
}

// ##n b or ##[m:n] b: it can fail only at its last frame.
bool delayed_state(const AssertionExpr &a)
{
  auto *c = a.as_if<SequenceConcatExpr>();
  return c && c->elements.size() == 1 && c->elements[0].delay.max &&
         is_state(*c->elements[0].sequence);
}

// Native disable iff is exact when every obligation is timed at the frame
// that decides it: an implication with any antecedent and a consequent
// that can fail only at its last frame.
bool safe_disable(const AssertionExpr &a)
{
  if(fixed_completion(a))
    return true;
  const auto *b = a.as_if<BinaryAssertionExpr>();
  return b &&
         (b->op == B::OverlappedImplication ||
          b->op == B::NonOverlappedImplication) &&
         (is_state(b->right) || delayed_state(b->right));
}

bool is_property(const AssertionExpr &a)
{
  if(auto *s = a.as_if<SimpleAssertionExpr>())
    return s->expr.type->isPropertyType();
  if(auto *b = a.as_if<BinaryAssertionExpr>())
  {
    if(b->op == B::And || b->op == B::Or)
      return is_property(b->left) || is_property(b->right);
    return b->op != B::Intersect && b->op != B::Within &&
           b->op != B::Throughout;
  }
  return a.as_if<UnaryAssertionExpr>() || a.as_if<AbortAssertionExpr>() ||
         a.as_if<ConditionalAssertionExpr>() || a.as_if<CaseAssertionExpr>() ||
         a.as_if<StrongWeakAssertionExpr>();
}
} // namespace

const SimpleAssertionExpr *state_predicate(const AssertionExpr &body)
{
  auto *s = body.as_if<SimpleAssertionExpr>();
  if(!s || s->repetition)
    return nullptr;
  bool pure = true;
  s->expr.visit(makeVisitor(
    [&](auto &, const CallExpression &) { pure = false; },
    [&](auto &, const AssertionInstanceExpression &) { pure = false; }));
  return pure ? s : nullptr;
}

bool declared_disable(const AssertionExpr &body)
{
  auto *s = body.as_if<SimpleAssertionExpr>();
  auto *call = s ? s->expr.as_if<AssertionInstanceExpression>() : nullptr;
  if(!call || !call->localVars.empty())
    return false;
  auto *clock = call->body.as_if<ClockingAssertionExpr>();
  return (clock ? clock->expr : call->body).as_if<DisableIffAssertionExpr>() !=
         nullptr;
}

// A negated timed implication is rewritten as followed-by. Iff uses each
// arm in both polarities, while not and an implies antecedent invert it.
const char *temporal_hazard(const AssertionExpr &a, bool disabled, bool cover)
{
  if(disabled && !safe_disable(a))
    return "variable completion under disable iff";
  const char *problem = nullptr;
  constexpr size_t limit = 4096;
  bool expands = false, compound_sequence = false;
  const auto visit =
    [&](auto &&self, const AssertionExpr &expr, bool neg, bool both) -> size_t
  {
    if(problem)
      return 0;
    size_t terms = 1;
    if(auto *s = expr.as_if<SimpleAssertionExpr>())
    {
      compound_sequence |= s->repetition.has_value();
      if(auto *call = s->expr.as_if<AssertionInstanceExpression>())
        terms = self(self, call->body, neg, both);
    }
    else if(auto *u = expr.as_if<UnaryAssertionExpr>())
    {
      terms = self(self, u->expr, neg != (u->op == U::Not), both);
      if(u->range)
      {
        const auto *syntax =
          written_operator<UnarySelectPropertyExprSyntax>(*u);
        const size_t lo = u->range->min;
        if(
          !syntax || !syntax->selector || !safe_selector(*syntax->selector) ||
          !u->range->max || lo > *u->range->max || *u->range->max > limit)
        {
          problem = "unsafe temporal bound";
          return 0;
        }
        expands = true;
        terms = interval_cost(terms, lo, *u->range->max);
      }
      else if(u->op == U::NextTime || u->op == U::SNextTime)
        ++terms;
    }
    else if(auto *b = expr.as_if<BinaryAssertionExpr>())
    {
      if(
        b->op == B::OverlappedFollowedBy || b->op == B::NonOverlappedFollowedBy)
        problem = "followed-by";
      if(
        (neg || both) &&
        (b->op == B::OverlappedImplication ||
         b->op == B::NonOverlappedImplication) &&
        !is_state(b->left))
        problem = "negated timed implication";
      const bool iff = both || b->op == B::Iff;
      terms = self(self, b->left, neg != (b->op == B::Implies), iff);
      terms += self(self, b->right, neg, iff);
      if(b->op == B::Iff)
      {
        expands = true;
        terms *= 2;
      }
    }
    else if(auto *cond = expr.as_if<ConditionalAssertionExpr>())
    {
      terms = self(self, cond->ifExpr, neg, both);
      if(cond->elseExpr)
        terms += self(self, *cond->elseExpr, neg, both);
    }
    else if(auto *cases = expr.as_if<CaseAssertionExpr>())
    {
      terms = case_cost;
      for(auto &item : cases->items)
        terms += self(self, *item.body, neg, both);
      if(cases->defaultCase)
        terms += self(self, *cases->defaultCase, neg, both);
    }
    else if(auto *ab = expr.as_if<AbortAssertionExpr>())
    {
      if(!fixed_completion(ab->expr))
        problem = "variable completion under assertion abort";
      terms = self(self, ab->expr, neg, both);
    }
    else if(auto *c = expr.as_if<ClockingAssertionExpr>())
      terms = self(self, c->expr, neg, both);
    else if(auto *d = expr.as_if<DisableIffAssertionExpr>())
    {
      if(!safe_disable(d->expr))
        problem = "variable completion under disable iff";
      terms = self(self, d->expr, neg, both);
    }
    else
      compound_sequence = true;
    if(terms > limit)
    {
      problem = "temporal expansion exceeds 4096 terms";
      return 0;
    }
    return terms;
  };
  visit(visit, a, cover, false);
  // The sequence rewriter has its own budget. Decline a temporal
  // expansion that could replicate an independently expanding sequence.
  if(!problem && expands && compound_sequence)
    return "temporal expansion with compound sequence";
  return problem;
}

namespace
{
// Record the earliest frame (from the attempt's start) of each system call
// in a, which starts at frame o, and return the earliest frame at which a
// match of a can end: o - 1 if it can be empty or a is not a known sequence.
// Every bound is a lower bound. Calls reached through anything not listed
// keep no entry.
int64_t history_walk(
  const AssertionExpr &a,
  int64_t o,
  std::map<const Expression *, uint32_t> &frames)
{
  const auto record = [&](const Expression &e)
  {
    e.visit(makeVisitor(
      [&](auto &, const CallExpression &call)
      {
        // A frame before the attempt's start counts as 0, which denies.
        const auto f = uint32_t(std::clamp<int64_t>(o, 0, UINT32_MAX));
        if(call.isSystemCall())
          if(auto [it, fresh] = frames.emplace(&call, f); !fresh)
            it->second = std::min(it->second, f);
      },
      [&](auto &, const AssertionInstanceExpression &) {}));
  };
  const auto walk = [&](const AssertionExpr &item, int64_t at)
  { return history_walk(item, at, frames); };
  if(auto *s = a.as_if<SimpleAssertionExpr>())
  {
    const int64_t times = s->repetition ? s->repetition->range.min : 1;
    auto *call = s->expr.as_if<AssertionInstanceExpression>();
    if(!call)
      record(s->expr);
    else if(!call->isRecursiveProperty)
    {
      const auto end = walk(call->body, o);
      return times == 0 ? o - 1 : end;
    }
    return call ? o - 1 : o + times - 1;
  }
  if(auto *c = a.as_if<SequenceConcatExpr>())
  {
    int64_t end = o;
    for(auto &e : c->elements)
      end = walk(*e.sequence, (&e == c->elements.data() ? o : end) + e.delay.min);
    return end;
  }
  if(auto *m = a.as_if<SequenceWithMatchExpr>())
  {
    const auto end = walk(m->expr, o);
    return m->repetition && m->repetition->range.min == 0 ? o - 1 : end;
  }
  if(auto *u = a.as_if<UnaryAssertionExpr>())
  {
    const bool next = u->op == U::NextTime || u->op == U::SNextTime;
    walk(u->expr, o + (u->range ? u->range->min : next ? 1 : 0));
  }
  else if(auto *b = a.as_if<BinaryAssertionExpr>())
  {
    const auto left = walk(b->left, o);
    const bool now = b->op == B::OverlappedImplication ||
                     b->op == B::OverlappedFollowedBy;
    const bool next = b->op == B::NonOverlappedImplication ||
                      b->op == B::NonOverlappedFollowedBy;
    // After an empty antecedent match, |=> starts at o, not o + 1.
    const auto right =
      walk(b->right, now || next ? std::max(o, left + (next ? 1 : 0)) : o);
    if(b->op == B::Throughout)
      return right;
    if(
      b->op == B::And || b->op == B::Or || b->op == B::Intersect ||
      b->op == B::Within)
      return std::min(left, right);
  }
  else if(auto *f = a.as_if<FirstMatchAssertionExpr>())
    return walk(f->seq, o);
  else if(auto *c = a.as_if<ClockingAssertionExpr>())
    return walk(c->expr, o);
  else if(auto *w = a.as_if<StrongWeakAssertionExpr>())
    walk(w->expr, o);
  else if(auto *ab = a.as_if<AbortAssertionExpr>())
  {
    record(ab->condition);
    walk(ab->expr, o);
  }
  else if(auto *cond = a.as_if<ConditionalAssertionExpr>())
  {
    record(cond->condition);
    walk(cond->ifExpr, o);
    if(cond->elseExpr)
      walk(*cond->elseExpr, o);
  }
  else if(auto *cases = a.as_if<CaseAssertionExpr>())
  {
    record(cases->expr);
    for(auto &item : cases->items)
    {
      for(auto *label : item.expressions)
        record(*label);
      walk(*item.body, o);
    }
    if(cases->defaultCase)
      walk(*cases->defaultCase, o);
  }
  else if(auto *d = a.as_if<DisableIffAssertionExpr>())
    walk(d->expr, o);
  return o - 1;
}
} // namespace

// A $past of a four-state operand is admitted only if every attempt reads a
// frame >= 0, so the native cold value 0 never stands in for X.
std::map<const Expression *, uint32_t> history_frames(const AssertionExpr &a)
{
  std::map<const Expression *, uint32_t> frames;
  history_walk(a, 0, frames);
  return frames;
}

// On a whole-design retry, recheck each bound property in its own
// clocking scope even if the original gap preceded its declaration.
void temporal_retryt::bind(
  Compilation &compilation,
  const SourceManager &sources)
{
  const Scope *scope = nullptr;
  auto visit_scope = [&](auto &v, const auto &s)
  {
    const auto *previous = scope;
    scope = &s;
    v.visitDefault(s);
    scope = previous;
  };
  auto visitor = makeVisitor(
    [&](auto &v, const InstanceBodySymbol &s) { visit_scope(v, s); },
    [&](auto &v, const GenerateBlockSymbol &s)
    {
      if(!s.isUninstantiated)
        visit_scope(v, s);
    },
    [&](auto &v, const ConcurrentAssertionStatement &s)
    {
      const auto &spec = s.propertySpec;
      const bool cover = s.assertionKind == AssertionKind::CoverProperty ||
                         s.assertionKind == AssertionKind::CoverSequence;
      const auto *clock = spec.as_if<ClockingAssertionExpr>();
      const auto &body = clock ? clock->expr : spec;
      const auto *dis = body.as_if<DisableIffAssertionExpr>();
      if(
        auto *reason = temporal_hazard(
          dis ? dis->expr : body,
          dis || (scope && compilation.getDefaultDisable(*scope) &&
                  !declared_disable(body)),
          cover))
        throw ebmc_errort{}.with_exit_code(2).with_location(
          location(sources, s.sourceRange.start()))
          << "slang frontend: " << reason << " on retry";
      if(s.syntax)
        checked.insert(s.syntax);
      v.visitDefault(s);
    });
  for(const auto *top : compilation.getRoot().topInstances)
    top->visit(visitor);
}

// Missing iterations and children have no bound assertion. Inspect only
// the current property's syntax and its enclosing defaults.
bool temporal_retryt::unsafe(
  const syntax::SyntaxNode &n,
  const std::set<std::string_view> &declarations) const
{
  using K = syntax::SyntaxKind;
  if(n.kind == K::FollowedByPropertyExpr)
    return true;
  if(auto *u = n.as_if<syntax::UnarySelectPropertyExprSyntax>())
    return u->selector && !safe_selector(*u->selector);
  auto *stmt = n.as_if<syntax::ConcurrentAssertionStatementSyntax>();
  if(!stmt || checked.count(&n))
    return false;
  bool abort = stmt->propertySpec->disable != nullptr;
  const auto has_default = [](const auto &scope)
  {
    for(const auto *item : scope.members)
      if(item->kind == K::DefaultDisableDeclaration)
        return true;
    return false;
  };
  for(auto *p = n.parent.get(); p; p = p->parent.get())
  {
    if(auto *s = p->as_if<syntax::GenerateBlockSyntax>())
      abort |= has_default(*s);
    if(auto *s = p->as_if<syntax::GenerateRegionSyntax>())
      abort |= has_default(*s);
    if(auto *s = p->as_if<syntax::ModuleDeclarationSyntax>())
    {
      abort |= has_default(*s);
      break;
    }
  }
  bool neg =
    n.kind == K::CoverPropertyStatement || n.kind == K::CoverSequenceStatement;
  bool complex = false, implication = false, timed = false, unverified = false;
  bool expands = false;
  const auto visit = [&](auto &&self, const syntax::SyntaxNode &item) -> size_t
  {
    size_t terms = item.kind == K::CasePropertyExpr ? case_cost : 0;
    for(uint32_t i = 0; i < item.getChildCount(); ++i)
      if(auto *child = item.childNode(i))
      {
        terms += self(self, *child);
        if(terms > 4096)
          return 4097;
      }
    auto k = item.kind;
    if(auto *id = item.as_if<syntax::IdentifierNameSyntax>())
      unverified |= declarations.count(id->identifier.valueText()) != 0;
    if(auto *u = item.as_if<syntax::UnarySelectPropertyExprSyntax>())
    {
      expands = true;
      if(!u->selector || !safe_selector(*u->selector))
        return 4097;
      if(auto *r = u->selector->as_if<syntax::RangeSelectSyntax>())
      {
        const auto lo = *small_tick(*r->left), hi = *small_tick(*r->right);
        terms = interval_cost(terms, lo, hi);
      }
      else
        terms += *small_tick(*u->selector->as<syntax::BitSelectSyntax>().expr);
      if(u->op.rawText() != "nexttime" && u->op.rawText() != "s_nexttime")
        complex = true;
    }
    if(auto *u = item.as_if<syntax::UnaryPropertyExprSyntax>())
    {
      if(u->op.rawText() == "nexttime" || u->op.rawText() == "s_nexttime")
        ++terms;
      neg |= u->op.rawText() == "not";
      complex |=
        u->op.rawText() == "always" || u->op.rawText() == "s_eventually";
    }
    if(k == K::AcceptOnPropertyExpr)
      abort = true;
    neg |= k == K::IffPropertyExpr || k == K::ImpliesPropertyExpr;
    implication |=
      k == K::ImplicationPropertyExpr || k == K::FollowedByPropertyExpr;
    complex |= item.as_if<syntax::BinaryPropertyExprSyntax>() ||
               k == K::ConditionalPropertyExpr || k == K::CasePropertyExpr ||
               k == K::StrongWeakPropertyExpr;
    timed |= k == K::DelayedSequenceExpr || k == K::SequenceRepetition ||
             k == K::SequenceMatchList || k == K::FirstMatchSequenceExpr ||
             item.as_if<syntax::BinarySequenceExprSyntax>();
    if(k == K::IffPropertyExpr)
    {
      expands = true;
      terms *= 2;
    }
    if(k == K::SimpleSequenceExpr)
      terms = std::max<size_t>(terms, 1);
    return terms;
  };
  const auto cost = visit(visit, *stmt->propertySpec);
  return cost > 4096 || unverified || (abort && (complex || timed)) ||
         (neg && implication && timed) || (expands && timed);
}

// Slang stores the default separately and visits it last. Both the
// instance-numbering pass and lowering need the original arm order.
std::vector<CaseAssertionExpr::ItemGroup>
loweringt::ordered_case(const CaseAssertionExpr &cases, SourceLocation at) const
{
  const auto *written = written_operator<CasePropertyExprSyntax>(cases);
  if(!written)
    gap(at, "property case syntax");
  std::vector<CaseAssertionExpr::ItemGroup> result;
  auto group = cases.items.begin();
  auto *fallback = cases.defaultCase;
  for(const auto *item : written->items)
  {
    if(item->as_if<syntax::DefaultPropertyCaseItemSyntax>())
    {
      if(!fallback)
        gap(at, "property case default");
      result.push_back({{}, fallback});
      fallback = nullptr;
    }
    else
    {
      if(group == cases.items.end() || group->expressions.empty())
        gap(at, "property case items");
      result.push_back(*group++);
    }
  }
  if(group != cases.items.end() || fallback)
    gap(at, "property case count");
  return result;
}

std::optional<exprt> loweringt::temporal_property(
  const AssertionExpr &a,
  AssertionKind kind,
  SourceLocation at) const
{
  const auto property = [&](const AssertionExpr &item)
  { return assertion_expr(item, kind, false); };
  const verilog_sva_property_typet t;
  if(auto *u = a.as_if<UnaryAssertionExpr>())
  {
    const auto op = u->op;
    // Only the flat Boolean dual handled by property_condition is admitted.
    if(op == U::Not && u->expr.as_if<StrongWeakAssertionExpr>())
      gap(at, "nested assertion strength under negation");
    if(!u->range)
    {
      const auto id = op == U::Not           ? ID_sva_not
                      : op == U::NextTime    ? ID_sva_nexttime
                      : op == U::SNextTime   ? ID_sva_s_nexttime
                      : op == U::Always      ? ID_sva_always
                      : op == U::SEventually ? ID_sva_s_eventually
                                             : ID_nil;
      if(id == ID_nil)
        gap(at, "unbounded property operator");
      return node(id, t, {property(u->expr)});
    }
    const auto *syntax = written_operator<UnarySelectPropertyExprSyntax>(*u);
    if(
      !syntax || !syntax->selector || !safe_selector(*syntax->selector) ||
      !u->range->max || *u->range->max < u->range->min)
      gap(at, "unsafe temporal bound");
    const auto lo = u->range->min, hi = *u->range->max;
    if(op == U::NextTime || op == U::SNextTime)
    {
      auto *index = syntax->selector->as_if<syntax::BitSelectSyntax>();
      if(!index || lo != hi)
        gap(at, "nexttime index");
      return node(
        op == U::NextTime ? ID_sva_indexed_nexttime : ID_sva_indexed_s_nexttime,
        t,
        {delay_bound(*index->expr, lo), property(u->expr)});
    }
    const auto id = op == U::Always        ? ID_sva_ranged_always
                    : op == U::SAlways     ? ID_sva_s_always
                    : op == U::Eventually  ? ID_sva_eventually
                    : op == U::SEventually ? ID_sva_ranged_s_eventually
                                           : ID_nil;
    auto *r = syntax->selector->as_if<syntax::RangeSelectSyntax>();
    if(!r || id == ID_nil)
      gap(at, "property interval");
    delay_bound(*r->left, lo);
    delay_bound(*r->right, hi);
    return node(
      id,
      t,
      {from_integer(lo, natural_typet{}),
       from_integer(hi, natural_typet{}),
       property(u->expr)});
  }
  if(auto *b = a.as_if<BinaryAssertionExpr>())
  {
    if(!is_property(a))
      return {};
    const auto op = b->op;
    const auto id = op == B::And          ? ID_sva_and
                    : op == B::Or         ? ID_sva_or
                    : op == B::Implies    ? ID_sva_implies
                    : op == B::Iff        ? ID_sva_iff
                    : op == B::Until      ? ID_sva_until
                    : op == B::SUntil     ? ID_sva_s_until
                    : op == B::UntilWith  ? ID_sva_until_with
                    : op == B::SUntilWith ? ID_sva_s_until_with
                                          : ID_nil;
    if(id != ID_nil)
      return node(id, t, {property(b->left), property(b->right)});
  }
  if(auto *cond = a.as_if<ConditionalAssertionExpr>())
    return node(
      ID_sva_if,
      t,
      {boolean(expression(cond->condition)),
       property(cond->ifExpr),
       cond->elseExpr ? property(*cond->elseExpr) : nil_exprt{}});
  if(auto *cases = a.as_if<CaseAssertionExpr>())
  {
    const auto value = [&](const Expression &e)
    {
      auto v = expression(e);
      if(
        aggregate_kind(e, v) ||
        v.type().get(ID_C_verilog_type) == ID_verilog_enum)
        gap(at, "aggregate property case");
      return v;
    };
    auto selector = value(cases->expr);
    exprt items;
    for(const auto &arm : ordered_case(*cases, at))
    {
      exprt item{ID_case_item};
      exprt patterns{
        arm.expressions.empty() ? ID_default : irep_idt{"patterns"}};
      for(const auto *label : arm.expressions)
      {
        auto pattern = value(*label);
        if(pattern.type() != selector.type())
          gap(at, "property case label conversion");
        patterns.add_to_operands(std::move(pattern));
      }
      item.add_to_operands(std::move(patterns), property(*arm.body));
      items.add_to_operands(std::move(item));
    }
    return sva_case_exprt{std::move(selector), std::move(items)};
  }
  if(auto *abort = a.as_if<AbortAssertionExpr>())
  {
    const bool accept = abort->action == AbortAssertionExpr::Accept;
    const auto id = abort->isSync
                      ? (accept ? ID_sva_sync_accept_on : ID_sva_sync_reject_on)
                      : (accept ? ID_sva_accept_on : ID_sva_reject_on);
    return node(
      id, t, {disable_condition(abort->condition), property(abort->expr)});
  }
  return {};
}
} // namespace slang_to_ebmc
