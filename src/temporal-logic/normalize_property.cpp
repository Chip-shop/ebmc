/*******************************************************************\

Module: Property Normalization

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "normalize_property.h"

#include <util/arith_tools.h>
#include <util/mathematical_types.h>
#include <util/std_expr.h>

#include <verilog/sva_expr.h>

#include "ltl.h"
#include "temporal_expr.h"
#include "temporal_logic.h"
#include "trivial_sva.h"

exprt normalize_pre_sva_non_overlapped_implication(
  sva_non_overlapped_implication_exprt expr)
{
  // a|=>b is the same as a->always[1:1] b if lhs is not a proper sequence.
  if(expr.lhs().id() == ID_sva_boolean)
  {
    const auto &lhs_cond = to_sva_boolean_expr(expr.lhs()).op();
    auto one = natural_typet{}.one_expr();
    auto ranged_always = sva_ranged_always_exprt{one, one, expr.rhs()};
    ranged_always.type() = bool_typet{};
    return or_exprt{not_exprt{lhs_cond}, ranged_always};
  }
  else
    return std::move(expr);
}

exprt normalize_pre_sva_overlapped_implication(
  sva_overlapped_implication_exprt expr)
{
  // a|->b is the same as a->b if lhs is not a proper sequence.
  if(expr.lhs().id() == ID_sva_boolean)
  {
    const auto &lhs_cond = to_sva_boolean_expr(expr.lhs()).op();
    return implies_exprt{lhs_cond, expr.rhs()};
  }
  else
    return std::move(expr);
}

/// Moves an abort condition into an unbounded operand, whose evaluation has
/// no last frame. An attempt that is aborted while undecided is true for
/// accept_on, and false for reject_on (1800-2017 F.5.3).
/// \return nil if there is no such equivalence
static exprt distribute_abort(bool accept, const exprt &abort, const exprt &op)
{
  const auto is_state_predicate = [](const exprt &expr)
  { return expr.type().id() == ID_bool && !has_temporal_operator(expr); };

  if(
    !is_state_predicate(abort) || op.operands().empty() ||
    !is_state_predicate(op.operands().front()))
  {
    return nil_exprt{};
  }

  exprt result = op;
  auto &operands = result.operands();

  if(accept && op.id() == ID_implies)
  {
    operands[1] = distribute_abort(accept, abort, operands[1]);
    return operands[1].is_nil() ? nil_exprt{} : result;
  }
  else if(accept && op.id() == ID_sva_s_eventually)
  {
    operands[0] = or_exprt{operands[0], abort};
    return result;
  }
  else if(
    accept && (op.id() == ID_sva_s_until || op.id() == ID_sva_until) &&
    is_state_predicate(operands[1]))
  {
    operands[1] = or_exprt{operands[1], abort};
    return result;
  }
  else if(!accept && op.id() == ID_sva_always)
  {
    operands[0] = and_exprt{operands[0], not_exprt{abort}};
    return result;
  }
  else
    return nil_exprt{};
}

exprt normalize_property_rec(exprt expr)
{
  // pre-traversal
  if(expr.id() == ID_sva_ranged_s_eventually)
  {
    // s_eventually [m:$] φ --> s_nexttime[m] s_eventually φ
    // The s_nexttime is rewritten further below.
    auto &s_eventually = to_sva_ranged_s_eventually_expr(expr);
    if(s_eventually.is_unbounded())
      expr = s_eventually.lower();
  }

  if(expr.id() == ID_sva_non_overlapped_implication)
  {
    expr = normalize_pre_sva_non_overlapped_implication(
      to_sva_non_overlapped_implication_expr(expr));
  }
  else if(expr.id() == ID_sva_overlapped_implication)
  {
    expr = normalize_pre_sva_overlapped_implication(
      to_sva_overlapped_implication_expr(expr));
  }
  else if(expr.id() == ID_sva_nexttime)
  {
    auto one = natural_typet{}.one_expr();
    expr = sva_ranged_always_exprt{
      one, one, to_sva_nexttime_expr(expr).op(), bool_typet{}};
  }
  else if(expr.id() == ID_sva_s_nexttime)
  {
    auto one = natural_typet{}.one_expr();
    expr = sva_s_always_exprt{
      one, one, to_sva_s_nexttime_expr(expr).op(), bool_typet{}};
  }
  else if(expr.id() == ID_sva_indexed_nexttime)
  {
    auto &nexttime_expr = to_sva_indexed_nexttime_expr(expr);
    expr = sva_ranged_always_exprt{
      nexttime_expr.index(),
      nexttime_expr.index(),
      nexttime_expr.op(),
      bool_typet{}};
  }
  else if(expr.id() == ID_sva_indexed_s_nexttime)
  {
    auto &nexttime_expr = to_sva_indexed_s_nexttime_expr(expr);
    expr = sva_s_always_exprt{
      nexttime_expr.index(),
      nexttime_expr.index(),
      nexttime_expr.op(),
      bool_typet{}};
  }

  // normalize the operands
  for(auto &op : expr.operands())
    op = normalize_property_rec(op); // recursive call

  // post-traversal
  if(expr.id() == ID_R)
  {
    if(to_R_expr(expr).lhs() == false)
    {
      // false R ψ ≡ G ψ
      expr = G_exprt{to_R_expr(expr).rhs()};
    }
  }

  else if(
    expr.id() == ID_sva_accept_on || expr.id() == ID_sva_sync_accept_on ||
    expr.id() == ID_sva_reject_on || expr.id() == ID_sva_sync_reject_on)
  {
    const auto &abort = to_sva_abort_expr(expr);
    auto distributed = distribute_abort(
      expr.id() == ID_sva_accept_on || expr.id() == ID_sva_sync_accept_on,
      abort.condition(),
      abort.property());
    if(distributed.is_not_nil())
      return distributed;
  }

  return expr;
}

// Turn "disable iff" into accept_on for assertions, and into reject_on
// for cover statements: a disabled attempt neither fails nor covers.
void rewrite_disable_iff(exprt &expr, bool cover)
{
  expr.visit_post(
    [cover](exprt &node)
    {
      if(node.id() == ID_sva_disable_iff)
      {
        auto &disable_iff = to_sva_disable_iff_expr(node);
        if(cover)
        {
          // The disable condition is checked at every cycle until the
          // attempt completes, not only at its start.
          node = sva_abort_exprt{
            ID_sva_reject_on, disable_iff.lhs(), disable_iff.rhs()};
        }
        else // assertion
        {
          // The disable condition disables the attempt if it becomes true
          // at any cycle during the evaluation of the operand property
          // (1800-2017 16.12).  A disabled attempt evaluates to true,
          // which is exactly the semantics of "accept_on".  We rewrite to
          // accept_on; trivial_sva then simplifies it to "a ∨ b" when b
          // completes within the first cycle, and the back-ends handle the
          // general case.
          node = sva_abort_exprt{
            ID_sva_accept_on, disable_iff.lhs(), disable_iff.rhs()};
        }
      }
      else if(node.id() == ID_sva_sequence_disable_iff)
      {
        // only used in cover sequence (disable iff ...)
        PRECONDITION(cover);
        auto &disable_iff = to_sva_sequence_disable_iff_expr(node);
        // a sva_disable_iff b --> ¬a throughout b
        exprt throughout = sva_sequence_throughout_exprt{
          not_exprt{disable_iff.lhs()}, disable_iff.rhs()};
        throughout.type() = verilog_sva_sequence_typet{};
        node = std::move(throughout);
      }
    });
}

exprt normalize_property(exprt expr)
{
  // top-level only
  if(expr.id() == ID_sva_cover)
  {
    rewrite_disable_iff(to_sva_cover_expr(expr).op(), true);
    expr = sva_always_exprt{sva_not_exprt{to_sva_cover_expr(expr).op()}};
  }
  else
  {
    rewrite_disable_iff(expr, false);
  }

  expr = trivial_sva(expr);

  // now do recursion
  expr = normalize_property_rec(expr);

  return expr;
}
