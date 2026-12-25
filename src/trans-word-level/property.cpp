/*******************************************************************\

Module: Unwinding the Properties

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "property.h"

#include <util/arith_tools.h>
#include <util/ebmc_util.h>
#include <util/expr_iterator.h>
#include <util/expr_util.h>
#include <util/format_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <ebmc/ebmc_error.h>
#include <temporal-logic/ctl.h>
#include <temporal-logic/ltl.h>
#include <temporal-logic/nnf.h>
#include <temporal-logic/temporal_logic.h>
#include <verilog/sva_expr.h>

#include "instantiate_word_level.h"
#include "lasso.h"
#include "obligations.h"
#include "sequence.h"

#include <algorithm>
#include <cstdlib>

/*******************************************************************\

Function: bmc_supports_LTL_property

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool bmc_supports_LTL_property(const exprt &expr)
{
  return true;
}

/*******************************************************************\

Function: bmc_supports_CTL_property

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool bmc_supports_CTL_property(const exprt &expr)
{
  // We map a subset of ACTL to LTL, following
  // Monika Maidl. "The common fragment of CTL and LTL"
  // http://dx.doi.org/10.1109/SFCS.2000.892332
  //
  // Specificially, we allow
  // * state predicates
  // * conjunctions of allowed formulas
  // * AX φ, where φ is allowed
  // * AF φ, where φ is allowed
  // * AG φ, where φ is allowed
  if(!has_CTL_operator(expr))
  {
    return true;
  }
  else if(expr.id() == ID_and)
  {
    for(auto &op : expr.operands())
      if(!bmc_supports_CTL_property(op))
        return false;
    return true;
  }
  else if(expr.id() == ID_AX)
  {
    return bmc_supports_CTL_property(to_AX_expr(expr).op());
  }
  else if(expr.id() == ID_AF)
  {
    return bmc_supports_CTL_property(to_AF_expr(expr).op());
  }
  else if(expr.id() == ID_AG)
  {
    return bmc_supports_CTL_property(to_AG_expr(expr).op());
  }
  else
    return false;
}

/*******************************************************************\

Function: bmc_supports_SVA_property

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool bmc_supports_SVA_property(const exprt &expr)
{
  return true;
}

/*******************************************************************\

Function: bmc_supports_property

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool bmc_supports_property(const exprt &expr)
{
  if(is_LTL(expr))
    return bmc_supports_LTL_property(expr);
  else if(is_CTL(expr))
    return bmc_supports_CTL_property(expr);
  else if(is_SVA(expr))
    return bmc_supports_SVA_property(expr);
  else
    return false; // unknown category
}

/*******************************************************************\

Function: property_obligations_rec

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

/// The timeframes visited, in path order, starting at (and including)
/// 'current'. This is used by operators whose semantics depend on the
/// order in which states are visited, e.g. until and release.
///
/// Without a lasso, this is simply current, current+1, ...,
/// no_timeframes-1.
///
/// With a lasso, the path loops back from state 'end' to state 'start'
/// (which are equal). Starting at 'current' (which lies within the loop
/// body [start, end)), the order is current, current+1, ..., end-1,
/// start, start+1, ..., current-1. One lap suffices to visit every
/// distinct state of the loop; further laps only repeat states.
/// Crucially, this never visits a state that precedes 'current' in the
/// path, which would evaluate the operands before the start of the
/// evaluation attempt.
static std::vector<mp_integer> path_order_timeframes(
  const mp_integer &current,
  const mp_integer &no_timeframes,
  const std::optional<bmc_lassot> &lasso)
{
  std::vector<mp_integer> result;

  if(lasso.has_value())
  {
    for(mp_integer j = current; j < lasso.value().end; ++j)
      result.push_back(j);
    for(mp_integer j = lasso.value().start; j < current; ++j)
      result.push_back(j);
  }
  else
  {
    for(mp_integer j = current; j < no_timeframes; ++j)
      result.push_back(j);
  }

  return result;
}

static bool is_abort(const exprt &expr)
{
  return expr.id() == ID_sva_accept_on || expr.id() == ID_sva_reject_on ||
         expr.id() == ID_sva_sync_accept_on ||
         expr.id() == ID_sva_sync_reject_on;
}

/// b, ##n b or ##[m:n] b with a Boolean b: it can fail only at its last
/// possible end frame
static bool late_deciding_sequence(const exprt &expr)
{
  if(
    expr.id() != ID_sva_strong && expr.id() != ID_sva_weak &&
    expr.id() != ID_sva_implicit_strong && expr.id() != ID_sva_implicit_weak)
  {
    return false;
  }
  const auto &sequence = to_sva_sequence_property_expr_base(expr).sequence();
  if(sequence.id() == ID_sva_boolean)
    return true;
  if(sequence.id() != ID_sva_cycle_delay)
    return false;
  const auto &delay = to_sva_cycle_delay_expr(sequence);
  return !delay.is_unbounded() && delay.lhs().is_nil() &&
         delay.rhs().id() == ID_sva_boolean;
}

/// The NNF property yields one obligation, timed at the frame that decides it
static bool single_obligation(const exprt &expr)
{
  const auto id = expr.id();
  if(!has_temporal_operator(expr) || late_deciding_sequence(expr))
    return true;
  if(id == ID_or)
    return std::all_of(
      expr.operands().begin(), expr.operands().end(), single_obligation);
  if(id == ID_X)
    return single_obligation(to_X_expr(expr).op());
  if(id == ID_sva_accept_on || id == ID_sva_sync_accept_on)
    return single_obligation(to_sva_abort_expr(expr).property());
  if(id == ID_sva_eventually || id == ID_sva_ranged_s_eventually)
    return !to_sva_ranged_predicate_exprt(expr).is_unbounded() &&
           single_obligation(to_sva_ranged_predicate_exprt(expr).op());
  if(id == ID_sva_ranged_always || id == ID_sva_s_always)
  {
    const auto &range = to_sva_ranged_predicate_exprt(expr);
    const auto from = numeric_cast<mp_integer>(range.from());
    return from.has_value() && numeric_cast<mp_integer>(range.to()) == from &&
           single_obligation(range.op());
  }
  return false;
}

/// Every obligation of the NNF property is timed at the frame that decides
/// it, which an enclosing abort reads as the end of its window
/// (1800-2017 F.5)
static bool decision_exact(const exprt &expr)
{
  const auto id = expr.id();
  if(single_obligation(expr))
    return true;
  if(id == ID_and)
    return std::all_of(
      expr.operands().begin(), expr.operands().end(), decision_exact);
  // one temporal disjunct; the others are decided at the attempt's start
  if(
    id == ID_or && std::count_if(
                     expr.operands().begin(),
                     expr.operands().end(),
                     has_temporal_operator) == 1)
  {
    return decision_exact(*std::find_if(
      expr.operands().begin(), expr.operands().end(), has_temporal_operator));
  }
  if(id == ID_G || id == ID_AG || id == ID_sva_always || id == ID_X)
    return decision_exact(to_unary_expr(expr).op());
  if(id == ID_sva_ranged_always || id == ID_sva_s_always)
    return decision_exact(to_sva_ranged_predicate_exprt(expr).op());
  if(id == ID_if)
    return !has_temporal_operator(to_if_expr(expr).cond()) &&
           decision_exact(to_if_expr(expr).true_case()) &&
           decision_exact(to_if_expr(expr).false_case());
  if(
    id == ID_sva_overlapped_implication ||
    id == ID_sva_non_overlapped_implication)
    return decision_exact(to_binary_expr(expr).rhs());
  if(
    id == ID_sva_overlapped_followed_by ||
    id == ID_sva_nonoverlapped_followed_by)
    return to_binary_expr(expr).lhs().id() == ID_sva_boolean &&
           decision_exact(to_binary_expr(expr).rhs());
  // a negated sequence: one obligation per match, at its end
  if(id == ID_not)
  {
    const auto op = to_not_expr(expr).op().id();
    return op == ID_sva_strong || op == ID_sva_weak ||
           op == ID_sva_implicit_strong || op == ID_sva_implicit_weak;
  }
  if(id == ID_sva_accept_on || id == ID_sva_sync_accept_on)
    return decision_exact(to_sva_abort_expr(expr).property());
  if(id == ID_sva_reject_on || id == ID_sva_sync_reject_on)
  {
    const auto &property = to_sva_abort_expr(expr).property();
    return decision_exact(property) &&
           decision_exact(property_nnf(not_exprt{property}));
  }
  return false;
}

/// accept_on needs the decision frame of each failure of p, reject_on that
/// of each success, i.e., of each failure of 'not p'
static bool exact_abort(const sva_abort_exprt &abort)
{
  const bool accept =
    abort.id() == ID_sva_accept_on || abort.id() == ID_sva_sync_accept_on;
  return accept ? decision_exact(abort.property())
                : decision_exact(property_nnf(not_exprt{abort.property()}));
}

static obligationst property_obligations_rec(
  const exprt &property_expr,
  bool allow_pending_matches,
  const mp_integer &path_time,
  const mp_integer &no_timeframes,
  const std::optional<bmc_lassot> &lasso)
{
  // On a lasso, there is a timeframe for any time of the infinite path.
  const mp_integer current =
    lasso.has_value() ? lasso->frame(path_time) : path_time;
  PRECONDITION(current >= 0 && current < no_timeframes);

  if(lasso.has_value())
  {
    PRECONDITION(lasso.value().start < lasso.value().end);
    PRECONDITION(lasso.value().end < no_timeframes);
  }

  if(
    property_expr.id() == ID_AG || property_expr.id() == ID_G ||
    property_expr.id() == ID_sva_always)
  {
    // We want AG phi.
    auto &phi = [](const exprt &expr) -> const exprt &
    {
      if(expr.id() == ID_AG)
        return to_AG_expr(expr).op();
      else if(expr.id() == ID_G)
        return to_G_expr(expr).op();
      else if(expr.id() == ID_sva_always)
        return to_sva_always_expr(expr).op();
      else
        PRECONDITION(false);
    }(property_expr);

    mp_integer from, to;

    if(lasso.has_value())
    {
      // From 'current', but include the loop of the lasso in case
      // we loop back before 'current'.
      from = std::min(current, lasso.value().start);

      // Up to the end of the lasso.
      to = lasso.value().end;
    }
    else
    {
      // From current, including, to the very end.
      from = current;
      to = no_timeframes - 1;
    }

    obligationst obligations;

    for(mp_integer c = from; c <= to; ++c)
    {
      obligations.add(property_obligations_rec(
        phi, allow_pending_matches, c, no_timeframes, lasso));
    }

    return obligations;
  }
  else if(property_expr.id() == ID_sva_eventually)
  {
    const auto &eventually_expr = to_sva_eventually_expr(property_expr);
    const auto &op = eventually_expr.op();

    // These are always bounded, no need for a lasso.
    mp_integer from = numeric_cast_v<mp_integer>(eventually_expr.from());
    mp_integer to = numeric_cast_v<mp_integer>(eventually_expr.to());

    // We rely on NNF.
    if(
      !lasso.has_value() &&
      (current + from >= no_timeframes || current + to >= no_timeframes))
    {
      DATA_INVARIANT(no_timeframes != 0, "must have timeframe");
      return obligationst{no_timeframes - 1, true_exprt()};
    }

    exprt::operandst disjuncts = {};
    mp_integer time = current;

    for(mp_integer u = current + from; u <= current + to; ++u)
    {
      auto obligations_rec =
        property_obligations_rec(
          op, allow_pending_matches, u, no_timeframes, lasso)
          .conjunction();
      time = std::max(time, obligations_rec.first);
      disjuncts.push_back(obligations_rec.second);
    }

    // decided once the operand has failed at every frame of the window
    return obligationst{time, disjunction(disjuncts)};
  }
  else if(
    property_expr.id() == ID_AF || property_expr.id() == ID_F ||
    property_expr.id() == ID_sva_s_eventually)
  {
    const auto &phi = to_unary_expr(property_expr).op();

    // Counterexamples to Fφ are infinite paths, and we look
    // for a lasso.

    if(!lasso.has_value())
      return {};

    const auto l = lasso.value();

    // we want counterexamples starting no later than 'current'
    if(l.start < current)
      return {};

    // The following needs to be satisfied for a counterexample
    // to Fφ that is a lassp with loop from l.start to l.end:
    //
    // (stem) No state j with current<j<l.start satisfies 'φ'.
    // (loop) No state j with l.start<=j<l.end satisfies 'φ'.
    //
    // There is no need to check state l.end, since that state
    // is equal to state l.start.
    exprt::operandst phi_disjuncts;

    phi_disjuncts.reserve(numeric_cast_v<std::size_t>(l.end - current));

    for(mp_integer j = current; j < l.end; ++j)
    {
      auto tmp = property_obligations_rec(
        phi, allow_pending_matches, j, no_timeframes, lasso);
      phi_disjuncts.push_back(tmp.conjunction().second);
    }

    auto phi_disjunction = disjunction(phi_disjuncts);

    // We want the counterexample to end with state l.end.
    return obligationst{l.end, std::move(phi_disjunction)};
  }
  else if(property_expr.id() == ID_sva_ranged_s_eventually)
  {
    const auto &s_eventually = to_sva_ranged_s_eventually_expr(property_expr);
    auto from = numeric_cast_v<mp_integer>(s_eventually.from());

    if(from < 0)
      throw ebmc_errort() << "SVA s_eventually from index must not be negative";

    mp_integer to;

    if(s_eventually.is_unbounded())
    {
      // 1800-2017 F.3.4.3.9:
      // s_eventually [m:$] p is s_nexttime[m] s_eventually p.
      // s_nexttime[m] is encoded as s_always[m:m], as in normalize_property.
      auto s_eventually_op = sva_s_eventually_exprt{s_eventually.op()};
      s_eventually_op.type() = bool_typet{};
      exprt tmp = sva_s_always_exprt{
        s_eventually.from(),
        s_eventually.from(),
        std::move(s_eventually_op),
        bool_typet{}};

      return property_obligations_rec(
        tmp, allow_pending_matches, current, no_timeframes, lasso);
    }
    else
    {
      auto to_opt = numeric_cast<mp_integer>(s_eventually.to());
      if(!to_opt.has_value())
        throw ebmc_errort() << "failed to convert SVA s_eventually to index";
      to = *to_opt;
    }

    // We rely on NNF.
    // If the window extends beyond the bound, the operand may hold in a
    // time frame that is not part of the unwinding.  Such an attempt is
    // inconclusive and must not produce a counterexample.
    if(
      !lasso.has_value() &&
      (current + from >= no_timeframes || current + to >= no_timeframes))
    {
      DATA_INVARIANT(no_timeframes != 0, "must have timeframe");
      return obligationst{no_timeframes - 1, true_exprt()};
    }

    exprt::operandst disjuncts;
    mp_integer time = 0;

    for(mp_integer c = current + from; c <= current + to; ++c)
    {
      auto tmp =
        property_obligations_rec(
          s_eventually.op(), allow_pending_matches, c, no_timeframes, lasso)
          .conjunction();
      time = std::max(time, tmp.first);
      disjuncts.push_back(tmp.second);
    }

    return obligationst{time, disjunction(disjuncts)};
  }
  else if(
    property_expr.id() == ID_sva_ranged_always ||
    property_expr.id() == ID_sva_s_always)
  {
    auto &phi = property_expr.id() == ID_sva_ranged_always
                  ? to_sva_ranged_always_expr(property_expr).op()
                  : to_sva_s_always_expr(property_expr).op();
    auto &from_expr = property_expr.id() == ID_sva_ranged_always
                        ? to_sva_ranged_always_expr(property_expr).from()
                        : to_sva_s_always_expr(property_expr).from();
    auto &to_expr = property_expr.id() == ID_sva_ranged_always
                      ? to_sva_ranged_always_expr(property_expr).to()
                      : to_sva_s_always_expr(property_expr).to();

    auto from_opt = numeric_cast<mp_integer>(from_expr);
    if(!from_opt.has_value())
      throw ebmc_errort() << "failed to convert SVA always from index";

    if(*from_opt < 0)
      throw ebmc_errort() << "SVA always from index must not be negative";

    auto from = current + *from_opt;

    mp_integer to;

    if(to_expr.id() == ID_infinity)
    {
      // on a lasso, the loop is visited once from 'from' or its start
      to = lasso.has_value()
             ? std::max(from, lasso->start) + lasso->end - lasso->start - 1
             : no_timeframes - 1;
    }
    else
    {
      auto to_opt = numeric_cast<mp_integer>(to_expr);
      if(!to_opt.has_value())
        throw ebmc_errort() << "failed to convert SVA always to index";
      to = current + *to_opt;
      if(!lasso.has_value())
        to = std::min(to, no_timeframes - 1);
    }

    obligationst obligations;

    for(mp_integer c = from; c <= to; ++c)
    {
      obligations.add(property_obligations_rec(
        phi, allow_pending_matches, c, no_timeframes, lasso));
    }

    return obligations;
  }
  else if(
    property_expr.id() == ID_X || property_expr.id() == ID_AX ||
    property_expr.id() == ID_sva_nexttime ||
    property_expr.id() == ID_sva_s_nexttime)
  {
    auto &phi = [](const exprt &expr) -> const exprt &
    {
      if(expr.id() == ID_X)
        return to_X_expr(expr).op();
      else if(expr.id() == ID_AX)
        return to_AX_expr(expr).op();
      else if(expr.id() == ID_sva_nexttime)
        return to_sva_nexttime_expr(expr).op();
      else if(expr.id() == ID_sva_s_nexttime)
        return to_sva_s_nexttime_expr(expr).op();
      else
        PRECONDITION(false);
    }(property_expr);

    const auto next = current + 1;

    if(lasso.has_value() || next < no_timeframes)
    {
      return property_obligations_rec(
        phi, allow_pending_matches, next, no_timeframes, lasso);
    }
    else
    {
      DATA_INVARIANT(no_timeframes != 0, "must have timeframe");
      return obligationst{no_timeframes - 1, true_exprt()}; // works on NNF only
    }
  }
  else if(property_expr.id() == ID_sva_s_until || property_expr.id() == ID_U)
  {
    auto &p = to_binary_expr(property_expr).lhs();
    auto &q = to_binary_expr(property_expr).rhs();

    // p U q ≡ Fq ∧ (p W q)
    exprt tmp = and_exprt{F_exprt{q}, weak_U_exprt{p, q}};

    return property_obligations_rec(
      tmp, allow_pending_matches, current, no_timeframes, lasso);
  }
  else if(property_expr.id() == ID_sva_until || property_expr.id() == ID_weak_U)
  {
    auto &binary_expr = to_binary_expr(property_expr);
    auto &p = binary_expr.lhs();
    auto &q = binary_expr.rhs();

    // p has to to be true until (not including) q is true
    exprt::operandst q_disjuncts;
    obligationst obligations;

    // The condition for timeframe j refers to the timeframes up to j;
    // it is keyed by the last one, which is the length of the
    // counterexample when it is violated.
    mp_integer q_time = current;

    // Visit the timeframes in path order starting at 'current'; the
    // operands must not be evaluated before the start of the attempt.
    auto timeframes = path_order_timeframes(current, no_timeframes, lasso);

    for(auto j : timeframes)
    {
      auto q_rec = property_obligations_rec(
                     q, allow_pending_matches, j, no_timeframes, lasso)
                     .conjunction();
      q_disjuncts.push_back(q_rec.second);
      q_time = std::max(q_time, q_rec.first);

      auto p_rec = property_obligations_rec(
                     p, allow_pending_matches, j, no_timeframes, lasso)
                     .conjunction();
      auto cond = or_exprt{p_rec.second, disjunction(q_disjuncts)};

      obligations.add(std::max(p_rec.first, q_time), cond);
    }

    return obligations;
  }
  else if(property_expr.id() == ID_R)
  {
    auto &R_expr = to_R_expr(property_expr);
    auto &p = R_expr.lhs();
    auto &q = R_expr.rhs();

    // q has to be true until (including) p is true
    exprt::operandst p_disjuncts;
    obligationst obligations;

    // The condition for timeframe j refers to the timeframes up to j;
    // it is keyed by the last one, which is the length of the
    // counterexample when it is violated.
    mp_integer p_time = current;

    // Visit the timeframes in path order starting at 'current'; the
    // operands must not be evaluated before the start of the attempt.
    auto timeframes = path_order_timeframes(current, no_timeframes, lasso);

    for(auto j : timeframes)
    {
      auto q_rec = property_obligations_rec(
                     q, allow_pending_matches, j, no_timeframes, lasso)
                     .conjunction();
      auto cond = or_exprt{q_rec.second, disjunction(p_disjuncts)};
      obligations.add(std::max(q_rec.first, p_time), cond);

      auto p_rec = property_obligations_rec(
                     p, allow_pending_matches, j, no_timeframes, lasso)
                     .conjunction();
      p_disjuncts.push_back(p_rec.second);
      p_time = std::max(p_time, p_rec.first);
    }

    return obligations;
  }
  else if(property_expr.id() == ID_strong_R)
  {
    auto &p = to_strong_R_expr(property_expr).lhs();
    auto &q = to_strong_R_expr(property_expr).rhs();

    // p strongR q ≡ Fp ∧ (p R q)
    exprt tmp = and_exprt{F_exprt{p}, R_exprt{p, q}};

    return property_obligations_rec(
      tmp, allow_pending_matches, current, no_timeframes, lasso);
  }
  else if(property_expr.id() == ID_sva_until_with)
  {
    // Rewrite to LTL (weak) R.
    // Note that lhs and rhs are flipped.
    auto &until_with = to_sva_until_with_expr(property_expr);
    auto R = R_exprt{until_with.rhs(), until_with.lhs()};
    return property_obligations_rec(
      R, allow_pending_matches, current, no_timeframes, lasso);
  }
  else if(property_expr.id() == ID_sva_s_until_with)
  {
    // Rewrite to LTL (strong) R.
    // Note that lhs and rhs are flipped.
    auto &s_until_with = to_sva_s_until_with_expr(property_expr);
    auto strong_R = strong_R_exprt{s_until_with.rhs(), s_until_with.lhs()};
    return property_obligations_rec(
      strong_R, allow_pending_matches, current, no_timeframes, lasso);
  }
  else if(property_expr.id() == ID_and)
  {
    // Generate seperate sets of obligations for each conjunct,
    // and then return the union.
    obligationst obligations;

    for(auto &op : to_and_expr(property_expr).operands())
    {
      obligations.add(property_obligations_rec(
        op, allow_pending_matches, current, no_timeframes, lasso));
    }

    return obligations;
  }
  else if(property_expr.id() == ID_or)
  {
    const auto &operands = to_or_expr(property_expr).operands();

    // One temporal disjunct, the others decided at 'current' (e.g., a
    // Boolean antecedent of |->): guard each obligation of the temporal
    // disjunct, keeping its time.
    if(
      std::count_if(operands.begin(), operands.end(), has_temporal_operator) ==
      1)
    {
      exprt::operandst guards;
      const exprt *temporal = nullptr;
      for(auto &op : operands)
      {
        if(has_temporal_operator(op))
          temporal = &op;
        else
          guards.push_back(
            instantiate_state_predicate(op, current, no_timeframes));
      }
      const auto guard = disjunction(guards);
      obligationst obligations;
      for(auto &[t, conditions] : property_obligations_rec(
                                    *temporal,
                                    allow_pending_matches,
                                    current,
                                    no_timeframes,
                                    lasso)
                                    .map)
      {
        for(auto &condition : conditions)
          obligations.add(t, or_exprt{guard, condition});
      }
      return obligations;
    }

    // Generate seperate obligations for each disjunct,
    // and then 'or' these.
    mp_integer t = 0;
    exprt::operandst disjuncts;

    for(auto &op : operands)
    {
      auto obligations = property_obligations_rec(
        op, allow_pending_matches, current, no_timeframes, lasso);
      auto conjunction = obligations.conjunction();
      t = std::max(t, conjunction.first);
      disjuncts.push_back(conjunction.second);
    }

    return obligationst{t, disjunction(disjuncts)};
  }
  else if(
    property_expr.id() == ID_equal &&
    to_equal_expr(property_expr).lhs().type().id() == ID_bool)
  {
    // we rely on NNF: a<=>b ---> a=>b && b=>a
    auto &equal_expr = to_equal_expr(property_expr);
    auto tmp = and_exprt{
      implies_exprt{equal_expr.lhs(), equal_expr.rhs()},
      implies_exprt{equal_expr.rhs(), equal_expr.lhs()}};
    return property_obligations_rec(
      tmp, allow_pending_matches, current, no_timeframes, lasso);
  }
  else if(property_expr.id() == ID_implies)
  {
    // we rely on NNF
    auto &implies_expr = to_implies_expr(property_expr);
    auto tmp = or_exprt{not_exprt{implies_expr.lhs()}, implies_expr.rhs()};
    return property_obligations_rec(
      tmp, allow_pending_matches, current, no_timeframes, lasso);
  }
  else if(property_expr.id() == ID_if)
  {
    // we rely on NNF
    auto &if_expr = to_if_expr(property_expr);
    // Each branch keeps its own obligation times, so that an enclosing
    // abort sees the time at which the selected branch is decided.
    exprt cond =
      instantiate_state_predicate(if_expr.cond(), current, no_timeframes);
    obligationst obligations;
    for(const auto &[guard, branch] :
        {std::pair{cond, if_expr.true_case()},
         std::pair{exprt{not_exprt{cond}}, if_expr.false_case()}})
    {
      auto branch_obligations = property_obligations_rec(
        branch, allow_pending_matches, current, no_timeframes, lasso);
      for(auto &[t, conditions] : branch_obligations.map)
        for(auto &condition : conditions)
          obligations.add(t, implies_exprt{guard, condition});
    }
    return obligations;
  }
  else if(
    property_expr.id() == ID_typecast &&
    to_typecast_expr(property_expr).op().type().id() == ID_bool)
  {
    // drop reduntant type casts
    return property_obligations_rec(
      to_typecast_expr(property_expr).op(),
      allow_pending_matches,
      current,
      no_timeframes,
      lasso);
  }
  else if(property_expr.id() == ID_not)
  {
    // We need NNF, try to eliminate the negation.
    auto &op = to_not_expr(property_expr).op();

    auto op_negated_opt = negate_property_node(op);

    if(op_negated_opt.has_value())
    {
      return property_obligations_rec(
        op_negated_opt.value(),
        allow_pending_matches,
        current,
        no_timeframes,
        lasso);
    }
    else if(
      op.id() == ID_sva_strong || op.id() == ID_sva_weak ||
      op.id() == ID_sva_implicit_strong || op.id() == ID_sva_implicit_weak)
    {
      auto &sequence = to_sva_sequence_property_expr_base(op).sequence();

      const auto matches =
        instantiate_sequence(sequence, current, no_timeframes, lasso);

      obligationst obligations;

      for(auto &match : matches)
      {
        // A pending match represents a sequence that cannot complete
        // within the bound.  It is inconclusive and provides no evidence
        // that the sequence matches, hence it must not refute the negated
        // sequence (IEEE 1800-2017 16.12.9).  Such matches are therefore
        // always dropped here, irrespective of allow_pending_matches.
        if(match.is_pending())
          continue;

        // The sequence must not match.
        if(!match.empty_match())
          obligations.add(match.end_time(), not_exprt{match.condition()});
      }

      return obligations;
    }
    else if(is_temporal_operator(op))
    {
      throw ebmc_errort() << "failed to make NNF for " << op.id();
    }
    else
    {
      // state formula
      return obligationst{
        current,
        instantiate_state_predicate(property_expr, current, no_timeframes)};
    }
  }
  else if(property_expr.id() == ID_sva_implies)
  {
    // We need NNF, hence we go via implies_exprt.
    // Note that this is not an SVA sequence operator.
    auto &sva_implies_expr = to_sva_implies_expr(property_expr);
    auto implies_expr =
      implies_exprt{sva_implies_expr.lhs(), sva_implies_expr.rhs()};
    return property_obligations_rec(
      implies_expr, allow_pending_matches, current, no_timeframes, lasso);
  }
  else if(property_expr.id() == ID_sva_iff)
  {
    // We need NNF, hence we go via equal_exprt.
    // Note that this is not an SVA sequence operator.
    auto &sva_iff_expr = to_sva_iff_expr(property_expr);
    auto equal_expr = equal_exprt{sva_iff_expr.lhs(), sva_iff_expr.rhs()};
    return property_obligations_rec(
      equal_expr, allow_pending_matches, current, no_timeframes, lasso);
  }
  else if(
    property_expr.id() == ID_sva_overlapped_implication ||
    property_expr.id() == ID_sva_non_overlapped_implication)
  {
    auto &implication = to_binary_expr(property_expr);

    // The LHS is a sequence, the RHS is a property.
    // The implication must hold for _all_ (strong) matches on the LHS,
    // i.e., each pair of LHS match and RHS obligation yields an obligation.
    const auto lhs_match_points =
      instantiate_sequence(implication.lhs(), current, no_timeframes, lasso);

    const bool overlapped = property_expr.id() == ID_sva_overlapped_implication;

    obligationst result;

    for(auto &lhs_match_point : lhs_match_points)
    {
      // drop pending matches
      if(lhs_match_point.is_pending())
        continue;

      if(lhs_match_point.empty_match() && overlapped)
      {
        // does not yield an obligation
        continue;
      }

      // The RHS of the non-overlapped implication starts one timeframe later,
      // unless the LHS is an empty match.
      auto t_rhs = !overlapped && !lhs_match_point.empty_match()
                     ? lhs_match_point.end_time() + 1
                     : lhs_match_point.end_time();

      // Do we exceed the bound? Make it 'true'
      if(!lasso.has_value() && t_rhs >= no_timeframes)
      {
        // The consequent can't be checked beyond the bound.
        // The implication is vacuously true for this match point.
        continue;
      }

      // Get obligations for RHS
      auto rhs_obligations_rec = property_obligations_rec(
        bind_sva_locals(implication.rhs(), lhs_match_point.locals),
        allow_pending_matches,
        t_rhs,
        no_timeframes,
        lasso);

      for(auto &rhs_obligation : rhs_obligations_rec.map)
      {
        auto rhs_conjunction = conjunction(rhs_obligation.second);
        auto cond = implies_exprt{lhs_match_point.condition(), rhs_conjunction};
        result.add(rhs_obligation.first, cond);
      }
    }

    return result;
  }
  else if(
    property_expr.id() == ID_sva_nonoverlapped_followed_by ||
    property_expr.id() == ID_sva_overlapped_followed_by)
  {
    // The LHS is a sequence, the RHS is a property expression,
    // the result is a property expression.
    auto &followed_by = to_sva_followed_by_expr(property_expr);
    const bool overlapped = property_expr.id() == ID_sva_overlapped_followed_by;

    // A single-sample antecedent a has its one match at 'current':
    // a #-# p ≡ a ∧ p and a #=# p ≡ a ∧ nexttime p. The obligations of p
    // keep their own times.
    if(followed_by.antecedent().id() == ID_sva_boolean)
    {
      obligationst obligations{
        current,
        instantiate_state_predicate(
          to_sva_boolean_expr(followed_by.antecedent()).op(),
          current,
          no_timeframes)};
      const auto start = overlapped ? current : current + 1;
      // relies on NNF
      if(lasso.has_value() || start < no_timeframes)
        obligations.add(property_obligations_rec(
          followed_by.consequent(),
          allow_pending_matches,
          start,
          no_timeframes,
          lasso));
      return obligations;
    }

    // get match points for LHS sequence
    auto matches = instantiate_sequence(
      followed_by.antecedent(), current, no_timeframes, lasso);

    exprt::operandst disjuncts;
    mp_integer t = current;

    for(auto &match : matches)
    {
      if(match.is_pending())
      {
        // A later endpoint can still satisfy the property even if every
        // completed match failed. Under weak semantics, the attempt is
        // inconclusive and must not yield a counterexample (relies on NNF).
        // Keep the prefix condition without starting the consequent at a
        // fictitious endpoint. Otherwise, drop the match.
        if(allow_pending_matches)
        {
          t = std::max(t, no_timeframes - 1);
          disjuncts.push_back(match.condition());
        }
        continue;
      }

      bool overlapped = property_expr.id() == ID_sva_overlapped_followed_by;

      // empty match?
      if(match.empty_match() && overlapped)
      {
        // won't yield a disjunct
        continue;
      }

      mp_integer property_start = match.end_time();

      // #=# advances the clock by one from the sequence match point,
      // unless the LHS is an empty match.
      if(!match.empty_match() && !overlapped)
        property_start += 1;

      // at the end?
      if(!lasso.has_value() && property_start >= no_timeframes)
      {
        // relies on NNF
        t = std::max(t, no_timeframes - 1);
        disjuncts.push_back(match.condition());
      }
      else
      {
        auto obligations_rec =
          property_obligations_rec(
            bind_sva_locals(followed_by.consequent(), match.locals),
            allow_pending_matches,
            property_start,
            no_timeframes,
            lasso)
            .conjunction();

        disjuncts.push_back(
          and_exprt{match.condition(), obligations_rec.second});
        t = std::max(t, obligations_rec.first);
      }
    }
    return obligationst{t, disjunction(disjuncts)};
  }
  else if(
    property_expr.id() == ID_sva_strong || property_expr.id() == ID_sva_weak ||
    property_expr.id() == ID_sva_implicit_strong ||
    property_expr.id() == ID_sva_implicit_weak)
  {
    // sequence expressions -- these may have multiple potential
    // match points, and evaluate to true if any of them matches
    auto &sequence =
      to_sva_sequence_property_expr_base(property_expr).sequence();

    const auto matches =
      instantiate_sequence(sequence, current, no_timeframes, lasso);
    exprt::operandst disjuncts;
    disjuncts.reserve(matches.size());
    mp_integer max = current;

    for(auto &match : matches)
    {
      // drop pending matches when not allowed
      if(match.is_pending() && !allow_pending_matches)
        continue;

      // empty matches are not considered
      if(!match.empty_match())
      {
        disjuncts.push_back(match.condition());
        max = std::max(max, match.end_time());
      }
    }

    return obligationst{max, disjunction(disjuncts)};
  }
  else if(property_expr.id() == ID_sva_sequence_property)
  {
    // Should have been turned into sva_implict_weak or sva_implict_strong in the type checker.
    PRECONDITION(false);
  }
  else if(
    property_expr.id() == ID_sva_accept_on ||
    property_expr.id() == ID_sva_sync_accept_on ||
    property_expr.id() == ID_sva_reject_on ||
    property_expr.id() == ID_sva_sync_reject_on)
  {
    // 1800-2017 16.12.11: the abort condition is checked at every cycle
    // until the evaluation of the operand property completes, not only in
    // the first cycle.
    //
    // accept_on (c) p : if c becomes true at any cycle during the
    //   evaluation of p (and before p has definitively failed), the
    //   attempt is accepted (evaluates to true).  Each obligation of p at
    //   timeframe t is discharged if c holds at any timeframe between the
    //   start of the attempt and t.
    //
    // reject_on (c) p : if c becomes true at any cycle during the
    //   evaluation of p, the attempt is rejected (evaluates to false).
    //   The operand property p must hold, and c must be false throughout
    //   the entire evaluation window.
    //
    // Both encodings are exact only if every obligation is timed at the
    // frame that decides it; bmc_exact_aborts admits those operands.
    auto &abort_expr = to_sva_abort_expr(property_expr);

    if(lasso.has_value() || !exact_abort(abort_expr))
      throw ebmc_errort() << "abort operand completion is not supported";

    const bool accept = property_expr.id() == ID_sva_accept_on ||
                        property_expr.id() == ID_sva_sync_accept_on;

    auto p_obligations = property_obligations_rec(
      abort_expr.property(),
      allow_pending_matches,
      current,
      no_timeframes,
      lasso);

    if(accept)
    {
      // Discharge each obligation of p at timeframe t if the abort
      // condition holds at some timeframe in [current, t].
      obligationst result;

      for(auto &obligation : p_obligations.map)
      {
        const auto t = obligation.first;

        exprt::operandst condition_disjuncts;
        for(mp_integer j = current; j <= t; ++j)
        {
          condition_disjuncts.push_back(instantiate_state_predicate(
            abort_expr.condition(), j, no_timeframes));
        }

        auto abort_so_far = disjunction(condition_disjuncts);

        for(auto &cond : obligation.second)
          result.add(t, or_exprt{abort_so_far, cond});
      }

      return result;
    }
    else
    {
      // reject_on (c) p ≡ not accept_on (c) not p (1800-2017 F.5): p must
      // hold, and c at frame i rejects unless p has succeeded by frame
      // i-1, i.e., unless an obligation of 'not p' before i has failed.
      // A pending match of 'not p' has not failed, so p has not succeeded.
      auto not_p_obligations = property_obligations_rec(
        property_nnf(not_exprt{abort_expr.property()}),
        true,
        current,
        no_timeframes,
        lasso);

      obligationst result = p_obligations;
      // grows by one 'or' per failed obligation, sharing the earlier ones
      exprt succeeded = false_exprt{};
      auto not_p = not_p_obligations.map.begin();

      for(mp_integer i = current; i < no_timeframes; ++i)
      {
        for(; not_p != not_p_obligations.map.end() && not_p->first < i; ++not_p)
          for(auto &obligation : not_p->second)
            succeeded = or_exprt{succeeded, not_exprt{obligation}};

        result.add(
          i,
          or_exprt{
            not_exprt{instantiate_state_predicate(
              abort_expr.condition(), i, no_timeframes)},
            succeeded});
      }

      return result;
    }
  }
  else
  {
    return obligationst{
      current,
      instantiate_state_predicate(property_expr, current, no_timeframes)};
  }
}

static bool nnf_may_use_lasso(const exprt &property_expr)
{
  return has_subexpr(
    property_expr,
    [](const exprt &expr)
    {
      return expr.id() == ID_F || expr.id() == ID_AF ||
             expr.id() == ID_sva_s_eventually || expr.id() == ID_sva_s_until ||
             expr.id() == ID_sva_s_until_with || expr.id() == ID_U ||
             expr.id() == ID_strong_R ||
             (expr.id() == ID_sva_ranged_s_eventually &&
              to_sva_ranged_s_eventually_expr(expr).is_unbounded());
    });
}

bool bmc_may_use_lasso(const exprt &property_expr)
{
  return nnf_may_use_lasso(property_nnf(property_expr));
}

bool bmc_exact_aborts(const exprt &property_expr)
{
  if(!has_subexpr(property_expr, is_abort))
    return true;

  const auto nnf = property_nnf(property_expr);
  bool has_abort = false, exact = true;
  nnf.visit_pre(
    [&has_abort, &exact](const exprt &expr)
    {
      if(is_abort(expr))
      {
        has_abort = true;
        exact = exact && exact_abort(to_sva_abort_expr(expr));
      }
    });
  // On a lasso, the frames of an abort window are not in path order.
  return !has_abort || (exact && !nnf_may_use_lasso(nnf));
}

/*******************************************************************\

Function: property_obligations_lasso

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

/// Equal states close a loop only if the earlier samples that the property
/// reads with $past are equal as well.
static exprt past_matches_loop(
  const exprt &property_expr,
  const bmc_lassot &lasso,
  const mp_integer &no_timeframes)
{
  exprt::operandst conjuncts;
  property_expr.visit_pre(
    [&](const exprt &expr)
    {
      if(expr.id() != ID_verilog_past)
        return;
      auto past = to_verilog_past_expr(expr);
      mp_integer ticks;
      if(to_integer_non_constant(past.ticks(), ticks))
        throw ebmc_errort() << "failed to convert $past number of ticks";
      for(mp_integer t = 1; t <= ticks; ++t)
      {
        past.ticks() = from_integer(t, past.ticks().type());
        conjuncts.push_back(equal_exprt{
          instantiate(past, lasso.start, no_timeframes),
          instantiate(past, lasso.end, no_timeframes)});
      }
    });
  return conjunction(conjuncts);
}

obligationst property_obligations_lasso(
  const exprt &property_expr,
  const mp_integer &no_timeframes)
{
  PRECONDITION(no_timeframes >= 1);

  if(!nnf_may_use_lasso(property_expr))
    return {};

  obligationst obligations;

  // This iterates over the possible shapes of a lasso.
  // This is quadratic in the bound.
  // State loop.start is required to be equal to state loop.end.
  bmc_lassot lasso;

  for(lasso.end = 1; lasso.end < no_timeframes; ++lasso.end)
    for(lasso.start = 0; lasso.start < lasso.end; ++lasso.start)
    {
      // The loop may be taken any number of times, and hence, a pending match
      // may still complete, or continue forever if the sequence is weak.
      auto obligations_lasso =
        property_obligations_rec(property_expr, true, 0, no_timeframes, lasso);

      const exprt is_lasso = conjunction(
        {lasso_symbol(lasso.start, lasso.end),
         past_matches_loop(property_expr, lasso, no_timeframes)});

      for(auto &[_, expr_vector] : obligations_lasso.map)
      {
        for(auto &expr : expr_vector)
        {
          // add the lasso constraint
          auto new_expr = implies_exprt{is_lasso, expr};

          // override the timeframe of the obligation to use the
          // end of the lasso -- we want to see the entire lasso
          obligations.add(lasso.end, new_expr);
        }
      }
    }

  return obligations;
}

/*******************************************************************\

Function: property_obligations

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

obligationst property_obligations(
  const exprt &property_expr,
  bool allow_pending_matches,
  message_handlert &message_handler,
  const mp_integer &no_timeframes)
{
  // The word-level BMC encoding works on NNF.
  auto nnf = property_nnf(property_expr);

  messaget message{message_handler};
  message.debug() << "NNF: " << format(nnf) << messaget::eom;

  // A counterexample to an LTL property can have one of two forms.
  // 1. A linear, finite path
  // 2. An infinite path, given in the form of a lasso, i.e.,
  //    a stem followed by a loop.

  obligationst obligations;

  // Form 1 -- linear path
  auto form_1 =
    property_obligations_rec(nnf, allow_pending_matches, 0, no_timeframes, {});

  // Form 2 -- lasso
  auto form_2 = property_obligations_lasso(nnf, no_timeframes);

  return obligations_union(form_1, form_2);
}

/*******************************************************************\

Function: property

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt::operandst property(
  const exprt &property_expr,
  bool allow_pending_matches,
  message_handlert &message_handler,
  std::size_t no_timeframes)
{
  // The first element of the pair is the length of the
  // counterexample, and the second is the condition that
  // must be valid for the property to hold.
  auto obligations = property_obligations(
    property_expr, allow_pending_matches, message_handler, no_timeframes);

  // Map obligations onto timeframes.
  exprt::operandst prop_handles{no_timeframes, true_exprt()};

  for(auto &obligation_it : obligations.map)
  {
    auto t = obligation_it.first;
    DATA_INVARIANT(
      t >= 0 && t < no_timeframes, "obligation must have valid timeframe");
    auto t_int = numeric_cast_v<std::size_t>(t);
    prop_handles[t_int] = conjunction(obligation_it.second);
  }

  return prop_handles;
}
