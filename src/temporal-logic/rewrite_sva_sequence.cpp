/*******************************************************************\

Module: Rewrite SVA Sequences

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "rewrite_sva_sequence.h"

#include <util/arith_tools.h>
#include <util/mathematical_types.h>

#include <verilog/sva_expr.h>

#include "temporal_logic.h"

/// The given cycle delay, without the delays of fewer than n cycles, and with
/// the remaining ones shortened by n cycles. Empty if there are none.
static std::optional<sva_cycle_delay_exprt>
reduce_delay(sva_cycle_delay_exprt expr, const mp_integer &n)
{
  auto from = numeric_cast_v<mp_integer>(expr.from());
  auto &type = expr.from().type();

  if(expr.is_range() && !expr.is_unbounded())
  {
    auto to = numeric_cast_v<mp_integer>(expr.to());
    if(to < n)
      return {};
    expr.to() = from_integer(to - n, type);
  }
  else if(!expr.is_range() && from < n)
    return {};

  expr.from() = from_integer(std::max(from - n, mp_integer{0}), type);
  return expr;
}

/// 1800-2017 F.4.3
/// Returns true iff the given SVA sequence admits an empty match.
bool admits_empty(const exprt &expr)
{
  PRECONDITION(expr.type().id() == ID_verilog_sva_sequence);
  PRECONDITION(is_SVA_sequence_operator(expr));

  if(expr.id() == ID_sva_boolean)
    return false; // admits_empty(b) = 0
  else if(expr.id() == ID_sva_sequence_match_items)
    return expr.get_bool(ID_initial) &&
           admits_empty(to_binary_expr(expr).lhs());
  else if(expr.id() == ID_sva_cycle_delay)
  {
    auto &cycle_delay = to_sva_cycle_delay_expr(expr);

    // admits_empty((r1 ##1 r2)) = admits_empty(r1) && admits_empty(r2),
    // and no other delay admits an empty match
    return reduce_delay(cycle_delay, 1).has_value() &&
           numeric_cast_v<mp_integer>(cycle_delay.from()) <= 1 &&
           cycle_delay.lhs().is_not_nil() && admits_empty(cycle_delay.lhs()) &&
           admits_empty(cycle_delay.rhs());
  }
  else if(expr.id() == ID_sva_cycle_delay_star)
  {
    auto &cycle_delay = to_sva_cycle_delay_star_expr(expr);

    return cycle_delay.lhs().is_not_nil() && admits_empty(cycle_delay.lhs()) &&
           admits_empty(cycle_delay.rhs());
  }
  else if(expr.id() == ID_sva_cycle_delay_plus)
  {
    auto &cycle_delay = to_sva_cycle_delay_plus_expr(expr);

    return cycle_delay.lhs().is_not_nil() && admits_empty(cycle_delay.lhs()) &&
           admits_empty(cycle_delay.rhs());
  }
  else if(expr.id() == ID_sva_or)
  {
    // admits_empty((r1 or r2)) = admits_empty(r1) || admits_empty(r2)
    auto &or_expr = to_sva_or_expr(expr);
    return admits_empty(or_expr.lhs()) || admits_empty(or_expr.rhs());
  }
  else if(expr.id() == ID_sva_sequence_intersect)
  {
    // admits_empty((r1 intersect r2)) = admits_empty(r1) && admits_empty(r2)
    auto &intersect_expr = to_sva_sequence_intersect_expr(expr);
    return admits_empty(intersect_expr.lhs()) &&
           admits_empty(intersect_expr.rhs());
  }
  else if(expr.id() == ID_sva_sequence_first_match)
  {
    // admits_empty(first_match(r)) = admits_empty(r)
    return admits_empty(to_sva_sequence_first_match_expr(expr).sequence());
  }
  else if(expr.id() == ID_sva_and)
  {
    // admits_empty((r1 and r2)) = admits_empty(r1) && admits_empty(r2)
    auto &and_expr = to_sva_and_expr(expr);
    return admits_empty(and_expr.lhs()) && admits_empty(and_expr.rhs());
  }
  else if(expr.id() == ID_sva_sequence_throughout)
  {
    // admits_empty(e throughout r) = admits_empty(r)
    auto &throughout_expr = to_sva_sequence_throughout_expr(expr);
    return admits_empty(throughout_expr.sequence());
  }
  else if(expr.id() == ID_sva_sequence_within)
  {
    // admits_empty((r1 within r2)) = admits_empty(r1) && admits_empty(r2)
    auto &within_expr = to_sva_sequence_within_expr(expr);
    return admits_empty(within_expr.lhs()) && admits_empty(within_expr.rhs());
  }
  else if(expr.id() == ID_sva_sequence_repetition_star)
  {
    // admits_empty(r[*0]) = 1
    // admits_empty(r[*1:$]) = admits_empty(r)
    auto &repetition_expr = to_sva_sequence_repetition_star_expr(expr);
    if(!repetition_expr.repetitions_given())
    {
      // s[*], same as s[0:$]
      return true;
    }
    else if(repetition_expr.is_range())
    {
      if(repetition_expr.from() == 0)
        return true;
      else
        return admits_empty(repetition_expr.op());
    }
    else // singleton
    {
      DATA_INVARIANT(
        repetition_expr.is_singleton(),
        "repetition must be singleton if not range");
      if(repetition_expr.repetitions() == 0)
        return true;
      else
        return admits_empty(repetition_expr.op());
    }
  }
  else if(expr.id() == ID_sva_sequence_repetition_plus)
  {
    // r[+] is equivalent to r[*1:$]
    auto &repetition_expr = to_sva_sequence_repetition_plus_expr(expr);
    return admits_empty(repetition_expr.op());
  }
  else if(
    expr.id() == ID_sva_sequence_goto_repetition ||
    expr.id() == ID_sva_sequence_non_consecutive_repetition)
  {
    return false;
  }
  else
  {
    DATA_INVARIANT(false, "unexpected SVA sequence: " + expr.id_string());
  }
}

exprt rewrite_sva_sequence(exprt expr)
{
  PRECONDITION(expr.type().id() == ID_verilog_sva_sequence);
  PRECONDITION(is_SVA_sequence_operator(expr));

  if(expr.id() == ID_sva_sequence_match_items)
  {
    auto &match = to_binary_expr(expr);
    match.lhs() = rewrite_sva_sequence(match.lhs());
    return expr;
  }
  if(expr.id() == ID_sva_cycle_delay)
  {
    // 1800-2017 16.9.2.1
    // - (empty ##0 seq) does not result in a match.
    // - (seq ##0 empty) does not result in a match.
    // - (empty ##n seq), where n is greater than 0, is equivalent to (##(n-1) seq).
    // - (seq ##n empty), where n is greater than 0, is equivalent to (seq ##(n-1) `true).
    auto &cycle_delay_expr = to_sva_cycle_delay_expr(expr);

    bool lhs_admits_empty = cycle_delay_expr.lhs().is_not_nil() &&
                            admits_empty(cycle_delay_expr.lhs());

    bool rhs_admits_empty = admits_empty(cycle_delay_expr.rhs());

    // apply recursively to operands
    if(cycle_delay_expr.lhs().is_not_nil())
      cycle_delay_expr.lhs() = rewrite_sva_sequence(cycle_delay_expr.lhs());

    cycle_delay_expr.rhs() = rewrite_sva_sequence(cycle_delay_expr.rhs());

    // Consider the empty matches. The operands above now denote the
    // matches that are not empty.
    exprt result = cycle_delay_expr;
    const sva_boolean_exprt true_sequence{true_exprt{}, expr.type()};

    auto add_case = [&](const mp_integer &n, exprt lhs, exprt rhs)
    {
      if(auto reduced = reduce_delay(cycle_delay_expr, n))
      {
        reduced->lhs() = std::move(lhs);
        reduced->rhs() = std::move(rhs);
        result =
          sva_or_exprt{std::move(*reduced), std::move(result), expr.type()};
      }
    };

    // (empty ##n seq), where n is greater than 0, is equivalent to
    // (##(n-1) seq).
    if(lhs_admits_empty)
      add_case(1, nil_exprt{}, cycle_delay_expr.rhs());

    // (seq ##n empty), where n is greater than 0, is equivalent to
    // (seq ##(n-1) `true).
    if(rhs_admits_empty)
      add_case(1, cycle_delay_expr.lhs(), true_sequence);

    // (empty ##n empty), where n is greater than 1, is hence equivalent to
    // (##(n-2) `true).
    if(lhs_admits_empty && rhs_admits_empty)
      add_case(2, nil_exprt{}, true_sequence);

    return result;
  }
  else if(expr.id() == ID_sva_sequence_repetition_star)
  {
    auto &repetition_expr = to_sva_sequence_repetition_star_expr(expr);
    bool op_admits_empty = admits_empty(repetition_expr.op());
    repetition_expr.op() = rewrite_sva_sequence(repetition_expr.op());

    if(repetition_expr.is_empty_match())
    {
      // There is no other match.
      return sva_boolean_exprt{false_exprt{}, expr.type()};
    }
    else if(!repetition_expr.repetitions_given())
    {
      // f [*] g    ---> f [*1:$] g
      repetition_expr = sva_sequence_repetition_star_exprt{
        repetition_expr.op(),
        from_integer(1, integer_typet{}),
        infinity_exprt{integer_typet{}}};
    }
    else if(
      repetition_expr.is_range() &&
      (repetition_expr.from() == 0 || op_admits_empty))
    {
      // f [*0:x] g ---> f [*1:x] g
      repetition_expr.from() = from_integer(1, repetition_expr.from().type());
    }
    else if(op_admits_empty)
    {
      // Up to n-1 of the n matches of the operand may be empty.
      repetition_expr = sva_sequence_repetition_star_exprt{
        repetition_expr.op(),
        from_integer(1, repetition_expr.repetitions().type()),
        repetition_expr.repetitions()};
    }

    return repetition_expr;
  }
  else if(expr.id() == ID_sva_sequence_repetition_plus)
  {
    auto &repetition_expr = to_sva_sequence_repetition_plus_expr(expr);
    repetition_expr.op() = rewrite_sva_sequence(repetition_expr.op());
    return repetition_expr;
  }
  else if(
    expr.id() == ID_sva_or || expr.id() == ID_sva_and ||
    expr.id() == ID_sva_sequence_intersect ||
    expr.id() == ID_sva_sequence_within)
  {
    // All operands are sequences
    auto &binary_expr = to_binary_expr(expr);
    bool lhs_admits_empty = admits_empty(binary_expr.lhs());
    bool rhs_admits_empty = admits_empty(binary_expr.rhs());

    for(auto &op : expr.operands())
      op = rewrite_sva_sequence(op);

    // (empty within seq) is equivalent to seq
    if(expr.id() == ID_sva_sequence_within && lhs_admits_empty)
      return binary_expr.rhs();

    // (empty and seq) and (seq and empty) are equivalent to seq
    exprt result = expr;
    if(expr.id() == ID_sva_and && lhs_admits_empty)
      result = sva_or_exprt{binary_expr.rhs(), result, expr.type()};
    if(expr.id() == ID_sva_and && rhs_admits_empty)
      result = sva_or_exprt{binary_expr.lhs(), result, expr.type()};

    return result;
  }
  else if(expr.id() == ID_sva_sequence_first_match)
  {
    auto &first_match = to_sva_sequence_first_match_expr(expr);
    // An empty match is the first one, and there are no others.
    if(admits_empty(first_match.sequence()))
      return sva_boolean_exprt{false_exprt{}, expr.type()};
    first_match.sequence() = rewrite_sva_sequence(first_match.sequence());
    return first_match;
  }
  else if(expr.id() == ID_sva_cycle_delay_star)
  {
    // ##[*] is ##[0:$], which has the empty match rules of ##n.
    return rewrite_sva_sequence(to_sva_cycle_delay_star_expr(expr).lower());
  }
  else if(expr.id() == ID_sva_cycle_delay_plus)
  {
    // ##[+] is ##[1:$], which has the empty match rules of ##n.
    return rewrite_sva_sequence(to_sva_cycle_delay_plus_expr(expr).lower());
  }
  else if(expr.id() == ID_sva_sequence_throughout)
  {
    auto &throughout = to_sva_sequence_throughout_expr(expr);
    throughout.sequence() = rewrite_sva_sequence(throughout.sequence());
    return expr;
  }
  else if(
    expr.id() == ID_sva_sequence_goto_repetition ||
    expr.id() == ID_sva_sequence_non_consecutive_repetition)
  {
    // these take a Boolean as argument, not a sequence
    return expr;
  }
  else if(expr.id() == ID_sva_boolean)
  {
    return expr;
  }
  else
  {
    DATA_INVARIANT(false, "unexpected SVA sequence: " + expr.id_string());
  }
}
