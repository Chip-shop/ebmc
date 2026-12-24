/*******************************************************************\

Module: Property Instrumentation via Buechi Automata

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "ltl_sva_to_string.h"

#include <util/arith_tools.h>
#include <util/mathematical_types.h>
#include <util/string2int.h>

#include <ebmc/ebmc_error.h>
#include <verilog/sva_expr.h>

#include "ltl.h"
#include "nnf.h"
#include "rewrite_sva_sequence.h"
#include "sva_to_ltl.h"
#include "temporal_expr.h"
#include "temporal_logic.h"

// https://spot.lre.epita.fr/tl.pdf

exprt ltl_sva_to_stringt::atom(const std::string &string) const
{
  if(string.empty() || string[0] != 'a')
    throw ebmc_errort{} << "got unexpected atom '" << string << "'";

  // map back to number
  auto number = safe_string2size_t(string.substr(1, std::string::npos));

  PRECONDITION(number < atoms.size());

  return atoms[number];
}

ltl_sva_to_stringt::resultt
ltl_sva_to_stringt::suffix(std::string s, const unary_exprt &expr, modet mode)
{
  auto op_rec = rec(expr.op(), mode);

  if(op_rec.p == precedencet::ATOM || op_rec.p == precedencet::SUFFIX)
    return resultt{precedencet::SUFFIX, op_rec.s + s};
  else
    return resultt{precedencet::SUFFIX, '(' + op_rec.s + ')' + s};
}

ltl_sva_to_stringt::resultt
ltl_sva_to_stringt::prefix(std::string s, const unary_exprt &expr, modet mode)
{
  auto op_rec = rec(expr.op(), mode);

  if(op_rec.p == precedencet::ATOM || op_rec.p == precedencet::PREFIX)
    return resultt{precedencet::PREFIX, s + op_rec.s};
  else
    return resultt{precedencet::PREFIX, s + '(' + op_rec.s + ')'};
}

ltl_sva_to_stringt::resultt
ltl_sva_to_stringt::infix(std::string s, const exprt &expr, modet mode)
{
  std::string result;
  bool first = true;

  for(auto &op : expr.operands())
  {
    if(first)
      first = false;
    else
      result += s;

    auto op_rec = rec(op, mode);

    if(op_rec.p == precedencet::ATOM)
      result += op_rec.s;
    else
      result += '(' + op_rec.s + ')';
  }

  return resultt{precedencet::INFIX, result};
}

static bool is_regular_abortable_sequence(const exprt &sequence)
{
  if(sequence.id() == ID_sva_boolean)
    return !has_temporal_operator(to_sva_boolean_expr(sequence).op());

  // Repetition of a Boolean is a pure regular sequence, including the
  // empty path of [*0:n] or [*0:$].
  if(sequence.id() == ID_sva_sequence_repetition_star)
  {
    const auto &body = to_sva_sequence_repetition_expr(sequence).op();
    return body.id() == ID_sva_boolean && is_regular_abortable_sequence(body);
  }

  if(sequence.id() != ID_sva_cycle_delay)
    return false;

  const auto &delay = to_sva_cycle_delay_expr(sequence);
  if(delay.is_unbounded() ||
     (delay.lhs().is_not_nil() &&
      !is_regular_abortable_sequence(delay.lhs())) ||
     !is_regular_abortable_sequence(delay.rhs()))
    return false;

  // Spot fusion (:), used for ##0, must have a tick on both sides.
  // Leave nullable operands on that boundary to another conversion.
  return !delay.from().is_zero() ||
         ((delay.lhs().is_nil() || !admits_empty(delay.lhs())) &&
          !admits_empty(delay.rhs()));
}

// IEEE 1800-2017 16.12: an abort discharges an active attempt. It
// cannot rescue a failure after its deadline or start a new attempt.
static exprt push_accept_on(const exprt &reset, const exprt &property)
{
  if(!has_temporal_operator(property))
    return or_exprt{reset, property};

  if(property.id() == ID_implies)
  {
    const auto &implication = to_implies_expr(property);
    if(!has_temporal_operator(implication.lhs()))
      return implies_exprt{
        implication.lhs(), push_accept_on(reset, implication.rhs())};
  }
  else if(
    property.id() == ID_sva_overlapped_implication ||
    property.id() == ID_sva_non_overlapped_implication)
  {
    const auto &implication = to_sva_implication_base_expr(property);
    auto consequent = push_accept_on(reset, implication.property());
    try
    {
      return SVA_abortable_implication_to_LTL(property, reset, consequent);
    }
    catch(sva_to_ltl_unsupportedt error)
    {
      const auto &sequence = implication.sequence();
      if(
        has_temporal_operator(reset) ||
        has_temporal_operator(implication.property()) ||
        !is_regular_abortable_sequence(sequence) || admits_empty(sequence))
        throw ltl_sva_to_string_unsupportedt{std::move(error.expr)};

      // Length-matching throughout checks reset at every tick of each
      // match, including delay gaps and internal zero-length repeats.
      // The abortable consequent separately checks reset at its first
      // tick, which is the following tick for a nonoverlapped implication.
      auto guarded = sva_sequence_throughout_exprt{not_exprt{reset}, sequence};
      guarded.type() = sequence.type();
      auto result = property;
      auto &result_implication = to_sva_implication_base_expr(result);
      result_implication.sequence() = std::move(guarded);
      result_implication.property() = std::move(consequent);
      return result;
    }
  }
  else if(property.id() == ID_and || property.id() == ID_or)
  {
    auto result = property;
    for(auto &op : result.operands())
      op = push_accept_on(reset, op);
    return result;
  }
  else if(property.id() == ID_X)
    return or_exprt{
      reset, X_exprt{push_accept_on(reset, to_X_expr(property).op())}};
  else if(
    property.id() == ID_sva_ranged_always || property.id() == ID_sva_s_always)
  {
    // Each due obligation must hold unless reset has occurred by its tick.
    const auto &range = to_sva_ranged_predicate_exprt(property);
    if(!range.is_unbounded())
    {
      auto first = numeric_cast_v<mp_integer>(range.from());
      auto last = range.is_range()
                    ? numeric_cast_v<mp_integer>(to_constant_expr(range.to()))
                    : first;
      const auto due = push_accept_on(reset, range.op());
      auto result = due;
      for(auto t = last; t > 0; --t)
      {
        exprt waiting = X_exprt{std::move(result)};
        if(t > first)
          waiting = and_exprt{due, std::move(waiting)};
        result = or_exprt{reset, std::move(waiting)};
      }
      return result;
    }
  }
  else if(
    property.id() == ID_sva_weak || property.id() == ID_sva_implicit_weak ||
    property.id() == ID_sva_strong || property.id() == ID_sva_implicit_strong)
  {
    const auto &seq = to_sva_sequence_property_expr_base(property).sequence();
    if(seq.id() == ID_sva_cycle_delay)
    {
      const auto &delay = to_sva_cycle_delay_expr(seq);
      if(
        !delay.is_unbounded() && delay.lhs().is_nil() &&
        delay.rhs().id() == ID_sva_boolean)
      {
        // ##[l:u] b can still match through tick u. Either it matches,
        // or an abort occurs in [0:u], including before its first possible match.
        const auto &last = delay.is_range() ? delay.to() : delay.from();
        auto abort_in_window = sva_ranged_predicate_exprt{
          ID_sva_eventually,
          natural_typet{}.zero_expr(),
          last,
          reset,
          bool_typet{}};
        return or_exprt{std::move(abort_in_window), property};
      }
    }
  }

  else if(
    (property.id() == ID_sva_eventually ||
     (property.id() == ID_sva_ranged_s_eventually &&
      !to_sva_ranged_predicate_exprt(property).is_unbounded())) &&
    !has_temporal_operator(to_sva_ranged_predicate_exprt(property).op()))
  {
    // [s_]eventually [l:u] b can still hold through tick u. Either it holds,
    // or an abort occurs in [0:u].
    const auto &range = to_sva_ranged_predicate_exprt(property);
    auto abort_in_window = sva_ranged_predicate_exprt{
      ID_sva_eventually,
      natural_typet{}.zero_expr(),
      range.is_range() ? range.to() : range.from(),
      reset,
      bool_typet{}};
    return or_exprt{std::move(abort_in_window), property};
  }

  throw ltl_sva_to_string_unsupportedt{property};
}

ltl_sva_to_stringt::resultt
ltl_sva_to_stringt::rec(const exprt &expr, modet mode)
{
  if(expr.id() == ID_sva_accept_on)
  {
    PRECONDITION(mode == PROPERTY);
    const auto &abort = to_sva_abort_expr(expr);
    return rec(push_accept_on(abort.condition(), abort.property()), mode);
  }
  else if(expr.id() == ID_sva_reject_on)
  {
    // reject_on (c) p ≡ not accept_on (c) not p (1800-2017 F.5)
    PRECONDITION(mode == PROPERTY);
    const auto &abort = to_sva_abort_expr(expr);
    return rec(
      not_exprt{push_accept_on(
        abort.condition(), property_nnf(not_exprt{abort.property()}))},
      mode);
  }
  else if(expr.id() == ID_and)
  {
    return infix("&", expr, mode);
  }
  else if(expr.id() == ID_or)
  {
    return infix("|", expr, mode);
  }
  else if(expr.id() == ID_xor)
  {
    return infix(" xor ", expr, mode);
  }
  else if(
    expr.id() == ID_equal && to_equal_expr(expr).lhs().type().id() == ID_bool)
  {
    return infix("<->", expr, mode);
  }
  else if(expr.id() == ID_implies)
  {
    return infix("->", expr, mode);
  }
  else if(expr.id() == ID_not)
  {
    return prefix("!", to_not_expr(expr), mode);
  }
  else if(expr.is_true())
  {
    // 1 is preferred, but G1 is parsed as an atom
    return resultt{precedencet::ATOM, "true"};
  }
  else if(expr.is_false())
  {
    // 0 is preferred, but G0 is parsed as an atom
    return resultt{precedencet::ATOM, "false"};
  }
  else if(expr.id() == ID_F)
  {
    PRECONDITION(mode == PROPERTY);
    return prefix("F", to_F_expr(expr), mode);
  }
  else if(expr.id() == ID_G)
  {
    PRECONDITION(mode == PROPERTY);
    return prefix("G", to_G_expr(expr), mode);
  }
  else if(expr.id() == ID_X)
  {
    PRECONDITION(mode == PROPERTY);
    return prefix("X", to_X_expr(expr), mode);
  }
  else if(expr.id() == ID_U)
  {
    PRECONDITION(mode == PROPERTY);
    return infix(" U ", expr, mode);
  }
  else if(expr.id() == ID_weak_U)
  {
    PRECONDITION(mode == PROPERTY);
    return infix(" W ", expr, mode);
  }
  else if(expr.id() == ID_R)
  {
    PRECONDITION(mode == PROPERTY);
    return infix(" R ", expr, mode);
  }
  else if(expr.id() == ID_strong_R)
  {
    PRECONDITION(mode == PROPERTY);
    return infix(" M ", expr, mode);
  }
  else if(expr.id() == ID_sva_always)
  {
    PRECONDITION(mode == PROPERTY);
    return prefix("G", to_sva_always_expr(expr), mode);
  }
  else if(expr.id() == ID_sva_ranged_always)
  {
    auto &always = to_sva_ranged_always_expr(expr);
    auto new_expr = unary_exprt{ID_sva_ranged_always, always.op()};
    auto from = numeric_cast_v<mp_integer>(always.from());
    if(!always.is_range())
      return prefix("G[" + integer2string(from) + "]", new_expr, mode);
    else if(always.is_unbounded())
      return prefix("G[" + integer2string(from) + ":]", new_expr, mode);
    else
    {
      auto to = numeric_cast_v<mp_integer>(to_constant_expr(always.to()));
      return prefix(
        "G[" + integer2string(from) + ":" + integer2string(to) + "]",
        new_expr,
        mode);
    }
  }
  else if(expr.id() == ID_sva_s_always)
  {
    auto &always = to_sva_s_always_expr(expr);
    auto new_expr = unary_exprt{ID_sva_s_always, always.op()};
    auto from = numeric_cast_v<mp_integer>(always.from());
    if(!always.is_range())
      return prefix("G[" + integer2string(from) + "]", new_expr, mode);
    else
    {
      auto to = numeric_cast_v<mp_integer>(always.to());
      return prefix(
        "G[" + integer2string(from) + ":" + integer2string(to) + "]",
        new_expr,
        mode);
    }
  }
  else if(expr.id() == ID_sva_s_eventually)
  {
    PRECONDITION(mode == PROPERTY);
    return prefix("F", to_sva_s_eventually_expr(expr), mode);
  }
  else if(
    expr.id() == ID_sva_ranged_s_eventually || expr.id() == ID_sva_eventually)
  {
    PRECONDITION(mode == PROPERTY);

    auto &eventually = to_sva_ranged_predicate_exprt(expr);
    auto new_expr = unary_exprt{expr.id(), eventually.op()};
    auto from = numeric_cast_v<mp_integer>(eventually.from());
    if(!eventually.is_range())
      return prefix("F[" + integer2string(from) + "]", new_expr, mode);
    else if(eventually.is_unbounded())
      return prefix("F[" + integer2string(from) + ":]", new_expr, mode);
    else
    {
      auto to = numeric_cast_v<mp_integer>(to_constant_expr(eventually.to()));
      return prefix(
        "F[" + integer2string(from) + ":" + integer2string(to) + "]",
        new_expr,
        mode);
    }
  }
  else if(expr.id() == ID_sva_s_nexttime)
  {
    PRECONDITION(mode == PROPERTY);
    return prefix("X", to_sva_s_nexttime_expr(expr), mode);
  }
  else if(expr.id() == ID_sva_nexttime)
  {
    PRECONDITION(mode == PROPERTY);
    return prefix("X", to_sva_nexttime_expr(expr), mode);
  }
  else if(expr.id() == ID_sva_overlapped_implication)
  {
    // maps to {f}|->g
    PRECONDITION(mode == PROPERTY);
    auto new_expr = to_sva_overlapped_implication_expr(expr);
    new_expr.sequence() = sva_sequence_property_expr_baset{
      ID_sva_implicit_weak, new_expr.sequence()};
    return infix("|->", new_expr, mode);
  }
  else if(expr.id() == ID_sva_non_overlapped_implication)
  {
    // maps to {f}|=>g
    PRECONDITION(mode == PROPERTY);
    auto new_expr = to_sva_non_overlapped_implication_expr(expr);
    new_expr.sequence() = sva_sequence_property_expr_baset{
      ID_sva_implicit_weak, new_expr.sequence()};
    return infix("|=>", new_expr, mode);
  }
  else if(expr.id() == ID_sva_overlapped_followed_by)
  {
    PRECONDITION(mode == PROPERTY);
    // 1800 2017 16.12.9
    // (a #-# b)   --->   !(a |-> !b)
    auto &followed_by = to_sva_followed_by_expr(expr);
    auto not_b = not_exprt{followed_by.consequent()};
    return rec(
      not_exprt{sva_overlapped_implication_exprt{
        followed_by.antecedent(), not_b, bool_typet{}}},
      mode);
  }
  else if(expr.id() == ID_sva_nonoverlapped_followed_by)
  {
    PRECONDITION(mode == PROPERTY);
    // 1800 2017 16.12.9
    // (a #=# b)   --->   !(a |=> !b)
    auto &followed_by = to_sva_followed_by_expr(expr);
    auto not_b = not_exprt{followed_by.consequent()};
    return rec(
      not_exprt{sva_non_overlapped_implication_exprt{
        followed_by.antecedent(), not_b, bool_typet{}}},
      mode);
  }
  else if(expr.id() == ID_sva_sequence_property)
  {
    // should have been turned into sva_implicit_weak or sva_implicit_strong
    PRECONDITION(false);
  }
  else if(expr.id() == ID_sva_s_until)
  {
    PRECONDITION(mode == PROPERTY);
    return infix(" U ", expr, mode);
  }
  else if(expr.id() == ID_sva_until)
  {
    PRECONDITION(mode == PROPERTY);
    return infix(" W ", expr, mode);
  }
  else if(expr.id() == ID_sva_s_until_with)
  {
    // This is strong release with swapped operands
    PRECONDITION(mode == PROPERTY);
    auto &until_with = to_sva_s_until_with_expr(expr);
    auto new_expr =
      strong_R_exprt{until_with.rhs(), until_with.lhs()}; // swapped
    return infix(" M ", new_expr, mode);
  }
  else if(expr.id() == ID_sva_until_with)
  {
    // This is weak release with swapped operands
    PRECONDITION(mode == PROPERTY);
    auto &until_with = to_sva_until_with_expr(expr);
    auto new_expr = R_exprt{until_with.rhs(), until_with.lhs()}; // swapped
    return infix(" R ", new_expr, mode);
  }
  else if(expr.id() == ID_sva_weak || expr.id() == ID_sva_implicit_weak)
  {
    PRECONDITION(mode == PROPERTY);
    auto &sequence = to_sva_sequence_property_expr_base(expr).sequence();
    auto op_rec = rec(sequence, SEQUENCE);

    // weak closure
    return resultt{precedencet::ATOM, '{' + op_rec.s + '}'};
  }
  else if(expr.id() == ID_sva_strong || expr.id() == ID_sva_implicit_strong)
  {
    PRECONDITION(mode == PROPERTY);
    auto &sequence = to_sva_sequence_property_expr_base(expr).sequence();
    auto op_rec = rec(sequence, SEQUENCE);

    // strong closure
    return resultt{precedencet::ATOM, "({" + op_rec.s + "}!)"};
  }
  else if(expr.id() == ID_sva_or)
  {
    // can be sequence or property
    PRECONDITION(mode == PROPERTY || mode == SEQUENCE);
    return infix("|", expr, mode);
  }
  else if(expr.id() == ID_sva_and)
  {
    // can be sequence or property
    PRECONDITION(mode == PROPERTY || mode == SEQUENCE);
    // NLM intersection
    return infix("&", expr, mode);
  }
  else if(expr.id() == ID_sva_sequence_intersect)
  {
    PRECONDITION(mode == SEQUENCE);
    return infix("&&", expr, mode);
  }
  else if(expr.id() == ID_sva_sequence_throughout)
  {
    // 1800-2017 16.9.9: `exp throughout seq' matches an interval iff seq
    // matches it and exp holds at every tick of it. `&&' is the
    // length-matching intersection, so it pins both operands to the same
    // interval; `exp[*]' then contributes one copy of exp per tick and
    // constrains the length not at all. The LHS is a Boolean condition
    // rather than a sequence -- see verilog_typecheck_sva.
    PRECONDITION(mode == SEQUENCE);
    auto &throughout = to_sva_sequence_throughout_expr(expr);
    auto condition = rec(throughout.lhs(), BOOLEAN);
    auto sequence = rec(throughout.sequence(), SEQUENCE);
    return resultt{
      precedencet::INFIX, '(' + condition.s + ")[*] && (" + sequence.s + ')'};
  }
  else if(expr.id() == ID_sva_sequence_within)
  {
    // 1800-2017 16.9.10 defines this as
    //   (1[*0:$] ##1 seq1 ##1 1[*0:$]) intersect seq2,
    // i.e. seq1 matches over some contiguous sub-interval of seq2's match,
    // with the two ends of the match padded out by anything at all. Spot
    // writes 1[*0:$] as `[*]' and ##1 as `;'.
    PRECONDITION(mode == SEQUENCE);
    auto &within = to_sva_sequence_within_expr(expr);
    auto lhs = rec(within.lhs(), SEQUENCE);
    auto rhs = rec(within.rhs(), SEQUENCE);
    return resultt{
      precedencet::INFIX, "(1[*] ; (" + lhs.s + ") ; 1[*]) && (" + rhs.s + ')'};
  }
  else if(expr.id() == ID_sva_boolean)
  {
    // can be sequence or property
    PRECONDITION(mode == PROPERTY || mode == SEQUENCE);
    return rec(to_sva_boolean_expr(expr).op(), BOOLEAN);
  }
  else if(expr.id() == ID_sva_cycle_delay)
  {
    PRECONDITION(mode == SEQUENCE);

    auto &delay = to_sva_cycle_delay_expr(expr);

    if(delay.lhs().is_nil())
    {
      // ##0 rhs is `true ##0 rhs, which does not match if rhs is empty
      if(delay.from().is_zero() && admits_empty(delay.rhs()))
        throw ltl_sva_to_string_unsupportedt{expr};

      auto new_expr = unary_exprt{expr.id(), delay.rhs()};

      if(delay.is_range()) // ##[from:to] rhs
      {
        auto from = numeric_cast_v<mp_integer>(delay.from());

        if(delay.is_unbounded()) // ##[n:$] rhs
        {
          return prefix(
            "1[*" + integer2string(from) + "..] ; ", new_expr, mode);
        }
        else
        {
          auto to = numeric_cast_v<mp_integer>(delay.to());
          PRECONDITION(to >= 0);
          return prefix(
            "1[*" + integer2string(from) + ".." + integer2string(to) + "] ; ",
            new_expr,
            mode);
        }
      }
      else // ##n rhs
      {
        auto i = numeric_cast_v<mp_integer>(delay.from());
        PRECONDITION(i >= 0);
        return prefix("1[*" + integer2string(i) + "] ; ", new_expr, mode);
      }
    }
    else // lhs is not nil
    {
      // We special-case the following for better readability:
      // f ##0 g  --> f : g
      // f ##1 g  --> f ; g
      // f ##n g  --> f ; 1[*n-1] ; b
      auto new_expr =
        binary_exprt{delay.lhs(), delay.id(), delay.rhs(), delay.type()};

      if(delay.is_range())
      {
        auto from = numeric_cast_v<mp_integer>(delay.from());

        if(from == 0)
        {
          // 1800-2017 16.9.2: f ##[0:to] g is the disjunction of f ##i g
          // for i in 0..to, and f ##0 g is the fusion f:g. Split the zero
          // off the rest: (f : g) | (f ; 1[*0..to-1] ; g).
          //
          // An lhs that admits an empty match is a different question --
          // 16.9.2.1 says (empty ##0 g) does not match at all, which the
          // fusion would not respect. Leave that unsupported rather than
          // silently wrong.
          if(delay.lhs().is_not_nil() && admits_empty(delay.lhs()))
            throw ltl_sva_to_string_unsupportedt{expr};

          auto fusion = infix(" : ", new_expr, mode);

          if(delay.is_unbounded()) // f ##[0:$] g
          {
            auto rest = infix(" ; 1[*] ; ", new_expr, mode);
            return resultt{
              precedencet::INFIX, '(' + fusion.s + ") | (" + rest.s + ')'};
          }

          auto to = numeric_cast_v<mp_integer>(delay.to());
          PRECONDITION(to >= 0);

          if(to == 0) // f ##[0:0] g is just the fusion
            return fusion;

          auto rest = infix(
            " ; 1[*0.." + integer2string(to - 1) + "] ; ", new_expr, mode);
          return resultt{
            precedencet::INFIX, '(' + fusion.s + ") | (" + rest.s + ')'};
        }
        else if(delay.is_unbounded()) // f ##[n:$] g
        {
          return infix(
            " ; 1[*" + integer2string(from - 1) + "..] ; ", new_expr, mode);
        }
        else // f ##[from:to] g
        {
          auto to = numeric_cast_v<mp_integer>(delay.to());
          PRECONDITION(to >= 0);
          return infix(
            " ; 1[*" + integer2string(from - 1) + ".." +
              integer2string(to - 1) + "] ; ",
            new_expr,
            mode);
        }
      }
      else // f ##n g
      {
        auto n = numeric_cast_v<mp_integer>(delay.from());
        PRECONDITION(n >= 0);
        if(n == 0)
          return infix(" : ", new_expr, mode);
        else if(n == 1)
          return infix(" ; ", new_expr, mode);
        else
        {
          return infix(
            " ; 1[*" + integer2string(n - 1) + "] ; ", new_expr, mode);
        }
      }
    }
  }
  else if(expr.id() == ID_sva_cycle_delay_star) // ##[*] something
  {
    // ##[*] x ---> 1[*] ; x
    PRECONDITION(mode == SEQUENCE);

    auto &cycle_delay_expr = to_sva_cycle_delay_star_expr(expr);
    if(cycle_delay_expr.has_lhs())
    {
      // w ##[*] x is w ##[0:$] x (1800-2017 16.9.2), which matches with
      // zero delay.  Emitting "w : 1[*] ; x" is wrong, as Spot parses this
      // as "{w : 1[*]} ; x", requiring x to start at least one cycle after
      // w, so the zero-delay case is lost.  We instead decompose into the
      // zero-delay (fusion) case and the positive-delay case:
      //   w ##[0:$] x ---> (w ##0 x) | (w ##[1:$] x)
      auto zero_delay = sva_cycle_delay_exprt{
        cycle_delay_expr.lhs(),
        from_integer(0, integer_typet{}),
        cycle_delay_expr.rhs()};
      auto positive_delay = sva_cycle_delay_plus_exprt{
        cycle_delay_expr.lhs(), cycle_delay_expr.rhs()};
      return rec(
        sva_or_exprt{
          std::move(zero_delay),
          std::move(positive_delay),
          verilog_sva_sequence_typet{}},
        mode);
    }
    else
      return rec(cycle_delay_expr.lower(), mode);
  }
  else if(expr.id() == ID_sva_cycle_delay_plus) // ##[+] something
  {
    // ##[+] x ---> 1[+] ; x
    // w ##[+] x ---> w ; 1[*] ; x, as w may be an empty match
    PRECONDITION(mode == SEQUENCE);

    auto &cycle_delay_expr = to_sva_cycle_delay_plus_expr(expr);
    if(cycle_delay_expr.has_lhs())
    {
      auto new_expr = binary_exprt{
        cycle_delay_expr.lhs(),
        ID_sva_cycle_delay_plus,
        cycle_delay_expr.rhs()};
      return infix(" ; 1[*] ; ", new_expr, mode);
    }
    else
    {
      auto new_expr =
        unary_exprt{ID_sva_cycle_delay_plus, cycle_delay_expr.rhs()};
      return prefix("1[+] ; ", new_expr, mode);
    }
  }
  else if(expr.id() == ID_if)
  {
    // c ? x : y  --->  (c∧x)∨(¬c∧y)
    auto &if_expr = to_if_expr(expr);
    auto a1 = and_exprt{if_expr.cond(), if_expr.true_case()};
    auto a2 = and_exprt{not_exprt{if_expr.cond()}, if_expr.false_case()};
    return rec(or_exprt{a1, a2}, mode);
  }
  else if(
    expr.id() ==
    ID_sva_sequence_repetition_star) // [*] or [*n] or [*x:y] or [*x:$]
  {
    PRECONDITION(mode == SEQUENCE);
    auto &repetition = to_sva_sequence_repetition_star_expr(expr);
    unary_exprt new_expr{ID_sva_sequence_repetition_star, repetition.op()};
    if(!repetition.repetitions_given())
    {
      return suffix("[*]", new_expr, mode);
    }
    else if(repetition.is_empty_match())
    {
      return resultt{precedencet::ATOM, "[*0]"};
    }
    else if(repetition.is_singleton())
    {
      auto n = numeric_cast_v<mp_integer>(repetition.repetitions());
      return suffix("[*" + integer2string(n) + "]", new_expr, mode);
    }
    else if(repetition.is_bounded_range())
    {
      auto from = numeric_cast_v<mp_integer>(repetition.from());
      auto to = numeric_cast_v<mp_integer>(repetition.to());
      return suffix(
        "[*" + integer2string(from) + ".." + integer2string(to) + "]",
        new_expr,
        mode);
    }
    else if(repetition.is_unbounded())
    {
      auto from = numeric_cast_v<mp_integer>(repetition.from());
      return suffix("[*" + integer2string(from) + "..]", new_expr, mode);
    }
    else
      DATA_INVARIANT(false, "unexpected sva_sequence_repetition_star");
  }
  else if(expr.id() == ID_sva_sequence_repetition_plus) // something[+]
  {
    PRECONDITION(mode == SEQUENCE);

    auto new_expr = unary_exprt{
      ID_sva_sequence_repetition_plus,
      to_sva_sequence_repetition_plus_expr(expr).op()};
    return suffix("[+]", new_expr, mode);
  }
  else if(expr.id() == ID_sva_sequence_goto_repetition) // something[->n]
  {
    PRECONDITION(mode == SEQUENCE);

    auto &repetition = to_sva_sequence_goto_repetition_expr(expr);
    unary_exprt new_expr{ID_sva_sequence_goto_repetition, repetition.op()};
    if(repetition.is_singleton())
    {
      auto n = numeric_cast_v<mp_integer>(repetition.repetitions());
      return suffix("[->" + integer2string(n) + "]", new_expr, mode);
    }
    else if(repetition.is_bounded_range())
    {
      auto from = numeric_cast_v<mp_integer>(repetition.from());
      auto to = numeric_cast_v<mp_integer>(repetition.to());
      return suffix(
        "[->" + integer2string(from) + ".." + integer2string(to) + "]",
        new_expr,
        mode);
    }
    else if(repetition.is_unbounded())
    {
      auto from = numeric_cast_v<mp_integer>(repetition.from());
      return suffix("[->" + integer2string(from) + "..]", new_expr, mode);
    }
    else
      DATA_INVARIANT(false, "unexpected sva_sequence_goto_repetition");
  }
  else if(
    expr.id() == ID_sva_sequence_non_consecutive_repetition) // something[=n]
  {
    PRECONDITION(mode == SEQUENCE);

    auto &repetition = to_sva_sequence_non_consecutive_repetition_expr(expr);
    unary_exprt new_expr{
      ID_sva_sequence_non_consecutive_repetition, repetition.op()};
    if(repetition.is_singleton())
    {
      auto n = numeric_cast_v<mp_integer>(repetition.repetitions());
      return suffix("[=" + integer2string(n) + "]", new_expr, mode);
    }
    else if(repetition.is_bounded_range())
    {
      auto from = numeric_cast_v<mp_integer>(repetition.from());
      auto to = numeric_cast_v<mp_integer>(repetition.to());
      return suffix(
        "[=" + integer2string(from) + ".." + integer2string(to) + "]",
        new_expr,
        mode);
    }
    else if(repetition.is_unbounded())
    {
      auto from = numeric_cast_v<mp_integer>(repetition.from());
      return suffix("[=" + integer2string(from) + "..]", new_expr, mode);
    }
    else
      DATA_INVARIANT(
        false, "unexpected sva_sequence_non_consecutive_repetition");
  }
  else if(expr.id() == ID_sva_sequence_first_match) // first_match(...)
  {
    PRECONDITION(mode == SEQUENCE);
    auto &sequence = to_sva_sequence_first_match_expr(expr).sequence();
    auto op_rec = rec(sequence, mode);
    return resultt{precedencet::ATOM, "first_match(" + op_rec.s + ')'};
  }
  else if(!is_temporal_operator(expr))
  {
    auto number = atoms.number(expr);

    // a0, a1, a2, a3, a4, ...
    std::string s = "a" + std::to_string(number);

    return resultt{precedencet::ATOM, s};
  }
  else
  {
    throw ltl_sva_to_string_unsupportedt{expr};
  }
}
