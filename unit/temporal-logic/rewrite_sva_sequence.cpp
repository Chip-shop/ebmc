/*******************************************************************\

Module: Rewrite SVA Sequences

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/mathematical_types.h>

#include <temporal-logic/rewrite_sva_sequence.h>
#include <testing-utils/use_catch.h>
#include <verilog/sva_expr.h>

SCENARIO("Checking whether an SVA sequence admits an empty match")
{
  auto p = sva_boolean_exprt{
    symbol_exprt{"p", bool_typet{}}, verilog_sva_sequence_typet{}};
  auto q = sva_boolean_exprt{
    symbol_exprt{"q", bool_typet{}}, verilog_sva_sequence_typet{}};

  GIVEN("A boolean formula")
  {
    REQUIRE(admits_empty(p) == false);
  }

  GIVEN("p ##0 q")
  {
    auto seq = sva_cycle_delay_exprt{p, from_integer(0, natural_typet{}), q};
    REQUIRE(admits_empty(seq) == false);
  }

  GIVEN("p[*] ##n q[*]")
  {
    auto p_star = sva_sequence_repetition_star_exprt{p};
    auto q_star = sva_sequence_repetition_star_exprt{q};
    auto delay = [](int n) { return from_integer(n, natural_typet{}); };
    auto admits_empty_range = [&](int from, int to)
    {
      return admits_empty(
        sva_cycle_delay_exprt{p_star, delay(from), delay(to), q_star});
    };

    REQUIRE(admits_empty(sva_cycle_delay_exprt{p_star, delay(1), q_star}));
    REQUIRE(!admits_empty(sva_cycle_delay_exprt{p_star, delay(2), q_star}));
    REQUIRE(admits_empty_range(0, 1));
    REQUIRE(!admits_empty_range(0, 0));
    REQUIRE(!admits_empty_range(2, 3));
  }

  GIVEN("p[+]")
  {
    auto seq = sva_sequence_repetition_plus_exprt{p};
    REQUIRE(admits_empty(seq) == false);
    REQUIRE(admits_empty(seq.lower()) == false);
  }

  GIVEN("(p[*])[+]")
  {
    auto star = sva_sequence_repetition_star_exprt{p};
    auto seq = sva_sequence_repetition_plus_exprt{star};
    REQUIRE(admits_empty(seq) == true);
  }

  GIVEN("p[*]")
  {
    auto seq = sva_sequence_repetition_star_exprt{p};
    REQUIRE(admits_empty(seq) == true);
  }
}
