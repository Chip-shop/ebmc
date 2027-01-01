#include <testing-utils/use_catch.h>

#include <util/arith_tools.h>
#include <util/mathematical_types.h>

#include <trans-word-level/cone_of_influence.h>
#include <trans-word-level/next_symbol.h>

SCENARIO("A total range monitor does not connect unrelated reset users")
{
  const integer_range_typet range{0, 2};
  const symbol_exprt state{"monitor", range}, reset{"reset", bool_typet{}},
    data{"data", bool_typet{}};
  const auto zero = range.zero_expr();
  const equal_exprt init{state, zero};
  const equal_exprt update{
    next_symbol_exprt{state},
    if_exprt{reset, zero, if_exprt{data, range.one_expr(), from_integer(2, range)}}};
  transt tr{ID_trans, true_exprt{}, init, update, typet{}};

  for(bool connected : {false, true})
  {
    REQUIRE(cone_of_influence(tr, {reset}, {}, {}, connected)
              .statistics.constraints_kept() == 0);
    REQUIRE(cone_of_influence(tr, {state}, {}, {}, connected).trans == tr);
  }

  SECTION("A non-total branch may constrain the design")
  {
    const symbol_exprt wider{"wider", integer_range_typet{0, 3}};
    tr.trans() = equal_exprt{
      next_symbol_exprt{state}, if_exprt{reset, zero, typecast_exprt{wider, range}}};
    REQUIRE(cone_of_influence(tr, {reset}, {}, {}, true).trans == tr);
  }

  SECTION("Two total writers can still conflict")
  {
    tr.trans() = and_exprt{update, equal_exprt{next_symbol_exprt{state}, zero}};
    REQUIRE(cone_of_influence(tr, {reset}, {}, {}, true).trans == tr);
  }
}
