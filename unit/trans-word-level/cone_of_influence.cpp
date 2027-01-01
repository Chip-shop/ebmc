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

  SECTION("Shared monitor branches are visited once per node")
  {
    exprt branch = zero;
    for(unsigned i = 0; i < 40; ++i)
      branch = if_exprt{data, branch, branch};
    tr.trans() = equal_exprt{next_symbol_exprt{state}, branch};
    REQUIRE(cone_of_influence(tr, {data}).statistics.constraints_kept() == 0);
  }

  SECTION("Two total writers can still conflict")
  {
    tr.trans() = and_exprt{update, equal_exprt{next_symbol_exprt{state}, zero}};
    REQUIRE(cone_of_influence(tr, {reset}, {}, {}, true).trans == tr);
  }
}

SCENARIO("Closures share a read-only index but grow independently")
{
  const symbol_exprt a{"a", bool_typet{}}, b{"b", bool_typet{}},
    q{"q", bool_typet{}}, w{"w", bool_typet{}};
  const equal_exprt update{next_symbol_exprt{q}, a}, driver{w, q};
  const transt tr{ID_trans, and_exprt{driver, not_exprt{b}}, true_exprt{},
                  update, typet{}};
  const cone_of_influence_indext index{tr, {}, {}, true};
  auto base = index.closure();
  base.extend({a});
  auto active = base;
  active.extend({w});
  REQUIRE(active.result().statistics.constraints_kept() == 2);
  REQUIRE(active.retained().count(q.identifier()));
  REQUIRE(base.result().statistics.constraints_kept() == 0);
  REQUIRE(index.closure().retained().empty());
  REQUIRE(index.is_free("a"));
  REQUIRE_FALSE(index.is_free("b"));
  REQUIRE_FALSE(index.is_free("w"));
  REQUIRE(index.definitions_of("q") == exprt::operandst{update});
  REQUIRE(base.has_dropped_general_constraints());
  base.extend({}, true);
  REQUIRE_FALSE(base.has_dropped_general_constraints());
  REQUIRE(base.result().statistics.constraints_kept() == 1);
  REQUIRE(active.has_dropped_general_constraints());
  active.extend({b});
  REQUIRE_FALSE(active.has_dropped_general_constraints());
  REQUIRE(active.result().trans == tr);
}
