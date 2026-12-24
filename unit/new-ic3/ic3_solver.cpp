/*******************************************************************\

Module: IC3 Solver Unit Tests

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/std_types.h>

#include <new-ic3/ic3_solver.h>
#include <new-ic3/initial_model_cache.h>
#include <testing-utils/use_catch.h>

#include <random>

/// Helper: build a netlist with a single 1-bit latch. The latch's
/// current-state is AIG node 0, next-state is `next_lit`. The
/// property literal is `prop_lit`. Initial state is constrained to
/// `init_lit` (a literal over the latch's current-state node).
static netlistt make_single_latch_netlist(
  literalt next_lit,
  literalt init_lit,
  literalt prop_lit)
{
  netlistt netlist;

  // Node 0: primary input (represents the current-state bit)
  literalt current = netlist.new_input();
  REQUIRE(current.var_no() == 0);

  // Register the latch in the var_map.
  var_mapt::vart var;
  var.vartype = var_mapt::vart::vartypet::LATCH;
  var.type = typet(ID_bool);
  var.bits.resize(1);
  var.bits[0].current = current;
  var.bits[0].next = next_lit;
  netlist.var_map.map.emplace("latch0", var);
  netlist.var_map.add("latch0", 0, var);

  // Initial state constraint
  netlist.initial.push_back(init_lit);

  return netlist;
}

SCENARIO("ic3_solvert proves a trivially safe property")
{
  GIVEN("A 1-bit latch initialized to 0 with next=current, property = !latch")
  {
    // Latch: current = node 0, next = node 0 (stays the same)
    // Init: latch = 0 (i.e., !current)
    // Property: !latch (i.e., !current) — always true since latch stays 0
    literalt current{0, false};
    literalt prop_lit = !current; // property is !latch, always true

    auto netlist = make_single_latch_netlist(current, !current, prop_lit);

    null_message_handlert mh;
    ic3_solvert solver(std::move(netlist), prop_lit, mh);

    THEN("IC3 proves the property")
    {
      REQUIRE(solver.solve().outcome == ic3_resultt::outcomet::PROVED);
    }
  }
}

SCENARIO("ic3_solvert refutes a property violated in the initial state")
{
  GIVEN("A 1-bit latch initialized to 1, property = !latch")
  {
    // Latch: current = node 0, next = node 0 (stays the same)
    // Init: latch = 1 (i.e., current is positive)
    // Property: !latch — violated immediately
    literalt current{0, false};
    literalt prop_lit = !current;

    auto netlist = make_single_latch_netlist(current, current, current);

    null_message_handlert mh;
    ic3_solvert solver(std::move(netlist), prop_lit, mh);

    THEN("IC3 refutes the property with a single-state counterexample")
    {
      auto result = solver.solve();
      REQUIRE(result.outcome == ic3_resultt::outcomet::REFUTED);
      REQUIRE(result.counterexample_length == 1);
    }
  }
}

SCENARIO("ic3_solvert refutes a property violated after one step")
{
  GIVEN("A 1-bit latch initialized to 0, next=1, property = !latch")
  {
    // Latch: current = node 0, next = const_literal(true) (flips to 1)
    // Init: latch = 0
    // Property: !latch — holds initially but violated at step 1
    literalt current{0, false};
    literalt prop_lit = !current;

    auto netlist =
      make_single_latch_netlist(const_literal(true), !current, prop_lit);

    null_message_handlert mh;
    ic3_solvert solver(std::move(netlist), prop_lit, mh);

    THEN("IC3 refutes the property with a two-state counterexample")
    {
      auto result = solver.solve();
      REQUIRE(result.outcome == ic3_resultt::outcomet::REFUTED);
      REQUIRE(result.counterexample_length == 2);
    }
  }
}

SCENARIO("ic3_solvert proves a property on a two-latch system")
{
  GIVEN("Two latches: a toggles, b stays 0; property = !b")
  {
    netlistt netlist;

    // Node 0: latch a (toggles)
    literalt a_current = netlist.new_input();
    // Node 1: latch b (stays 0)
    literalt b_current = netlist.new_input();

    // a's next = !a (toggle)
    literalt a_next = !a_current;
    // b's next = b (stays the same)
    literalt b_next = b_current;

    // Register latch a
    var_mapt::vart var_a;
    var_a.vartype = var_mapt::vart::vartypet::LATCH;
    var_a.type = typet(ID_bool);
    var_a.bits.resize(1);
    var_a.bits[0].current = a_current;
    var_a.bits[0].next = a_next;
    netlist.var_map.map.emplace("a", var_a);
    netlist.var_map.add("a", 0, var_a);

    // Register latch b
    var_mapt::vart var_b;
    var_b.vartype = var_mapt::vart::vartypet::LATCH;
    var_b.type = typet(ID_bool);
    var_b.bits.resize(1);
    var_b.bits[0].current = b_current;
    var_b.bits[0].next = b_next;
    netlist.var_map.map.emplace("b", var_b);
    netlist.var_map.add("b", 0, var_b);

    // Init: a=0, b=0
    netlist.initial.push_back(!a_current);
    netlist.initial.push_back(!b_current);

    // Property: !b (always true since b stays 0)
    literalt prop_lit = !b_current;

    null_message_handlert mh;
    ic3_solvert solver(std::move(netlist), prop_lit, mh);

    THEN("IC3 proves the property")
    {
      REQUIRE(solver.solve().outcome == ic3_resultt::outcomet::PROVED);
    }
  }
}

SCENARIO("ic3_solvert proves a property requiring inductive strengthening")
{
  GIVEN("A 2-bit counter that stays in {0,1,2}, property = counter != 3")
  {
    netlistt netlist;

    // Node 0: bit 0 of counter
    literalt b0 = netlist.new_input();
    // Node 1: bit 1 of counter
    literalt b1 = netlist.new_input();
    // Node 2: input (nondeterministic choice to increment or not)
    literalt inp = netlist.new_input();

    // Counter increments when inp=1, saturates at 2.
    // next_b0 = b0 XOR (inp AND !b1)
    //         = b0 XOR (inp AND !b1)
    // next_b1 = b1 XOR (b0 AND inp AND !b1)
    //
    // Simpler encoding: use AND gates in the AIG.
    // !b1
    literalt not_b1 = !b1;

    // inp AND !b1 (only increment if counter < 2, i.e. b1=0)
    literalt inc = netlist.new_and_node(inp, not_b1);

    // b0 XOR inc = (b0 AND !inc) OR (!b0 AND inc)
    //            = !( !(b0 AND !inc) AND !(!b0 AND inc) )
    //            -- build with AND nodes
    literalt b0_and_not_inc = netlist.new_and_node(b0, !inc);
    literalt not_b0_and_inc = netlist.new_and_node(!b0, inc);
    // XOR = !(!a AND !b) when a,b are the two AND terms... no.
    // XOR(a,b) = (a OR b) AND !(a AND b)
    // OR(a,b) = !(!a AND !b)
    literalt or_node = !netlist.new_and_node(!b0_and_not_inc, !not_b0_and_inc);
    // a AND b cannot both be true (they share b0/!b0), so XOR = OR here
    literalt next_b0 = or_node;

    // b0 AND inc (carry into bit 1)
    literalt carry = netlist.new_and_node(b0, inc);

    // b1 XOR carry
    literalt b1_and_not_carry = netlist.new_and_node(b1, !carry);
    literalt not_b1_and_carry = netlist.new_and_node(!b1, carry);
    literalt next_b1 =
      !netlist.new_and_node(!b1_and_not_carry, !not_b1_and_carry);

    // Register latches
    var_mapt::vart var_b0;
    var_b0.vartype = var_mapt::vart::vartypet::LATCH;
    var_b0.type = typet(ID_bool);
    var_b0.bits.resize(1);
    var_b0.bits[0].current = b0;
    var_b0.bits[0].next = next_b0;
    netlist.var_map.map.emplace("b0", var_b0);
    netlist.var_map.add("b0", 0, var_b0);

    var_mapt::vart var_b1;
    var_b1.vartype = var_mapt::vart::vartypet::LATCH;
    var_b1.type = typet(ID_bool);
    var_b1.bits.resize(1);
    var_b1.bits[0].current = b1;
    var_b1.bits[0].next = next_b1;
    netlist.var_map.map.emplace("b1", var_b1);
    netlist.var_map.add("b1", 0, var_b1);

    // Register input
    var_mapt::vart var_inp;
    var_inp.vartype = var_mapt::vart::vartypet::INPUT;
    var_inp.type = typet(ID_bool);
    var_inp.bits.resize(1);
    var_inp.bits[0].current = inp;
    var_inp.bits[0].next = inp;
    netlist.var_map.map.emplace("inp", var_inp);
    netlist.var_map.add("inp", 0, var_inp);

    // Init: counter = 0
    netlist.initial.push_back(!b0);
    netlist.initial.push_back(!b1);

    // Property: counter != 3, i.e., !(b0 AND b1) = !b0 OR !b1 = NAND
    literalt prop_lit = !netlist.new_and_node(b0, b1);

    null_message_handlert mh;
    ic3_solvert solver(std::move(netlist), prop_lit, mh);

    THEN("IC3 proves the property (requires inductive strengthening)")
    {
      REQUIRE(solver.solve().outcome == ic3_resultt::outcomet::PROVED);
    }
  }
}

SCENARIO("ic3_solvert reports the length of a deeper counterexample")
{
  GIVEN("A 2-bit counter that increments every cycle, property = counter != 3")
  {
    netlistt netlist;

    // Node 0: bit 0 of counter
    literalt b0 = netlist.new_input();
    // Node 1: bit 1 of counter
    literalt b1 = netlist.new_input();

    // The counter increments unconditionally:
    // next_b0 = !b0
    literalt next_b0 = !b0;

    // next_b1 = b1 XOR b0, built with AND nodes
    literalt b1_and_not_b0 = netlist.new_and_node(b1, !b0);
    literalt not_b1_and_b0 = netlist.new_and_node(!b1, b0);
    literalt next_b1 = !netlist.new_and_node(!b1_and_not_b0, !not_b1_and_b0);

    // Register latches
    var_mapt::vart var_b0;
    var_b0.vartype = var_mapt::vart::vartypet::LATCH;
    var_b0.type = bool_typet{};
    var_b0.bits.resize(1);
    var_b0.bits[0].current = b0;
    var_b0.bits[0].next = next_b0;
    netlist.var_map.map.emplace("b0", var_b0);
    netlist.var_map.add("b0", 0, var_b0);

    var_mapt::vart var_b1;
    var_b1.vartype = var_mapt::vart::vartypet::LATCH;
    var_b1.type = bool_typet{};
    var_b1.bits.resize(1);
    var_b1.bits[0].current = b1;
    var_b1.bits[0].next = next_b1;
    netlist.var_map.map.emplace("b1", var_b1);
    netlist.var_map.add("b1", 0, var_b1);

    // Init: counter = 0
    netlist.initial.push_back(!b0);
    netlist.initial.push_back(!b1);

    // Property: counter != 3, i.e., !(b0 AND b1)
    literalt prop_lit = !netlist.new_and_node(b0, b1);

    null_message_handlert mh;
    ic3_solvert solver(std::move(netlist), prop_lit, mh);

    THEN("IC3 refutes the property with a four-state counterexample")
    {
      // The system is deterministic with a unique initial state, so
      // the only counterexample is 0, 1, 2, 3: four states.
      auto result = solver.solve();
      REQUIRE(result.outcome == ic3_resultt::outcomet::REFUTED);
      REQUIRE(result.counterexample_length == 4);
    }
  }
}

TEST_CASE("An IC3 initial SAT cache matches one signed model")
{
  null_message_handlert mh;
  satcheck_no_simplifiert solver(mh);
  const auto x = solver.new_variable();
  const auto y = solver.new_variable();
  const auto input = solver.new_variable();
  const auto omitted = solver.new_variable();
  solver.lcnf({!x, y});
  solver.lcnf({x, !y});
  solver.lcnf({input});

  using resultt = propt::resultt;
  const bvt cube{x, y, input};
  initial_model_cachet cache{solver, {x.var_no(), y.var_no(), input.var_no()}};
  const auto read = [&](literalt literal) { return solver.l_get(literal); };

  REQUIRE(solver.prop_solve(cube) == resultt::P_SATISFIABLE);
  cache.capture(solver, read);
  CHECK(cache.matches(solver, cube));
  CHECK_FALSE(cache.matches(solver, {x, !y}));
  CHECK_FALSE(cache.matches(solver, {x, !x}));
  CHECK_FALSE(cache.matches(solver, {x, !input}));
  CHECK_FALSE(cache.matches(solver, {omitted}));
  CHECK_FALSE(cache.matches(solver, {!omitted}));
  CHECK_FALSE(cache.matches(solver, {const_literal(false)}));

  REQUIRE(solver.prop_solve({x, !y}) == resultt::P_UNSATISFIABLE);
  CHECK(cache.matches(solver, cube));
  REQUIRE(solver.prop_solve(cube) == resultt::P_SATISFIABLE);
  CHECK(solver.l_get(y).is_true());

  cache.capture(
    solver,
    [&](literalt literal)
    { return literal == y ? tvt::unknown() : read(literal); });
  CHECK_FALSE(cache.matches(solver, cube));

  cache.capture(solver, read);
  REQUIRE(cache.matches(solver, cube));
  satcheck_no_simplifiert alternate(mh);
  for(unsigned i = 0; i < 4; ++i)
    (void)alternate.new_variable();
  alternate.lcnf({!input});
  CHECK_FALSE(cache.matches(alternate, cube));
  CHECK(alternate.prop_solve(cube) == resultt::P_UNSATISFIABLE);

  (void)solver.new_variable();
  CHECK_FALSE(cache.matches(solver, cube));
}

TEST_CASE("The invariant of a proof satisfies the three proof obligations")
{
  // Random netlists with four latches, two inputs and up to two constraints,
  // small enough to try all states and inputs
  constexpr std::size_t latches = 4, variables = 6, gates = 14;
  std::mt19937 random{1};
  std::size_t proved = 0, clauses = 0;

  for(std::size_t run = 0; run < 1000; run++)
  {
    netlistt netlist;
    const auto literal = [&](std::size_t nodes)
    { return literalt(random() % nodes, random() % 2 != 0); };

    for(std::size_t i = 0; i < variables; i++)
      netlist.new_input();
    for(std::size_t i = 0; i < gates; i++)
    {
      const auto a = literal(netlist.number_of_nodes());
      netlist.new_and_node(a, literal(netlist.number_of_nodes()));
    }
    const auto nodes = netlist.number_of_nodes();

    for(std::size_t i = 0; i < variables; i++)
    {
      using vartypet = var_mapt::vart::vartypet;
      var_mapt::vart var;
      var.vartype = i < latches ? vartypet::LATCH : vartypet::INPUT;
      var.type = bool_typet{};
      // the literal of a latch may be negated
      const literalt current(i, i == 1);
      var.bits.push_back({current, i < latches ? literal(nodes) : current});
      const auto name = "v" + std::to_string(i);
      netlist.var_map.map.emplace(name, var);
      netlist.var_map.add(name, 0, var);
      if(i < latches && random() % 4 != 0)
        netlist.initial.push_back(literalt(i, random() % 2 != 0));
    }
    for(auto i = random() % 3; i > 0; i--)
      netlist.constraints.push_back(literal(nodes));
    const auto property = literal(nodes);

    null_message_handlert mh;
    ic3_solvert solver(netlist, property, mh);
    if(solver.solve().outcome != ic3_resultt::outcomet::PROVED)
      continue;
    const auto invariant = solver.invariant(netlist);
    REQUIRE(!solver.needs_property());
    proved++;
    clauses += invariant.size();

    // the values of all nodes for each value of the latches and inputs
    std::vector<std::vector<bool>> values;
    for(std::size_t v = 0; v < (1u << variables); v++)
    {
      std::vector<bool> value;
      const auto of = [&](literalt l)
      { return l.is_constant() ? l.is_true() : value[l.var_no()] != l.sign(); };
      for(std::size_t n = 0; n < nodes; n++)
        value.push_back(
          n < variables ? (v >> n) % 2 != 0
                        : of(netlist.nodes[n].a) && of(netlist.nodes[n].b));
      values.push_back(std::move(value));
    }

    const auto all = [&](std::size_t v, const bvt &literals)
    {
      return std::all_of(
        literals.begin(),
        literals.end(),
        [&](literalt l) { return values[v][l.var_no()] != l.sign(); });
    };
    const auto invariant_holds = [&](std::size_t v)
    {
      return std::none_of(
        invariant.begin(),
        invariant.end(),
        [&](const clauset &clause) { return all(v, negate_cube(clause)); });
    };

    for(std::size_t v = 0; v < values.size(); v++)
    {
      if(!all(v, netlist.constraints))
        continue;
      if(all(v, netlist.initial))
        CHECK(invariant_holds(v));
      if(!invariant_holds(v))
        continue;
      CHECK(all(v, {property}));
      std::size_t next = 0;
      for(std::size_t i = 0; i < latches; i++)
      {
        const auto &bit =
          netlist.var_map.map.at("v" + std::to_string(i)).bits[0];
        if(all(v, {bit.next}) != bit.current.sign())
          next |= std::size_t{1} << i;
      }
      CHECK(invariant_holds(next));
    }
  }

  CHECK(proved > 100);
  CHECK(clauses > 100);
}
