/*******************************************************************\

Module: Demand-driven assumption cone tests

\*******************************************************************/

#include <testing-utils/use_catch.h>

#include <ebmc/ebmc_parse_options.h>
#include <ebmc/ic3_property_checker.h>
#include <ebmc/k_induction.h>
#include <trans-word-level/next_symbol.h>
#include <verilog/sva_expr.h>
#include <verilog/verilog_types.h>

#include <sstream>

namespace
{
struct fixturet
{
  transition_systemt system;
  ebmc_propertiest properties;
  cmdlinet options;
  std::ostringstream log;

  fixturet()
  {
    symbolt top{"top", module_typet{}, ID_Verilog};
    top.module = "top";
    REQUIRE_FALSE(system.symbol_table.add(top));
    system.main_symbol = &system.symbol_table.lookup_ref("top");
    const char *args[] = {"ebmc", "--coi", "--coi-lazy-assumptions"};
    REQUIRE_FALSE(options.parse(3, args, EBMC_OPTIONS));
  }

  symbol_exprt signal(const std::string &name, exprt initial = nil_exprt{})
  {
    symbolt s{"top." + name, bool_typet{}, ID_Verilog};
    s.module = "top";
    s.base_name = name;
    s.is_input = initial.is_nil();
    s.is_state_var = !s.is_input;
    REQUIRE_FALSE(system.symbol_table.add(s));
    if(s.is_input)
      to_module_type(system.symbol_table.get_writeable_ref("top").type)
        .ports().emplace_back(s.name, name, s.type, ID_input);
    else
    {
      auto &init = system.trans_expr.init();
      init = and_exprt{init, equal_exprt{s.symbol_expr(), initial}};
    }
    return s.symbol_expr();
  }

  void update(const symbol_exprt &q, const exprt &value)
  {
    auto &next = system.trans_expr.trans();
    next = and_exprt{next, equal_exprt{next_symbol_exprt{q}, value}};
  }

  void assume(const exprt &expr, bool pinned = false)
  {
    auto &a = properties.properties.emplace_back();
    a.identifier = a.name = "assume" + std::to_string(properties.properties.size());
    a.normalized_expr = sva_always_exprt{expr};
    a.original_expr = sva_assume_exprt{a.normalized_expr};
    a.assumed();
    a.pinned_assumption = pinned;
  }

  ebmc_propertiest::propertyt
  check(const exprt &expr, bool induction = false, bool cover = false)
  {
    auto &p = properties.properties.emplace_back();
    p.identifier = p.name = "goal";
    p.normalized_expr = sva_always_exprt{expr};
    p.original_expr = cover ? exprt{sva_cover_exprt{not_exprt{expr}}}
                            : p.normalized_expr;
    stream_message_handlert messages{log};
    messages.set_verbosity(9);
    if(induction)
    {
      options.set("bound", "1");
      return k_induction(options, system, properties, messages).properties.back();
    }
    return ic3_property_checker(options, system, properties, messages)
      .properties.back();
  }

  bool saw(const std::string &text) const
  {
    return log.str().find(text) != std::string::npos;
  }
};
} // namespace

SCENARIO("Lazy COI starts with contained assumptions and pins lemmas")
{
  fixturet f;
  const auto a = f.signal("a"), u = f.signal("u");
  const auto q = f.signal("q", false_exprt{});
  f.update(q, u);
  f.assume(a);
  f.assume(u, true);
  f.assume(implies_exprt{u, q});

  SECTION("The default seed skips a disconnected driver")
  {
    REQUIRE(f.check(a).is_proved());
    REQUIRE(f.saw("iter 0: used 2/3"));
    REQUIRE(f.saw("Latches: 0,"));
    REQUIRE_FALSE(f.saw("iter 1"));
  }
  SECTION("Empty still includes the pinned lemma")
  {
    f.options.set("coi-lazy-assumptions-seed", "empty");
    REQUIRE(f.check(a).is_proved());
    REQUIRE(f.saw("iter 0: used 1/3"));
    REQUIRE(f.saw("stage1_concrete"));
    REQUIRE(f.saw("+assume assume1"));
  }
}

SCENARIO("Lazy COI extends the contained seed with monitor definitions")
{
  fixturet f;
  const auto a = f.signal("a"), history = f.signal("history", false_exprt{});
  f.system.symbol_table.get_writeable_ref(history.identifier()).is_auxiliary =
    true;
  f.update(history, a);
  f.assume(equal_exprt{a, history});
  REQUIRE(f.check(not_exprt{a}).is_proved());
  REQUIRE(f.saw("iter 0: used 1/1"));
  REQUIRE(f.saw("Latches: 1,"));
}

SCENARIO("Lazy COI jointly synthesizes inputs without the dropped RTL")
{
  fixturet f;
  const auto x = f.signal("x"), valid = f.signal("valid"), u = f.signal("u");
  auto q = f.signal("q", false_exprt{});
  f.update(q, u);
  f.assume(u);
  f.assume(implies_exprt{valid, q});
  f.options.set("coi-seed");
  REQUIRE(f.check(x).is_refuted());
  REQUIRE(f.saw("stage2_zero_rtl_cegis"));
  REQUIRE_FALSE(f.saw("rounds=1"));
  REQUIRE_FALSE(f.saw("stage3_targeted_full"));
  REQUIRE_FALSE(f.saw("iter 1"));
}

SCENARIO("Lazy COI extracts an RTL conflict or a joint contradiction")
{
  fixturet f;
  const auto x = f.signal("x"), u = f.signal("u");
  SECTION("An invariant latch blocks the trace")
  {
    auto q = f.signal("q", true_exprt{});
    f.update(q, true_exprt{});
    f.assume(equal_exprt{x, q});
    f.assume(u);
    REQUIRE(f.check(x).is_proved());
    REQUIRE(f.saw("stage3_targeted_full"));
    REQUIRE(f.saw("iter 1: used 1/2"));
  }
  SECTION("One free input cannot be both true and false")
  {
    f.assume(u);
    f.assume(not_exprt{u});
    REQUIRE(f.check(x).is_proved());
    REQUIRE(f.saw("used 2/2"));
  }
  SECTION("Targeted replay and CEGIS must agree on a shared input")
  {
    auto q = f.signal("q", true_exprt{});
    f.update(q, true_exprt{});
    f.assume(equal_exprt{u, q});
    f.assume(not_exprt{u});
    REQUIRE(f.check(x).is_proved());
  }
}

SCENARIO("Lazy COI handles a step-only CTI and an existential goal")
{
  fixturet f;
  const auto a = f.signal("a");
  const auto pending = f.signal("pending", false_exprt{});
  const auto bad = f.signal("bad", false_exprt{});
  f.update(pending, false_exprt{});
  f.update(bad, and_exprt{pending, a});
  f.assume(not_exprt{a});
  f.options.set("coi-lazy-assumptions-seed", "empty");

  // Only an uninitialized step can start with pending true.
  SECTION("A spurious step is refined")
  {
    REQUIRE(f.check(not_exprt{bad}, true).is_proved());
    REQUIRE(f.saw("stage1_concrete"));
  }
  SECTION("A failed cover step can be strengthened after refinement")
  {
    REQUIRE(f.check(not_exprt{bad}, true, true).is_refuted());
    REQUIRE(f.saw("stage1_concrete"));
  }
  SECTION("A cover hit is a candidate witness")
  {
    REQUIRE(f.check(not_exprt{a}, false, true).is_refuted());
    REQUIRE(f.saw("stage1_concrete"));
  }
}

SCENARIO("A seeded finite witness needs disconnected constraints without assumptions")
{
  fixturet f;
  const auto a = f.signal("a"), u = f.signal("u");
  f.system.trans_expr.invar() = and_exprt{u, not_exprt{u}};
  const char *args[] = {
    "ebmc", "--coi-seed", "--coi-lazy-assumptions", "--finite-prefix"};
  REQUIRE_FALSE(f.options.parse(4, args, EBMC_OPTIONS));
  for(bool induction : {false, true})
  {
    f.properties.properties.clear();
    REQUIRE(f.check(a, induction).is_proved());
  }
}

SCENARIO("A discharged assumption can connect a strict seed to inconsistent RTL")
{
  fixturet f;
  const auto x = f.signal("x"), y = f.signal("y"), u = f.signal("u");
  f.system.trans_expr.invar() = and_exprt{y, not_exprt{y}};
  f.options.set("coi-seed");
  f.assume(or_exprt{y, u});
  REQUIRE(f.check(x).is_proved());
}

SCENARIO("A failed induction step refines only what can block the step")
{
  fixturet f;
  const auto pending = f.signal("pending", false_exprt{});
  const auto bad = f.signal("bad", false_exprt{});
  const auto data = f.signal("data"), other = f.signal("other");
  f.update(pending, false_exprt{});
  f.update(bad, and_exprt{pending, data});
  f.options.set("coi-seed");
  f.system.abstract_model = true;
  f.system.abstract_symbols = {other.identifier()};

  SECTION("A discharged assumption needs neither a driver nor a concrete trace")
  {
    f.assume(implies_exprt{f.signal("valid"), other});
    const auto result = f.check(not_exprt{bad}, true);
    REQUIRE(result.is_inconclusive());
    REQUIRE_FALSE(result.has_cti_trace());
    REQUIRE_FALSE(result.has_witness_trace());
    REQUIRE(f.saw("stage2_zero_rtl_cegis"));
    REQUIRE_FALSE(f.saw("iter 1"));
  }
  SECTION("Deferred assumptions are requested before giving up")
  {
    f.system.deferred_assumptions = true;
    REQUIRE_THROWS_AS(f.check(not_exprt{bad}, true), expand_conet);
  }
  SECTION("Only the missing input to the step is requested")
  {
    f.system.abstract_symbols.insert(data.identifier());
    try
    {
      f.check(not_exprt{bad}, true);
      FAIL("missing driver request");
    }
    catch(const expand_conet &request)
    {
      REQUIRE(request.symbols == std::set<irep_idt>{data.identifier()});
    }
  }
  SECTION("A disconnected contradiction blocks an exact-model CTI")
  {
    f.system.abstract_model = false;
    f.system.abstract_symbols.clear();
    f.system.trans_expr.invar() = and_exprt{other, not_exprt{other}};
    REQUIRE(f.check(not_exprt{bad}, true).is_proved());
    REQUIRE(f.saw("iter 1"));
  }
}

SCENARIO("Abstract reachability claims need replay even without traces")
{
  fixturet f;
  f.system.abstract_model = true;
  property_checker_resultt result{f.properties};
  auto &goal = result.properties.emplace_back();
  goal.original_expr = sva_cover_exprt{true_exprt{}};
  goal.proved();
  REQUIRE_THROWS_AS(guard_abstract_results(f.system, result), expand_conet);
  goal.proved_with_bound(1);
  REQUIRE_THROWS_AS(guard_abstract_results(f.system, result), expand_conet);
  goal.refuted_with_bound(1);
  REQUIRE_NOTHROW(guard_abstract_results(f.system, result));
  goal.original_expr = sva_always_exprt{false_exprt{}};
  REQUIRE_THROWS_AS(guard_abstract_results(f.system, result), expand_conet);
}

SCENARIO("Lazy COI includes discharged assumptions in a finite witness")
{
  fixturet f;
  const auto a = f.signal("a"), u = f.signal("u");
  f.assume(u);
  f.options.set("finite-prefix");
  const auto goal = f.check(a);
  REQUIRE(goal.is_refuted());
  REQUIRE(goal.witness_trace.has_value());
  const auto &values = goal.witness_trace->states.front().assignments;
  REQUIRE(std::any_of(values.begin(), values.end(), [&](const auto &v) {
    return v.lhs == u && v.rhs.is_true();
  }));
}

SCENARIO("Sliced induction may close early only on a state invariant")
{
  fixturet f;
  const auto u = f.signal("u"), q = f.signal("q", false_exprt{});
  f.system.abstract_model = true;
  f.update(q, false_exprt{});
  SECTION("An input identity holds in every state")
  {
    REQUIRE(f.check(equal_exprt{u, u}, true).is_proved());
    REQUIRE_FALSE(f.saw("Induction Base"));
  }
  SECTION("An arbitrary unreachable state does not refute the target")
  {
    REQUIRE(f.check(not_exprt{q}, true).is_proved());
    REQUIRE(f.saw("Induction Base"));
  }
}

SCENARIO("Lazy COI requests only an implicated abstract driver")
{
  fixturet f;
  const auto x = f.signal("x"), y = f.signal("y"), z = f.signal("z");
  f.system.abstract_model = true;
  f.system.abstract_symbols = {y.identifier(), z.identifier()};
  f.assume(equal_exprt{x, y});
  SECTION("A proof does not require the abstract driver")
  {
    REQUIRE(f.check(equal_exprt{x, x}).is_proved());
  }
  SECTION("Contradictory predicates need no supplier")
  {
    f.assume(y);
    f.assume(not_exprt{y});
    REQUIRE(f.check(x).is_proved());
    REQUIRE(f.saw("stage3_targeted_full"));
  }
  SECTION("A direct witness requests the target driver")
  {
    try
    {
      f.check(y);
      FAIL("missing driver request");
    }
    catch(const expand_conet &request)
    {
      REQUIRE(request.symbols == std::set<irep_idt>{y.identifier()});
    }
  }
  SECTION("A failed universal extension requests the supplier")
  {
    try
    {
      f.check(x);
      FAIL("missing driver request");
    }
    catch(const expand_conet &request)
    {
      REQUIRE(request.symbols == std::set<irep_idt>{y.identifier()});
    }
  }
}
