/*******************************************************************\

Module: Finite-prefix certification of AIGER/BTOR2 counterexamples

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/cmdline.h>
#include <util/message.h>
#include <util/tempdir.h>

#include <btor/btor_ebmc_language.h>
#include <btor/btor_language.h>
#include <ebmc/property_checker.h>
#include <ebmc/witness_lasso.h>
#include <langapi/mode.h>
#include <testing-utils/use_catch.h>

#include <array>
#include <fstream>
#include <iostream>
#include <sstream>
#include <utility>
#include <vector>

// cnt counts 0, 1, 2, ...; bad is cnt = 2. The constraint !z on the
// constant state z makes the relation non-total; the input y is
// constrained to 0.
static const char *model =
  "1 sort bitvec 1\n"
  "2 sort bitvec 2\n"
  "3 zero 2\n"
  "4 state 2 cnt\n"
  "5 init 2 4 3\n"
  "6 one 2\n"
  "7 add 2 4 6\n"
  "8 next 2 4 7\n"
  "9 zero 1\n"
  "10 state 1 z\n"
  "11 init 1 10 9\n"
  "12 next 1 10 10\n"
  "13 not 1 10\n"
  "14 constraint 13\n"
  "15 input 1 y\n"
  "16 not 1 15\n"
  "17 constraint 16\n"
  "18 constd 2 2\n"
  "19 eq 1 4 18\n"
  "20 bad 19 deep\n";

static symbol_exprt symbol(const transition_systemt &ts, const char *base)
{
  for(const auto &entry : ts.symbol_table.symbols)
    if(entry.second.base_name == base && !entry.second.is_property)
      return entry.second.symbol_expr();
  UNREACHABLE;
}

// a hand-made trace: one state per (cnt, z, y), bad in the last state
static trans_tracet
trace(const transition_systemt &ts, const std::vector<std::array<int, 3>> &v)
{
  trans_tracet t;
  for(const auto &[cnt, z, y] : v)
  {
    trans_tracet::statet s;
    for(const auto &[name, value] :
        {std::pair<const char *, int>{"cnt", cnt}, {"z", z}, {"y", y}})
    {
      auto lhs = symbol(ts, name);
      s.assignments.emplace_back(lhs, from_integer(value, lhs.type()));
    }
    t.states.push_back(std::move(s));
  }
  t.states.back().property_failed = true;
  return t;
}

SCENARIO("finite-prefix certification replays the engine trace")
{
  // EBMC registers its languages in main(); the BTOR2 symbols need theirs
  register_language(new_btor_language);
  temp_dirt dir("finite_prefix_XXXXXX");
  const std::string file = dir("model.btor2");
  std::ofstream(file) << model;
  cmdlinet cmdline;
  cmdline.args.push_back(file);
  null_message_handlert null;
  auto ts = *btor_ebmc_languaget{cmdline, null}.transition_system();
  REQUIRE(ts.finite_safety_semantics);

  const auto certify = [&](const trans_tracet &engine_trace, bool cubes = false)
  {
    auto properties = ebmc_propertiest::from_transition_system(ts, null);
    property_checker_resultt result{properties};
    auto &p = result.properties.back();
    p.refuted();
    (cubes ? p.engine_cube_trace : p.witness_trace) = engine_trace;
    std::ostringstream out;
    stream_message_handlert messages{out};
    certify_property_witnesses(cmdlinet{}, ts, result, {}, messages);
    return std::make_pair(result.properties.back(), out.str());
  };
  using certificate = ebmc_propertiest::propertyt::witness_certificatet;

  GIVEN("the engine's valid trace")
  {
    auto [p, log] = certify(trace(ts, {{0, 0, 0}, {1, 0, 0}, {2, 0, 0}}));
    REQUIRE(p.is_refuted());
    REQUIRE(p.witness_certificate == certificate::FINITE_PREFIX);
    REQUIRE(log.find("(replayed engine trace;") != std::string::npos);
    REQUIRE(p.witness_trace->finite_prefix);
    for(const auto &state : p.witness_trace->states)
      REQUIRE(!state.assignments.empty());
  }

  GIVEN("a trace whose frame 0 violates INIT")
  {
    // cnt = 1 at frame 0; the search at depth 1 has no counterexample
    auto [p, log] = certify(trace(ts, {{1, 0, 0}, {2, 0, 0}}));
    REQUIRE(log.find("replayed engine trace") == std::string::npos);
    REQUIRE(!p.is_refuted());
  }

  GIVEN("a trace whose constraint is false at the bad frame")
  {
    // y = 1 at frame 2 violates the constraint !y; the search finds the
    // real counterexample with y = 0
    auto [p, log] = certify(trace(ts, {{0, 0, 0}, {1, 0, 0}, {2, 0, 1}}));
    REQUIRE(log.find("replayed engine trace") == std::string::npos);
    REQUIRE(log.find("(search;") != std::string::npos);
    REQUIRE(p.is_refuted());
    // the search returns its own trace, which satisfies !y at its bad frame
    const auto &found = *p.witness_trace;
    const auto bad = found.get_min_failing_timeframe();
    REQUIRE(bad.has_value());
    const auto y = symbol(ts, "y");
    bool y_at_bad_is_zero = false;
    for(const auto &a : found.states[*bad].assignments)
      if(a.lhs == y)
        y_at_bad_is_zero = a.rhs == from_integer(0, y.type());
    REQUIRE(y_at_bad_is_zero);
    std::cout << "finite_prefix: constraint-false trace rejected by the replay;"
                 " the search returned its own trace, bad frame "
              << *bad << ", y = 0 there (the hand-made trace had y = 1)\n";
  }

  // new IC3's cube chain: the bits of cnt per frame, as in a partial cube
  const auto chain = [&](const std::vector<std::array<bool, 2>> &frames)
  {
    const auto cnt = symbol(ts, "cnt");
    trans_tracet t;
    for(const auto &bits : frames)
    {
      trans_tracet::statet s;
      for(std::size_t i = 0; i < 2; ++i)
        s.assignments.emplace_back(
          extractbit_exprt{cnt, i},
          bits[i] ? exprt{true_exprt{}} : exprt{false_exprt{}});
      t.states.push_back(std::move(s));
    }
    t.states.back().property_failed = true;
    return t;
  };

  GIVEN("new IC3's valid cube chain")
  {
    auto [p, log] =
      certify(chain({{false, false}, {true, false}, {false, true}}), true);
    REQUIRE(p.is_refuted());
    REQUIRE(log.find("(replayed engine trace;") != std::string::npos);
  }

  GIVEN("a cube chain with one bit flipped mid-chain")
  {
    // cnt = 1 at frame 1 becomes cnt = 0: no initialized path has it
    auto [p, log] =
      certify(chain({{false, false}, {false, false}, {false, true}}), true);
    REQUIRE(log.find("does not replay on the full model") != std::string::npos);
    REQUIRE(log.find("replayed engine trace") == std::string::npos);
    std::cout << "finite_prefix: corrupted cube chain rejected by the replay; "
                 "the fallback search then gave "
              << (p.is_refuted() ? "REFUTED (search)" : "no verdict") << "\n";
  }
}

SCENARIO("finite-prefix certification needs a successor of the bad state")
{
  // Known limit (incomplete, not unsound): the unwinding asserts TRANS out
  // of the last frame, and conflicting next functions leave no successor.
  // --new-ic3 rejects such a model up front (transition constraints).
  register_language(new_btor_language);
  temp_dirt dir("finite_prefix_XXXXXX");
  const std::string file = dir("model.btor2");
  std::ofstream(file) << "1 sort bitvec 1\n"
                         "2 zero 1\n"
                         "3 one 1\n"
                         "4 state 1 s\n"
                         "5 init 1 4 2\n"
                         "6 next 1 4 3\n"
                         "7 next 1 4 2\n"
                         "8 bad 3 no_successor\n";
  cmdlinet cmdline;
  cmdline.args.push_back(file);
  null_message_handlert null;
  auto ts = *btor_ebmc_languaget{cmdline, null}.transition_system();
  auto properties = ebmc_propertiest::from_transition_system(ts, null);
  property_checker_resultt result{properties};
  auto &p = result.properties.back();
  p.refuted();
  p.witness_trace = trans_tracet{};
  p.witness_trace->states.resize(1);
  p.witness_trace->states.back().property_failed = true;
  std::ostringstream out;
  stream_message_handlert messages{out};
  certify_property_witnesses(cmdlinet{}, ts, result, {}, messages);
  const auto log = out.str();
  REQUIRE(!result.properties.back().is_refuted());
  REQUIRE(log.find("does not replay on the full model") != std::string::npos);
  REQUIRE(
    log.find("no full-model bad prefix was established within 0 transitions") !=
    std::string::npos);
}
