/*******************************************************************\

Module: Certification of new IC3's AIGER/BTOR2 counterexamples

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

SCENARIO("certification replays new IC3's cube chain")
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
    REQUIRE(p.witness_certificate == certificate::TOTAL_PREFIX);
    REQUIRE(log.find("does not replay") == std::string::npos);
  }

  GIVEN("a cube chain with one bit flipped mid-chain")
  {
    // cnt = 1 at frame 1 becomes cnt = 0: no initialized path has it
    auto [p, log] =
      certify(chain({{false, false}, {false, false}, {false, true}}), true);
    REQUIRE(log.find("does not replay on the full model") != std::string::npos);
    // the search at the chain's depth finds the real counterexample
    REQUIRE(p.is_refuted());
  }
}

SCENARIO("a duplicate next does not block the certification of a bad state")
{
  // the second next only has to agree with the first on the transitions taken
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
  REQUIRE(result.properties.back().is_refuted());
  REQUIRE(
    result.properties.back().witness_certificate ==
    ebmc_propertiest::propertyt::witness_certificatet::TOTAL_PREFIX);
}
