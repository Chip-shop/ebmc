#include <util/cmdline.h>
#include <util/message.h>
#include <util/tempfile.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/transition_system.h>
#include <slang-to-ebmc/slang_frontend.h>
#include <testing-utils/use_catch.h>

#include <fstream>
#include <string>
#include <vector>

TEST_CASE("Diagnostic limits cannot hide a generate error", "[ebmc][verilog]")
{
  temporary_filet fixture{"generate-errors", ".sv"};
  const auto path = fixture();
  // Slang reports 20 errors and stops visiting after 64. Exercise both
  // boundaries in isolation so even an incorrect fallback cannot start
  // native expansion of the loops.
  const unsigned count = GENERATE(21u, 70u);
  CAPTURE(count);
  std::ofstream source(path);
  source << "module main;\n";
  for(unsigned i = 0; i < count; ++i)
    source << "for(genvar k=0; k<131073; ++k) begin : g" << i << " end\n";
  source << "wire q = undeclared_name; endmodule\n";
  source.close();
  for(const auto *frontend : {"slang", "slang-strict"})
  {
    CAPTURE(frontend);
    const char *argv[] = {"ebmc", "--frontend", frontend, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    null_message_handlert messages;
    try
    {
      slang_elaborate(cmdline, messages);
      FAIL("An incomplete scan or a second error must stop elaboration");
    }
    catch(const ebmc_errort &error)
    {
      CHECK(error.exit_code() == 2);
      CHECK(error.what().find("maximum step limit") != std::string::npos);
      const bool incomplete =
        error.what().find("incomplete diagnostic collection") !=
        std::string::npos;
      CHECK(incomplete == (count == 70));
    }
  }
}

TEST_CASE("An undriven override selects one Verilog child", "[ebmc][verilog]")
{
  temporary_filet fixture{"verilog-hierarchy", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << R"(
module child(output wire q);
  wire floating;
  assign q = floating;
endmodule
module main(output wire a, b);
  child left(.q(a)), right(.q(b));
endmodule
)";

  for(const auto *frontend : {"ebmc", "slang-strict"})
  {
    CAPTURE(frontend);
    const char *argv[] = {
      "ebmc", "--frontend", frontend, "--top", "main", path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(6, argv, "(frontend):(top):"));
    null_message_handlert messages;
    verilog_ebmc_languaget language{cmdline, messages};
    if(cmdline.get_value("frontend") == "slang-strict")
      language.typed_frontend = slang_elaborate;

    std::vector<std::string> reported;
    auto system = language.transition_system(
      [&](const auto &nets)
      {
        for(const auto &net : nets)
          reported.push_back(net.name);
      },
      {{"main.left.floating", verilog_undriven_modet::CONST}});
    REQUIRE(system);
    CHECK(reported == std::vector<std::string>{"main.right.floating"});
    const auto &symbols = system->symbol_table.symbols;
    const auto held =
      symbols.find("Verilog::$root.main.left.floating::undriven_0");
    REQUIRE(held != symbols.end());
    CHECK(held->second.is_state_var);
    CHECK_FALSE(
      symbols.count("Verilog::$root.main.right.floating::undriven_0"));
  }
}
