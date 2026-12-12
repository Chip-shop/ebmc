#include <util/cmdline.h>
#include <util/message.h>
#include <util/tempfile.h>

#include <ebmc/transition_system.h>
#include <slang-to-ebmc/slang_frontend.h>
#include <testing-utils/use_catch.h>

#include <fstream>
#include <string>
#include <vector>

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
