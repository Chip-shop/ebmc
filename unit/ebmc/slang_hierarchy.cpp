#include <util/cmdline.h>
#include <util/message.h>
#include <util/tempfile.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/transition_system.h>
#include <slang-to-ebmc/slang_frontend.h>
#include <testing-utils/use_catch.h>

#include <fstream>
#include <sstream>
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

static void
require_call_gap(const std::string &source, const std::string &reason)
{
  temporary_filet fixture{"call-gap", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << source;
  // Inspect the retry decision without invoking the native RTL builder.
  for(const auto *frontend : {"slang", "slang-strict"})
  {
    CAPTURE(frontend);
    const char *argv[] = {"ebmc", "--frontend", frontend, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    std::ostringstream output;
    stream_message_handlert messages{output};
    if(cmdline.get_value("frontend") == "slang")
    {
      CHECK_FALSE(slang_elaborate(cmdline, messages).has_value());
      CHECK(messages.get_message_count(messaget::M_WARNING) == 1);
      CHECK(output.str().find(reason) != std::string::npos);
    }
    else
    {
      try
      {
        slang_elaborate(cmdline, messages);
        FAIL("Strict mode must reject the unsupported call");
      }
      catch(const ebmc_errort &error)
      {
        CHECK(error.exit_code() == 2);
        CHECK(error.what().find(reason) != std::string::npos);
      }
    }
  }
}

TEST_CASE(
  "Recursive early returns stop before RTL expansion",
  "[ebmc][verilog]")
{
  const std::string reason = "recursive call chain with early return";
  require_call_gap(
    R"(
module main(input wire clk);
  function automatic bit even(input int n);
    if(n==0) return 1;
    return odd(n-1);
  endfunction
  function automatic bit odd(input int n);
    if(n==0) return 0;
    return even(n-1);
  endfunction
  wire y = odd(3);
  p: assert property (@(posedge clk) y);
endmodule
)",
    reason);
  require_call_gap(
    R"(
module main;
  function automatic int f(input int n);
    f = n == 0 ? 0 : f(n-1)+1;
  endfunction
  wire [31:0] y = f(3);
endmodule
)",
    reason);
  require_call_gap(
    R"(
module main;
  function automatic int f(input int n);
    if(n == 0) return n == 0 ? 0 : f(n-1);
    else return f(n-1)+1;
  endfunction
  wire [31:0] y = f(3);
endmodule
)",
    "recursive conditional expression");
}

TEST_CASE(
  "Subroutine outputs are defined before use and copy-out",
  "[ebmc][verilog]")
{
  require_call_gap(
    R"(
module main(input int a);
  function automatic int f(input int v, output int q);
    f = q;
    q = v;
  endfunction
  int y, z;
  always_comb y = f(a,z);
endmodule
)",
    "read before local assignment");
  require_call_gap(
    R"(
module main(input bit c);
  task t(input bit flag, output int q);
    if(flag) return;
    q = 1;
  endtask
  int y;
  always_comb t(c,y);
endmodule
)",
    "unassigned output argument");
  require_call_gap(
    R"(
module main(input bit c);
  function automatic int f(input bit flag);
    if(flag) f = 1;
  endfunction
  wire [31:0] y = f(c);
endmodule
)",
    "unassigned function result");
}

TEST_CASE("A nested static local marks its function", "[ebmc][verilog]")
{
  temporary_filet fixture{"nested-static", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << R"(
module main(input int a);
  function automatic int f(input int v);
    begin : inner
      static int x;
      x = v;
      f = x;
    end
  endfunction
  wire [31:0] y = f(a);
endmodule
)";
  const char *argv[] = {"ebmc", "--frontend", "slang-strict", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
  null_message_handlert messages;
  const auto model = slang_elaborate(cmdline, messages);
  REQUIRE(model.has_value());
  const auto &function =
    model->symbol_table.lookup_ref("Verilog::$root.main.f");
  CHECK(function.type.get_bool("verilog_has_static_locals"));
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
