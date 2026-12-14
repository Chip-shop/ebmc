#include <util/cmdline.h>
#include <util/message.h>
#include <util/tempfile.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/format_hooks.h>
#include <ebmc/resident_session.h>
#include <ebmc/transition_system.h>
#include <langapi/mode.h>
#include <slang-to-ebmc/slang_frontend.h>
#include <testing-utils/use_catch.h>
#include <verilog/verilog_expr.h>
#include <verilog/verilog_language.h>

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

TEST_CASE(
  "A failed default only affects dependent properties",
  "[ebmc][verilog]")
{
  const bool late = GENERATE(false, true);
  temporary_filet fixture{"disable", ".sv"};
  const auto path = fixture();
  const std::string declaration = "default disable iff (rst);\n";
  std::ofstream(path) << R"(
module main(input wire clk, d);
  bit rst = 1;
  always_ff @(posedge clk) rst <= 0;
)" << (late ? "" : declaration)
                      << R"(
  guard: assume property (@(posedge clk) d);
  restrict property (@(posedge clk) d);
  dependent: assert property (@(posedge clk) !rst);
  independent: assert property (@(posedge clk) disable iff (1'b0) d || !d);
  always @(posedge clk) begin : checks
    now: assert(d || !d);
  end
)" << (late ? declaration : "")
                      << "endmodule\n";

  // The native retry would test rst before the nonblocking update.
  // Inspect both decisions without synthesizing this design.
  for(const auto *mode : {"slang-strict", "slang"})
  {
    CAPTURE(late, mode);
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    std::ostringstream output;
    stream_message_handlert messages{output};
    if(cmdline.get_value("frontend") == "slang-strict")
    {
      try
      {
        slang_elaborate(cmdline, messages);
        FAIL("strict accepted a state-dependent disable");
      }
      catch(const ebmc_errort &error)
      {
        CHECK(error.exit_code() == 2);
        CHECK(
          error.what().find("state-dependent disable iff") !=
          std::string::npos);
      }
      continue;
    }
    const auto model = slang_elaborate(cmdline, messages);
    REQUIRE(model.has_value());
    CHECK(messages.get_message_count(messaget::M_WARNING) == 3);
    for(std::string name :
        {"guard", ".1", "dependent", "independent", "checks.now"})
    {
      CAPTURE(name);
      const auto &symbols = model->symbol_table.symbols;
      const auto it = symbols.find("Verilog::$root.main." + name);
      REQUIRE(it != symbols.end());
      const auto &type = it->second.type;
      const bool assumption = name == "guard" || name == ".1";
      CHECK(type.get_bool("#slang_assumption") == assumption);
      CHECK(
        type.get("#slang_unsupported") == (assumption || name == "dependent"
                                             ? "state-dependent disable iff"
                                             : ""));
    }
    for(const auto &item :
        model->symbol_table.lookup_ref("Verilog::main").value.operands())
      CHECK(item.id() != ID_verilog_default_disable);
  }
}

TEST_CASE("Unsupported timing stays local to the property", "[ebmc][verilog]")
{
  // Check elaboration only. The shared evaluator can refute a pending
  // followed-by alternative before its last permissible match.
  const std::string item = GENERATE(
    "p: assert property",
    "p: assume property",
    "restrict property",
    "p: cover property");
  const std::string op = GENERATE("#-#", "#=#");
  const bool cover = item == "p: cover property";
  const bool restrict_item = item == "restrict property";
  const std::string body =
    cover ? "a ##1 b" : "a |-> ((a ##[1:2] b) " + op + " d)";
  temporary_filet file{"timing-gap", ".sv"};
  const auto path = file();
  const bool dual_first = cover && op == "#=#";
  const std::string dual =
    "dual: assert property (@(posedge clk) not strong(a ##1 b));\n";
  const auto check = item + " (@(posedge clk) " + body + ");\n";
  std::ofstream(path)
    << "module main(input wire clk, a, b, d);\n"
    << (dual_first ? dual + check : check + dual)
    << "keep: assert property (@(posedge clk) a || !a);\nendmodule\n";
  for(const auto *mode : {"slang-strict", "slang"})
  {
    CAPTURE(item, op, mode);
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    null_message_handlert messages;
    const std::string reason = cover ? "property CoverProperty" : "followed-by";
    if(cmdline.get_value("frontend") == "slang-strict")
    {
      try
      {
        slang_elaborate(cmdline, messages);
        FAIL("strict accepted unsupported timing");
      }
      catch(const ebmc_errort &error)
      {
        CHECK(error.exit_code() == 2);
        CHECK(
          error.what().find(dual_first ? "property Assert" : reason) !=
          std::string::npos);
      }
      continue;
    }
    const auto model = slang_elaborate(cmdline, messages);
    REQUIRE(model.has_value());
    const auto &symbols = model->symbol_table;
    const auto &p = symbols.lookup_ref(
      restrict_item ? "Verilog::$root.main..1" : "Verilog::$root.main.p");
    CHECK(p.type.get("#slang_unsupported") == reason);
    CHECK(
      p.type.get_bool("#slang_assumption") ==
      (restrict_item || item == "p: assume property"));
    CHECK(
      symbols.lookup_ref("Verilog::$root.main.dual")
        .type.get("#slang_unsupported") == "property Assert");
    CHECK(symbols.lookup_ref("Verilog::$root.main.keep")
            .type.get("#slang_unsupported")
            .empty());
  }
}

TEST_CASE(
  "Temporal hazards stay local or block a native retry",
  "[ebmc][verilog]")
{
  // These are frontend-only checks. Never run a native evaluator on them.
  const std::string text = GENERATE(
    "nexttime[1+2] a",
    "s_nexttime[4097] b",
    "always[0:19] always[0:19] a",
    "always[0:89] (case (a) b: d; endcase)",
    "always[0:1] strong(a[*3000])",
    "not (a ##1 b |-> d)",
    "(a ##1 b |-> d) implies a",
    "b iff (a ##1 b |-> d)",
    "not (if(a) a ##1 b |=> d else b)",
    "accept_on (stop) (if (a) nexttime b else nexttime[4] d)",
    "sync_accept_on (stop) eventually[1:2] b",
    "reject_on (stop) ((nexttime a) implies nexttime[4] b)",
    "sync_reject_on (stop) (a ##[1:3] b)",
    "disable iff (stop) (if(a) nexttime b else nexttime[4] d)",
    "inherited",
    "named",
    "cover");
  const bool inherited = text == "inherited";
  const bool cover = text == "cover";
  const bool named = text == "named";
  const std::string body = inherited ? "if(a) nexttime b else nexttime[4] d"
                           : named   ? "accept_on (stop) delayed"
                           : cover   ? "a ##1 b |-> d"
                                     : text;
  const std::string reason =
    text.find("nexttime[1+2]") == 0 || text == "s_nexttime[4097] b"
      ? "unsafe temporal bound"
    : text.find("always[") == 0 ? "temporal expansion"
    : text.find("disable iff") == 0 || inherited
      ? "variable completion under disable iff"
    : body.find("_on") != std::string::npos
      ? "variable completion under assertion abort"
      : "negated timed implication";
  for(const auto *mode : {"slang-strict", "slang", "retry"})
  {
    const std::string test = mode;
    const bool retry = test == "retry";
    temporary_filet file{"temporal-guard", ".sv"};
    const auto path = file();
    std::ofstream source(path);
    if(retry)
      source << "typedef bit unused_t;\n";
    source << "module main(input bit clk, a, b, d, stop);\n";
    if(inherited)
      source << "default disable iff (stop);\n";
    if(named)
      source << "property delayed; if(a) nexttime b else nexttime[4] d; "
                "endproperty\n";
    source << "guard: " << (cover ? "cover" : "assume")
           << " property (@(posedge clk) " << body << ");\n"
           << "keep: assert property (@(posedge clk) a || !a); endmodule\n";
    source.close();
    const char *argv[] = {
      "ebmc", "--frontend", retry ? "slang" : mode, path.c_str()};
    cmdlinet cmdline;
    CAPTURE(text, mode);
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    null_message_handlert messages;
    try
    {
      auto model = slang_elaborate(cmdline, messages);
      REQUIRE(test == "slang");
      REQUIRE(model.has_value());
      const auto &symbols = model->symbol_table;
      const auto &guard = symbols.lookup_ref("Verilog::$root.main.guard").type;
      CHECK(guard.get_bool("#slang_assumption") == !cover);
      CHECK(
        id2string(guard.get("#slang_unsupported"))
          .find(cover ? "property CoverProperty" : reason) !=
        std::string::npos);
      CHECK(symbols.lookup_ref("Verilog::$root.main.keep")
              .type.get("#slang_unsupported")
              .empty());
    }
    catch(const ebmc_errort &error)
    {
      CAPTURE(error.what());
      REQUIRE(test != "slang");
      CHECK(error.exit_code() == 2);
      CHECK(
        error.what().find(
          named && !retry   ? "named assertion body"
          : cover && !retry ? "property CoverProperty"
                            : reason) != std::string::npos);
    }
  }
}

TEST_CASE("Unrelated properties do not prevent safe retries", "[ebmc][verilog]")
{
  const std::string text = GENERATE(
    "accept_on (stop) a); assert property (@(posedge clk) if(a) b else d",
    "not d); assert property (@(posedge clk) a ##1 b |-> d",
    "not (not (a ##1 b |-> d))",
    "not ((a ##1 b |-> d) implies a)");
  temporary_filet file{"separate-properties", ".sv"};
  const auto path = file();
  std::ofstream(path)
    << "typedef bit unused_t; module main(input bit clk, a,b,d,stop);\n"
    << "assert property (@(posedge clk) " << text << "); endmodule\n";
  CAPTURE(text);
  const char *argv[] = {"ebmc", "--frontend", "slang", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
  std::ostringstream output;
  stream_message_handlert messages{output};
  CHECK_FALSE(slang_elaborate(cmdline, messages).has_value());
  CHECK(output.str().find("compilation-unit typedef") != std::string::npos);
}

TEST_CASE("Property cases retain sequence guards", "[ebmc][verilog]")
{
  const std::string test = GENERATE(
    "case (a) b: b[*4097]; default: d; endcase",
    "case (a) b: b; default: d[*4097]; endcase",
    "case (a) b: b[*3000]; default: d[*3000]; endcase",
    "case (a) b: b; default: d[*0:1] ##[1:2] b; endcase",
    "d |-> (not strong(a ##1 b))");
  temporary_filet file{"case-limits", ".sv"};
  const auto path = file();
  std::ofstream(path) << "module main(input bit clk,a,b,d);\n"
                      << "restrict property (@(posedge clk) " << test
                      << "); endmodule\n";
  const char *argv[] = {"ebmc", "--frontend", "slang", path.c_str()};
  CAPTURE(test);
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
  null_message_handlert messages;
  auto model = slang_elaborate(cmdline, messages);
  REQUIRE(model.has_value());
  const auto &guard =
    model->symbol_table.lookup_ref("Verilog::$root.main..1").type;
  CHECK(guard.get_bool("#slang_assumption"));
  CHECK(
    guard.get("#slang_unsupported") ==
    (test[0] == 'd' ? "nested assertion strength under negation"
     : test.find("##") != std::string::npos
       ? "empty sequence in ranged delay"
       : "repetition expansion exceeds 4096 terms"));
}

TEST_CASE(
  "Unelaborated assertions cannot expose an unsafe retry",
  "[ebmc][verilog]")
{
  const std::string body = GENERATE(
    "a ##[1:2] b #-# d",
    "a ##[1:2] b #=# d",
    "always[0:4096] b",
    "nexttime[4096] b",
    "always[0:89] (nexttime b)",
    "always[0:89] (case (a) b: d; endcase)",
    "(always[0:64] b) iff a",
    "reject_on(stop) delayed()",
    "sync_accept_on(stop) delayed",
    "safe");
  const bool safe = body == "safe";
  const bool named = body.find("delayed") != std::string::npos;
  for(bool truncated : {false, true})
  {
    if(named && truncated)
      continue; // Named declarations already stop incomplete generation.
    temporary_filet file{"unbound-temporal", ".sv"};
    const auto path = file();
    std::ofstream src(path);
    if(!truncated)
      src << "typedef bit unused_t;\n";
    src << "module main(input bit clk, a, b, d, stop);\n";
    if(truncated)
      src << "for(genvar i=0;i<131073;++i) begin : g if(i==131072) begin : "
             "last\n";
    else
      src << "if(0) begin : inactive\n";
    src << "leaf u(clk,a,b,d,stop); end\n"
        << (truncated ? "end\n" : "")
        << "endmodule\nmodule leaf(input bit clk, a, b, d, stop);\n";
    if(named)
      src << "property delayed; if(a) nexttime b else nexttime[4] d; "
             "endproperty\n";
    if(safe)
      src << "assert property (@(posedge clk) accept_on(stop) a);\n"
             "assert property (@(posedge clk) if(a) b else d);\n";
    else
      src << "assert property (@(posedge clk) " << body << ");\n";
    src << "endmodule\n";
    src.close();
    const char *argv[] = {
      "ebmc", "--top", "main", "--frontend", "slang", path.c_str()};
    cmdlinet cmdline;
    CAPTURE(body, truncated);
    REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):"));
    std::ostringstream output;
    stream_message_handlert messages{output};
    try
    {
      auto model = slang_elaborate(cmdline, messages);
      REQUIRE(safe);
      CHECK_FALSE(model.has_value());
      CHECK(
        output.str().find(
          truncated ? "MaxGenerateStepsExceeded"
                    : "compilation-unit typedef") != std::string::npos);
    }
    catch(const ebmc_errort &error)
    {
      CAPTURE(error.what());
      REQUIRE_FALSE(safe);
      CHECK(error.exit_code() == 2);
      CHECK(
        error.what().find("unverified temporal property on retry") !=
        std::string::npos);
    }
  }
}

TEST_CASE("Property cases number calls in source order", "[ebmc][verilog]")
{
  temporary_filet file{"case-order", ".sv"};
  const auto path = file();
  std::ofstream(path) << R"(
module main(input bit clk,sel,key,d);
  property capA; bit x; (1,x=d) |=> x; endproperty
  property capB; bit y; (1,y=!d) |=> y; endproperty
  property plain; d; endproperty
  p: assert property (@(posedge clk) case(sel) default: capA; key: capB; endcase);
  q: assert property (@(posedge clk) case(sel) default: plain; key: capB; endcase);
endmodule
)";
  const char *argv[] = {"ebmc", "--frontend", "slang-strict", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
  null_message_handlert messages;
  const auto model = slang_elaborate(cmdline, messages);
  REQUIRE(model.has_value());
  std::vector<std::string> ids;
  const auto visit = [&](auto &&self, const exprt &e) -> void
  {
    if(e.id() == ID_sva_local)
      ids.push_back(id2string(e.get(ID_identifier)));
    for(const auto &op : e.operands())
      self(self, op);
  };
  visit(visit, model->symbol_table.lookup_ref("Verilog::main").value);
  const std::string a = "Verilog::$root.main.capA.x::1";
  const std::string b = "Verilog::$root.main.capB.y::";
  const std::vector<std::string> expected = {
    a, a, b + "2", b + "2", b + "4", b + "4"};
  CHECK(ids == expected);
}

TEST_CASE("Unsafe delay bounds never reach synthesis", "[ebmc][verilog]")
{
  const std::string bound =
    GENERATE("[1:$]", "[3:1]", "(-1)", "(2'bxx)", "(64'd4294967297)", "(n)");
  temporary_filet file{"delay-gap", ".sv"};
  const auto path = file();
  std::ofstream(path)
    << "module main(input wire clk, a, b, input bit [3:0] n);\n"
    << "p: assert property (@(posedge clk) a ##" << bound << " b);\n"
    << "endmodule\n";
  for(const auto *mode : {"slang-strict", "slang"})
  {
    CAPTURE(mode, bound);
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    null_message_handlert messages;
    try
    {
      const auto model = slang_elaborate(cmdline, messages);
      REQUIRE(cmdline.get_value("frontend") == "slang");
      REQUIRE(model.has_value());
      CHECK(!model->symbol_table.lookup_ref("Verilog::$root.main.p")
               .type.get("#slang_unsupported")
               .empty());
    }
    catch(const ebmc_errort &error)
    {
      CHECK(error.exit_code() == 2);
    }
  }
}

TEST_CASE(
  "Bounded sequence expansion is checked before synthesis",
  "[ebmc][verilog]")
{
  // Inspect the elaboration result only. Expanding these operands in RTL
  // would defeat the purpose of the check.
  const std::string text = GENERATE(
    "a[*4096]",
    "a[*4097]",
    "a[*1:90]",
    "a[*1:91]",
    "(a[*64])[*64]",
    "(a[*64])[*65]",
    "(a or b)[*12]",
    "(a or b)[*13]",
    "(a or b)[*7] ##1 (a or b)[*6]",
    "(a within (b ##2 c))[*7]",
    "(a within (b ##2 c))[*8]",
    "a within (b ##4095 c)",
    "a within (b ##4096 c)",
    "a ##1 (a[*0:1])[*2]",
    "a[->4097]",
    "a[=4097]");
  const bool accepted = text == "a[*4096]" || text == "a[*1:90]" ||
                        text == "(a[*64])[*64]" || text == "(a or b)[*12]" ||
                        text == "(a within (b ##2 c))[*7]" ||
                        text == "a within (b ##4095 c)";
  temporary_filet file{"sequence-cost", ".sv"};
  const auto path = file();
  std::ofstream(path) << "module main(input wire clk, a, b, c);\n"
                      << "p: assert property (@(posedge clk) " << text << ");\n"
                      << "endmodule\n";
  for(const auto *mode : {"slang-strict", "slang"})
  {
    CAPTURE(text, mode);
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    null_message_handlert messages;
    const bool reject =
      !accepted && cmdline.get_value("frontend") == "slang-strict";
    const std::string reason = text == "a ##1 (a[*0:1])[*2]"
                                 ? "repeated sequence with empty match"
                                 : "repetition expansion exceeds 4096 terms";
    try
    {
      const auto model = slang_elaborate(cmdline, messages);
      REQUIRE_FALSE(reject);
      REQUIRE(model.has_value());
      const auto &type =
        model->symbol_table.lookup_ref("Verilog::$root.main.p").type;
      CHECK(type.get("#slang_unsupported") == (accepted ? "" : reason));
    }
    catch(const ebmc_errort &error)
    {
      REQUIRE(reject);
      CHECK(error.exit_code() == 2);
      CHECK(error.what().find(reason) != std::string::npos);
    }
  }
}

TEST_CASE(
  "Named assertion hazards cannot request a native retry",
  "[ebmc][verilog]")
{
  const std::string where =
    GENERATE("unused", "child", "unit", "package", "forward", "unselected");
  const bool child = where == "child";
  const bool package = where == "package";
  const bool forward = where == "forward";
  const bool decoy = where == "unselected";
  const std::string ports = "property named(bit x); x; endproperty\n";
  temporary_filet fixture{"named-port", ".sv"};
  const auto path = fixture();
  std::ofstream(path)
    << (where == "unit" ? ports : "")
    << (package ? "package unused; " + ports + "endpackage\n" : "")
    << (child || decoy ? "module leaf; " + ports + "endmodule\n" : "")
    << "module main(input wire clk,d);\n"
    << (decoy || package || forward ? ""
                                    : "logic q; always_latch if (d) q <= d;\n")
    << (where == "unused" ? ports
        : child           ? "leaf u();\n"
                          : "")
    << (forward ? "p: assert property (@(posedge clk) later);\nproperty later; "
                  "d; endproperty\n"
                : "p: assert property (@(posedge clk) d);\n")
    << "endmodule\n";
  for(const auto *mode : {"slang-strict", "slang"})
  {
    CAPTURE(where, mode);
    const char *argv[] = {
      "ebmc", "--top", "main", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):"));
    null_message_handlert messages;
    try
    {
      const auto result = slang_elaborate(cmdline, messages);
      REQUIRE(decoy);
      CHECK(result.has_value());
    }
    catch(const ebmc_errort &error)
    {
      REQUIRE_FALSE(decoy);
      CHECK(error.exit_code() == 2);
      CAPTURE(error.what());
      CHECK(
        error.what().find(
          forward ? "recursive or forward named assertion"
                  : "named assertion formal ports") != std::string::npos);
    }
  }
}

TEST_CASE(
  "An incomplete generate hierarchy is screened before retry",
  "[ebmc][verilog]")
{
  const std::string which =
    GENERATE("loop", "child", "bind", "plain", "decoy", "package", "fill");
  const std::string decl =
    which == "fill" ? "property named; bit [3:0] v='1; v==4'd15; endproperty\n"
                    : "property named(bit x); x; endproperty\n";
  const bool retry = which == "plain" || which == "decoy";
  temporary_filet file{"assertion-limit", ".sv"};
  const auto path = file();
  std::ofstream source(path);
  if(which == "package")
    source << "package unused; " << decl << "endpackage\n";
  source << "module main(input wire clk);\n"
         << "for(genvar i=0;i<131073;++i) begin : g\n";
  if(which == "loop" || which == "child" || which == "fill")
    source << "if(i==131072) begin : last\n"
           << (which == "loop" ? decl : "leaf u();\n") << "end\n";
  source << "end\nendmodule\n";
  if(which == "bind")
    source << "bind main leaf u();\n";
  if(which != "plain")
    source << "module leaf; " << decl << "endmodule\n";
  source.close();
  CAPTURE(which);
  const char *argv[] = {
    "ebmc", "--top", "main", "--frontend", "slang", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):"));
  std::ostringstream output;
  stream_message_handlert messages{output};
  try
  {
    auto result = slang_elaborate(cmdline, messages);
    REQUIRE(retry);
    CHECK_FALSE(result.has_value());
    CHECK(output.str().find("MaxGenerateStepsExceeded") != std::string::npos);
    CHECK(messages.get_message_count(messaget::M_WARNING) == 1);
  }
  catch(const ebmc_errort &error)
  {
    CAPTURE(error.what());
    REQUIRE_FALSE(retry);
    CHECK(error.exit_code() == 2);
    CHECK(
      error.what().find("named assertion in incomplete hierarchy") !=
      std::string::npos);
  }
}

TEST_CASE("A named helper cannot capture the caller's scope", "[ebmc][verilog]")
{
  temporary_filet file{"named-scope", ".sv"};
  const auto path = file();
  std::ofstream(path) << R"(
module main(input wire clk, a);
  property helper; a; endproperty
  property through; helper(); endproperty
  if (1) begin : inner
    property helper; !a; endproperty
    guard: assume property (@(posedge clk) through);
    keep: assert property (@(posedge clk) helper);
  end
endmodule
)";
  for(const auto *mode : {"slang-strict", "slang"})
  {
    CAPTURE(mode);
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    null_message_handlert messages;
    const std::string reason = "named assertion scope or arguments";
    try
    {
      const auto model = slang_elaborate(cmdline, messages);
      REQUIRE(cmdline.get_value("frontend") == "slang");
      REQUIRE(model.has_value());
      const auto &symbols = model->symbol_table;
      const auto &g = symbols.lookup_ref("Verilog::$root.main.inner.guard");
      CHECK(g.type.get_bool("#slang_assumption"));
      CHECK(g.type.get("#slang_unsupported") == reason);
      CHECK(symbols.lookup_ref("Verilog::$root.main.inner.keep")
              .type.get("#slang_unsupported")
              .empty());
    }
    catch(const ebmc_errort &error)
    {
      CAPTURE(error.what());
      CHECK(cmdline.get_value("frontend") == "slang-strict");
      CHECK(error.exit_code() == 2);
      CHECK(error.what().find(reason) != std::string::npos);
    }
  }
}

TEST_CASE("Named calls honor scope and expansion limits", "[ebmc][verilog]")
{
  const std::string which =
    GENERATE("doubling", "procedural", "expanded-window");
  const bool doubling = which == "doubling";
  const bool procedural = which == "procedural";
  temporary_filet fixture{"named-calls", ".sv"};
  const auto path = fixture();
  std::ofstream source(path);
  source << "module main(input wire clk,a,b);\n";
  if(doubling)
  {
    source << "sequence s0; a; endsequence\n";
    for(unsigned i = 1; i <= 12; i++)
      source << "sequence s" << i << "; s" << i - 1 << " ##1 s" << i - 1
             << "; endsequence\n";
    source << "guard: assume property (@(posedge clk) s12 |-> b);\n";
  }
  else if(procedural)
    source << "property p; a; endproperty\n"
           << "always @(posedge clk) begin : block_a\n"
           << "guard: assume property (p); end\n";
  else
    source
      << "sequence window; a ##4096 b; endsequence\n"
      << "guard: assume property (@(posedge clk) (a within window) |-> b);\n";
  source << "keep: assert property (@(posedge clk) a || !a); endmodule\n";
  source.close();
  const std::string reason =
    doubling     ? "named assertion expansion exceeds 4096 calls"
    : procedural ? "procedural named assertion"
                 : "repetition expansion exceeds 4096 terms";
  const auto id = procedural ? "Verilog::$root.main.block_a.guard"
                             : "Verilog::$root.main.guard";
  for(const auto *mode : {"slang-strict", "slang"})
  {
    CAPTURE(which, mode);
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    null_message_handlert messages;
    try
    {
      const auto model = slang_elaborate(cmdline, messages);
      REQUIRE(cmdline.get_value("frontend") == "slang");
      REQUIRE(model.has_value());
      const auto &type = model->symbol_table.lookup_ref(id).type;
      CHECK(type.get("#slang_unsupported") == reason);
      CHECK(type.get_bool("#slang_assumption"));
    }
    catch(const ebmc_errort &error)
    {
      CAPTURE(error.what());
      CHECK(cmdline.get_value("frontend") == "slang-strict");
      CHECK(error.exit_code() == 2);
      CHECK(error.what().find(reason) != std::string::npos);
    }
  }
}

TEST_CASE(
  "Native retry screens unelaborated assertion dependencies",
  "[ebmc][verilog]")
{
  const std::string which = GENERATE("unit", "inactive", "package", "safe");
  temporary_filet file{"named-retry", ".sv"};
  const auto path = file();
  std::ofstream source(path);
  if(which == "package")
    source
      << "package unused; property check_port(x); x; endproperty endpackage\n";
  if(which == "unit")
    source << "property helper; 1'b1; endproperty\n"
           << "property through; helper(); endproperty\n";
  source << "module main(input wire clk,d);\n"
         << "logic q; always_latch if(d) q <= d;\n";
  if(which == "unit")
    source << "p: assert property (@(posedge clk) through);\n"
           << "property helper; d; endproperty\n";
  if(which == "inactive")
    source << "case (4'hf) 4'shf: begin : selected end\n"
           << "default: begin : other leaf u(); end endcase\n";
  source
    << "endmodule\nmodule leaf; property helper(x);x;endproperty endmodule\n";
  source.close();
  const char *argv[] = {
    "ebmc", "--top", "main", "--frontend", "slang", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):"));
  std::ostringstream output;
  stream_message_handlert messages{output};
  CAPTURE(which);
  try
  {
    const auto result = slang_elaborate(cmdline, messages);
    REQUIRE(which == "safe");
    CHECK_FALSE(result.has_value());
    CHECK(output.str().find("using --frontend ebmc") != std::string::npos);
  }
  catch(const ebmc_errort &error)
  {
    CAPTURE(error.what());
    REQUIRE(which != "safe");
    CHECK(error.exit_code() == 2);
    CHECK(
      error.what().find(
        which == "unit" ? "compilation-unit assertion on retry"
                        : "named assertion formal ports") != std::string::npos);
  }
}

static void
require_lowering_gap(const std::string &source, const std::string &reason)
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
        FAIL("Strict mode must reject the unsupported construct");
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
  "Assertion local effects require whole-design recovery",
  "[ebmc][verilog]")
{
  const std::string prefix = R"(
module main(input bit clk, d);
  bit q;
  function automatic bit touch();
    q = d;
    return 1;
  endfunction
  property test;
)";
  const std::string suffix = R"(
  endproperty
  guard: assume property (@(posedge clk) test);
  keep: assert property (@(posedge clk) !q);
endmodule
)";
  require_lowering_gap(
    prefix + "bit v = touch(); v;" + suffix,
    "side effect in assertion local initializer");
  require_lowering_gap(
    prefix + "bit v; (1,v=$unsigned(touch())) |-> v;" + suffix,
    "side effect in sequence match action");
}

TEST_CASE(
  "Rejected assertion locals leave no orphan symbols",
  "[ebmc][verilog]")
{
  const std::string which = GENERATE(
    "self",
    "later",
    "earlier",
    "late-type",
    "body",
    "retry",
    "fill-init",
    "fill-match",
    "fill-field",
    "fill-nested",
    "fill-retry",
    "fill-write-retry",
    "operation",
    "operation-retry",
    "operation-init-retry");
  const bool op_retry =
    which == "operation-retry" || which == "operation-init-retry";
  const bool fill = which.rfind("fill-", 0) == 0;
  const bool earlier = which == "earlier";
  const bool retry = op_retry || which == "retry" || which == "fill-retry" ||
                     which == "fill-write-retry";
  const std::string reason =
    which == "operation"   ? "widened assertion local operation"
    : fill                 ? "widened assertion local fill"
    : which == "late-type" ? "aggregate or signed assertion local"
    : which == "body"      ? "named assertion body"
                           : "shadowed assertion local initializer";
  temporary_filet fixture{"assertion-scope", ".sv"};
  const auto path = fixture();
  std::ofstream src(path);
  if(op_retry)
    src << "typedef bit unused_t;\n";
  src << "module main(input bit clk, a, x);\n";
  if(retry && !op_retry)
    src << "logic q; always_latch if(a) q <= x;\n";
  src << "property test; ";
  if(which == "late-type")
    src << "bit x; bit signed [2:0] y; (1,x=a,y=0) |-> x;";
  else if(which == "body")
    src << "bit x = a; (x ? a : !a);";
  else if(which == "operation-init-retry")
    src << "bit [3:0] x=3'd7 + 3'd1; x==4'd8;";
  else if(which == "operation" || which == "operation-retry")
    src << "bit [3:0] x; (1, x=3'd7 + 3'd1) |-> x==4'd8;";
  else if(which == "fill-init" || which == "fill-retry")
    src << "bit [3:0] x = '1; x==4'd15;";
  else if(which == "fill-match" || which == "fill-write-retry")
    src << "bit [3:0] x; (1,x='1) |-> x==4'd15;";
  else if(which == "fill-field")
    src << "bit [3:0] x; (1,x[2:1]='1) |-> x[2:1]==2'd3;";
  else if(which == "fill-nested")
    src << "bit [3:0] x; (1,x=('1 ^ 4'd1)) |-> x==4'd14;";
  else if(which == "later")
    src << "bit y=x, x=a; y;";
  else if(earlier)
    src << "bit x=a, y=x; y;";
  else
    src << "bit x=x; x;";
  src << " endproperty\n"
         "guard: assume property (@(posedge clk) test);\n"
         "keep: assert property (@(posedge clk) a || !a); endmodule\n";
  src.close();
  for(const auto *mode : {"slang-strict", "slang"})
  {
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    const bool strict = cmdline.get_value("frontend") == "slang-strict";
    if(retry && strict)
      continue;
    CAPTURE(which, mode);
    null_message_handlert messages;
    try
    {
      const auto model = slang_elaborate(cmdline, messages);
      REQUIRE(model.has_value());
      REQUIRE((earlier || (!strict && !retry)));
      const auto &symbols = model->symbol_table;
      if(!fill && which != "operation")
        for(auto name : {"test", "test.x", "test.y"})
          CHECK(
            symbols.has_symbol(std::string("Verilog::$root.main.") + name) ==
            earlier);
      const auto &guard = symbols.lookup_ref("Verilog::$root.main.guard").type;
      CHECK(guard.get("#slang_unsupported") == (earlier ? "" : reason));
      if(!earlier)
        CHECK(guard.get_bool("#slang_assumption"));
      CHECK(symbols.lookup_ref("Verilog::$root.main.keep")
              .type.get("#slang_unsupported")
              .empty());
    }
    catch(const ebmc_errort &error)
    {
      CAPTURE(error.what());
      REQUIRE((!earlier && (strict || retry)));
      CHECK(error.exit_code() == 2);
      CHECK(
        error.what().find(
          op_retry ? "widened assertion local operation on retry"
          : retry  ? (fill ? "assertion local fill on retry"
                           : "shadowed assertion initializer on retry")
                   : reason) != std::string::npos);
    }
  }
}

TEST_CASE("Assertion actions require a whole-design retry", "[ebmc][verilog]")
{
  require_lowering_gap(
    R"(
module main(input wire clk);
  bit q = 0;
  function automatic bit touch();
    q = 1;
    return 1;
  endfunction
  always @(posedge clk) begin
    cover(touch());
    p: assert(!q);
  end
endmodule
)",
    "call in immediate assertion");
  // Even an unsupported temporal property must not hide an RTL write.
  require_lowering_gap(
    R"(
module main(input wire clk, a, b);
  bit failed;
  always @(posedge clk)
    assert property (a |-> b) else failed <= 1'b1;
endmodule
)",
    "assertion action");
  require_lowering_gap(
    R"(
module main(input wire clk, a);
  bit ok;
  always @(posedge clk)
    assert(a) ok = 1'b1;
endmodule
)",
    "assertion action");
}

TEST_CASE(
  "Recursive early returns stop before RTL expansion",
  "[ebmc][verilog]")
{
  const std::string reason = "recursive call chain with early return";
  require_lowering_gap(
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
  require_lowering_gap(
    R"(
module main;
  function automatic int f(input int n);
    f = n == 0 ? 0 : f(n-1)+1;
  endfunction
  wire [31:0] y = f(3);
endmodule
)",
    reason);
  require_lowering_gap(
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
  require_lowering_gap(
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
  require_lowering_gap(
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
  require_lowering_gap(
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

TEST_CASE(
  "Undriven overrides preserve sibling identity and read masks",
  "[ebmc][verilog]")
{
  temporary_filet fixture{"verilog-hierarchy", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << R"(
module child(output wire q);
  wire floating;
  assign q = floating;
endmodule
module source(inout wire pad);
  assign pad = 1'b1;
endmodule
module main(input wire d, output wire a,b,y);
  child left(.q(a)), right(.q(b));
  wire bus;
  source s(bus);
  wire [3:0] partial;
  wire unused;
  assign partial[1:0] = {d,d};
  (* anyconst *) wire held;
  (* anyseq *) wire fresh;
  assign y = partial[3] ^ held ^ fresh ^ bus;
endmodule
)";

  using mode = verilog_undriven_modet;
  for(const auto *frontend : {"ebmc", "slang-strict"})
    for(bool global_const : {false, true})
    {
      CAPTURE(frontend, global_const);
      const char *argv[] = {
        "ebmc",
        "--frontend",
        frontend,
        "--top",
        "main",
        "--undriven",
        global_const ? "const" : "seq",
        path.c_str()};
      cmdlinet cmdline;
      REQUIRE_FALSE(cmdline.parse(8, argv, "(frontend):(top):(undriven):"));
      null_message_handlert messages;
      verilog_ebmc_languaget language{cmdline, messages};
      if(cmdline.get_value("frontend") == "slang-strict")
        language.typed_frontend = slang_elaborate;
      const auto opposite = global_const ? mode::SEQ : mode::CONST;
      std::map<std::string, std::string> reported;
      auto system = language.transition_system(
        [&](const auto &nets)
        {
          for(const auto &net : nets)
          {
            CHECK(id2string(net.location.get_file()) == path);
            CHECK(reported.emplace(net.name, id2string(net.location.get_line()))
                    .second);
          }
        },
        {{"main.left.floating", opposite},
         {"main.held", mode::SEQ},
         {"main.fresh", mode::CONST}});
      REQUIRE(system);
      REQUIRE(reported.size() == 2);
      CHECK(reported.at("main.right.floating") == "3");
      CHECK(reported.at("main.partial[3]") == "13");
      const auto &symbols = system->symbol_table.symbols;
      const auto has_state = [&](const std::string &net)
      {
        auto it = symbols.find("Verilog::$root.main." + net);
        return it != symbols.end() && it->second.is_state_var;
      };
      CHECK(has_state("left.floating::undriven_0") == !global_const);
      CHECK(has_state("right.floating::undriven_0") == global_const);
      CHECK(has_state("partial::undriven_2") == global_const);
      CHECK(has_state("held::undriven_0"));
      CHECK_FALSE(has_state("fresh::undriven_0"));
      for(const auto *bad :
          {"main.partial", "main.left.q", "main.bus", "main.missing"})
      {
        CAPTURE(bad);
        try
        {
          language.transition_system({}, {{bad, opposite}});
          FAIL("accepted invalid override");
        }
        catch(const ebmc_errort &e)
        {
          CHECK(e.exit_code() == 2);
          CHECK(e.what().find(bad) != std::string::npos);
        }
      }
    }
}

TEST_CASE("Resident slang injections use the open design", "[ebmc][resident]")
{
  register_language(new_verilog_language);
  format_hooks();
  using frontend = resident_sessiont::frontendt;
  using status = resident_propertyt::statust;
  using session = std::unique_ptr<resident_sessiont>;
  using kind = resident_errort::kindt;
  null_message_handlert messages;
  temporary_filet fixture{"resident", ".sv"};
  resident_open_optionst options;
  options.live = GENERATE(false, true);
  options.files = {fixture()};
  options.allow_constant_oob_read = true;
  const auto mode = GENERATE(frontend::SLANG, frontend::SLANG_STRICT);
  std::ofstream(fixture()) << R"(
module main(input wire clk, input bit d);
  bit q = 0;
  always_ff @(posedge clk) q <= d;
  clocking cb @(posedge clk); endclocking
  zero: assert property (@(posedge clk) !q);
endmodule
)";
  auto opened = resident_sessiont::open(options, messages, mode);
  REQUIRE(std::holds_alternative<session>(opened));
  auto &s = std::get<session>(opened);
  std::ofstream(fixture()) << "module main; endmodule\n";

  resident_check_requestt request;
  request.bound = 2;
  request.inject = {{"main", "cb: assert property (@(posedge clk) d);"}};
  CHECK(
    std::get<resident_errort>(s->model(request, messages)).kind ==
    kind::BAD_REQUEST);
  const auto clash = std::get<resident_errort>(s->check(request, messages));
  CHECK(clash.kind == kind::BAD_REQUEST);
  CHECK(clash.message.find("label already declared: cb") != std::string::npos);
  request.inject = {
    {"main", "limit: assume property (@(posedge clk) !d);"},
    {"main", "safe: assert property (@(posedge clk) !q);"}};
  auto result = std::get<resident_check_resultt>(s->check(request, messages));
  REQUIRE(result.properties.size() == 3);
  CHECK(result.properties[0].status == status::PROVED_WITH_BOUND);
  CHECK(result.properties[1].name == "main.limit");
  CHECK(result.properties[1].status == status::ASSUMED);
  CHECK(result.properties[2].name == "main.safe");
  CHECK(result.properties[2].status == status::PROVED_WITH_BOUND);

  request.inject = {
    {"main", "guard: assume property (@(posedge clk) $onehot0({d,1'b1}));"}};
  auto model = s->model(request, messages);
  if(mode == frontend::SLANG_STRICT)
  {
    CHECK(std::get<resident_errort>(model).kind == kind::BAD_REQUEST);
    CHECK(
      std::get<resident_errort>(s->check(request, messages)).kind ==
      kind::BAD_REQUEST);
  }
  else
  {
    auto &p = std::get<resident_modelt>(model).properties.properties;
    REQUIRE(p.size() == 2);
    CHECK(p.back().is_assumption());
    CHECK(p.back().is_unsupported());
    auto dropped =
      std::get<resident_check_resultt>(s->check(request, messages));
    REQUIRE(dropped.properties.size() == 2);
    CHECK(dropped.properties[0].status == status::INCONCLUSIVE);
    CHECK_FALSE(dropped.properties[0].witness_trace.has_value());
    CHECK(dropped.properties[1].status == status::UNSUPPORTED);
  }
  request.inject.clear();
  auto clean = std::get<resident_check_resultt>(s->check(request, messages));
  REQUIRE(clean.properties.size() == 1);
  CHECK(clean.properties[0].status == status::REFUTED);
  CHECK(clean.properties[0].failing_frame == 1);
}

TEST_CASE(
  "Resident injection respects omitted default disables",
  "[ebmc][resident]")
{
  register_language(new_verilog_language);
  format_hooks();
  temporary_filet fixture{"default-disable", ".sv"};
  std::ofstream(fixture()) << R"(
module main(input wire clk, d);
  bit rst = 1;
  always_ff @(posedge clk) rst <= 0;
  default disable iff (rst);
endmodule
)";
  null_message_handlert messages;
  resident_open_optionst options;
  options.files = {fixture()};
  auto opened = resident_sessiont::open(
    options, messages, resident_sessiont::frontendt::SLANG);
  auto &s = std::get<std::unique_ptr<resident_sessiont>>(opened);
  resident_check_requestt request;
  request.inject = {{"main", "a: assume property (@(posedge clk) d);"}};
  auto inherited = s->model(request, messages);
  REQUIRE(
    std::get<resident_errort>(inherited).kind ==
    resident_errort::kindt::BAD_REQUEST);
  request.inject = {
    {"main", "a: assume property (@(posedge clk) disable iff (0) d);"}};
  auto model = s->model(request, messages);
  auto &p = std::get<resident_modelt>(model).properties.properties;
  REQUIRE(p.size() == 1);
  CHECK(p.front().status == resident_propertyt::statust::ASSUMED);
}
