/*******************************************************************\

Module: Resident Proof Session Unit Tests

Author: EBMC contributors

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/message.h>
#include <util/std_expr.h>
#include <util/tempdir.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/format_hooks.h>
#include <ebmc/resident_session.h>
#include <langapi/mode.h>
#include <trans-word-level/next_symbol.h>
#include <verilog/sva_expr.h>
#include <verilog/typed_frontend.h>
#include <verilog/verilog_language.h>
#include <testing-utils/use_catch.h>

#include <cstdlib>
#include <fstream>
#include <functional>
#include <iostream>
#include <new>

// fails the next allocation once
static bool fail_next_allocation = false;

void *operator new(std::size_t size)
{
  if(fail_next_allocation)
  {
    fail_next_allocation = false;
    throw std::bad_alloc{};
  }
  if(void *memory = std::malloc(size != 0 ? size : 1))
    return memory;
  throw std::bad_alloc{};
}
// libstdc++'s operator delete calls free

TEST_CASE("resident session", "[core][ebmc][resident]")
{
  temp_dirt dir("resident_session_XXXXXX");
  const std::string file = dir("main.sv");
  std::ofstream(file)
    << "module main(input clk, input [3:0] in);\n"
       "  reg [3:0] x = 4'd0;\n"
       "  always @(posedge clk) x <= x + in;\n"
       "  p_three: assert property (@(posedge clk) x != 4'd3);\n"
       "  p_wrap: assert property (@(posedge clk) x <= 4'd15);\n"
       "endmodule\n";
  // as the command line does it
  register_language(new_verilog_language);
  format_hooks();
  // a plain handler, not a ui_message_handlert
  stream_message_handlert message_handler(std::cerr);
  using kindt = resident_errort::kindt;
  using statust = resident_propertyt::statust;

  resident_open_optionst options;
  REQUIRE(
    std::get<resident_errort>(resident_sessiont::open(options, message_handler))
      .kind == kindt::BAD_REQUEST);

  options.files = {file};
  auto opened = resident_sessiont::open(options, message_handler);
  REQUIRE(std::holds_alternative<std::unique_ptr<resident_sessiont>>(opened));
  auto &session = std::get<std::unique_ptr<resident_sessiont>>(opened);

  resident_check_requestt request;
  request.bound = 3;
  auto checked = session->check(request, message_handler);
  REQUIRE(std::holds_alternative<resident_check_resultt>(checked));
  const auto &result = std::get<resident_check_resultt>(checked);
  REQUIRE(result.exit_code == 10);
  REQUIRE(result.properties.size() == 2);
  REQUIRE(result.properties[0].name == "main.p_three");
  REQUIRE(result.properties[0].status == statust::REFUTED);
  REQUIRE(result.properties[0].failing_frame == 1);
  REQUIRE(result.properties[1].status == statust::PROVED_WITH_BOUND);
  REQUIRE(result.properties[1].bound == 3);
  REQUIRE(result.state == resident_worker_statet::CLEAN);

  request.solver = "no-such-solver";
  REQUIRE(
    std::get<resident_errort>(session->check(request, message_handler)).kind ==
    kindt::BAD_REQUEST);

  request.solver = {};
  request.properties = {"main.no_such_property"};
  const auto error =
    std::get<resident_errort>(session->check(request, message_handler));
  REQUIRE(error.kind == kindt::EBMC_ERROR);
  REQUIRE_FALSE(error.message.empty());
  REQUIRE(error.state == resident_worker_statet::CLEAN);

  // The value of a register after the clock edge needs an auxiliary wire,
  // which can't be added to the open design.
  request.properties = {"main.p"};
  request.inject = {
    {"main", "p: assert property (@(posedge clk) disable iff (in[0]) x < 9);"}};
  REQUIRE(std::holds_alternative<resident_check_resultt>(
    session->check(request, message_handler)));
  request.inject = {
    {"main", "p: assert property (@(posedge clk) disable iff (x[0]) x < 9);"}};
  REQUIRE(
    std::get<resident_errort>(session->check(request, message_handler)).kind ==
    kindt::BAD_REQUEST);

  REQUIRE_FALSE(session->poisoned());
  session.reset(); // close
}

TEST_CASE("resident session scalar comparison", "[core][ebmc][resident]")
{
  temp_dirt dir("resident_session_XXXXXX");
  const std::string file = dir("main.sv");
  std::ofstream(file) << "module main(input clk, input bit a, input bit b);\n"
                         "endmodule\n";
  register_language(new_verilog_language);
  format_hooks();
  stream_message_handlert message_handler(std::cerr);

  resident_open_optionst options;
  options.files = {file};
  auto opened = resident_sessiont::open(options, message_handler);
  REQUIRE(std::holds_alternative<std::unique_ptr<resident_sessiont>>(opened));
  auto &session = std::get<std::unique_ptr<resident_sessiont>>(opened);

  // a scalar is a one-bit vector: a < b is !a && b
  resident_check_requestt request;
  request.bound = 3;
  request.expression = "(main.a < main.b) == (!main.a && main.b)";
  auto checked = session->check(request, message_handler);
  REQUIRE(std::holds_alternative<resident_check_resultt>(checked));
  const auto &result = std::get<resident_check_resultt>(checked);
  REQUIRE(result.exit_code == 0);
  REQUIRE(result.properties.size() == 1);
  REQUIRE(
    result.properties[0].status ==
    resident_propertyt::statust::PROVED_WITH_BOUND);

  // the same comparison in an injected property
  request.expression.reset();
  request.inject = {
    {"main", "p: assert property (@(posedge clk) (a < b) == (!a && b));"}};
  auto injected = session->check(request, message_handler);
  REQUIRE(std::holds_alternative<resident_check_resultt>(injected));
  const auto &injected_result = std::get<resident_check_resultt>(injected);
  REQUIRE(injected_result.exit_code == 0);
  REQUIRE(injected_result.properties.size() == 1);
  REQUIRE(injected_result.properties[0].name == "main.p");
  REQUIRE(
    injected_result.properties[0].status ==
    resident_propertyt::statust::PROVED_WITH_BOUND);
}

TEST_CASE("resident session out of memory", "[core][ebmc][resident]")
{
  temp_dirt dir("resident_session_XXXXXX");
  const std::string file = dir("leaf.sv");
  std::ofstream(file) << "module leaf(input clk, i);\n"
                         "  wire [2:0] u;\n"
                         "  assign u[0] = i;\n"
                         "endmodule\n"
                         "module top(input clk, i);\n"
                         "  leaf left(clk,i), right(clk,i);\n"
                         "  p_existing: assert property (@(posedge clk) "
                         "left.u[0] == i);\n"
                         "endmodule\n";
  register_language(new_verilog_language);
  format_hooks();
  null_message_handlert message_handler;
  using kindt = resident_errort::kindt;

  resident_open_optionst options;
  options.files = {file};
  options.top = "top";

  // the first allocation of the open
  fail_next_allocation = true;
  auto failed = resident_sessiont::open(options, message_handler);
  REQUIRE(std::holds_alternative<resident_errort>(failed));
  REQUIRE(std::get<resident_errort>(failed).kind == kindt::OUT_OF_MEMORY);
  REQUIRE(
    std::get<resident_errort>(failed).state ==
    resident_worker_statet::POISONED);

  auto opened = resident_sessiont::open(options, message_handler);
  REQUIRE(std::holds_alternative<std::unique_ptr<resident_sessiont>>(opened));
  auto &session = std::get<std::unique_ptr<resident_sessiont>>(opened);
  resident_check_requestt request;
  request.bound = 3;

  // the first allocation of the check
  fail_next_allocation = true;
  auto result = session->check(request, message_handler);
  REQUIRE(std::holds_alternative<resident_errort>(result));
  REQUIRE(std::get<resident_errort>(result).kind == kindt::OUT_OF_MEMORY);
  REQUIRE(
    std::get<resident_errort>(result).state ==
    resident_worker_statet::POISONED);
  REQUIRE(session->poisoned());

  auto next = session->check(request, message_handler);
  REQUIRE(std::holds_alternative<resident_errort>(next));
  REQUIRE(std::get<resident_errort>(next).kind == kindt::POISONED);
}

TEST_CASE("resident session client hooks", "[core][ebmc][resident]")
{
  temp_dirt dir("resident_session_XXXXXX");
  const std::string file = dir("main.sv");
  std::ofstream(file)
    << "module main(input clk, input i);\n"
       "  wire u, v;\n"
       "  reg [3:0] x = 0, y = 0;\n"
       "  always @(posedge clk) begin x <= x + 1; y <= y + i; end\n"
       "  p_x: assert property (@(posedge clk) x != 4'd2);\n"
       "  p_y: assert property (@(posedge clk) y != 4'd1);\n"
       "  p_u: assert property (@(posedge clk) ##1 u == $past(u));\n"
       "  p_v: assert property (@(posedge clk) v || !v);\n"
       "endmodule\n";
  register_language(new_verilog_language);
  format_hooks();
  null_message_handlert message_handler;
  using statust = resident_propertyt::statust;

  resident_open_optionst options;
  options.files = {file};
  // R1: the reporter and the overrides reach the Verilog front end
  std::vector<std::string> reported;
  options.undriven_reporter =
    [&](const std::vector<verilog_undriven_nett> &nets)
  {
    for(auto &net : nets)
      reported.push_back(net.name);
  };
  options.undriven_overrides = {{"main.u", verilog_undriven_modet::CONST}};
  // R2: holds the input i at 0, so y stays 0
  int prepared = 0;
  options.prepare = [&](transition_systemt &model)
  {
    prepared++;
    const auto &i = model.symbol_table.lookup_ref("Verilog::$root.main.i");
    auto &invar = model.trans_expr.invar();
    invar = and_exprt{invar, equal_exprt{i.symbol_expr(), false_exprt{}}};
  };
  auto opened = resident_sessiont::open(options, message_handler);
  REQUIRE(std::holds_alternative<std::unique_ptr<resident_sessiont>>(opened));
  auto &session = std::get<std::unique_ptr<resident_sessiont>>(opened);
  REQUIRE(prepared == 1);
  REQUIRE(reported.size() == 1);
  REQUIRE(reported.front().find(".v") != std::string::npos);

  resident_check_requestt request;
  request.bound = 3;
  auto checked = session->check(request, message_handler);
  REQUIRE(std::holds_alternative<resident_check_resultt>(checked));
  auto &result = std::get<resident_check_resultt>(checked);
  REQUIRE(result.properties.size() == 4);
  auto property = [&](const char *name) -> const resident_propertyt &
  {
    for(auto &p : result.properties)
      if(p.name == name)
        return p;
    return result.properties.front();
  };
  auto status = [&](const char *name) { return property(name).status; };
  REQUIRE(status("main.p_y") == statust::PROVED_WITH_BOUND);
  REQUIRE(status("main.p_u") == statust::PROVED_WITH_BOUND);
  // R3: the witness, in the symbols of the returned table
  const auto &p_x = property("main.p_x");
  REQUIRE(p_x.name == "main.p_x");
  REQUIRE(p_x.status == statust::REFUTED);
  REQUIRE(p_x.witness_trace.has_value());
  std::size_t symbols = 0;
  for(auto &state : p_x.witness_trace->states)
    for(auto &assignment : state.assignments)
      if(assignment.lhs.id() == ID_symbol)
      {
        symbols++;
        REQUIRE(result.symbol_table.has_symbol(
          to_symbol_expr(assignment.lhs).get_identifier()));
      }
  REQUIRE(symbols > 0);

  // R4: the model of a request with an inject item, without solving
  request.inject = {{"main", "p_new: assert property (@(posedge clk) 1);"}};
  auto modelled = session->model(request, message_handler);
  REQUIRE(std::holds_alternative<resident_modelt>(modelled));
  const auto &model = std::get<resident_modelt>(modelled);
  REQUIRE(model.properties.properties.size() == 5);
  REQUIRE(model.properties.properties.back().name == "main.p_new");
  request.inject.clear();
  auto again = session->check(request, message_handler);
  REQUIRE(std::get<resident_check_resultt>(again).properties.size() == 4);
  REQUIRE(prepared == 1);

  // R1, R2: an exception of a callback leaves open() unchanged, also one
  // of a type that open() maps for its own errors
  struct reporter_errort
  {
  };
  options.undriven_reporter = [](const std::vector<verilog_undriven_nett> &)
  { throw reporter_errort{}; };
  REQUIRE_THROWS_AS(
    resident_sessiont::open(options, message_handler), reporter_errort);
  options.undriven_reporter = [](const std::vector<verilog_undriven_nett> &)
  { throw std::bad_alloc{}; };
  REQUIRE_THROWS_AS(
    resident_sessiont::open(options, message_handler), std::bad_alloc);
  options.undriven_reporter = {};
  options.prepare = [](transition_systemt &)
  { throw ebmc_errort{} << "from prepare"; };
  REQUIRE_THROWS_AS(
    resident_sessiont::open(options, message_handler), ebmc_errort);

  // a failure of the front end is still an error result
  const std::string broken = dir("broken.sv");
  std::ofstream(broken) << "module broken(\n";
  options.files = {broken};
  options.undriven_reporter = [](const std::vector<verilog_undriven_nett> &) {};
  auto failed = resident_sessiont::open(options, message_handler);
  REQUIRE(std::holds_alternative<resident_errort>(failed));
  REQUIRE(
    std::get<resident_errort>(failed).kind ==
    resident_errort::kindt::EBMC_ERROR);
}

namespace
{
/// Leaves the design to the native front end and injects what a test gives.
class monitor_frontendt : public typed_frontendt
{
public:
  verilog_injectiont injection;

  std::string name() const override
  {
    return "monitor";
  }
  std::string options() const override
  {
    return "(slang-multi-clock)(four-state)";
  }
  std::string help() const override
  {
    return {};
  }
  std::optional<verilog_elaborationt> elaborate(
    const cmdlinet &,
    message_handlert &,
    std::unique_ptr<typed_frontend_sessiont> *) override
  {
    return {};
  }
  verilog_injectiont inject(
    const verilog_elaborationt &,
    const verilog_instance_ordert &,
    const std::vector<verilog_injected_itemt> &,
    const typed_frontend_sessiont *,
    message_handlert &) override
  {
    return injection;
  }
};
} // namespace

TEST_CASE("resident session monitor injection", "[core][ebmc][resident]")
{
  temp_dirt dir("resident_session_XXXXXX");
  const std::string file = dir("main.sv");
  std::ofstream(file) << "module main(input clk, input i);\n"
                         "  reg [1:0] x = 0;\n"
                         "  always @(posedge clk) if(i) x <= x + 1;\n"
                         "  p: assert property (@(posedge clk) x != 2'd2);\n"
                         "endmodule\n";
  register_language(new_verilog_language);
  format_hooks();
  null_message_handlert message_handler;
  static monitor_frontendt frontend;
  register_typed_frontend(frontend);
  using statust = resident_propertyt::statust;

  resident_open_optionst options;
  options.files = {file};
  auto opened = resident_sessiont::open(options, message_handler, "monitor");
  REQUIRE(std::holds_alternative<std::unique_ptr<resident_sessiont>>(opened));
  auto &session = std::get<std::unique_ptr<resident_sessiont>>(opened);

  resident_check_requestt request;
  request.bound = 3;
  REQUIRE(
    std::get<resident_check_resultt>(session->check(request, message_handler))
      .properties.front()
      .status == statust::REFUTED);

  const std::string main = "Verilog::$root.main.";
  const auto design =
    std::get<resident_modelt>(session->model(request, message_handler));
  const auto x = design.model.symbol_table.lookup_ref(main + "x").symbol_expr();
  const auto i = design.model.symbol_table.lookup_ref(main + "i").symbol_expr();
  const auto declare = [&](const char *name, bool state)
  {
    symbolt symbol{main + name, bool_typet{}, ID_Verilog};
    symbol.module = "Verilog::$root";
    symbol.base_name = name;
    symbol.pretty_name = std::string("main.") + name;
    symbol.is_state_var = state;
    return symbol;
  };
  const auto seen = declare("seen", true).symbol_expr();
  const auto ok = declare("ok", false).symbol_expr();
  const notequal_exprt high{i, from_integer(0, i.type())};
  // i is high at most once: seen holds whether it was high before
  verilog_injectiont good;
  good.monitor.symbols = {declare("seen", true), declare("ok", false)};
  good.monitor.init = {equal_exprt{seen, false_exprt{}}};
  good.monitor.trans = {
    equal_exprt{next_symbol_exprt{seen}, or_exprt{seen, high}}};
  good.monitor.invar = {equal_exprt{ok, not_exprt{and_exprt{seen, high}}}};
  good.properties = {declare("a", false)};
  good.properties.front().is_property = true;
  good.properties.front().value = sva_assume_exprt{sva_always_exprt{ok}};
  good.owners = {0};

  request.inject = {{"main", "given by the test"}};
  frontend.injection = good;
  auto checked = session->check(request, message_handler);
  REQUIRE(std::holds_alternative<resident_check_resultt>(checked));
  auto &result = std::get<resident_check_resultt>(checked);
  REQUIRE(result.properties.size() == 2);
  REQUIRE(result.properties[0].status == statust::PROVED_WITH_BOUND);
  REQUIRE(result.properties[1].name == "main.a");
  REQUIRE(result.properties[1].status == statust::ASSUMED);
  const auto model =
    std::get<resident_modelt>(session->model(request, message_handler));
  REQUIRE(model.model.state_variables().size() == 2);

  // A monitor only defines its own signals, from the current state.
  const auto refused = [&](
                         const char *reason,
                         std::function<void(verilog_injectiont::monitort &)> f)
  {
    CAPTURE(reason);
    frontend.injection = good;
    f(frontend.injection.monitor);
    const auto error =
      std::get<resident_errort>(session->check(request, message_handler));
    REQUIRE(error.kind == resident_errort::kindt::BAD_REQUEST);
    REQUIRE(error.message.find(reason) != std::string::npos);
    REQUIRE(std::holds_alternative<resident_errort>(
      session->model(request, message_handler)));
  };
  refused(
    "drives Verilog::$root.main.x",
    [&](auto &m)
    {
      m.trans.push_back(
        equal_exprt{next_symbol_exprt{x}, from_integer(0, x.type())});
    });
  refused(
    "drives Verilog::$root.main.i",
    [&](auto &m)
    { m.invar.push_back(equal_exprt{i, from_integer(0, i.type())}); });
  refused(
    "drives Verilog::$root.main.seen",
    [&](auto &m) { m.invar.push_back(equal_exprt{seen, false_exprt{}}); });
  refused(
    "not a definition", [&](auto &m) { m.invar.push_back(not_exprt{high}); });
  refused(
    "redeclares x",
    [&](auto &m)
    {
      m.symbols.push_back(declare("x", true));
      m.symbols.back().type = x.type();
    });
  refused(
    "defines Verilog::$root.main.ok twice",
    [&](auto &m) { m.invar.push_back(m.invar.front()); });
  refused("no single driver", [](auto &m) { m.trans.clear(); });
  refused(
    "combinational cycle",
    [&](auto &m) { m.invar = {equal_exprt{ok, not_exprt{ok}}}; });
  refused(
    "reads Verilog::$root.main.i",
    [&](auto &m) { m.init = {equal_exprt{seen, high}}; });
  refused(
    "reads a next state",
    [&](auto &m) { m.invar = {equal_exprt{ok, next_symbol_exprt{seen}}}; });
  refused(
    "reads Verilog::$root.main.none",
    [&](auto &m)
    { m.invar = {equal_exprt{ok, symbol_exprt{main + "none", bool_typet{}}}}; });
  refused(
    "reads Verilog::$root.main.x",
    [&](auto &m)
    { m.invar = {equal_exprt{ok, symbol_exprt{x.identifier(), bool_typet{}}}}; });

  // a refused monitor leaves the design as it was
  request.inject.clear();
  REQUIRE(
    std::get<resident_check_resultt>(session->check(request, message_handler))
      .properties.front()
      .status == statust::REFUTED);
}
