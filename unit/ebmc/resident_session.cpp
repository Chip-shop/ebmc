/*******************************************************************\

Module: Resident Proof Session Unit Tests

Author: EBMC contributors

\*******************************************************************/

#include <util/message.h>
#include <util/tempdir.h>

#include <ebmc/format_hooks.h>
#include <ebmc/resident_session.h>
#include <langapi/mode.h>
#include <verilog/verilog_language.h>
#include <testing-utils/use_catch.h>

#include <cstdlib>
#include <fstream>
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

  REQUIRE_FALSE(session->poisoned());
  session.reset(); // close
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
