/*******************************************************************\

Module: Parameter Port Kind Unit Tests

\*******************************************************************/

#include <util/cout_message.h>

#include <testing-utils/use_catch.h>
#include <verilog/verilog_expr.h>
#include <verilog/verilog_parser.h>

#include <map>
#include <sstream>

// 1800-2017 6.20.1: a parameter port declaration without a keyword has the
// kind of the one before it, and a body parameter of a module with a parameter
// port list, even #(), is local. The parser records the localparam kind.
TEST_CASE("Port-list localparams carry #localparam", "[verilog]")
{
  console_message_handlert message_handler;
  std::istringstream in(R"(
module main #(parameter A = 1, localparam B = 2, C = 3, parameter D = 4, E = 5,
              localparam type T = bit, type U = logic) ();
endmodule
module first #(F = 1, localparam G = 2) ();
endmodule
module after #(H = 1) ();
  parameter I = 1;
  localparam J = 2;
endmodule
module empty #() ();
  parameter K = 1;
endmodule
module none;
  parameter L = 1;
endmodule
)");
  verilog_scopest scopes;
  verilog_parsert parser{verilog_standardt::SV2023, scopes, message_handler};
  parser.set_file("parameter_port_kind.sv");
  parser.in = &in;
  parser.grammar = verilog_parsert::LANGUAGE;
  verilog_scanner_init();
  REQUIRE(!parser.parse());

  std::map<std::string, bool> local;
  for(const auto &item : parser.parse_tree.items)
    if(item.id() == ID_verilog_module)
      for(const auto &decl : to_verilog_module_source(item).parameter_port_decls())
        for(const auto &declarator : decl.declarators())
          local[id2string(declarator.base_name())] =
            decl.get_bool(ID_C_localparam);
  // body parameters: local under a parameter port list, even #()
  for(const auto &item : parser.parse_tree.items)
    if(item.id() == ID_verilog_module)
      for(const auto &module_item : to_verilog_module_source(item).module_items())
        if(module_item.id() == ID_parameter_decl)
          for(const auto &declarator :
              to_verilog_parameter_decl(module_item).declarators())
            local[id2string(declarator.base_name())] =
              module_item.get_bool(ID_C_localparam);

  const std::map<std::string, bool> expected = {
    {"A", false},
    {"B", true},
    {"C", true},
    {"D", false},
    {"E", false},
    {"T", true},
    {"U", true},
    {"F", false},
    {"G", true},
    {"H", false},
    {"I", true},
    {"K", true},
    {"L", false}};
  CHECK(local == expected);
}
