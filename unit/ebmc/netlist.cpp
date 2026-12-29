#include <ebmc/ebmc_parse_options.h>
#include <ebmc/ic3_property_checker.h>
#include <ebmc/netlist.h>

#include <testing-utils/use_catch.h>
#include <trans-netlist/netlist.h>
#include <verilog/sva_expr.h>
#include <verilog/verilog_expr.h>

#include <sstream>

SCENARIO("Repeated netlist construction gives each history its own latch")
{
  transition_systemt system;
  symbolt module{"main", typet{ID_module}, ID_Verilog};
  module.module = module.name;
  REQUIRE_FALSE(system.symbol_table.add(module));
  system.main_symbol = &system.symbol_table.lookup_ref("main");

  const cmdlinet cmdline;
  null_message_handlert messages;
  auto check_history = [&](const irep_idt &input_name, std::size_t width)
  {
    symbolt input{input_name, unsignedbv_typet{width}, ID_Verilog};
    input.is_input = true;
    input.module = system.main_symbol->name;
    REQUIRE_FALSE(system.symbol_table.add(input));

    ebmc_propertiest properties;
    auto &p = properties.properties.emplace_back();
    p.identifier = input_name;
    auto input_expr = input.symbol_expr();
    auto previous = verilog_past_exprt{input_expr, integer_typet{}.one_expr()};
    p.normalized_expr = sva_always_exprt{equal_exprt{input_expr, previous}};

    auto netlist = make_netlist(system, properties, cmdline, messages);
    const auto &history = to_symbol_expr(
      to_equal_expr(to_sva_always_expr(p.normalized_expr).op()).rhs());
    REQUIRE(netlist.var_map.map.at(history.identifier()).bits.size() == width);
    return history.identifier();
  };

  const auto narrow = check_history("small", 8);
  const auto wide = check_history("wide", 16);
  const auto other = check_history("other", 8);
  REQUIRE(narrow != wide);
  REQUIRE(narrow != other);
  REQUIRE(wide != other);
}

SCENARIO("Seeded IC3 projects undriven wires into the caller's VCD")
{
  transition_systemt system;
  symbolt module{"main", typet{ID_module}, ID_Verilog};
  module.module = module.name;
  REQUIRE_FALSE(system.symbol_table.add(module));
  system.main_symbol = &system.symbol_table.lookup_ref("main");

  // The flattened names retain the space terminating the escaped instance.
  symbolt a{"main.\\gen[0].u .a", bool_typet(), ID_Verilog};
  symbolt b{"main.\\gen[0].u .b", bool_typet(), ID_Verilog};
  a.module = b.module = module.name;
  REQUIRE_FALSE(system.symbol_table.add(a));
  REQUIRE_FALSE(system.symbol_table.add(b));

  ebmc_propertiest properties;
  auto &p = properties.properties.emplace_back();
  p.identifier = p.name = "main.p";
  p.original_expr = p.normalized_expr =
    sva_always_exprt{implies_exprt{a.symbol_expr(), b.symbol_expr()}};

  cmdlinet options;
  const char *args[] = {
    "ebmc", "--new-ic3", "--coi-seed", "--finite-prefix", "--vcd", "-"};
  REQUIRE_FALSE(options.parse(6, args, EBMC_OPTIONS));
  null_message_handlert messages;
  auto result = ic3_property_checker(options, system, properties, messages);
  REQUIRE(result.properties.front().is_refuted());
  auto &trace = result.properties.front().witness_trace;
  REQUIRE(trace);
  REQUIRE(trace->states.size() == 1);
  REQUIRE(trace->states.front().assignments.size() == 2);

  // An unknown first assignment must not hide the design signals.
  if(GENERATE(false, true))
  {
    auto &assignments = trace->states.front().assignments;
    assignments.emplace(
      assignments.begin(), symbol_exprt{"missing", bool_typet()}, true_exprt{});
  }

  messaget message{messages};
  std::ostringstream out;
  show_trans_trace_vcd(*trace, message, namespacet{system.symbol_table}, out);
  const auto vcd = out.str();
  REQUIRE(vcd.find("$scope module \\gen[0].u $end\n") != std::string::npos);
  REQUIRE(vcd.find("$var wire 1 !0 a $end\n") != std::string::npos);
  REQUIRE(vcd.find("$var wire 1 !1 b $end\n") != std::string::npos);
  REQUIRE(vcd.find("\n1!0\n") != std::string::npos);
  REQUIRE(vcd.find("\n0!1\n") != std::string::npos);
}
