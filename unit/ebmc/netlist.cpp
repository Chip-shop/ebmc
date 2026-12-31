#include <util/arith_tools.h>
#include <util/c_types.h>

#include <ebmc/ebmc_parse_options.h>
#include <ebmc/ic3_property_checker.h>
#include <ebmc/netlist.h>
#include <testing-utils/use_catch.h>
#include <trans-netlist/netlist.h>
#include <trans-word-level/next_symbol.h>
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

SCENARIO("IC3 shows variables of struct and union tag type")
{
  transition_systemt system;
  symbolt module{"main", typet{ID_module}, ID_Verilog};
  module.module = module.name;
  REQUIRE_FALSE(system.symbol_table.add(module));
  system.main_symbol = &system.symbol_table.lookup_ref("main");

  const unsignedbv_typet two{2}, three{3};
  symbolt s_type{
    "tag-s", struct_typet{{{"a", two}, {"b", bool_typet{}}}}, ID_Verilog};
  symbolt u_type{"tag-u", union_typet{{{"w", three}}}, ID_Verilog};
  s_type.is_type = u_type.is_type = true;
  symbolt s{"main.s", struct_tag_typet{s_type.name}, ID_Verilog};
  symbolt u{"main.u", union_tag_typet{u_type.name}, ID_Verilog};
  s.module = u.module = module.name;
  for(const auto *symbol : {&s_type, &u_type, &s, &u})
    REQUIRE_FALSE(system.symbol_table.add(*symbol));

  // fails for s = '{a: 2, b: 1} and u = '{w: 5}
  ebmc_propertiest properties;
  auto &p = properties.properties.emplace_back();
  p.identifier = p.name = "main.p";
  p.original_expr = p.normalized_expr = sva_always_exprt{not_exprt{and_exprt{
    equal_exprt{member_exprt{s.symbol_expr(), "a", two}, from_integer(2, two)},
    member_exprt{s.symbol_expr(), "b", bool_typet{}},
    equal_exprt{
      member_exprt{u.symbol_expr(), "w", three}, from_integer(5, three)}}}};

  cmdlinet options;
  const char *args[] = {"ebmc", "--new-ic3", "--finite-prefix", "--vcd", "-"};
  REQUIRE_FALSE(options.parse(5, args, EBMC_OPTIONS));
  null_message_handlert messages;
  auto result = ic3_property_checker(options, system, properties, messages);
  REQUIRE(result.properties.front().is_refuted());
  auto &trace = result.properties.front().witness_trace;
  REQUIRE(trace);

  messaget message{messages};
  std::ostringstream out;
  show_trans_trace_vcd(*trace, message, namespacet{system.symbol_table}, out);
  const auto vcd = out.str();
  REQUIRE(vcd.find("$var wire 3 main.s s [2:0] $end\n") != std::string::npos);
  REQUIRE(vcd.find("$var wire 3 main.u u [2:0] $end\n") != std::string::npos);
  REQUIRE(vcd.find("\nb101 main.s\n") != std::string::npos);
  REQUIRE(vcd.find("\nb101 main.u\n") != std::string::npos);
}

SCENARIO("IC3 COI prunes large flattened modules without quadratic erasure")
{
  transition_systemt system;
  module_typet module_type;
  module_type.ports().emplace_back("main.d", "d", bool_typet{}, ID_input);
  symbolt module{"main", module_type, ID_Verilog};
  module.module = module.name;
  REQUIRE_FALSE(system.symbol_table.add(module));
  system.main_symbol = &system.symbol_table.lookup_ref("main");

  symbolt d{"main.d", bool_typet{}, ID_Verilog};
  d.base_name = "d";
  d.is_input = true;
  d.module = module.name;
  REQUIRE_FALSE(system.symbol_table.add(d));

  // A bound child input port outside the cone should be removable, while a
  // top-level port with an equality constraint is not treated as a child port.
  symbolt child_in{"main.u_sub.in", bool_typet{}, ID_Verilog};
  child_in.base_name = "in";
  child_in.is_input = true;
  child_in.module = module.name;
  REQUIRE_FALSE(system.symbol_table.add(child_in));
  system.verilog_bound_input_ports.insert(child_in.name);
  system.verilog_bound_input_ports.insert(d.name);

  symbolt q{"main.q", bool_typet{}, ID_Verilog};
  q.base_name = "q";
  q.is_state_var = true;
  q.module = module.name;
  REQUIRE_FALSE(system.symbol_table.add(q));

  // Unrelated type, macro, property and foreign-module symbols stay intact.
  symbolt type_sym{"main.t", bool_typet{}, ID_Verilog};
  type_sym.base_name = "t";
  type_sym.is_type = true;
  type_sym.module = module.name;
  REQUIRE_FALSE(system.symbol_table.add(type_sym));

  symbolt other{"other.w", bool_typet{}, ID_Verilog};
  other.base_name = "w";
  other.module = "other";
  REQUIRE_FALSE(system.symbol_table.add(other));

  exprt::operandst invars;
  constexpr std::size_t unused_count = 10000;
  invars.reserve(unused_count + 1);
  invars.push_back(equal_exprt{child_in.symbol_expr(), d.symbol_expr()});
  for(std::size_t i = 0; i < unused_count; ++i)
  {
    symbolt w{"main.unused_" + std::to_string(i), bool_typet{}, ID_Verilog};
    w.base_name = "unused_" + std::to_string(i);
    w.module = module.name;
    REQUIRE_FALSE(system.symbol_table.add(w));
    invars.push_back(equal_exprt{w.symbol_expr(), d.symbol_expr()});
  }

  system.trans_expr = transt{
    ID_trans,
    conjunction(invars),
    equal_exprt{q.symbol_expr(), false_exprt{}},
    equal_exprt{next_symbol_exprt{q.name, q.type}, q.symbol_expr()},
    typet{}};

  ebmc_propertiest properties;
  auto &p = properties.properties.emplace_back();
  p.identifier = p.name = "main.p";
  p.original_expr = p.normalized_expr =
    sva_always_exprt{equal_exprt{q.symbol_expr(), false_exprt{}}};

  cmdlinet options;
  const char *args[] = {"ebmc", "--ic3", "--coi"};
  REQUIRE_FALSE(options.parse(3, args, EBMC_OPTIONS));
  null_message_handlert messages;
  auto result = ic3_property_checker(options, system, properties, messages);
  REQUIRE(result.properties.front().is_proved());
  // The original system passed by caller remains untouched for witness checks.
  REQUIRE(system.symbol_table.has_symbol("main.unused_0"));
  REQUIRE(system.symbol_table.has_symbol("main.t"));
  REQUIRE(system.symbol_table.has_symbol("other.w"));
}
