/*******************************************************************\

Module: Typed Verilog Front End Unit Tests

Author: EBMC contributors

\*******************************************************************/

#include <util/cmdline.h>
#include <util/message.h>
#include <util/std_types.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/transition_system.h>
#include <testing-utils/use_catch.h>
#include <verilog/typed_frontend.h>
#include <verilog/verilog_frontend_attrs.h>
#include <verilog/verilog_typecheck_base.h>

/// a design with one input and one property
static verilog_elaborationt design()
{
  verilog_elaborationt result;
  result.top_module = "main";
  const auto top = verilog_module_symbol("main");
  result.symbol_table.add(symbolt{top, typet{ID_module}, ID_Verilog});
  for(const auto *name : {"a", "p"})
  {
    symbolt symbol{id2string(top) + '.' + name, bool_typet{}, ID_Verilog};
    symbol.base_name = name;
    symbol.module = top;
    symbol.is_property = symbol.base_name == "p";
    result.symbol_table.add(symbol);
  }
  return result;
}

static std::string validation_error(const verilog_elaborationt &design)
{
  try
  {
    validate_elaboration(design);
    return {};
  }
  catch(const ebmc_errort &error)
  {
    return error.what();
  }
}

TEST_CASE("Validate the result of a typed front end", "[verilog][frontend]")
{
  auto good = design();
  const auto symbol = [&](const std::string &name) -> symbolt &
  {
    return good.symbol_table.get_writeable_ref(
      id2string(verilog_module_symbol("main")) + '.' + name);
  };
  REQUIRE(validation_error(good).empty());

  set_net_kind(symbol("a").type, ID_tri0);
  set_formal_choice(symbol("a").type, "anyconst");
  set_unsupported_property(symbol("p").type, "reason");
  set_unsupported_assumption(symbol("p").type);
  CHECK(validation_error(good).empty());

  const auto rejects = [](const verilog_elaborationt &bad, const char *reason)
  {
    CAPTURE(reason);
    CHECK(validation_error(bad).find(reason) != std::string::npos);
  };

  SECTION("top module")
  {
    good.top_module = "other";
    rejects(good, "is not a top module");
    good.top_module = "main.a";
    rejects(good, "is not a top module");
  }
  SECTION("symbol name")
  {
    symbol("a").name = "b";
    rejects(good, "names the symbol b");
  }
  SECTION("net type")
  {
    set_net_kind(symbol("a").type, "tri2");
    rejects(good, "unknown net type tri2");
  }
  SECTION("formal choice")
  {
    set_formal_choice(symbol("a").type, "allconst");
    rejects(good, "unknown formal choice allconst");
  }
  SECTION("unsupported mark on a signal")
  {
    set_unsupported_property(symbol("a").type, "reason");
    rejects(good, "not a property");
  }
  SECTION("omitted assumption without a reason")
  {
    set_unsupported_property(symbol("p").type, "");
    rejects(good, "without a reason");
  }
  SECTION("clock gate")
  {
    good.clock_gate = clock_gate_environmentt{
      symbol("a").name, symbol("a").name, "missing", false};
    rejects(good, "missing of the clock gate");
  }
}

TEST_CASE("Elaboration rejects an invalid typed result", "[verilog][frontend]")
{
  cmdlinet cmdline;
  null_message_handlert messages;
  verilog_ebmc_languaget language{cmdline, messages};
  auto bad = design();
  bad.top_module = "other";
  language.typed_frontend = [&](const cmdlinet &, message_handlert &)
  { return std::optional<verilog_elaborationt>{bad}; };
  CHECK_THROWS_AS(language.transition_system(), ebmc_errort);
}
