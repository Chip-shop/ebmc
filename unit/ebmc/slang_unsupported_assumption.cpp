#include <util/cmdline.h>
#include <util/ui_message.h>

#include <ebmc/format_hooks.h>
#include <ebmc/property_checker.h>
#include <ebmc/transition_system.h>
#include <langapi/mode.h>
#include <testing-utils/use_catch.h>
#include <verilog/sva_expr.h>
#include <verilog/verilog_language.h>

TEST_CASE("An unsupported slang assumption invalidates cover results", "[ebmc]")
{
  // M0 does not lower cover syntax. Supply a typed cover to exercise the
  // shared result handler independently of the frontend's coverage.
  register_language(new_verilog_language);
  format_hooks();
  cmdlinet cmdline;
  const char *argv[] = {"ebmc", "--bound", "2", "--finite-prefix"};
  REQUIRE_FALSE(cmdline.parse(4, argv, "(bound):(finite-prefix)"));
  ui_message_handlert messages(cmdline, "ebmc");
  using status = ebmc_propertiest::propertyt::statust;

  for(const bool reachable : {false, true})
  {
    CAPTURE(reachable);
    transition_systemt system;
    symbolt module{"main", module_typet{}, ID_Verilog};
    REQUIRE_FALSE(system.symbol_table.add(module));
    system.main_symbol = &system.symbol_table.lookup_ref("main");

    symbolt cover{"main.cover", bool_typet{}, ID_Verilog};
    cover.module = "main";
    cover.is_property = true;
    cover.value =
      sva_cover_exprt{reachable ? exprt{true_exprt{}} : exprt{false_exprt{}}};
    REQUIRE_FALSE(system.symbol_table.add(cover));

    auto properties =
      ebmc_propertiest::from_transition_system(system, messages);
    const auto original =
      property_checker(cmdline, system, properties, messages);
    REQUIRE(original.properties.size() == 1);
    CHECK(
      original.properties.front().status ==
      (reachable ? status::PROVED : status::REFUTED_WITH_BOUND));

    symbolt guard{"main.guard", bool_typet{}, ID_Verilog};
    guard.module = "main";
    guard.is_property = true;
    guard.type.set("#slang_assumption", true);
    guard.type.set("#slang_unsupported", "property Assume");
    REQUIRE_FALSE(system.symbol_table.add(guard));
    properties = ebmc_propertiest::from_transition_system(system, messages);
    const auto guarded =
      property_checker(cmdline, system, properties, messages);
    REQUIRE(guarded.properties.size() == 2);
    for(const auto &property : guarded.properties)
    {
      CHECK(
        property.status == (property.is_assumption() ? status::UNSUPPORTED
                                                     : status::INCONCLUSIVE));
      CHECK_FALSE(property.has_witness_trace());
    }
  }
}
