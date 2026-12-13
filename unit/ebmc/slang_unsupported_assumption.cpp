#include <util/cmdline.h>
#include <util/ui_message.h>

#include <ebmc/format_hooks.h>
#include <ebmc/property_checker.h>
#include <ebmc/transition_system.h>
#include <langapi/mode.h>
#include <testing-utils/use_catch.h>
#include <trans-word-level/next_symbol.h>
#include <verilog/sva_expr.h>
#include <verilog/verilog_language.h>

TEST_CASE(
  "A dropped slang assumption preserves only sound cover misses",
  "[ebmc]")
{
  // Use typed properties until the frontend accepts concurrent covers.
  register_language(new_verilog_language);
  format_hooks();
  using propertyt = ebmc_propertiest::propertyt;
  using status = propertyt::statust;
  for(const auto *engine : {"word", "bit", "finite-bit", "bdd"})
  {
    const std::string mode = engine;
    CAPTURE(mode);
    const bool finite_bit = mode == "finite-bit";
    const char *argv[] = {"ebmc", "--bound", "2", "--aig", "--finite-prefix"};
    const char *bdd[] = {"ebmc", "--bdd"};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(
      mode == "bdd"    ? 2
      : mode == "word" ? 3
      : finite_bit     ? 5
                       : 4,
      mode == "bdd" ? bdd : argv,
      "(bound):(aig)(finite-prefix)(bdd)"));
    ui_message_handlert messages(cmdline, "ebmc");

    for(const auto *policy : {"omitted", "supported", "unsupported"})
    {
      const std::string guard = policy;
      CAPTURE(guard);
      transition_systemt system;
      symbolt module{"main", module_typet{}, ID_Verilog};
      REQUIRE_FALSE(system.symbol_table.add(module));
      system.main_symbol = &system.symbol_table.lookup_ref("main");
      symbolt input{"main.x", bool_typet{}, ID_Verilog};
      input.module = "main";
      input.is_input = true;
      REQUIRE_FALSE(system.symbol_table.add(input));
      const auto x = input.symbol_expr();

      const auto add = [&](irep_idt id, exprt expr)
      {
        symbolt p{id, bool_typet{}, ID_Verilog};
        p.module = "main";
        p.is_property = true;
        p.value = std::move(expr);
        if(id == "main.guard" && guard == "unsupported")
        {
          p.type.set("#slang_assumption", true);
          p.type.set("#slang_unsupported", "property Assume");
        }
        REQUIRE_FALSE(system.symbol_table.add(p));
      };
      add("main.hit", sva_cover_exprt{x});
      add("main.miss", sva_cover_exprt{false_exprt{}});
      add("main.safe", sva_always_exprt{true_exprt{}});
      add("main.unsafe", sva_always_exprt{not_exprt{x}});
      if(guard != "omitted")
        add("main.guard", sva_assume_exprt{sva_always_exprt{not_exprt{x}}});

      auto properties =
        ebmc_propertiest::from_transition_system(system, messages);
      if(guard == "unsupported")
        for(auto &p : properties.properties)
          if(p.is_exists_path() || p.identifier == "main.unsafe")
          {
            p.witness_trace.emplace();
            p.witness_depth_hint = 42;
            p.engine_cube_trace.emplace();
            p.witness_certificate = propertyt::witness_certificatet::LASSO;
          }
      const auto result =
        property_checker(cmdline, system, properties, messages);
      REQUIRE(result.properties.size() == (guard == "omitted" ? 4 : 5));
      std::size_t number = 0;
      for(const auto &p : result.properties)
      {
        CAPTURE(p.identifier);
        CHECK(p.number == number++);
        const auto proof =
          mode == "bdd" ? status::PROVED : status::PROVED_WITH_BOUND;
        const auto miss =
          mode == "bdd" ? status::REFUTED : status::REFUTED_WITH_BOUND;
        if(p.is_assumption())
          CHECK(
            p.status ==
            (guard == "supported" ? status::ASSUMED : status::UNSUPPORTED));
        else if(p.identifier == "main.safe")
          CHECK(p.status == proof);
        else if(guard == "unsupported")
        {
          const bool negative = p.identifier == "main.miss" && !finite_bit;
          CHECK(p.status == (negative ? miss : status::INCONCLUSIVE));
          CHECK_FALSE(p.has_witness_trace());
          CHECK_FALSE(p.witness_depth_hint);
          CHECK_FALSE(p.engine_cube_trace);
          CHECK(p.witness_certificate == propertyt::witness_certificatet::NONE);
        }
        else if(p.identifier == "main.unsafe")
          CHECK(p.status == (guard == "supported" ? proof : status::REFUTED));
        else if(p.identifier == "main.hit" && guard == "omitted")
        {
          CHECK(p.status == (finite_bit ? status::REFUTED : status::PROVED));
          CHECK(p.has_witness_trace());
        }
        else
          CHECK(p.status == (finite_bit ? proof : miss));
        if(
          p.status == status::REFUTED_WITH_BOUND ||
          p.status == status::PROVED_WITH_BOUND)
          CHECK(p.bound == 2);
      }
    }
  }
}

#ifndef _WIN32
TEST_CASE("A finite-prefix IC3 cover hit cannot become a miss", "[ebmc]")
{
  register_language(new_verilog_language);
  format_hooks();
  using propertyt = ebmc_propertiest::propertyt;
  using status = propertyt::statust;
  for(bool reachable : {false, true})
  {
    CAPTURE(reachable);
    transition_systemt system;
    symbolt module{"main", module_typet{}, ID_Verilog};
    module.base_name = "main";
    REQUIRE_FALSE(system.symbol_table.add(module));
    system.main_symbol = &system.symbol_table.lookup_ref("main");
    symbolt latch{"main.q", bool_typet{}, ID_Verilog};
    latch.module = "main";
    latch.base_name = "q";
    latch.is_state_var = true;
    REQUIRE_FALSE(system.symbol_table.add(latch));
    const auto q = latch.symbol_expr();
    system.trans_expr.init() = not_exprt{q};
    system.trans_expr.trans() = equal_exprt{
      next_symbol_exprt{latch.name, latch.type},
      reachable ? exprt{true_exprt{}} : exprt{q}};
    symbolt cover{"main.hit", bool_typet{}, ID_Verilog};
    cover.module = "main";
    cover.is_property = true;
    cover.value = sva_cover_exprt{q};
    REQUIRE_FALSE(system.symbol_table.add(cover));
    for(bool dropped : {false, true})
    {
      CAPTURE(dropped);
      if(dropped)
      {
        symbolt guard{"main.guard", bool_typet{}, ID_Verilog};
        guard.module = "main";
        guard.is_property = true;
        guard.type.set("#slang_assumption", true);
        guard.type.set("#slang_unsupported", "property Assume");
        REQUIRE_FALSE(system.symbol_table.add(guard));
      }
      const char *argv[] = {
        "ebmc",
        "--ic3",
        "--finite-prefix",
        "--property",
        "main.hit",
        "main.sv"};
      cmdlinet cmdline;
      REQUIRE_FALSE(cmdline.parse(6, argv, "(ic3)(finite-prefix)(property):"));
      ui_message_handlert messages(cmdline, "ebmc");
      auto properties =
        ebmc_propertiest::from_transition_system(system, messages);
      properties.select_property(cmdline, messages);
      if(dropped)
        for(auto &p : properties.properties)
          if(p.is_exists_path())
          {
            p.witness_trace.emplace();
            p.engine_cube_trace.emplace();
            p.witness_depth_hint = 42;
            p.witness_certificate = propertyt::witness_certificatet::LASSO;
          }
      const auto result =
        property_checker(cmdline, system, properties, messages);
      REQUIRE(result.properties.size() == (dropped ? 2 : 1));
      for(const auto &p : result.properties)
      {
        if(p.is_assumption())
          CHECK(p.is_unsupported());
        else if(dropped)
        {
          CHECK(p.is_inconclusive());
          CHECK_FALSE(p.witness_trace);
          CHECK_FALSE(p.engine_cube_trace);
          CHECK_FALSE(p.witness_depth_hint);
          CHECK(p.witness_certificate == propertyt::witness_certificatet::NONE);
        }
        else
          CHECK(p.status == (reachable ? status::REFUTED : status::PROVED));
      }
    }
  }
}
#endif
