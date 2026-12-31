/*******************************************************************\

Module: Property Checking with IC3

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Prepares the model for the IC3 engine. The reductions are done on copies
/// of the transition system and of the properties, so that the witness
/// certification checks the original.

#include "ic3_property_checker.h"

#include <util/expr_util.h>

#include <ic3/ic3_engine.h>
#include <old-ic3/minisat/minisat/mtl/XAlloc.h>
#include <temporal-logic/ctl.h>
#include <temporal-logic/ltl.h>
#include <temporal-logic/temporal_logic.h>
#include <trans-netlist/netlist.h>
#include <trans-word-level/cone_of_influence.h>
#include <verilog/sva_expr.h>
#include <verilog/verilog_types.h>

#include "instrument_past.h"
#include "liveness_to_safety.h"
#include "netlist.h"
#include "output_aiger.h"
#include "witness_lasso.h"

#include <algorithm>
#include <new>
#include <unordered_set>
#include <utility>

static bool ic3_supports_property(const exprt &expr)
{
  if(!is_temporal_operator(expr))
    return false;
  if(expr.id() == ID_sva_always)
    return !has_temporal_operator(to_sva_always_expr(expr).op());
  if(expr.id() == ID_G)
    return !has_temporal_operator(to_G_expr(expr).op());
  if(expr.id() == ID_AG)
    return !has_temporal_operator(to_AG_expr(expr).op());
  return false;
}

/// An input port of a module instance below the top-level module whose
/// port connection `port == actual' the native Verilog front end recorded
/// (transition_systemt::verilog_bound_input_ports). In the flattened design
/// such a port is a wire, and its binding may be a definition. Top-level
/// inputs, inout and ref ports, unconnected ports and nets freed by
/// --cutpoint keep their existing treatment.
static bool is_bound_child_input(
  const transition_systemt &transition_system,
  const symbolt &symbol,
  const std::unordered_set<irep_idt> &top_ports)
{
  if(
    !symbol.is_input || symbol.is_output || symbol.mode != ID_Verilog ||
    transition_system.verilog_bound_input_ports.count(symbol.name) == 0)
  {
    return false;
  }

  // never a top-level port of the design
  return top_ports.count(symbol.name) == 0;
}

static transition_systemt copy(const transition_systemt &src)
{
  transition_systemt result = src;
  result.main_symbol = &result.symbol_table.lookup_ref(src.main_symbol->name);
  return result;
}

/// Rebuild the symbol table without discarded main-module symbols.
/// Erasing individually scans symbol_module_map linearly per removal, which is
/// quadratic on large flattened modules.
static void prune_symbol_table(
  transition_systemt &system,
  const std::unordered_set<irep_idt> &retained)
{
  const irep_idt main_name = system.main_symbol->name;
  const auto keep = [&](const irep_idt &identifier, const symbolt &symbol)
  {
    return symbol.module != main_name || symbol.is_type || symbol.is_macro ||
           symbol.is_property || identifier == main_name ||
           retained.count(identifier) != 0;
  };

  bool any_removed = false;
  for(const auto &[identifier, symbol] : system.symbol_table.symbols)
    if(!keep(identifier, symbol))
    {
      any_removed = true;
      break;
    }
  if(!any_removed)
    return;

  symbol_tablet reduced_symbols;
  std::unordered_set<irep_idt> inserted;
  // Preserve relative symbol_module_map order for module-scoped symbols.
  for(const auto &[module, identifier] : system.symbol_table.symbol_module_map)
  {
    const auto &symbol = system.symbol_table.lookup_ref(identifier);
    if(keep(identifier, symbol) && inserted.insert(identifier).second)
      reduced_symbols.insert(symbol);
  }
  // Preserve remaining symbols that have an empty module.
  for(const auto &[identifier, symbol] : system.symbol_table.symbols)
  {
    if(keep(identifier, symbol) && inserted.insert(identifier).second)
      reduced_symbols.insert(symbol);
  }

  system.symbol_table.swap(reduced_symbols);
  system.main_symbol = &system.symbol_table.lookup_ref(main_name);
}

/// Reduces the transition relation to the cone of influence of the given
/// properties, and removes the symbols outside of it.
/// \return the identifiers of the symbols that were kept
static std::unordered_set<irep_idt> reduce_to_cone(
  transition_systemt &transition_system,
  const ebmc_propertiest &properties,
  bool seed,
  message_handlert &message_handler)
{
  exprt::operandst seeds;
  for(const auto &property : properties.properties)
    seeds.push_back(property.normalized_expr);

  const auto &symbols = transition_system.symbol_table;
  const auto &module = transition_system.main_symbol->name;
  std::unordered_set<irep_idt> top_ports;
  if(transition_system.main_symbol->type.id() == ID_module)
  {
    for(const auto &port :
        to_module_type(transition_system.main_symbol->type).ports())
      top_ports.insert(port.identifier());
  }
  auto removable_driver =
    [&symbols, &module, &transition_system, &top_ports](
      const equal_exprt &equality)
  {
    const auto &lhs = equality.lhs();
    const auto *symbol = symbols.lookup(lhs.get(ID_identifier));
    if(!symbol || symbol->module != module)
      return false;
    // A bound child input port is defined by its port connection.
    // Other inputs are free or constrained.
    if(
      symbol->is_input &&
      (lhs.id() != ID_symbol ||
       !is_bound_child_input(transition_system, *symbol, top_ports)))
    {
      return false;
    }
    // Preserve relations involving multiple next values and the converter's
    // diagnostics for next-state references that it cannot encode.
    if(has_subexpr(equality.rhs(), ID_next_symbol))
      return false;
    return symbol->is_state_var == (lhs.id() == ID_next_symbol);
  };

  const auto reduced = cone_of_influence(
    transition_system.trans_expr, seeds, {}, removable_driver, seed);
  messaget message{message_handler};
  reduced.report(message);
  // with --coi-seed, name the cyclic definitions and whether they were kept
  for(const auto &[variable, kept] :
      seed ? reduced.statistics.cyclic_variables
           : decltype(reduced.statistics.cyclic_variables){})
  {
    const auto *symbol = symbols.lookup(variable);
    auto &out = message.statistics();
    out << "Cone of influence: cyclic definition "
        << (kept ? "kept" : "dropped") << ": "
        << (symbol ? symbol->display_name() : variable);
    if(symbol && symbol->location.is_not_nil())
      out << " (" << symbol->location.as_string() << ')';
    out << messaget::eom;
  }

  std::unordered_set<irep_idt> retained_symbols;
  auto collect = [&retained_symbols](const exprt &expr)
  {
    expr.visit_pre(
      [&retained_symbols](const exprt &node)
      {
        if(node.id() == ID_symbol || node.id() == ID_next_symbol)
          retained_symbols.insert(node.get(ID_identifier));
      });
  };
  collect(reduced.trans);
  for(const auto &seed_expr : seeds)
    collect(seed_expr);

  transition_system.trans_expr = reduced.trans;

  return retained_symbols;
}

/// Runs the IC3 engine. When it runs out of memory, the property that it was
/// checking is inconclusive, and the others are still checked.
static property_checker_resultt run_ic3(
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  const auto out_of_memory = [&]
  {
    for(auto &property : properties.properties)
      if(property.is_unknown())
      {
        messaget{message_handler}.status()
          << property.name << ": solver ran out of memory" << messaget::eom;
        property.inconclusive();
        return;
      }
    throw std::bad_alloc();
  };

  while(true)
  {
    try
    {
      return ic3_engine(
        cmdline, transition_system, properties, message_handler);
    }
    // IC3's MiniSAT throws its own type
    catch(const IctMinisat::OutOfMemoryException &)
    {
      out_of_memory();
    }
    catch(const std::bad_alloc &)
    {
      out_of_memory();
    }
  }
}

static property_checker_resultt ic3_on(
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  messaget message{message_handler};
  auto options = cmdline;

  if(cmdline.isset("liveness-to-safety"))
  {
    // before the reduction, and only once
    liveness_to_safety(transition_system, properties);
    options.set("liveness-to-safety", false);
  }

  // AIGER/BTOR2 only: the length of the counterexample is the depth at which
  // the certification looks for a counterexample of the full model.
  if(std::any_of(
       properties.properties.begin(),
       properties.properties.end(),
       [&transition_system](const auto &property) {
         return property.is_unknown() &&
                finite_prefix_eligible(transition_system, property);
       }))
  {
    options.set("trace");
  }

  const bool coi = cmdline.isset("coi") || cmdline.isset("coi-seed");
  const auto &hint = transition_system.ic3_state_hint;
  const bool unsupported_assumption = std::any_of(
    properties.properties.begin(),
    properties.properties.end(),
    [](const auto &property) {
      return property.is_assumed() &&
             !ic3_supports_property(property.normalized_expr);
    });

  // the engine reports unsupported assumptions
  if((!coi && hint.is_true()) || unsupported_assumption)
    return run_ic3(options, transition_system, properties, message_handler);

  // Match the full-model instrumentation used without COI. Even a history
  // latch for a disabled property can affect equality of lasso endpoints.
  instrument_past(transition_system, properties);

  auto system = copy(transition_system);
  ebmc_propertiest selected;
  for(auto &property : properties.properties)
  {
    const bool supported = ic3_supports_property(property.normalized_expr);
    if(property.is_assumed() || (property.is_unknown() && supported))
      selected.properties.push_back(property);
    else if(property.is_unknown())
      property.failure("property not supported by IC3 engine");
  }

  // Every counterexample state satisfies the hint, so IC3 may assume it.
  const auto number_of_properties = selected.properties.size();
  if(!hint.is_true())
  {
    ebmc_propertiest::propertyt assumption;
    assumption.identifier = "ic3::state_hint";
    assumption.name = assumption.identifier;
    assumption.original_expr = assumption.normalized_expr = G_exprt{hint};
    assumption.assumed();
    selected.properties.push_back(std::move(assumption));
  }

  if(coi)
  {
    const auto retained = reduce_to_cone(
      system, selected, cmdline.isset("coi-seed"), message_handler);

    if(cmdline.isset("coi-cert-dir"))
    {
      const auto directory = cmdline.get_value("coi-cert-dir");
      auto certified = selected;
      certified.properties.resize(number_of_properties);
      const auto netlist_of =
        [&](transition_systemt &of, const std::unordered_set<irep_idt> *only)
      {
        return make_netlist(
          of.symbol_table,
          of.main_symbol->name,
          of.trans_expr,
          certified.make_property_map(),
          cmdline,
          message_handler,
          only);
      };
      output_coi_certificate(
        netlist_of(transition_system, nullptr),
        netlist_of(system, &retained),
        certified,
        directory);
      message.status() << "Wrote the cone of influence to " << directory
                       << messaget::eom;
    }

    prune_symbol_table(system, retained);
  }

  const auto reduced_result =
    run_ic3(options, system, selected, message_handler);
  if(
    reduced_result.status !=
    property_checker_resultt::statust::VERIFICATION_RESULT)
  {
    return reduced_result;
  }

  for(const auto &source : reduced_result.properties)
    for(auto &property : properties.properties)
      if(property.identifier == source.identifier)
        property.copy_results_from(source);

  return property_checker_resultt{properties};
}

property_checker_resultt ic3_property_checker(
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  if(!properties.has_unfinished_property())
    return property_checker_resultt{properties};

  if(cmdline.isset("cadical") || cmdline.isset("ipasir"))
  {
    messaget{message_handler}.status()
      << "IC3 uses MiniSAT for its search" << messaget::eom;
  }

  auto result = [&]
  {
    if(!has_finite_arrays(transition_system))
      return ic3_on(cmdline, transition_system, properties, message_handler);

    // lower copies, so that the witness certification checks the original
    auto system = copy(transition_system);
    ebmc_propertiest lowered = properties;
    finite_arrays(system, lowered);
    auto lowered_result = ic3_on(cmdline, system, lowered, message_handler);
    for(auto &p : lowered_result.properties)
      for(const auto &original : properties.properties)
        if(original.identifier == p.identifier)
        {
          p.original_expr = original.original_expr;
          p.normalized_expr = original.normalized_expr;
        }
    return lowered_result;
  }();

  // The certification replays the trace of the netlist on the full model.
  for(auto &p : result.properties)
    if(finite_prefix_eligible(transition_system, p))
      p.engine_cube_trace = std::exchange(p.witness_trace, {});

  return result;
}
