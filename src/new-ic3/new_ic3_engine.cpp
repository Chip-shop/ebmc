/*******************************************************************\

Module: New IC3 Engine

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Bit-level IC3/PDR engine operating on the netlist (AIG) encoding
/// of the transition system. The netlist is encoded once into CNF,
/// with the next-state functions available as literals in the same
/// variable space, so a single timeframe copy suffices.
/// Inspired by rIC3 (arXiv:2502.13605).

#include "new_ic3_engine.h"

#include <util/bitvector_expr.h>
#include <util/expr_util.h>
#include <util/json.h>
#include <util/output_file.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/instrument_past.h>
#include <ebmc/liveness_to_safety.h>
#include <ebmc/netlist.h>
#include <ebmc/output_aiger.h>
#include <ebmc/report_results.h>
#include <ebmc/witness_lasso.h>
#include <ic3/minisat/minisat/mtl/XAlloc.h>
#include <temporal-logic/ctl.h>
#include <temporal-logic/ltl.h>
#include <temporal-logic/temporal_logic.h>
#include <trans-netlist/aig_prop.h>
#include <trans-netlist/instantiate_netlist.h>
#include <trans-word-level/cone_of_influence.h>
#include <verilog/sva_expr.h>
#include <verilog/verilog_types.h>

#include "ic3_solver.h"

#include <algorithm>
#include <cctype>
#include <filesystem>
#include <new>
#include <sstream>

static bool new_ic3_supports_property(const exprt &expr)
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
  const symbolt &symbol)
{
  if(
    !symbol.is_input || symbol.is_output || symbol.mode != ID_Verilog ||
    transition_system.verilog_bound_input_ports.count(symbol.name) == 0)
  {
    return false;
  }

  // never a top-level port of the design
  const auto &root = *transition_system.main_symbol;
  if(root.type.id() == ID_module)
  {
    for(auto &port : to_module_type(root.type).ports())
      if(port.identifier() == symbol.name)
        return false;
  }

  return true;
}

static netlistt make_ic3_netlist(
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  const bool seed = cmdline.isset("coi-seed");
  if(!cmdline.isset("coi") && !seed)
    return make_netlist(
      transition_system, properties, cmdline, message_handler);

  // Match the full-model instrumentation used without COI. Even a history
  // latch for a disabled property can affect equality of lasso endpoints.
  instrument_past(transition_system, properties);

  exprt::operandst seeds;
  std::map<irep_idt, exprt> property_map;
  for(const auto &property : properties.properties)
  {
    if(
      property.is_assumed() ||
      (property.is_unknown() &&
       new_ic3_supports_property(property.normalized_expr)))
    {
      seeds.push_back(property.normalized_expr);
      property_map.emplace(property.identifier, property.normalized_expr);
    }
  }
  if(!transition_system.ic3_state_hint.is_true())
    seeds.push_back(transition_system.ic3_state_hint);

  auto &symbols = transition_system.symbol_table;
  const auto &module = transition_system.main_symbol->name;
  auto removable_driver =
    [&symbols, &module, &transition_system](const equal_exprt &equality)
  {
    const auto &lhs = equality.lhs();
    const auto *symbol = symbols.lookup(lhs.get(ID_identifier));
    if(!symbol || symbol->module != module)
      return false;
    // A bound child input port is defined by its port connection.
    // Other inputs are free or constrained.
    if(
      symbol->is_input && (lhs.id() != ID_symbol ||
                           !is_bound_child_input(transition_system, *symbol)))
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
  for(const auto &seed : seeds)
    collect(seed);

  return make_netlist(
    symbols,
    module,
    reduced.trans,
    property_map,
    cmdline,
    message_handler,
    &retained_symbols);
}

static literalt build_property_literal(
  netlistt &prop_netlist,
  const exprt &property_expr,
  const namespacet &ns,
  message_handlert &message_handler)
{
  aig_prop_constraintt aig_prop(prop_netlist, message_handler);
  return instantiate_convert(
    aig_prop,
    prop_netlist.var_map,
    to_unary_expr(property_expr).op(),
    ns,
    message_handler);
}

// The latch bits that the cubes of a refutation specify, as bit-level
// assignments: one state per cube, the bad state last.
static trans_tracet cube_trace(
  const netlistt &netlist,
  const ic3_solvert &solver,
  const ic3_resultt &result,
  message_handlert &message_handler)
{
  messaget message{message_handler};
  const bool show = message_handler.get_verbosity() >= messaget::M_DEBUG;
  trans_tracet trace;
  trace.states.resize(std::max<std::size_t>(result.counterexample_length, 1));
  for(std::size_t t = 0; t < result.counterexample_cubes.size(); ++t)
  {
    std::ostringstream debug;
    for(const auto l : result.counterexample_cubes[t])
      if(const auto bit = solver.latch_bit(l))
      {
        const auto &[id, index, value] = *bit;
        const symbol_exprt symbol{id, netlist.var_map.map.at(id).type};
        // no pin for a lowered array: the replay falls back to the search
        if(symbol.type().id() == ID_array)
          continue;
        trace.states[t].assignments.emplace_back(
          symbol.type().id() == ID_bool
            ? exprt{symbol}
            : exprt{extractbit_exprt{symbol, index}},
          value ? exprt{true_exprt{}} : exprt{false_exprt{}});
        if(show)
          debug << ' ' << id << '[' << index << "]=" << value;
      }
    if(show)
      message.debug() << "counterexample cube " << t << ':' << debug.str()
                      << messaget::eom;
  }
  trace.states.back().property_failed = true;
  return trace;
}

static ic3_resultt check_property(
  const netlistt &netlist,
  const ebmc_propertiest::propertyt &property,
  const namespacet &ns,
  message_handlert &message_handler,
  std::optional<trans_tracet> *chain = nullptr,
  ic3_invariantt *invariant = nullptr)
{
  // Add the property cone to a local copy of the netlist and obtain
  // the property literal in the AIG variable space.
  netlistt prop_netlist(netlist);
  literalt prop_lit = build_property_literal(
    prop_netlist, property.normalized_expr, ns, message_handler);

  // IC3's MiniSAT throws its own type when it runs out of memory
  try
  {
    ic3_solvert solver{prop_netlist, prop_lit, message_handler};
    solver.record_chain = chain != nullptr;
    auto result = solver.solve();
    if(chain && result.outcome == ic3_resultt::outcomet::REFUTED)
      *chain = cube_trace(netlist, solver, result, message_handler);
    if(invariant && result.outcome == ic3_resultt::outcomet::PROVED)
    {
      invariant->clauses = solver.invariant(prop_netlist);
      invariant->needs_property = solver.needs_property();
    }
    return result;
  }
  catch(const IctMinisat::OutOfMemoryException &)
  {
    throw std::bad_alloc();
  }
}

/// The certificates of --ic3-cert-dir: one directory for each proved property,
/// and an index of them
class ic3_certificatest
{
public:
  /// \p netlist is the one of the engine, before the assumptions are added.
  ic3_certificatest(
    const cmdlinet &cmdline,
    transition_systemt &transition_system,
    ebmc_propertiest &properties,
    const netlistt &netlist,
    message_handlert &message_handler)
    : directory(cmdline.get_value("ic3-cert-dir")),
      netlist(netlist),
      properties(properties),
      message(message_handler)
  {
    // before the proofs, to report errors early and to replace an old index
    std::error_code error;
    std::filesystem::create_directories(directory, error);
    write_index();

    if(cmdline.isset("coi") || cmdline.isset("coi-seed"))
      full =
        make_netlist(transition_system, properties, cmdline, message_handler);

    if(!transition_system.ic3_state_hint.is_true())
    {
      aig_prop_constraintt aig_prop(this->netlist, message_handler);
      hint = instantiate_convert(
        aig_prop,
        this->netlist.var_map,
        transition_system.ic3_state_hint,
        namespacet{transition_system.symbol_table},
        message_handler);
    }
  }

  void
  add(const ebmc_propertiest::propertyt &property, ic3_invariantt invariant)
  {
    // The proof is about the dual of a cover property.
    if(property.is_exists_path())
    {
      message.status() << "no certificate for the cover property "
                       << property.name << messaget::eom;
      return;
    }

    // the assumptions of the proof and this property only
    ebmc_propertiest selected = properties;
    std::size_t position = 0, number = 0;
    for(auto &p : selected.properties)
    {
      position++;
      if(p.identifier == property.identifier)
        number = position;
      else if(!p.is_assumed())
        p.disable();
    }

    std::string name = std::to_string(number) + '_' + id2string(property.name);
    name.resize(std::min<std::size_t>(name.size(), 100));
    for(auto &ch : name)
      if(!isalnum(static_cast<unsigned char>(ch)) && ch != '.' && ch != '-')
        ch = '_';

    invariant.hint = hint;
    output_ic3_certificate(
      netlist,
      full.has_value() ? &*full : nullptr,
      selected,
      invariant,
      directory + '/' + name);
    message.status() << "Wrote the certificate for " << property.name << " to "
                     << directory << '/' << name << messaget::eom;

    json_objectt entry;
    entry["property"] = json_stringt(property.identifier);
    entry["directory"] = json_stringt(name);
    index.push_back(std::move(entry));
    write_index();
  }

private:
  void write_index() const
  {
    output_filet file{directory + "/index.json"};
    file.stream() << index << '\n';
  }

  const std::string directory;
  netlistt netlist;
  std::optional<netlistt> full;
  std::optional<literalt> hint;
  const ebmc_propertiest &properties;
  messaget message;
  json_arrayt index;
};

static void apply_result(
  ebmc_propertiest::propertyt &property,
  ic3_resultt::outcomet outcome)
{
  // record the outcome produced by this engine
  constexpr auto engine = "ic3";

  // For exists-path properties (cover), the normalized expression is
  // the dual safety property: a refutation is a witness trace, and a
  // proof shows that no witness exists.
  switch(outcome)
  {
  case ic3_resultt::outcomet::PROVED:
    if(property.is_exists_path())
      property.refuted(engine);
    else
      property.proved(engine);
    break;
  case ic3_resultt::outcomet::REFUTED:
    if(property.is_exists_path())
      property.proved(engine);
    else
      property.refuted(engine);
    break;
  }
}

static property_checker_resultt new_ic3_engine_on(
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  messaget message{message_handler};

  if(!properties.has_unfinished_property())
    return property_checker_resultt{properties};

  if(cmdline.isset("cadical") || cmdline.isset("ipasir"))
    message.status() << "New IC3 uses MiniSAT for its search" << messaget::eom;

  if(cmdline.isset("liveness-to-safety"))
    liveness_to_safety(transition_system, properties);

  // Check whether all assumptions are supported (invariant-only).
  for(auto &property : properties.properties)
  {
    if(property.is_assumed())
    {
      if(!new_ic3_supports_property(property.normalized_expr))
      {
        message.error()
          << "assumption " << property.name
          << " not supported by new IC3 engine (only invariant assumptions)"
          << messaget::eom;
        return property_checker_resultt::error();
      }
    }
  }

  message.progress() << "Creating netlist for IC3" << messaget::eom;

  const namespacet ns(transition_system.symbol_table);

  auto netlist =
    make_ic3_netlist(cmdline, transition_system, properties, message_handler);

  message.statistics() << "Latches: " << netlist.var_map.latches.size()
                       << ", nodes: " << netlist.number_of_nodes()
                       << messaget::eom;

  // The engine assumes that the transition relation is given by the
  // next-state functions of the latches (see ic3_solvert). Transition
  // constraints, e.g., from the transition relation of a nondeterministic
  // Buechi automaton (--buechi), make it report spurious counterexamples.
  // Hence models with transition constraints are not supported.
  bool have_transition_constraints = std::any_of(
    netlist.transition.begin(),
    netlist.transition.end(),
    [](literalt l) { return !l.is_true(); });

  if(have_transition_constraints)
  {
    message.error() << "transition constraints are not supported by new IC3 "
                       "engine"
                    << messaget::eom;

    for(auto &property : properties.properties)
    {
      if(property.is_disabled() || !property.is_unknown())
        continue;

      property.unsupported(
        "transition constraints not supported by new IC3 engine");
    }

    return property_checker_resultt{properties};
  }

  if(cmdline.isset("coi-cert-dir"))
  {
    const auto directory = cmdline.get_value("coi-cert-dir");
    output_coi_certificate(
      make_netlist(transition_system, properties, cmdline, message_handler),
      netlist,
      properties,
      directory);
    message.status() << "Wrote the cone of influence to " << directory
                     << messaget::eom;
  }

  std::optional<ic3_certificatest> certificates;
  if(cmdline.isset("ic3-cert-dir"))
    certificates.emplace(
      cmdline, transition_system, properties, netlist, message_handler);

  // Convert invariant assumptions to netlist constraints.
  for(auto &property : properties.properties)
  {
    if(property.is_assumed())
    {
      aig_prop_constraintt aig_prop(netlist, message_handler);
      literalt assumption_lit = instantiate_convert(
        aig_prop,
        netlist.var_map,
        to_unary_expr(property.normalized_expr).op(),
        ns,
        message_handler);
      netlist.constraints.push_back(assumption_lit);
    }
  }

  // every counterexample state satisfies the hint, so IC3 may assume it
  if(!transition_system.ic3_state_hint.is_true())
  {
    aig_prop_constraintt aig_prop(netlist, message_handler);
    netlist.constraints.push_back(instantiate_convert(
      aig_prop,
      netlist.var_map,
      transition_system.ic3_state_hint,
      ns,
      message_handler));
  }

  for(auto &property : properties.properties)
  {
    if(property.is_disabled() || !property.is_unknown())
      continue;

    if(!new_ic3_supports_property(property.normalized_expr))
    {
      property.failure("property not supported by new IC3 engine");
      continue;
    }

    message.status() << "Checking " << property.name << " with new IC3 engine"
                     << messaget::eom;

    // AIGER/BTOR2 only: the chain is an untrusted hint for the replay in
    // certify_property_witnesses
    std::optional<trans_tracet> chain;
    const bool want_chain = finite_prefix_eligible(transition_system, property);
    std::optional<ic3_resultt> result;
    ic3_invariantt invariant;
    try
    {
      result = check_property(
        netlist,
        property,
        ns,
        message_handler,
        want_chain ? &chain : nullptr,
        certificates ? &invariant : nullptr);
    }
    catch(const std::bad_alloc &)
    {
      // each property has its own solver, so the others can still be checked
      message.status() << property.name << ": solver ran out of memory"
                       << messaget::eom;
      property.inconclusive();
      continue;
    }
    if(certificates && result->outcome == ic3_resultt::outcomet::PROVED)
      certificates->add(property, std::move(invariant));
    apply_result(property, result->outcome);
    if(chain && property.is_refuted())
    {
      property.engine_cube_trace = std::move(chain);
      message.debug() << property.name << ": counterexample chain of "
                      << result->counterexample_cubes.size() << " cubes"
                      << messaget::eom;
    }
  }

  return property_checker_resultt{properties};
}

property_checker_resultt new_ic3_engine(
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  if(!has_finite_arrays(transition_system))
    return new_ic3_engine_on(
      cmdline, transition_system, properties, message_handler);
  // lower copies, so that the witness certification checks the original
  transition_systemt system = transition_system;
  system.main_symbol =
    &system.symbol_table.lookup_ref(transition_system.main_symbol->name);
  ebmc_propertiest lowered = properties;
  finite_arrays(system, lowered);
  auto result = new_ic3_engine_on(cmdline, system, lowered, message_handler);
  for(auto &p : result.properties)
    for(const auto &original : properties.properties)
      if(original.identifier == p.identifier)
      {
        p.original_expr = original.original_expr;
        p.normalized_expr = original.normalized_expr;
      }
  return result;
}
