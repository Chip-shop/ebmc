/*******************************************************************\

Module: Demand-driven assumption cones

\*******************************************************************/

#include "lazy_assumptions.h"

#include <util/arith_tools.h>
#include <util/expr_util.h>
#include <util/prefix.h>
#include <util/replace_expr.h>

#include <solvers/flattening/boolbv.h>
#include <solvers/prop/literal_expr.h>
#include <solvers/sat/satcheck.h>
#include <trans-word-level/cone_of_influence.h>
#include <trans-word-level/instantiate_word_level.h>
#include <trans-word-level/unwind.h>

#include "ebmc_error.h"

#include <algorithm>
#include <unordered_set>

lazy_assumption_modet lazy_assumption_mode(const cmdlinet &cmdline)
{
  if(!cmdline.isset("coi-lazy-assumptions"))
    return lazy_assumption_modet::OFF;
  if(cmdline.isset("coi-lazy-assumptions-seed"))
  {
    const auto &seed = cmdline.get_value("coi-lazy-assumptions-seed");
    if(seed == "empty")
      return lazy_assumption_modet::EMPTY;
    if(seed != "contained")
      throw ebmc_errort{}
        << "--coi-lazy-assumptions-seed must be 'empty' or 'contained'";
  }
  return lazy_assumption_modet::CONTAINED;
}

namespace
{
using propertyt = ebmc_propertiest::propertyt;
using symbol_sett = std::unordered_set<irep_idt>;
using resultt = decision_proceduret::resultt;

void require_drivers(const transition_systemt &system, const symbol_sett &cone)
{
  expand_conet request;
  for(const auto &id : system.abstract_symbols)
    if(cone.count(id))
      request.symbols.insert(id);
  if(!request.symbols.empty())
    throw request;
}

/// The predicate and only its auxiliary definitions, never the RTL producing
/// sampled design signals. A conflicting or cyclic writer already demoted by
/// COI cannot be used as a monitor definition.
struct assumptiont
{
  const propertyt &property;
  symbol_sett inputs, monitors;
  exprt::operandst init, next;

  assumptiont(
    const propertyt &p,
    const transition_systemt &system,
    const cone_of_influence_indext &index)
    : property(p)
  {
    std::vector<exprt> todo{p.normalized_expr};
    while(!todo.empty())
    {
      const auto expr = std::move(todo.back());
      todo.pop_back();
      expr.visit_pre([&](const exprt &node) {
        if(node.id() != ID_symbol && node.id() != ID_next_symbol)
          return;
        const auto id = node.get(ID_identifier);
        if(inputs.count(id) || monitors.count(id))
          return;
        const auto *sym = system.symbol_table.lookup(id);
        if(
          sym && sym->is_state_var && !system.abstract_symbols.count(id) &&
          (sym->is_auxiliary || has_prefix(id2string(id), "ebmc::$past")))
        {
          const auto defs = index.definitions_of(id);
          // A separate initial and next definition ensures that a current
          // equality is an initializer, never an invariant, for a step CTI.
          if(defs.size() == 2)
          {
            monitors.insert(id);
            for(const auto &d : defs)
            {
              const auto &eq = to_equal_expr(d);
              (eq.lhs().id() == ID_next_symbol ? next : init).push_back(d);
              todo.push_back(eq.rhs());
            }
            return;
          }
        }
        inputs.insert(id);
      });
    }
  }
};

using assumptionst = std::vector<const assumptiont *>;

/// Selectors are direct assumptions of the SAT backend. Keep one selector
/// per predicate across samples so an inconsistent set yields a useful core.
struct queryt
{
  satcheckt sat;
  boolbvt solver;
  std::map<const assumptiont *, literalt> selectors;

  queryt(const namespacet &ns, message_handlert &messages)
    : sat(messages), solver(ns, sat, messages)
  {
    solver.freeze_all = true;
  }

  void gate(const assumptiont *a, const exprt &predicate)
  {
    auto entry = selectors.find(a);
    if(entry == selectors.end())
    {
      const auto s = sat.new_variable();
      sat.set_frozen(s);
      entry = selectors.emplace(a, s).first;
    }
    solver.set_to_true(implies_exprt{literal_exprt{entry->second}, predicate});
  }

  resultt solve(assumptionst &core)
  {
    exprt::operandst required;
    for(const auto &entry : selectors)
      required.emplace_back(literal_exprt{entry.second});
    solver.push(required);
    const auto result = solver();
    if(result == resultt::D_UNSATISFIABLE)
      for(const auto &entry : selectors)
        if(sat.is_in_conflict(entry.second))
          core.push_back(entry.first);
    solver.pop();
    return result;
  }
};

/// Only values of retained symbols belong to an engine trace. In particular,
/// never pin arbitrary values printed by an SMT model for discarded wires.
struct prefixt
{
  const std::size_t frames;
  const bool initialized;
  replace_mapt fixed;

  prefixt(
    const trans_tracet &trace,
    const symbol_sett &retained,
    bool initialized)
    : frames(trace.states.size()), initialized(initialized)
  {
    for(std::size_t t = 0; t < frames; ++t)
      for(const auto &a : trace.states[t].assignments)
        if(
          a.lhs.id() == ID_symbol && retained.count(a.lhs.get(ID_identifier)) &&
          a.rhs.is_constant() && a.rhs.type() == a.lhs.type())
          fixed.emplace(timeframe_symbol(t, to_symbol_expr(a.lhs)), a.rhs);
  }

  exprt predicate(const propertyt &p) const
  {
    exprt::operandst body;
    for(std::size_t t = 0; t < frames; ++t)
      body.push_back(instantiate(to_unary_expr(p.normalized_expr).op(), t, frames));
    return conjunction(std::move(body));
  }

  exprt monitor(const assumptiont &a) const
  {
    exprt::operandst equations;
    if(initialized)
      for(const auto &init : a.init)
        equations.push_back(instantiate(init, 0, frames));
    for(std::size_t t = 1; t < frames; ++t)
      for(const auto &next : a.next)
        equations.push_back(instantiate(next, t - 1, frames));
    return conjunction(std::move(equations));
  }
};

/// Distinguish genuinely free primary inputs from every unpinned driven,
/// constrained, bound or abstract signal. Unknown classifications are
/// universal. Values in the retained cone are never chosen independently.
bool free_input(
  const transition_systemt &system,
  const cone_of_influence_indext &index,
  const symbol_sett &retained,
  const symbolt &symbol)
{
  const auto &id = symbol.name;
  const auto &type = symbol.type;
  return symbol.is_input && !symbol.is_state_var && !symbol.is_auxiliary &&
         !symbol.is_output && !retained.count(id) &&
         !system.verilog_bound_input_ports.count(id) &&
         !system.abstract_symbols.count(id) && index.is_free(id) &&
         (type.id() == ID_bool || type.id() == ID_unsignedbv ||
          type.id() == ID_signedbv);
}

/// Check all concrete assumptions jointly. With no initial state, monitors
/// shared by two predicates can have several possible starting values.
assumptionst concrete(
  const assumptionst &dropped,
  const prefixt &prefix,
  const namespacet &ns,
  message_handlert &messages)
{
  queryt check{ns, messages};
  for(const auto *a : dropped)
  {
    bool known = true;
    for(const auto &id : a->inputs)
    {
      const symbolt *symbol;
      if(ns.lookup(id, symbol))
      {
        known = false;
        break;
      }
      for(std::size_t t = 0; t < prefix.frames; ++t)
        if(!prefix.fixed.count(timeframe_symbol(t, symbol->symbol_expr())))
        {
          known = false;
          break;
        }
      if(!known)
        break;
    }
    if(known)
    {
      exprt formula = and_exprt{prefix.monitor(*a), prefix.predicate(a->property)};
      replace_expr(prefix.fixed, formula);
      check.gate(a, formula);
    }
  }
  assumptionst core;
  if(!check.selectors.empty())
    check.solve(core);
  return core;
}

/// Seek one joint input vector U working for every trajectory Y of omitted
/// drivers. The verifier is a fresh SAT instance for each U. Its UNSAT result
/// discharges every predicate together, including the concrete ones. SAT in
/// the candidate solver is only a suggestion and never establishes validity.
bool universal(
  const transition_systemt &system,
  const cone_of_influence_indext &index,
  const symbol_sett &retained,
  const assumptionst &dropped,
  const prefixt &prefix,
  assumptionst &core,
  message_handlert &messages)
{
  const namespacet ns{system.symbol_table};
  replace_mapt candidate;
  std::set<exprt> outputs, auxiliary;
  std::map<const assumptiont *, exprt> predicates;
  exprt::operandst definitions;
  for(const auto *a : dropped)
  {
    for(const auto &id : a->inputs)
    {
      const auto *sym = system.symbol_table.lookup(id);
      if(!sym)
        return false;
      for(std::size_t t = 0; t < prefix.frames; ++t)
      {
        const auto signal = timeframe_symbol(t, sym->symbol_expr());
        if(prefix.fixed.count(signal))
          continue;
        if(free_input(system, index, retained, *sym))
          candidate.emplace(
            signal, sym->type.id() == ID_bool ? exprt{false_exprt{}}
                                              : from_integer(0, sym->type));
        else
          outputs.insert(signal);
      }
    }
    for(const auto &id : a->monitors)
      for(std::size_t t = 0; t < prefix.frames; ++t)
        auxiliary.insert(timeframe_symbol(t, ns.lookup(id).symbol_expr()));
    definitions.push_back(prefix.monitor(*a));
    auto predicate = prefix.predicate(a->property);
    replace_expr(prefix.fixed, predicate);
    predicates.emplace(a, std::move(predicate));
  }
  auto monitors = conjunction(std::move(definitions));
  replace_expr(prefix.fixed, monitors);

  queryt finder{ns, messages};
  for(unsigned round = 0; round < 8; ++round)
  {
    queryt verifier{ns, messages};
    verifier.solver.set_to_true(monitors);
    for(const auto &entry : candidate)
      verifier.solver.set_to_true(equal_exprt{entry.first, entry.second});

    exprt::operandst failed;
    for(const auto &entry : predicates)
      failed.emplace_back(not_exprt{entry.second});
    const auto violation =
      verifier.solver.handle(disjunction(std::move(failed)));
    const auto result = verifier.solver(violation);
    if(result == resultt::D_UNSATISFIABLE)
    {
      // Do not infer universal satisfaction from an inconsistent monitor
      // relation or from conflicting pins on a shared history register.
      if(verifier.solver() != resultt::D_SATISFIABLE)
        return false;
      messaget{messages}.statistics()
        << "Lazy COI stage=stage2_zero_rtl_cegis rounds=" << round + 1
        << messaget::eom;
      return true;
    }
    if(result != resultt::D_SATISFIABLE)
      return false;

    // Replace the exact timeframed symbols in *both* monitor equations and
    // property bodies. Auxiliary states are local to a sample, while U is
    // shared by every sample. Missing model values require targeted replay.
    replace_mapt sample;
    for(const auto &y : outputs)
    {
      const auto value = verifier.solver.get(y);
      if(!value.is_constant() || value.type() != y.type())
        return false;
      sample.emplace(y, value);
    }
    for(const auto &state : auxiliary)
      sample.emplace(
        state,
        symbol_exprt{
          id2string(state.get(ID_identifier)) + "::sample" + std::to_string(round),
          state.type()});
    auto equations = monitors;
    replace_expr(sample, equations);
    finder.solver.set_to_true(equations);
    for(const auto &entry : predicates)
    {
      auto predicate = entry.second;
      replace_expr(sample, predicate);
      finder.gate(entry.first, predicate);
    }
    if(finder.solve(core) != resultt::D_SATISFIABLE)
      return false;
    for(auto &entry : candidate)
    {
      auto value = finder.solver.get(entry.first);
      if(value.is_constant() && value.type() == entry.first.type())
        entry.second = std::move(value);
    }
  }
  return false;
}

/// Replay a candidate jointly with the CTI or bad-state predicate. Selectors
/// appear only on the assumptions being tested, never on their RTL drivers.
assumptionst refine(
  const transition_systemt &system,
  const cone_of_influence_indext &index,
  cone_of_influence_indext::closuret cone,
  const propertyt &target,
  const assumptionst &active,
  assumptionst dropped,
  const trans_tracet &trace,
  bool initialized,
  message_handlert &messages)
{
  messaget log{messages};
  const namespacet ns{system.symbol_table};

  assumptionst targeted;
  prefixt prefix{trace, cone.retained(), initialized};
  auto violated = concrete(dropped, prefix, ns, messages);
  if(!violated.empty())
  {
    log.statistics() << "Lazy COI stage=stage1_concrete" << messaget::eom;
    return violated;
  }

  while(!dropped.empty())
  {
    assumptionst sample_core;
    if(universal(
         system, index, cone.retained(), dropped, prefix, sample_core, messages))
      break;
    if(sample_core.empty())
      sample_core = dropped;
    for(const auto *a : sample_core)
    {
      targeted.push_back(a);
      dropped.erase(std::find(dropped.begin(), dropped.end(), a));
      cone.extend({a->property.normalized_expr});
    }
    log.statistics() << "Lazy COI stage=stage3_targeted_full" << messaget::eom;
    queryt check{ns, messages};
    auto &solver = check.solver;
    word_level_unwind_optionst options;
    options.add_initial_state = initialized;
    unwind(cone.result().trans, messages, solver, prefix.frames, ns, options);
    for(const auto &entry : prefix.fixed)
      solver.set_to_true(equal_exprt{entry.first, entry.second});
    for(const auto *a : active)
      solver.set_to_true(prefix.predicate(a->property));
    if(initialized)
      solver.set_to_false(prefix.predicate(target));
    else
    {
      const auto &body = to_unary_expr(target.normalized_expr).op();
      for(std::size_t t = 0; t < prefix.frames; ++t)
        solver.set_to(
          instantiate(body, t, prefix.frames), t + 1 != prefix.frames);
    }
    for(const auto *a : targeted)
      check.gate(a, prefix.predicate(a->property));
    assumptionst core;
    const auto result = check.solve(core);
    if(result != resultt::D_SATISFIABLE)
      return core.empty() ? targeted : core;

    // An extended candidate may have assigned inputs shared by the other
    // predicates. Recheck them against this same model, never independently.
    if(!dropped.empty())
      for(const auto &id : cone.retained())
      {
        const auto *sym = system.symbol_table.lookup(id);
        if(!sym)
          continue;
        for(std::size_t t = 0; t < prefix.frames; ++t)
        {
          const auto signal = timeframe_symbol(t, sym->symbol_expr());
          const auto value = solver.get(signal);
          if(value.is_constant() && value.type() == signal.type())
            prefix.fixed.emplace(signal, value);
        }
      }
  }
  // Even a free output cannot satisfy contradictory assumptions. Request
  // concrete drivers only after the joint candidate survives refinement.
  require_drivers(system, cone.retained());
  return {};
}

/// Build only the selected symbol table. Preserve the original module order
/// used by the netlist converter. Certification still sees the original.
void select_symbols(
  const transition_systemt &source,
  transition_systemt &result,
  const symbol_sett &retained)
{
  const auto &main = source.main_symbol->name;
  const auto &table = source.symbol_table;
  for(const auto &[module, id] : table.symbol_module_map)
  {
    const auto &symbol = table.lookup_ref(id);
    if(
      module != main || id == main || retained.count(id) || symbol.is_type ||
      symbol.is_macro || symbol.is_property)
      result.symbol_table.insert(symbol);
  }
  for(const auto &[id, symbol] : table.symbols)
    if(symbol.module.empty())
      result.symbol_table.insert(symbol);
  result.main_symbol = &result.symbol_table.lookup_ref(main);
}
} // namespace

property_checker_resultt lazy_assumption_check(
  lazy_assumption_modet mode,
  const transition_systemt &system,
  ebmc_propertiest &properties,
  const cone_of_influence_indext &index,
  bool finite_prefix,
  bool seed_connected,
  message_handlert &messages,
  const std::function<property_checker_resultt(
    transition_systemt &, ebmc_propertiest &)> &solve)
{
  messaget log{messages};
  std::vector<assumptiont> assumptions;
  for(const auto &p : properties.properties)
    if(p.is_assumed())
      assumptions.emplace_back(p, system, index);

  for(auto &target : properties.properties)
  {
    if(!target.is_unknown())
      continue;
    assumptionst active, dropped;
    auto cone = index.closure();
    exprt::operandst roots{target.normalized_expr};
    for(const auto &a : assumptions)
      if(a.property.pinned_assumption)
        roots.push_back(a.property.normalized_expr);
    cone.extend(roots);
    exprt::operandst contained;
    for(const auto &a : assumptions)
    {
      if(
        a.property.pinned_assumption ||
        (mode == lazy_assumption_modet::CONTAINED &&
         std::all_of(a.inputs.begin(), a.inputs.end(), [&](const irep_idt &id) {
           return cone.retained().count(id);
         })))
      {
        active.push_back(&a);
        if(!a.property.pinned_assumption)
          contained.push_back(a.property.normalized_expr);
      }
      else
        dropped.push_back(&a);
    }
    // Extend the existing base with the contained monitors, including their
    // initial values and any shared history. Never repeat the base traversal.
    cone.extend(contained);

    bool exact = false;
    for(std::size_t iteration = 0;; ++iteration)
    {
      ebmc_propertiest attempt;
      for(const auto *a : active)
        attempt.properties.push_back(a->property);
      attempt.properties.push_back(target);
      transition_systemt reduced;
      if(exact)
      {
        reduced = system;
        reduced.main_symbol =
          &reduced.symbol_table.lookup_ref(system.main_symbol->name);
      }
      else
      {
        auto relation = cone.result();
        relation.report(log);
        select_symbols(system, reduced, cone.retained());
        reduced.trans_expr = std::move(relation.trans);
      }
      log.statistics() << "Lazy COI [" << target.name << "] iter " << iteration
                       << ": used " << active.size() << '/' << assumptions.size()
                       << " assumptions" << messaget::eom;
      const auto result = solve(reduced, attempt);
      if(result.status != property_checker_resultt::statust::VERIFICATION_RESULT)
        return result;
      const auto &checked = result.properties.back();
      DATA_INVARIANT(
        checked.identifier == target.identifier, "engine kept the single goal");
      const bool witness =
        checked.is_exists_path() ? checked.is_proved() : checked.is_refuted();
      const bool step = checked.has_cti_trace();
      if((!witness && !step) || exact)
      {
        target.copy_results_from(checked);
        break;
      }
      const auto &trace = step ? checked.cti_trace : checked.witness_trace;
      assumptionst blockers;
      if(!dropped.empty())
      {
        if(!trace || trace->states.empty())
          blockers = dropped;
        else
          blockers = refine(
            system, index, cone, target, active, dropped, *trace, !step, messages);
      }
      if(blockers.empty())
      {
        // Strict witnesses are certified by property_checker on the complete
        // model. For a finite trace or a CTI, obtain a concrete assignment
        // from the original engine, including disconnected constraints.
        require_drivers(system, cone.retained());
        if(system.abstract_model)
          throw expand_conet{};
        if((finite_prefix || step) && (seed_connected || !dropped.empty()))
        {
          exact = seed_connected;
          blockers = dropped;
          if(exact)
          {
            active.insert(active.end(), dropped.begin(), dropped.end());
            dropped.clear();
            continue;
          }
        }
        else
        {
          target.copy_results_from(checked);
          break;
        }
      }
      for(const auto *a : blockers)
      {
        log.statistics() << "Lazy COI: +assume " << a->property.name
                         << messaget::eom;
        active.push_back(a);
        dropped.erase(std::find(dropped.begin(), dropped.end(), a));
        cone.extend({a->property.normalized_expr});
      }
    }
    if(target.is_refuted_with_bound())
      target.cti_trace.reset();
  }
  return property_checker_resultt{properties};
}
