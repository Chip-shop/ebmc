/*******************************************************************\

Module: k Induction

Author: Daniel Kroening, daniel.kroening@inf.ethz.ch

\*******************************************************************/

#include "k_induction.h"

#include <util/string2int.h>

#include <temporal-logic/temporal_logic.h>
#include <trans-word-level/cone_of_influence.h>
#include <trans-word-level/instantiate_word_level.h>
#include <trans-word-level/trans_trace_word_level.h>
#include <trans-word-level/unwind.h>

#include "bmc.h"
#include "ebmc_error.h"
#include "ebmc_solver_factory.h"
#include "instrument_past.h"
#include "liveness_to_safety.h"
#include "resident_encoding.h"
#include "solver_child_limit.h"

#include <algorithm>

/*******************************************************************\

   Class: k_inductiont

 Purpose:

\*******************************************************************/

class k_inductiont
{
public:
  k_inductiont(
    std::size_t _k,
    bool _cone_of_influence,
    const transition_systemt &_transition_system,
    ebmc_propertiest &_properties,
    const ebmc_solver_factoryt &_solver_factory,
    message_handlert &_message_handler,
    bool _coi_seed,
    bool _trace_cover_step = false)
    : k(_k),
      cone_of_influence(_cone_of_influence),
      coi_seed(_coi_seed),
      trace_cover_step(_trace_cover_step),
      transition_system(_transition_system),
      properties(_properties),
      solver_factory(_solver_factory),
      message(_message_handler)
  {
  }

  void operator()(bool try_invariant = false);

  static bool
  have_supported_property(const ebmc_propertiest::propertiest &properties)
  {
    for(auto &p : properties)
      if(supported(p))
        return true;
    return false;
  }

protected:
  const std::size_t k;
  const bool cone_of_influence;
  const bool coi_seed;
  const bool trace_cover_step;
  const transition_systemt &transition_system;
  ebmc_propertiest &properties;
  const ebmc_solver_factoryt &solver_factory;
  messaget message;

  void induction_base();
  void induction_step(bool invariant_only = false);

public:
  static bool supported(const ebmc_propertiest::propertyt &p)
  {
    auto &expr = p.normalized_expr;
    if(expr.id() == ID_sva_always || expr.id() == ID_AG || expr.id() == ID_G)
    {
      // Must be AG p or equivalent.
      auto &op = to_unary_expr(expr).op();
      return !has_temporal_operator(op);
    }
    else
      return false;
  }
};

/*******************************************************************\

Function: k_induction

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

property_checker_resultt k_induction(
  std::size_t k,
  bool cone_of_influence,
  const transition_systemt &transition_system,
  const ebmc_propertiest &properties,
  const ebmc_solver_factoryt &solver_factory,
  message_handlert &message_handler,
  bool coi_seed,
  lazy_assumption_modet mode,
  bool finite_prefix)
{
  // copy
  auto properties_copy = properties;

  // Are there any properties suitable for k-induction?
  // Fail early if not.
  if(!k_inductiont::have_supported_property(properties.properties))
  {
    for(auto &property : properties_copy.properties)
    {
      if(
        !property.is_assumed() && !property.is_disabled() &&
        !property.is_proved())
      {
        property.unsupported("unsupported by k-induction");
      }
    }
    return property_checker_resultt{properties_copy};
  }

  // Leave the existing diagnostics for unsupported assumptions and goals
  // to the ordinary batch checker.
  if(
    cone_of_influence && mode != lazy_assumption_modet::OFF &&
    (transition_system.abstract_model ||
     coi_seed ||
     std::any_of(
       properties.properties.begin(), properties.properties.end(),
       [](const auto &p) { return p.is_assumed(); })) &&
    std::all_of(
      properties.properties.begin(), properties.properties.end(),
      [](const auto &p) {
        return p.is_disabled() || p.is_proved() || k_inductiont::supported(p);
      }))
  {
    const cone_of_influence_indext index{
      transition_system.trans_expr, {}, {}, coi_seed};
    return lazy_assumption_check(
      mode,
      transition_system,
      properties_copy,
      index,
      finite_prefix,
      message_handler,
      [&](transition_systemt &model, ebmc_propertiest &attempt) {
        k_inductiont(
          k, false, model, attempt, solver_factory, message_handler, false, true)(
            transition_system.abstract_model);
        return property_checker_resultt{attempt};
      });
  }

  k_inductiont(
    k,
    cone_of_influence,
    transition_system,
    properties_copy,
    solver_factory,
    message_handler,
    coi_seed)();

  return property_checker_resultt{properties_copy};
}

/*******************************************************************\

Function: k_induction

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

property_checker_resultt k_induction(
  const cmdlinet &cmdline,
  const transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  std::size_t k = [&cmdline, &message_handler]() -> std::size_t
  {
    if(!cmdline.isset("bound"))
    {
      messaget message(message_handler);
      message.warning() << "using 1-induction" << messaget::eom;
      return 1;
    }
    else
      return unsafe_string2unsigned(cmdline.get_value("bound"));
  }();

  if(properties.properties.empty())
    throw ebmc_errort() << "no properties";

  // Are there any properties suitable for k-induction?
  // Fail early if not.
  if(!k_inductiont::have_supported_property(properties.properties))
  {
    throw ebmc_errort() << "there is no property suitable for k-induction";
  }

  auto solver_factory = ebmc_solver_factory(cmdline);

  const bool coi_seed = cmdline.isset("coi-seed");
  return k_induction(
    k,
    cmdline.isset("coi") || coi_seed,
    transition_system,
    properties,
    solver_factory,
    message_handler,
    coi_seed,
    lazy_assumption_mode(cmdline),
    cmdline.isset("finite-prefix"));
}

/*******************************************************************\

Function: k_inductiont::operator()

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void k_inductiont::operator()(bool try_invariant)
{
  // check that $past is not present
  PRECONDITION(!has_past(transition_system, properties));

  // Unsupported assumption? Mark as such.
  bool assumption_unsupported = false;
  for(auto &property : properties.properties)
  {
    if(!supported(property) && property.is_assumed())
    {
      assumption_unsupported = true;
      property.unsupported("unsupported by k-induction");
    }
  }

  // Fail unsupported properties that are not proved yet
  for(auto &property : properties.properties)
  {
    if(
      !supported(property) && !property.is_assumed() &&
      !property.is_disabled() && !property.is_proved() &&
      !property.is_unsupported())
    {
      property.unsupported("unsupported by k-induction");
    }
  }

  // On a sliced query a cut often leaves a combinational identity. A
  // one-frame proof for every current state needs neither a base case nor
  // unrolling. SAT here says nothing about reachability or induction at k.
  if(try_invariant && k > 0)
  {
    induction_step(true);
    if(std::all_of(
         properties.properties.begin(), properties.properties.end(),
         [](const auto &p) {
           return p.is_assumed() || p.is_disabled() || p.is_proved();
         }))
      return;
  }

  // do induction base
  induction_base();

  // do induction step
  induction_step();

  // Any refuted properties are really inconclusive if there are
  // unsupported assumptions, as the assumption might have
  // proven the property.
  if(assumption_unsupported)
  {
    for(auto &property : properties.properties)
    {
      if(property.is_refuted())
      {
        property.inconclusive();
        // the trace may violate the assumption
        property.witness_trace.reset();
      }
    }
  }
}

/*******************************************************************\

Function: k_inductiont::induction_base

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void k_inductiont::induction_base()
{
  message.status() << "Induction Base" << messaget::eom;

  // the base has its own resident key
  auto store = resident_encoding();
  if(store != nullptr)
    store->phase = "kind-base";

  auto result = bmc(
    k,
    false, // convert_only
    false, // bmc_with_assumptions
    cone_of_influence,
    transition_system,
    properties,
    solver_factory,
    message.get_message_handler(),
    coi_seed);

  if(store != nullptr)
    store->phase = "bmc";

  properties.properties = std::move(result.properties);
}

/*******************************************************************\

Function: k_inductiont::induction_step

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void k_inductiont::induction_step(bool invariant_only)
{
  message.status() << "Induction Step" << messaget::eom;

  const std::size_t no_timeframes = invariant_only ? 1 : k + 1;
  const namespacet ns(transition_system.symbol_table);

  for(auto &p_it : properties.properties)
  {
    if(
      p_it.is_disabled() || p_it.is_failure() || p_it.is_assumed() ||
      p_it.is_unsupported() || p_it.is_proved() ||
      (invariant_only && p_it.is_exists_path()))
    {
      continue;
    }

    // If it's not failed, then it's supported.
    DATA_INVARIANT(supported(p_it), "property must be supported");

    // Do not run the step case for properties that have
    // failed the base case already. Properties may pass the step
    // case, but are still false when the base case fails.
    // An inconclusive base case (e.g. solver out of memory) is no base case.
    if(p_it.is_refuted() || p_it.is_inconclusive())
      continue;

    auto solver_wrapper = solver_factory(ns, message.get_message_handler());
    auto &solver = solver_wrapper.decision_procedure();

    // Reduce the transition system to the cone of influence
    // of this property and the assumptions, if asked to do so.
    auto trans_expr = [&]() -> transt
    {
      if(!cone_of_influence)
        return transition_system.trans_expr;

      exprt::operandst seeds{p_it.normalized_expr};
      for(auto &property : properties.properties)
        if(property.is_assumed())
          seeds.push_back(property.normalized_expr);

      auto coi_result = ::cone_of_influence(
        transition_system.trans_expr, seeds, {}, {}, coi_seed);
      coi_result.report(message);
      return std::move(coi_result.trans);
    }();

    // A proof from state invariants alone also covers dead-end states.
    if(invariant_only)
      trans_expr.trans() = true_exprt{};

    // *no* initial state
    word_level_unwind_optionst unwind_options;
    unwind_options.add_initial_state = false;
    unwind(
      trans_expr,
      message.get_message_handler(),
      solver,
      no_timeframes,
      ns,
      unwind_options);

    // add all assumptions for all time frames
    for(auto &property : properties.properties)
      if(property.is_assumed())
      {
        const exprt &p = to_unary_expr(property.normalized_expr).op();
        for(std::size_t c = 0; c < no_timeframes; c++)
        {
          exprt tmp = instantiate(p, c, no_timeframes);
          solver.set_to_true(tmp);
        }
      }

    const exprt property(p_it.normalized_expr);
    const exprt &p = to_unary_expr(property).op();

    // assumption: time frames 0,...,k-1
    for(std::size_t c = 0; c < no_timeframes - 1; c++)
    {
      exprt tmp = instantiate(p, c, no_timeframes - 1);
      solver.set_to_true(tmp);
    }

    // property: time frame k
    {
      exprt tmp = instantiate(p, no_timeframes - 1, no_timeframes);
      solver.set_to_false(tmp);
    }

    decision_proceduret::resultt dec_result;
    {
      solver_child_limitt child_limit;
      dec_result = solver();
    }

    if(
      invariant_only &&
      dec_result != decision_proceduret::resultt::D_UNSATISFIABLE)
      continue;
    switch(dec_result)
    {
    case decision_proceduret::resultt::D_SATISFIABLE:
      // The base case of an exists-path property (cover) records
      // REFUTED_WITH_BOUND when no witness exists within the bound.
      // The inductive step failing does not retract that. The step
      // can still strengthen it to an unbounded refutation when the
      // negated property is inductive.
      if(p_it.is_refuted_with_bound())
      {
        if(trace_cover_step)
          p_it.cti_trace = compute_trans_trace(
            solver, no_timeframes, ns, transition_system.main_symbol->name);
        message.result()
          << "SAT: inductive step failed; keeping the base-case result"
          << messaget::eom;
      }
      else
      {
        message.result()
          << "SAT: inductive proof failed, k-induction is inconclusive"
          << messaget::eom;
        // The model is a counterexample to induction (CTI): k+1
        // consecutive states that need not be reachable, where the
        // property holds in the first k states and fails in the last.
        p_it.inconclusive_cti(compute_trans_trace(
          solver, no_timeframes, ns, transition_system.main_symbol->name));
      }
      break;

    case decision_proceduret::resultt::D_UNSATISFIABLE:
      message.result() << "UNSAT: inductive proof successful, property holds"
                       << messaget::eom;
      {
        auto engine = std::to_string(no_timeframes - 1) + "-induction";

        if(p_it.is_exists_path())
          p_it.refuted(engine);
        else
          p_it.proved(engine);
      }
      break;

    case decision_proceduret::resultt::D_ERROR:
      if(solver_out_of_memory(solver))
      {
        message.status() << p_it.name << ": solver ran out of memory"
                         << messaget::eom;
        p_it.inconclusive();
        break;
      }
      throw ebmc_errort() << "Error from decision procedure";

    default:
      throw ebmc_errort() << "Unexpected result from decision procedure";
    }
  }
}
