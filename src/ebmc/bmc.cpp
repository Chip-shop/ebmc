/*******************************************************************\

Module: Bounded Model Checking

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "bmc.h"

#include <util/cmdline.h>
#include <util/expr_util.h>

#include <solvers/prop/literal_expr.h>
#include <solvers/prop/prop_conv_solver.h>
#include <trans-word-level/cone_of_influence.h>
#include <trans-word-level/lasso.h>
#include <trans-word-level/trans_trace_word_level.h>
#include <trans-word-level/unwind.h>

#include "ebmc_error.h"
#include "ebmc_solver_factory.h"
#include "resident_encoding.h"
#include "solver_child_limit.h"

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <optional>

void bmc_with_assumptions(
  std::size_t bound,
  const transition_systemt &transition_system,
  ebmc_propertiest &properties,
  decision_proceduret &solver,
  message_handlert &message_handler)
{
  messaget message(message_handler);
  const namespacet ns(transition_system.symbol_table);

  // Use assumptions to check the properties separately

  for(auto &property : properties.properties)
  {
    if(
      property.is_disabled() || property.is_failure() ||
      property.is_assumed() || property.is_unsupported())
    {
      continue;
    }

    message.status() << "Checking " << property.name << messaget::eom;

    auto assumption = not_exprt{conjunction(property.timeframe_handles)};

    decision_proceduret::resultt dec_result;
    {
      solver_child_limitt child_limit;
      dec_result = solver(assumption);
    }

    switch(dec_result)
    {
    case decision_proceduret::resultt::D_SATISFIABLE:
      if(property.is_exists_path())
      {
        property.proved();
        message.result() << "SAT: path found" << messaget::eom;
      }
      else // universal path property
      {
        property.refuted();
        message.result() << "SAT: counterexample found" << messaget::eom;
      }

      property.witness_trace = compute_trans_trace(
        property.timeframe_handles,
        solver,
        bound + 1,
        ns,
        transition_system.main_symbol->name,
        transition_system.slot_trace);
      break;

    case decision_proceduret::resultt::D_UNSATISFIABLE:
      if(property.is_exists_path())
      {
        message.result() << "UNSAT: No path found within bound"
                         << messaget::eom;
        property.refuted_with_bound(bound);
      }
      else // universal path property
      {
        message.result() << "UNSAT: No counterexample found within bound"
                         << messaget::eom;
        property.proved_with_bound(bound);
      }
      break;

    case decision_proceduret::resultt::D_ERROR:
      if(solver_out_of_memory(solver))
      {
        message.status() << property.name << ": solver ran out of memory"
                         << messaget::eom;
        property.inconclusive();
        break;
      }
      message.error() << "Error from decision procedure" << messaget::eom;
      property.failure();
      break;

    default:
      property.failure();
      throw ebmc_errort() << "Unexpected result from decision procedure";
    }
  }
}

/// VMCAI 2009 Query-driven program testing,
/// "iterative constraint strengthening"
void bmc_with_iterative_constraint_strengthening(
  std::size_t bound,
  const transition_systemt &transition_system,
  ebmc_propertiest &properties,
  decision_proceduret &solver,
  message_handlert &message_handler)
{
  messaget message(message_handler);
  const namespacet ns(transition_system.symbol_table);

  auto trace_found = [&solver](const ebmc_propertiest::propertyt &property)
  {
    for(auto &h : property.timeframe_handles)
      if(solver.get(h) == false)
        return true;
    return false;
  };

  while(true)
  {
    // At least one of the remaining properties
    // should be falsified.
    exprt::operandst disjuncts;

    for(auto &property : properties.properties)
    {
      if(property.is_unknown())
      {
        for(auto &h : property.timeframe_handles)
          disjuncts.push_back(not_exprt{h});
      }
    }

    // This constraint is strenthened in each iteration.
    solver.set_to_true(disjunction(disjuncts));

    decision_proceduret::resultt dec_result;
    {
      solver_child_limitt child_limit;
      dec_result = solver();
    }

    switch(dec_result)
    {
    case decision_proceduret::resultt::D_SATISFIABLE:
      // Found a trace for at least one further property with unknown state
      message.result() << "SAT: path found" << messaget::eom;

      for(auto &property : properties.properties)
      {
        if(property.is_unknown() && trace_found(property))
        {
          if(property.is_exists_path())
            property.proved();
          else // universal path property
            property.refuted();

          property.witness_trace = compute_trans_trace(
            property.timeframe_handles,
            solver,
            bound + 1,
            ns,
            transition_system.main_symbol->name,
            transition_system.slot_trace);
        }
      }
      break; // next iteration of while loop

    case decision_proceduret::resultt::D_UNSATISFIABLE:
      message.result() << "UNSAT: No path found within bound" << messaget::eom;

      for(auto &property : properties.properties)
      {
        if(property.is_unknown())
        {
          if(property.is_exists_path())
            property.refuted_with_bound(bound);
          else // universal path property
            property.proved_with_bound(bound);
        }
      }
      return;

    case decision_proceduret::resultt::D_ERROR:
      if(solver_out_of_memory(solver))
      {
        message.status() << "solver ran out of memory" << messaget::eom;
        for(auto &property : properties.properties)
        {
          if(property.is_unknown())
            property.inconclusive();
        }
        return;
      }
      for(auto &property : properties.properties)
      {
        if(property.is_unknown())
          property.failure();
      }
      message.error() << "Error from decision procedure" << messaget::eom;
      return;

    default:
      for(auto &property : properties.properties)
      {
        if(property.is_unknown())
          property.failure();
      }
      throw ebmc_errort() << "Unexpected result from decision procedure";
    }
  }
}

/// Extension of solver.handle(...) from expressions to vectors of expressions
static exprt::operandst
handles(const exprt::operandst &exprs, decision_proceduret &solver)
{
  exprt::operandst result;
  result.reserve(exprs.size());
  for(auto &expr : exprs)
    result.push_back(solver.handle(expr));
  return result;
}

static void mark_inexact_abort(ebmc_propertiest::propertyt &property)
{
  if(!property.is_unsupported())
    property.unsupported("abort operand completion is not supported");
}

/// A refutation found without an assumption that could not be added as a
/// constraint is inconclusive, as the assumption might have prevented it.
static void
drop_unconstrained_refutations(ebmc_propertiest::propertiest &properties)
{
  if(std::none_of(
       properties.begin(),
       properties.end(),
       [](const ebmc_propertiest::propertyt &p)
       { return p.is_assumption() && (p.is_unsupported() || p.is_failure()); }))
  {
    return;
  }

  for(auto &property : properties)
    if(property.is_refuted() || (property.is_exists_path() && property.is_proved()))
    {
      property.inconclusive();
      // the trace may violate the assumption
      property.witness_trace.reset();
    }
}

/// Returns the transition relation to be unwound, reduced to the
/// cone of influence of the properties if \p cone_of_influence is set.
static transt bmc_trans(
  bool cone_of_influence,
  const transition_systemt &transition_system,
  const ebmc_propertiest &properties,
  bool coi_seed,
  messaget &message)
{
  if(!cone_of_influence)
    return transition_system.trans_expr;

  auto coi_result = ::cone_of_influence(
    transition_system.trans_expr,
    properties.active_expressions(),
    {},
    {},
    coi_seed);
  coi_result.report(message);
  return std::move(coi_result.trans);
}

static bool have_supported_property(ebmc_propertiest &properties)
{
  bool have_supported = false;

  for(auto &property : properties.properties)
  {
    // An unsupported property is not solved, and may have no expression.
    if(
      property.is_disabled() || property.is_failure() ||
      property.is_unsupported())
    {
      continue;
    }

    // Is it supported by the BMC engine?
    if(!bmc_supports_property(property.normalized_expr))
      property.failure("property not supported by BMC engine");
    else if(!bmc_exact_aborts(property.normalized_expr))
      mark_inexact_abort(property);
    else
      have_supported = true;
  }

  return have_supported;
}

/// Converts the properties at the positions [first, last), in order, as
/// bmc() does; returns whether lasso constraints are required.
static bool convert_properties(
  ebmc_propertiest &properties,
  std::size_t first,
  std::size_t last,
  decision_proceduret &solver,
  std::size_t no_timeframes,
  message_handlert &message_handler)
{
  bool requires_lasso_constraints = false;

  std::size_t position = 0;
  for(auto &property : properties.properties)
  {
    if(position < first || position >= last)
    {
      position++;
      continue;
    }
    position++;

    if(
      property.is_disabled() || property.is_failure() ||
      property.is_unsupported())
    {
      continue;
    }

    // Is it supported by the BMC engine?
    if(!bmc_supports_property(property.normalized_expr))
    {
      property.failure("property not supported by BMC engine");
      continue;
    }

    if(!bmc_exact_aborts(property.normalized_expr))
    {
      mark_inexact_abort(property);
      continue;
    }

    auto obligations = ::property(
      property.normalized_expr,
      !property.is_exists_path(),
      message_handler,
      no_timeframes);

    if(uses_lasso_symbol(obligations))
      requires_lasso_constraints = true;

    property.timeframe_handles = handles(obligations, solver);

    // If it's an assumption, then add it as constraint.
    if(property.is_assumed())
      solver.set_to_true(conjunction(property.timeframe_handles));
  }

  return requires_lasso_constraints;
}

static void solve_properties(
  std::size_t bound,
  bool bmc_with_assumptions,
  const transition_systemt &transition_system,
  ebmc_propertiest &properties,
  decision_proceduret &solver,
  message_handlert &message_handler)
{
  messaget message(message_handler);

  message.status() << "Solving with " << solver.decision_procedure_text()
                   << messaget::eom;

  auto sat_start_time = std::chrono::steady_clock::now();

  if(bmc_with_assumptions)
  {
    ::bmc_with_assumptions(
      bound, transition_system, properties, solver, message_handler);
  }
  else
  {
    ::bmc_with_iterative_constraint_strengthening(
      bound, transition_system, properties, solver, message_handler);
  }

  auto sat_stop_time = std::chrono::steady_clock::now();

  message.statistics()
    << "Solver time: "
    << std::chrono::duration<double>(sat_stop_time - sat_start_time).count()
    << messaget::eom;
}

/// releases the live context and detaches its base's recorder
static void drop_live_context(resident_encodingt &store)
{
  if(!store.live_context.has_value())
    return;
  auto *base = store.live_context->base;
  if(base != nullptr && base->sink != nullptr)
    base->sink->detach();
  store.live_context.reset();
}

/// Word-level BMC on the resident encoding. The base is the unwinding
/// plus the background properties: the design assumptions that precede
/// the first queried property in the conversion order. Returns nothing
/// when the check cannot use the resident encoding.
static std::optional<property_checker_resultt> resident_bmc(
  resident_encodingt &store,
  std::size_t bound,
  bool bmc_with_assumptions,
  const transt &trans_expr,
  const transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  const auto &cmdline = *store.cmdline;

  // in-process MiniSAT, or Yices
  for(const char *option :
      {"bitwuzla", "boolector", "cvc5", "mathsat", "z3", "cadical", "ipasir"})
  {
    if(cmdline.isset(option))
      return {};
  }

  const std::size_t no_timeframes = bound + 1;

  // the background prefix
  std::size_t first_query = 0;
  std::vector<exprt> background;
  for(auto &property : properties.properties)
  {
    if(
      property.is_disabled() || property.is_failure() ||
      !property.is_assumed() ||
      store.injected_properties.count(property.identifier) != 0)
    {
      break;
    }
    background.push_back(property.normalized_expr);
    first_query++;
  }

  // the converter copies do not carry function applications
  auto has_function_application = [](const exprt &expr)
  { return has_subexpr(expr, ID_function_application); };
  if(
    has_function_application(trans_expr) ||
    std::any_of(background.begin(), background.end(), has_function_application))
  {
    return {};
  }

  const bool yices = cmdline.isset("yices");
  resident_keyt key{
    trans_expr,
    no_timeframes,
    transition_system.main_symbol->name,
    store.phase,
    yices,
    std::move(background)};

  messaget message(message_handler);

  // lookup, comparing the full key; keep the list in use order
  auto base_it = std::find_if(
    store.bases.begin(),
    store.bases.end(),
    [&key](const resident_baset &base) { return base.key == key; });

  if(base_it != store.bases.end())
    store.bases.splice(store.bases.begin(), store.bases, base_it);
  else
  {
    store.bases.emplace_front(std::move(key));
    // a base whose construction fails is discarded
    struct discard_on_throwt
    {
      resident_encodingt &store;
      bool armed = true;
      ~discard_on_throwt()
      {
        if(armed)
          store.bases.pop_front();
      }
    } discard_on_throw{store};

    auto &base = store.bases.front();
    base.symbol_table = transition_system.symbol_table;
    base.ns = std::make_unique<namespacet>(base.symbol_table);
    base.messages.set_target(&message_handler);
    decision_proceduret *converter;
    if(yices)
    {
      base.smt2 =
        make_ebmc_smt2_dec(smt2_convt::solvert::YICES, *base.ns, base.messages);
      converter = base.smt2.get();
    }
    else
    {
      base.sink = std::make_unique<resident_cnft>(base.messages);
      base.converter =
        std::make_unique<resident_boolbvt>(*base.ns, *base.sink, base.messages);
      converter = base.converter.get();
    }

    word_level_unwind_optionst unwind_options;
    unwind_options.add_initial_state = true;
    ::unwind(
      base.key.trans,
      base.messages,
      *converter,
      no_timeframes,
      *base.ns,
      unwind_options);

    base.requires_lasso_constraints = convert_properties(
      properties, 0, first_query, *converter, no_timeframes, base.messages);

    auto property_it = properties.properties.begin();
    for(std::size_t i = 0; i < first_query; i++, property_it++)
      base.background_handles.push_back(property_it->timeframe_handles);

    if(base.sink != nullptr)
      base.sink->end_recording();
    discard_on_throw.armed = false;
  }

  // evict the least recently used bases beyond max_bases, and inactive
  // ones (all but the front) beyond the inactive budget
  auto inactive_bytes = [&store]
  {
    std::size_t sum = 0;
    for(auto it = std::next(store.bases.begin()); it != store.bases.end(); it++)
      sum += it->bytes();
    return sum;
  };
  while(store.bases.size() > store.max_bases ||
        (store.bases.size() > 1 && inactive_bytes() > store.inactive_budget))
  {
    if(
      store.live_context.has_value() &&
      store.live_context->base == &store.bases.back())
    {
      drop_live_context(store);
    }
    store.bases.pop_back();
  }

  auto &base = store.bases.front();

  // A query that fails (an exception, or an error of the decision
  // procedure) discards its base and the live context.
  struct release_on_exitt
  {
    resident_encodingt &store;
    resident_baset *base;
    bool failed = true;
    ~release_on_exitt()
    {
      const bool live =
        store.live_context.has_value() && store.live_context->base == base;
      if(live && failed)
        drop_live_context(store);
      else if(!live && base->sink != nullptr)
        base->sink->detach();
      base->messages.set_target(nullptr);
      if(failed)
      {
        store.bases.remove_if([this](const resident_baset &b)
                              { return &b == base; });
      }
    }
  } release_on_exit{store, &base};
  base.messages.set_target(&message_handler);

  std::unique_ptr<cnft> backend;
  std::optional<resident_boolbvt> sat_solver;
  std::optional<finite_array_smt2t<smt2_dect>> smt2_solver;
  std::optional<guarded_decision_proceduret> guarded;
  decision_proceduret *solver;

  // A live MiniSAT converter post-processes only once: a query that may
  // need post-processing runs on a fresh solver with the base replayed.
  bool deferred = false;
  if(base.sink != nullptr)
  {
    for(const auto &property : properties.properties)
    {
      if(
        !property.is_disabled() &&
        base.converter->may_defer(property.normalized_expr))
      {
        deferred = true;
        break;
      }
    }
  }

  if(deferred)
  {
    drop_live_context(store);
    backend = make_ebmc_sat_solver(cmdline, message_handler);
    message.status() << "Using " << backend->solver_text() << messaget::eom;
    base.sink->attach(*backend);
    sat_solver.emplace(*base.converter);
    solver = &*sat_solver;
  }
  else
  {
    // the live context, rebuilt from the base when needed
    auto &live = store.live_context;
    const bool sat = base.smt2 == nullptr;
    const bool rebuild =
      !live.has_value() || live->base != &base ||
      live->guards >= store.max_guards ||
      (sat ? base.sink->added_bytes() >=
               std::max<std::size_t>(base.bytes() / 4, std::size_t{1} << 20)
           : !live->session->ok());

    if(rebuild)
    {
      drop_live_context(store);
      live.emplace();
      live->base = &base;
      if(sat)
      {
        // the backend outlives the check: it logs via the base's handler
        live->backend = make_ebmc_sat_solver(cmdline, base.messages);
        message.status() << "Using " << live->backend->solver_text()
                         << messaget::eom;
        base.sink->attach(*live->backend);
        // a later query may reuse any base literal through the converter
        const auto base_variables =
          static_cast<literalt::var_not>(base.sink->base_variable_count());
        for(literalt::var_not v = 1; v < base_variables; v++)
          live->backend->set_frozen(literalt{v, false});
        live->converter.emplace(*base.converter);
        live->converter->set_all_frozen();
      }
      else
      {
        // the session starts its solver process now
        solver_child_limitt child_limit;
        live->session = std::make_shared<smt2_live_sessiont>(
          std::vector<std::string>{"yices-smt2", "--incremental"});
        live->session->start_out_of_memory = child_limit.starved();
      }
    }

    live->guards++;
    if(sat)
    {
      // a deadline sets the limit before each solve
      live->backend->set_time_limit_seconds(0);
      // everything the query asserts is under a fresh activation literal
      const literalt guard = base.sink->new_variable();
      base.sink->set_frozen(guard);
      guarded.emplace(*live->converter, literal_exprt{guard});
      solver = &*guarded;
    }
    else
    {
      // a session whose solver had no room to start runs no query: its
      // properties are out of memory, and the next check starts afresh
      if(live->session->start_out_of_memory)
      {
        message.status() << "solver ran out of memory" << messaget::eom;
        for(auto &property : properties.properties)
          if(property.is_unknown())
            property.inconclusive();
        drop_live_context(store);
        return property_checker_resultt{std::move(properties)};
      }
      // the query is one push/pop scope on the session
      live->session->set_deadline(
        store.deadline.value_or(std::chrono::steady_clock::time_point::max()));
      smt2_solver.emplace(*base.smt2, message_handler);
      smt2_solver->set_live_session(live->session);
      solver = &*smt2_solver;
    }
  }

  // every solve of the check is bounded by its deadline
  std::optional<deadline_decision_proceduret> bounded;
  if(store.deadline.has_value())
  {
    // MiniSAT: the fallback's backend or the live one; Yices: none
    propt *prop = backend != nullptr    ? backend.get()
                  : guarded.has_value() ? store.live_context->backend.get()
                                        : nullptr;
    solver = &bounded.emplace(*solver, prop, *store.deadline);
  }

  auto property_it = properties.properties.begin();
  for(std::size_t i = 0; i < first_query; i++, property_it++)
    property_it->timeframe_handles = base.background_handles[i];

  message.status() << "Properties" << messaget::eom;

  const bool requires_lasso_constraints =
    base.requires_lasso_constraints | convert_properties(
                                        properties,
                                        first_query,
                                        properties.properties.size(),
                                        *solver,
                                        no_timeframes,
                                        message_handler);

  if(requires_lasso_constraints)
  {
    message.status() << "Adding lasso constraints" << messaget::eom;
    lasso_constraints(*solver, no_timeframes, *base.ns, base.key.main_module);
  }

  auto failures = [&properties]
  {
    return std::count_if(
      properties.properties.begin(),
      properties.properties.end(),
      [](const ebmc_propertiest::propertyt &p) { return p.is_failure(); });
  };
  const auto failures_before = failures();

  solve_properties(
    bound,
    bmc_with_assumptions,
    transition_system,
    properties,
    *solver,
    message_handler);

  // a live SMT2 query closes its scope; a failure there ends the session
  // and fails the query
  const bool scope_closed =
    !smt2_solver.has_value() || smt2_solver->end_live_query();
  bounded.reset();
  guarded.reset();
  sat_solver.reset();
  smt2_solver.reset();
  // keep the base unless the decision procedure reported an error
  release_on_exit.failed = failures() != failures_before;
  if(!scope_closed)
  {
    // no verdict of this query is published
    message.error() << "SMT2 live session: closing the query scope failed"
                    << messaget::eom;
    for(auto &property : properties.properties)
      if(
        !property.is_disabled() && !property.is_assumed() &&
        !property.is_failure())
      {
        property.witness_trace.reset();
        property.failure("live SMT2 session: closing the query scope failed");
      }
    release_on_exit.failed = true;
    // the request fails as a whole
    store.scope_failed = true;
  }

  return property_checker_resultt{std::move(properties)};
}

property_checker_resultt bmc(
  std::size_t bound,
  bool convert_only,
  bool bmc_with_assumptions,
  bool cone_of_influence,
  const transition_systemt &transition_system,
  const ebmc_propertiest &properties_in,
  const ebmc_solver_factoryt &solver_factory,
  message_handlert &message_handler,
  bool coi_seed)
{
  // copy
  ebmc_propertiest properties = properties_in;

  messaget message(message_handler);

  // exit early if there is no supported property
  if(!have_supported_property(properties))
  {
    message.status() << "No supported property" << messaget::eom;
    return property_checker_resultt{std::move(properties)};
  }

  // Reduce the transition system to the cone of influence
  // of the properties, if asked to do so.
  const auto trans_expr = bmc_trans(
    cone_of_influence, transition_system, properties, coi_seed, message);

  message.status() << "Generating Decision Problem" << messaget::eom;

  // the resident encoding of a resident session
  if(auto store = resident_encoding();
     store != nullptr && store->live && !convert_only)
  {
    auto result = resident_bmc(
      *store,
      bound,
      bmc_with_assumptions,
      trans_expr,
      transition_system,
      properties,
      message_handler);
    if(result.has_value())
    {
      drop_unconstrained_refutations(result->properties);
      return std::move(*result);
    }
  }

  // convert the transition system
  const namespacet ns(transition_system.symbol_table);

  auto solver_wrapper = solver_factory(ns, message_handler);
  auto &solver = solver_wrapper.decision_procedure();
  auto no_timeframes = bound + 1;

  word_level_unwind_optionst unwind_options;
  unwind_options.add_initial_state = true;
  ::unwind(
    trans_expr, message_handler, solver, no_timeframes, ns, unwind_options);

  // convert the properties
  message.status() << "Properties" << messaget::eom;

  bool requires_lasso_constraints = convert_properties(
    properties,
    0,
    properties.properties.size(),
    solver,
    no_timeframes,
    message_handler);

  // lasso constraints, if needed
  if(requires_lasso_constraints)
  {
    message.status() << "Adding lasso constraints" << messaget::eom;
    lasso_constraints(
      solver, no_timeframes, ns, transition_system.main_symbol->name);
  }

  if(convert_only)
  {
    // At least one property must be violated in at least one
    // timeframe.
    exprt::operandst disjuncts;

    for(const auto &property : properties.properties)
    {
      if(property.is_assumed())
      {
        // already added as constraint above
      }
      else if(!property.is_disabled())
      {
        for(auto &h : property.timeframe_handles)
          disjuncts.push_back(not_exprt{h});
      }
    }

    solver.set_to_true(disjunction(disjuncts));

    // Call decision_proceduret::dec_solve to finish the conversion
    // process.
    (void)solver();
  }
  else
  {
    solve_properties(
      bound,
      bmc_with_assumptions,
      transition_system,
      properties,
      solver,
      message_handler);
  }

  drop_unconstrained_refutations(properties.properties);
  return property_checker_resultt{std::move(properties)};
}

/// Solves the BMC problem for the given bound, for all properties
/// that are still unknown. The obligations for this bound are
/// conditional on \p activation.
/// \return false if the solver reported an error
static bool bmc_incremental_solve(
  std::size_t bound,
  const exprt &activation,
  bool bmc_with_assumptions,
  const transition_systemt &transition_system,
  ebmc_propertiest &properties,
  decision_proceduret &solver,
  messaget &message)
{
  const namespacet ns(transition_system.symbol_table);
  const auto no_timeframes = bound + 1;

  auto is_open = [](const ebmc_propertiest::propertyt &property)
  { return property.is_unknown(); };

  auto record_trace = [&](ebmc_propertiest::propertyt &property)
  {
    if(property.is_exists_path())
    {
      property.proved();
      message.result() << "SAT: path found for " << property.name
                       << messaget::eom;
    }
    else // universal path property
    {
      property.refuted();
      message.result() << "SAT: counterexample found for " << property.name
                       << messaget::eom;
    }

    property.witness_trace = compute_trans_trace(
      property.timeframe_handles,
      solver,
      no_timeframes,
      ns,
      transition_system.main_symbol->name);
  };

  auto fail_open_properties = [&]()
  {
    for(auto &property : properties.properties)
      if(is_open(property))
        property.failure();
  };

  if(bmc_with_assumptions)
  {
    // check the properties separately
    for(auto &property : properties.properties)
    {
      if(!is_open(property))
        continue;

      message.status() << "Checking " << property.name << messaget::eom;

      auto assumption = and_exprt{
        activation, not_exprt{conjunction(property.timeframe_handles)}};

      switch(solver(assumption))
      {
      case decision_proceduret::resultt::D_SATISFIABLE:
        record_trace(property);
        break;

      case decision_proceduret::resultt::D_UNSATISFIABLE:
        break;

      case decision_proceduret::resultt::D_ERROR:
        message.error() << "Error from decision procedure" << messaget::eom;
        property.failure();
        break;

      default:
        property.failure();
        throw ebmc_errort() << "Unexpected result from decision procedure";
      }
    }

    return true;
  }

  auto trace_found = [&solver](const ebmc_propertiest::propertyt &property)
  {
    for(auto &h : property.timeframe_handles)
      if(solver.get(h).is_false())
        return true;
    return false;
  };

  // Ask for a trace that violates at least one of the open properties,
  // until there is none.
  while(true)
  {
    exprt::operandst disjuncts;

    for(auto &property : properties.properties)
      if(is_open(property))
        for(auto &h : property.timeframe_handles)
          disjuncts.push_back(not_exprt{h});

    if(disjuncts.empty())
      return true;

    auto assumption = and_exprt{activation, disjunction(disjuncts)};

    switch(solver(assumption))
    {
    case decision_proceduret::resultt::D_SATISFIABLE:
    {
      bool found = false;

      for(auto &property : properties.properties)
      {
        if(is_open(property) && trace_found(property))
        {
          record_trace(property);
          found = true;
        }
      }

      if(!found)
      {
        fail_open_properties();
        throw ebmc_errort() << "decision procedure returned a model that "
                               "does not violate any property";
      }
    }
    break; // next iteration of while loop

    case decision_proceduret::resultt::D_UNSATISFIABLE:
      return true;

    case decision_proceduret::resultt::D_ERROR:
      fail_open_properties();
      message.error() << "Error from decision procedure" << messaget::eom;
      return false;

    default:
      fail_open_properties();
      throw ebmc_errort() << "Unexpected result from decision procedure";
    }
  }
}

property_checker_resultt bmc_incremental(
  std::size_t max_bound,
  bool bmc_with_assumptions,
  bool cone_of_influence,
  const transition_systemt &transition_system,
  const ebmc_propertiest &properties_in,
  const ebmc_solver_factoryt &solver_factory,
  message_handlert &message_handler)
{
  // copy
  ebmc_propertiest properties = properties_in;

  messaget message(message_handler);

  // exit early if there is no supported property
  if(!have_supported_property(properties))
  {
    message.status() << "No supported property" << messaget::eom;
    return property_checker_resultt{std::move(properties)};
  }

  const auto trans_expr =
    bmc_trans(cone_of_influence, transition_system, properties, false, message);

  const namespacet ns(transition_system.symbol_table);

  auto solver_wrapper = solver_factory(ns, message_handler);
  auto &solver = solver_wrapper.decision_procedure();

  // We add clauses to the SAT solver after it has been run.
  // A SAT solver with preprocessing (e.g., MiniSat's SimpSolver)
  // may have eliminated any variable that is not frozen, and new
  // clauses must not mention eliminated variables. The new clauses
  // can reuse any literal that the propositional encoding has cached
  // (symbols in any timeframe, subexpressions shared between
  // obligations of different bounds). We therefore freeze all
  // literals that the encoding hands out. Auxiliary literals that are
  // internal to the encoding of an expression are never referenced
  // again and remain subject to elimination.
  auto prop_conv_solver = dynamic_cast<prop_conv_solvert *>(&solver);
  if(prop_conv_solver == nullptr)
    throw ebmc_errort() << "--max-bound requires a SAT-based solver; it is not "
                           "supported with SMT solvers";

  prop_conv_solver->set_all_frozen();

  message.status() << "Solving with " << solver.decision_procedure_text()
                   << " incrementally up to bound " << max_bound
                   << messaget::eom;

  std::chrono::duration<double> solver_time{0};

  bool requires_lasso_constraints = false;
  std::size_t unwound_timeframes = 0;
  std::size_t lasso_timeframes = 0;

  // We start with bound 0, i.e., a single timeframe, as --bound 0 does.
  // A property is refuted at the smallest bound with a counterexample,
  // and hence, the counterexample is a shortest one.
  for(std::size_t bound = 0; bound <= max_bound; bound++)
  {
    bool have_unknown_property = std::any_of(
      properties.properties.begin(),
      properties.properties.end(),
      [](const ebmc_propertiest::propertyt &p) { return p.is_unknown(); });

    // stop early once all properties are decided
    if(!have_unknown_property)
      break;

    const auto no_timeframes = bound + 1;

    message.status() << "Doing BMC with bound " << bound << messaget::eom;

    // Add the new timeframe. The constraints for the earlier
    // timeframes do not depend on the bound, and are reused.
    word_level_unwind_optionst unwind_options;
    unwind_options.add_initial_state = true;
    ::unwind(
      trans_expr,
      message_handler,
      solver,
      unwound_timeframes,
      no_timeframes,
      no_timeframes,
      ns,
      unwind_options);
    unwound_timeframes = no_timeframes;

    // The property obligations depend on the bound (e.g., weak
    // semantics at the end of the bound, pending matches, lassos).
    // They are made conditional on a fresh activation literal, which
    // is retired after this bound has been solved.
    const exprt activation = solver.handle(symbol_exprt{
      "ebmc::bmc::activation::" + std::to_string(bound), bool_typet{}});

    for(auto &property : properties.properties)
    {
      if(!property.is_unknown() && !property.is_assumed())
        continue;

      auto obligations = ::property(
        property.normalized_expr,
        !property.is_exists_path(),
        message_handler,
        no_timeframes);

      if(uses_lasso_symbol(obligations))
        requires_lasso_constraints = true;

      property.timeframe_handles = handles(obligations, solver);

      // Assumptions constrain this bound only.
      if(property.is_assumed())
      {
        solver.set_to_true(
          implies_exprt{activation, conjunction(property.timeframe_handles)});
      }
    }

    // The lasso constraints define the lasso symbols, and hence,
    // can be added for all timeframes unconditionally.
    if(requires_lasso_constraints && lasso_timeframes < no_timeframes)
    {
      lasso_constraints(
        solver,
        lasso_timeframes,
        no_timeframes,
        no_timeframes,
        ns,
        transition_system.main_symbol->name);
      lasso_timeframes = no_timeframes;
    }

    // The decision procedure post-processes the propositional encoding
    // (e.g., it adds the constraints of the array theory) only when it
    // is first run. Do this for the constraints of the later bounds.
    if(bound != 0)
      prop_conv_solver->finish_eager_conversion();

    auto sat_start_time = std::chrono::steady_clock::now();

    bool ok = bmc_incremental_solve(
      bound,
      activation,
      bmc_with_assumptions,
      transition_system,
      properties,
      solver,
      message);

    solver_time += std::chrono::steady_clock::now() - sat_start_time;

    if(!ok)
      break;

    // retire the obligations of this bound
    solver.set_to_true(not_exprt{activation});
  }

  // The properties that remain unknown hold up to the maximum bound.
  for(auto &property : properties.properties)
  {
    if(property.is_unknown())
    {
      if(property.is_exists_path())
        property.refuted_with_bound(max_bound);
      else
        property.proved_with_bound(max_bound);
    }
  }

  message.statistics() << "Solver time: " << solver_time.count()
                       << messaget::eom;

  drop_unconstrained_refutations(properties.properties);
  return property_checker_resultt{std::move(properties)};
}
