/*******************************************************************\

Module: Random Trace Generation

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "random_traces.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/console.h>
#include <util/expr_util.h>
#include <util/find_symbols.h>
#include <util/output_file.h>
#include <util/string2int.h>
#include <util/unicode.h>

#include <trans-word-level/cone_of_influence.h>
#include <trans-word-level/instantiate_word_level.h>
#include <trans-word-level/lasso.h>
#include <trans-word-level/property.h>
#include <trans-word-level/trans_trace_word_level.h>
#include <trans-word-level/unwind.h>

#include "ebmc_error.h"
#include "ebmc_properties.h"
#include "transition_system.h"
#include "waveform.h"

#include <algorithm>
#include <iostream>
#include <random>

/*******************************************************************\

   Class: random_tracest

 Purpose:

\*******************************************************************/

class random_tracest
{
public:
  explicit random_tracest(
    const transition_systemt &_transition_system,
    const ebmc_solver_factoryt &_solver_factory,
    message_handlert &_message_handler)
    : transition_system(_transition_system),
      solver_factory(_solver_factory),
      ns(_transition_system.symbol_table),
      message(_message_handler)
  {
  }

  void operator()(
    std::function<void(trans_tracet)> consumer,
    std::size_t random_seed,
    std::size_t number_of_traces,
    std::size_t number_of_trace_steps,
    const ebmc_propertiest &properties = {});

protected:
  const transition_systemt &transition_system;
  const ebmc_solver_factoryt &solver_factory;
  const namespacet ns;
  messaget message;

  using symbolst = std::vector<symbol_exprt>;

  std::vector<exprt> random_input_constraints(
    decision_proceduret &,
    const symbolst &inputs,
    size_t number_of_timeframes);

  std::vector<exprt> random_initial_state_constraints(
    decision_proceduret &,
    const symbolst &state_variables);

  static std::vector<exprt>
  merge_constraints(const std::vector<exprt> &a, const std::vector<exprt> &b)
  {
    std::vector<exprt> result;
    result.reserve(a.size() + b.size());
    result.insert(result.end(), a.begin(), a.end());
    result.insert(result.end(), b.begin(), b.end());
    return result;
  }

  constant_exprt random_value(const typet &);

  static symbolst
  remove_constrained(const symbolst &, const find_symbols_sett &);

  find_symbols_sett constraint_symbols(
    const symbolst &inputs,
    const exprt::operandst &seeds) const;

  void freeze(
    const symbolst &,
    std::size_t number_of_timeframes,
    decision_proceduret &) const;

  // Random number generator. These are fully specified in
  // the C++ standard, and produce the same values on compliant
  // implementations.
  std::mt19937 generator;
  bool random_bit();
};

static ebmc_propertiest trace_properties(
  const transition_systemt &transition_system,
  const cmdlinet &cmdline,
  message_handlert &message_handler)
{
  if(!cmdline.isset("trace-assumptions"))
    return {};

  if(
    cmdline.isset("buechi") || cmdline.isset("liveness-to-safety") ||
    cmdline.isset('p'))
    throw ebmc_errort()
      << "--trace-assumptions uses finite BMC and cannot be "
      << "combined with --buechi, --liveness-to-safety, or -p";

  return ebmc_propertiest::from_command_line(
    cmdline, transition_system, message_handler);
}

static exprt::operandst add_trace_assumptions(
  const ebmc_propertiest &properties,
  std::size_t number_of_timeframes,
  decision_proceduret &solver,
  message_handlert &message_handler)
{
  exprt::operandst seeds;
  for(const auto &assumption : properties.properties)
  {
    if(assumption.is_disabled() || !assumption.is_assumption())
      continue;

    try
    {
      const auto &expr = assumption.normalized_expr;
      if(!bmc_supports_property(expr))
        throw ebmc_errort() << "assumption is unsupported by word-level BMC";
      if(bmc_may_use_lasso(expr))
        throw ebmc_errort() << "assumption requires lasso semantics";

      // Match word-level BMC. Pending obligations past the end of the
      // prefix are not requirements on the sampled frames.
      const auto obligations =
        ::property(expr, true, message_handler, number_of_timeframes);
      if(uses_lasso_symbol(obligations))
        throw ebmc_errort() << "assumption requires lasso semantics";

      solver.set_to_true(conjunction(obligations));
      seeds.push_back(expr);
    }
    catch(const ebmc_errort &error)
    {
      throw ebmc_errort().with_location(assumption.location)
        << "Cannot sample with assumption " << assumption.name << ": "
        << error.what();
    }
  }
  return seeds;
}

/*******************************************************************\

Function: random_traces

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

int random_traces(
  const transition_systemt &transition_system,
  const cmdlinet &cmdline,
  message_handlert &message_handler)
{
  const auto number_of_traces = [&cmdline]() -> std::size_t {
    if(cmdline.isset("traces"))
    {
      auto number_of_traces_opt =
        string2optional_size_t(cmdline.get_value("traces"));

      if(!number_of_traces_opt.has_value())
        throw ebmc_errort() << "failed to parse number of traces";

      return number_of_traces_opt.value();
    }
    else
      return 10; // default
  }();

  const std::size_t random_seed = [&cmdline]() -> std::size_t
  {
    if(cmdline.isset("random-seed"))
    {
      auto random_seed_opt =
        string2optional_size_t(cmdline.get_value("random-seed"));

      if(!random_seed_opt.has_value())
        throw ebmc_errort() << "failed to parse random seed";

      return random_seed_opt.value();
    }
    else
      return 0;
  }();

  const std::size_t number_of_trace_steps = [&cmdline]() -> std::size_t
  {
    if(cmdline.isset("trace-steps"))
    {
      auto trace_steps_opt =
        string2optional_size_t(cmdline.get_value("trace-steps"));

      if(!trace_steps_opt.has_value())
        throw ebmc_errort() << "failed to parse number of trace steps";

      return trace_steps_opt.value();
    }
    else
      return 10; // default
  }();

  if(cmdline.isset("vcd") && cmdline.get_value("vcd") == "-")
    throw ebmc_errort() << "no stdout output for multiple VCDs";

  const auto outfile_prefix = [&cmdline]() -> std::optional<std::string> {
    if(cmdline.isset("vcd"))
      return cmdline.get_value("vcd") + ".";
    else
      return {};
  }();

  if(cmdline.isset("waveform") && cmdline.isset("vcd"))
    throw ebmc_errort() << "cannot do VCD and ASCII waveform simultaneously";

  auto consumer = [&, trace_nr = 0ull](trans_tracet trace) mutable -> void {
    namespacet ns(transition_system.symbol_table);
    if(cmdline.isset("vcd"))
    {
      PRECONDITION(outfile_prefix.has_value());
      auto filename = outfile_prefix.value() + std::to_string(trace_nr + 1);
      auto outfile = output_filet{filename};

      consolet::out() << "*** Writing " << outfile.name() << '\n';

      messaget message(message_handler);
      show_trans_trace_vcd(trace, message, ns, outfile.stream());
    }
    else if(cmdline.isset("waveform"))
    {
      consolet::out() << "*** Trace " << (trace_nr + 1) << '\n';
      show_waveform(trace, ns);
    }
    else if(cmdline.isset("numbered-trace"))
    {
      consolet::out() << "*** Trace " << (trace_nr + 1) << '\n';
      messaget message(message_handler);
      show_trans_trace_numbered(trace, message, ns, consolet::out());
    }
    else // default
    {
      consolet::out() << "*** Trace " << (trace_nr + 1) << '\n';
      messaget message(message_handler);
      show_trans_trace(trace, message, ns, consolet::out());
    }

    trace_nr++;
  };

  const auto solver_factory = ebmc_solver_factory(cmdline);

  random_tracest(transition_system, solver_factory, message_handler)(
    consumer,
    random_seed,
    number_of_traces,
    number_of_trace_steps,
    trace_properties(transition_system, cmdline, message_handler));

  return 0;
}

/*******************************************************************\

Function: random_trace

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

int random_trace(
  const transition_systemt &transition_system,
  const cmdlinet &cmdline,
  message_handlert &message_handler)
{
  if(cmdline.isset("traces"))
    throw ebmc_errort() << "must not give number of traces";

  const std::size_t random_seed = [&cmdline]() -> std::size_t {
    if(cmdline.isset("random-seed"))
    {
      auto random_seed_opt =
        string2optional_size_t(cmdline.get_value("random-seed"));

      if(!random_seed_opt.has_value())
        throw ebmc_errort() << "failed to parse random seed";

      return random_seed_opt.value();
    }
    else
      return 0;
  }();

  const std::size_t number_of_trace_steps = [&cmdline]() -> std::size_t {
    if(cmdline.isset("trace-steps"))
    {
      auto trace_steps_opt =
        string2optional_size_t(cmdline.get_value("trace-steps"));

      if(!trace_steps_opt.has_value())
        throw ebmc_errort() << "failed to parse number of trace steps";

      return trace_steps_opt.value();
    }
    else if(cmdline.isset("bound"))
    {
      auto bound_opt = string2optional_size_t(cmdline.get_value("bound"));

      if(!bound_opt.has_value())
        throw ebmc_errort() << "failed to parse bound";

      return bound_opt.value();
    }
    else
      return 10; // default
  }();

  auto consumer = [&](trans_tracet trace) -> void {
    namespacet ns(transition_system.symbol_table);
    if(cmdline.isset("random-waveform") || cmdline.isset("waveform"))
    {
      show_waveform(trace, ns);
    }
    else if(cmdline.isset("numbered-trace"))
    {
      messaget message(message_handler);
      show_trans_trace_numbered(trace, message, ns, consolet::out());
    }
    else if(cmdline.isset("vcd"))
    {
      auto filename = cmdline.get_value("vcd");
      auto outfile = output_filet{filename};

      if(filename != "-")
        consolet::out() << "*** Writing " << filename << '\n';

      messaget message(message_handler);
      show_trans_trace_vcd(trace, message, ns, outfile.stream());
    }
    else // default
    {
      messaget message(message_handler);
      show_trans_trace(trace, message, ns, consolet::out());
    }
  };

  const auto solver_factory = ebmc_solver_factory(cmdline);

  random_tracest(transition_system, solver_factory, message_handler)(
    consumer,
    random_seed,
    1,
    number_of_trace_steps,
    trace_properties(transition_system, cmdline, message_handler));

  return 0;
}

/*******************************************************************\

Function: random_traces

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void random_traces(
  const transition_systemt &transition_system,
  const std::string &outfile_prefix,
  std::size_t number_of_traces,
  std::size_t number_of_trace_steps,
  const ebmc_solver_factoryt &solver_factory,
  message_handlert &message_handler)
{
  std::size_t random_seed = 0;

  auto consumer = [&, trace_nr = 0ull](trans_tracet trace) mutable -> void {
    namespacet ns(transition_system.symbol_table);
    auto filename = outfile_prefix + std::to_string(trace_nr + 1);
    auto outfile = output_filet{filename};
    messaget message(message_handler);
    show_trans_trace_vcd(trace, message, ns, outfile.stream());

    trace_nr++;
  };

  random_tracest(transition_system, solver_factory, message_handler)(
    consumer, random_seed, number_of_traces, number_of_trace_steps);
}

/*******************************************************************\

Function: random_traces

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void random_traces(
  const transition_systemt &transition_system,
  std::function<void(trans_tracet)> consumer,
  std::size_t number_of_traces,
  std::size_t number_of_trace_steps,
  const ebmc_solver_factoryt &solver_factory,
  message_handlert &message_handler)
{
  std::size_t random_seed = 0;

  random_tracest(transition_system, solver_factory, message_handler)(
    consumer, random_seed, number_of_traces, number_of_trace_steps);
}

/*******************************************************************\

Function: random_tracest::random_bit

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool random_tracest::random_bit()
{
  // We do not use std::uniform_int_distribution, as the results
  // are implementation-dependent.
  return generator() & 1;
}

/*******************************************************************\

Function: random_tracest::random_value

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

constant_exprt random_tracest::random_value(const typet &type)
{
  if(type.id() == ID_unsignedbv || type.id() == ID_signedbv)
  {
    auto width = to_bitvector_type(type).get_width();
    std::string binary_string;
    binary_string.reserve(width);
    for(std::size_t index = 0; index < width; index++)
      binary_string.push_back(random_bit() ? '1' : '0');

    return from_integer(
      binary2integer(binary_string, type.id() == ID_signedbv), type);
  }
  else if(
    type.id() == ID_bv || type.id() == ID_floatbv || type.id() == ID_fixedbv)
  {
    // from_integer doesn't support these; build the bit representation
    auto width = to_bitvector_type(type).get_width();
    std::string binary_string;
    binary_string.reserve(width);
    for(std::size_t index = 0; index < width; index++)
      binary_string.push_back(random_bit() ? '1' : '0');

    return constant_exprt{
      integer2bvrep(binary2integer(binary_string, false), width), type};
  }
  else if(type.id() == ID_bool)
  {
    return make_boolean_expr(random_bit());
  }
  else
    PRECONDITION(false);
}

/*******************************************************************\

Function: random_tracest::remove_constrained

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

random_tracest::symbolst random_tracest::remove_constrained(
  const symbolst &symbols,
  const find_symbols_sett &constrained_symbols)
{
  symbolst result;
  result.reserve(symbols.size());

  for(auto &symbol : symbols)
    if(constrained_symbols.count(symbol.identifier()) == 0)
      result.push_back(symbol);

  return result;
}

find_symbols_sett random_tracest::constraint_symbols(
  const symbolst &inputs,
  const exprt::operandst &seeds) const
{
  find_symbols_sett input_names;
  for(const auto &input : inputs)
    input_names.insert(input.identifier());

  const auto is_input = [&](const exprt &expr)
  {
    return expr.id() == ID_symbol &&
           input_names.count(to_symbol_expr(expr).identifier()) != 0;
  };

  // The COI driver filter does not apply to INIT definitions. Keep direct
  // input definitions as seeds without seeding inputs that only appear on
  // the right-hand side of an initial-state assignment.
  auto constraint_seeds = seeds;
  std::vector<const exprt *> initial{&transition_system.trans_expr.init()};
  while(!initial.empty())
  {
    const auto &constraint = *initial.back();
    initial.pop_back();
    if(constraint.id() == ID_and)
    {
      for(const auto &operand : constraint.operands())
        initial.push_back(&operand);
    }
    else if(
      constraint.id() == ID_equal && is_input(to_equal_expr(constraint).lhs()))
    {
      constraint_seeds.push_back(to_equal_expr(constraint).lhs());
    }
  }

  // Retain hard relations and their dependencies, including definitions
  // of wires used in --reset. A direct definition of an input is itself
  // a constraint on random sampling. Ordinary uses of inputs to compute
  // wires or next-state values do not make those inputs constrained.
  const auto cone = cone_of_influence(
    transition_system.trans_expr,
    constraint_seeds,
    {},
    [&](const equal_exprt &driver) { return !is_input(driver.lhs()); });

  find_symbols_sett constrained;
  find_type_and_expr_symbols(cone.trans, constrained, {ID_next_symbol});
  for(const auto &seed : constraint_seeds)
    find_symbols(seed, constrained);
  return constrained;
}

/*******************************************************************\

Function: random_tracest::freeze

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void random_tracest::freeze(
  const symbolst &symbols,
  std::size_t number_of_timeframes,
  decision_proceduret &solver) const
{
  for(std::size_t i = 0; i < number_of_timeframes; i++)
  {
    for(auto &symbol : symbols)
    {
      auto symbol_in_timeframe = instantiate(symbol, i, number_of_timeframes);
      (void)solver.handle(symbol_in_timeframe);
    }
  }
}

/*******************************************************************\

Function: random_tracest::random_input_constraints

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::vector<exprt> random_tracest::random_input_constraints(
  decision_proceduret &solver,
  const std::vector<symbol_exprt> &inputs,
  std::size_t number_of_timeframes)
{
  std::vector<exprt> result;

  for(std::size_t i = 0; i < number_of_timeframes; i++)
  {
    for(auto &input : inputs)
    {
      auto input_in_timeframe = instantiate(input, i, number_of_timeframes);
      auto constraint =
        equal_exprt(input_in_timeframe, random_value(input.type()));
      result.push_back(constraint);
    }
  }

  return result;
}

/*******************************************************************\

Function: random_tracest::random_initial_state_constraints

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::vector<exprt> random_tracest::random_initial_state_constraints(
  decision_proceduret &solver,
  const symbolst &state_variables)
{
  std::vector<exprt> result;

  for(auto &symbol : state_variables)
  {
    auto symbol_in_timeframe = instantiate(symbol, 0, 1);
    auto constraint =
      equal_exprt(symbol_in_timeframe, random_value(symbol.type()));
    result.push_back(std::move(constraint));
  }

  return result;
}

/*******************************************************************\

Function: random_tracest::operator()()

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void random_tracest::operator()(
  std::function<void(trans_tracet)> consumer,
  std::size_t random_seed,
  std::size_t number_of_traces,
  std::size_t number_of_trace_steps,
  const ebmc_propertiest &properties)
{
  generator.seed(random_seed);

  auto number_of_timeframes = number_of_trace_steps + 1;

  message.status() << "Passing transition system to solver" << messaget::eom;

  auto solver_container = solver_factory(ns, message.get_message_handler());
  auto &solver = solver_container.decision_procedure();

  word_level_unwind_optionst unwind_options;
  unwind_options.add_initial_state = true;
  ::unwind(
    transition_system.trans_expr,
    message.get_message_handler(),
    solver,
    number_of_timeframes,
    ns,
    unwind_options);

  auto inputs = transition_system.inputs();

  if(inputs.empty())
    throw ebmc_errort() << "module does not have inputs";

  auto state_variables = transition_system.state_variables();

  message.statistics() << "Found " << inputs.size() << " input(s) and "
                       << state_variables.size() << " state variable(s)"
                       << messaget::eom;

  const auto seeds = add_trace_assumptions(
    properties, number_of_timeframes, solver, message.get_message_handler());
  const auto constrained = constraint_symbols(inputs, seeds);
  const auto unrestricted_inputs = remove_constrained(inputs, constrained);
  auto constrained_initial =
    find_symbol_identifiers(transition_system.trans_expr.init());
  if(!seeds.empty())
    constrained_initial.insert(constrained.begin(), constrained.end());
  auto unconstrained_state_variables =
    remove_constrained(state_variables, constrained_initial);

  // Initial arrays remain solver-chosen. They need no random sampling handle.
  unconstrained_state_variables.erase(
    std::remove_if(
      unconstrained_state_variables.begin(),
      unconstrained_state_variables.end(),
      [](const symbol_exprt &state) { return state.type().id() == ID_array; }),
    unconstrained_state_variables.end());

  freeze(unrestricted_inputs, number_of_timeframes, solver);
  freeze(unconstrained_state_variables, 1, solver);

  message.status() << "Solving with " << solver.decision_procedure_text()
                   << messaget::eom;

  std::size_t unsat = 0;
  for(std::size_t trace_nr = 0; trace_nr < number_of_traces; trace_nr++)
  {
    auto input_constraints = random_input_constraints(
      solver, unrestricted_inputs, number_of_timeframes);

    auto initial_state_constraints =
      random_initial_state_constraints(solver, unconstrained_state_variables);

    auto merged =
      merge_constraints(input_constraints, initial_state_constraints);

    auto dec_result = solver(conjunction(merged));

    switch(dec_result)
    {
    case decision_proceduret::resultt::D_SATISFIABLE:
    {
      auto trace = compute_trans_trace(
        solver, number_of_timeframes, ns, transition_system.main_symbol->name);
      consumer(std::move(trace));
    }
    break;

    case decision_proceduret::resultt::D_UNSATISFIABLE:
      ++unsat;
      break;

    case decision_proceduret::resultt::D_ERROR:
      throw ebmc_errort() << "Error from decision procedure at random trace "
                         << "attempt " << trace_nr + 1 << " ("
                         << trace_nr - unsat << " SAT, " << unsat << " UNSAT)";

    default:
      throw ebmc_errort() << "Unexpected result from decision procedure";
    }
  }

  auto &summary = unsat == 0 ? message.status() : message.warning();
  summary << "Random traces: " << number_of_traces - unsat << " SAT, " << unsat
          << " UNSAT (" << number_of_traces << " attempts)" << messaget::eom;
}
