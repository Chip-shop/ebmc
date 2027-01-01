/*******************************************************************\

Module: Resident Proof Sessions

Author: EBMC contributors

\*******************************************************************/

#include "resident_session.h"

#include <util/cmdline.h>
#include <util/config.h>
#include <util/exception_utils.h>
#include <util/exit_codes.h>
#include <util/invariant.h>
#include <util/ui_message.h>

#include <verilog/settle_disable_iff.h>
#include <verilog/typed_frontend.h>

#include "build_transition_system.h"
#include "ebmc_error.h"
#include "ebmc_parse_options.h"
#include "instrument_buechi.h"
#include "property_checker.h"
#include "resident_encoding.h"

#include <exception>
#include <list>
#include <map>
#include <set>

struct resident_sessiont::designt
{
  /// the open options in command-line form
  std::vector<std::string> arguments;
  std::optional<verilog_elaborationt> elaboration;
  std::optional<verilog_instance_ordert> order;
  /// the typed front end and its session, or null for the native one
  typed_frontendt *frontend = nullptr;
  std::unique_ptr<typed_frontend_designt> lazy;
  std::unique_ptr<typed_frontend_sessiont> session;
  // The open design fixes sources, reset and language semantics. Cache only
  // uninstrumented projections, before cuts and lemmas supplied by model()
  // clients. Each caller owns a copy and selects its own property.
  struct projectiont
  {
    typed_frontend_queryt roots;
    resident_check_requestt::enginet engine;
    transition_systemt model;
    ebmc_propertiest predicates;
  };
  std::list<projectiont> projections;
  // declared last: refers to nothing above
  transition_systemt transition_system;
  bool live;
  resident_encodingt resident;
};

namespace
{
using errort = resident_errort;
using kindt = resident_errort::kindt;

/// An exception of a callback of the caller, which passes the error
/// mapping of open() unchanged
struct callback_exceptiont
{
  std::exception_ptr exception;
};

template <typename F, typename... Args>
void call_back(const F &callback, Args &...args)
{
  try
  {
    callback(args...);
  }
  catch(...)
  {
    throw callback_exceptiont{std::current_exception()};
  }
}

/// Out of memory always poisons. Allocation-free: the message fits the
/// string's own buffer.
errort out_of_memory()
{
  return {
    kindt::OUT_OF_MEMORY,
    "Out of memory",
    CPROVER_EXIT_INTERNAL_OUT_OF_MEMORY,
    resident_worker_statet::POISONED};
}

errort bad_request(std::string message)
{
  return {kindt::BAD_REQUEST, std::move(message), {}};
}

/// Forwards the messages and keeps the text of the errors: the command
/// line prints some errors, e.g., of a conversion, before it throws
class error_recordert : public message_handlert
{
public:
  explicit error_recordert(message_handlert &_next) : next(_next)
  {
  }

  void print(unsigned level, const std::string &message) override
  {
    record(level, message);
    next.print(level, message);
  }

  void print(
    unsigned level,
    const std::string &message,
    const source_locationt &location) override
  {
    record(level, location.as_string() + ": " + message);
    next.print(level, message, location);
  }

  void print(unsigned level, const xmlt &xml) override
  {
    next.print(level, xml);
  }

  void print(unsigned level, const jsont &json) override
  {
    next.print(level, json);
  }

  void flush(unsigned level) override
  {
    next.flush(level);
  }

  /// the message of an error that the exception does not carry
  std::string message_of(const std::string &what) const
  {
    return what.empty() ? errors : what;
  }

private:
  message_handlert &next;
  std::string errors;

  void record(unsigned level, const std::string &message)
  {
    if(level != messaget::M_ERROR || message.empty())
      return;
    if(!errors.empty())
      errors += '\n';
    errors += message;
  }
};

/// the command line of the given arguments, with EBMC's options
cmdlinet parse(const std::vector<std::string> &arguments)
{
  std::vector<const char *> argv{"ebmc"};
  for(auto &argument : arguments)
    argv.push_back(argument.c_str());
  cmdlinet cmdline;
  if(cmdline.parse(int(argv.size()), argv.data(), ebmc_options().c_str()))
    throw bad_request("cannot parse the option " + cmdline.unknown_arg);
  return cmdline;
}

void add(
  std::vector<std::string> &arguments,
  const char *option,
  const std::vector<std::string> &values)
{
  for(auto &value : values)
    arguments.insert(arguments.end(), {option, value});
}

void add(
  std::vector<std::string> &arguments,
  const char *option,
  const std::optional<std::string> &value)
{
  if(value.has_value())
    arguments.insert(arguments.end(), {option, *value});
}

void add(std::vector<std::string> &arguments, const char *option, bool value)
{
  if(value)
    arguments.push_back(option);
}

std::vector<std::string> arguments(const resident_open_optionst &options)
{
  std::vector<std::string> result;
  add(result, "-I", options.include_paths);
  add(result, "-D", options.defines);
  add(result, "-l", options.library_files);
  add(result, "-y", options.library_dirs);
  add(result, "--libext", options.library_extensions);
  add(result, "--top", options.top);
  add(result, "--module", options.module);
  add(result, "--reset", options.reset);
  add(result, "--undriven", options.undriven);
  add(result, "--systemverilog", options.systemverilog);
  add(result, "--vl2smv-extensions", options.vl2smv_extensions);
  add(result, "--warn-implicit-nets", options.warn_implicit_nets);
  add(result, "--allow-constant-oob-read", options.allow_constant_oob_read);
  add(result, "--ignore-initial", options.ignore_initial);
  add(result, "--initial-zero", options.initial_zero);
  if(options.verbosity.has_value())
    add(result, "--verbosity", std::to_string(*options.verbosity));
  using clock_modet = resident_open_optionst::clock_modet;
  if(options.slang_clock_mode != clock_modet::auto_mode)
    result.insert(
      result.end(),
      {"--slang-clock-mode",
       options.slang_clock_mode == clock_modet::single ? "single" : "multi"});
  add(result, "--slang-multi-clock", options.slang_multi_clock);
  result.insert(result.end(), options.files.begin(), options.files.end());
  return result;
}

/// the solver options a check may give
const std::set<std::string> solvers = {
  "bitwuzla",
  "boolector",
  "cvc5",
  "mathsat",
  "yices",
  "z3",
  "minisat",
  "cadical",
  "ipasir"};

std::vector<std::string> arguments(const resident_check_requestt &request)
{
  using enginet = resident_check_requestt::enginet;
  std::vector<std::string> result;
  static const std::map<enginet, const char *> engines = {
    {enginet::K_INDUCTION, "--k-induction"},
    {enginet::BDD, "--bdd"},
    {enginet::IC3, "--ic3"},
    {enginet::NEW_IC3, "--new-ic3"},
    {enginet::OLD_IC3, "--old-ic3"},
    {enginet::AIG, "--aig"}};
  if(auto engine = engines.find(request.engine); engine != engines.end())
    result.push_back(engine->second);
  if(request.bound.has_value())
    add(result, "--bound", std::to_string(*request.bound));
  add(result, "--property", request.properties);
  add(result, "--cutpoint", request.cutpoints);
  if(request.solver.has_value())
  {
    if(solvers.count(*request.solver) == 0)
      throw bad_request("unknown solver " + *request.solver);
    result.push_back("--" + *request.solver);
  }
  add(result, "--coi", request.coi);
  add(result, "--coi-seed", request.coi_seed);
  add(result, "--coi-lazy-assumptions", request.lazy_assumptions);
  add(result, "--coi-lazy-assumptions-seed", request.lazy_assumptions_seed);
  add(result, "--buechi", request.buechi);
  add(result, "--finite-prefix", request.finite_prefix);
  add(result, "--witness-lasso", request.witness_lasso);
  add(result, "--witness-lasso-memory", request.witness_lasso_memory);
  add(result, "--trace", request.trace);
  add(result, "--waveform", request.waveform);
  add(result, "--vcd", request.vcd);
  add(result, "--json-result", request.json_result);
  return result;
}

/// a copy of the resident model that owns its symbols
transition_systemt copy_model(const transition_systemt &resident)
{
  transition_systemt copy = resident;
  copy.main_symbol = &copy.symbol_table.lookup_ref(resident.main_symbol->name);
  return copy;
}

/// The properties of the model as the command line selects them. New
/// properties go where the command line creates them: after the
/// properties of every instance that the type checker finishes no later
/// than the instance of the new property.
ebmc_propertiest properties(
  const cmdlinet &cmdline,
  const transition_systemt &transition_system,
  const std::optional<verilog_injectiont> &injection,
  const verilog_instance_ordert *order,
  message_handlert &message_handler)
{
  if(cmdline.isset('p'))
    return ebmc_propertiest::from_command_line(
      cmdline, transition_system, message_handler);

  auto result = ebmc_propertiest::from_transition_system(
    transition_system, message_handler);

  if(injection.has_value())
  {
    std::map<irep_idt, std::size_t> owner;
    for(std::size_t i = 0; i < injection->properties.size(); i++)
      owner[injection->properties[i].name] = injection->owners[i];

    ebmc_propertiest::propertiest resident, injected;
    for(auto &p : result.properties)
    {
      const bool added = owner.count(p.identifier) != 0;
      p.pinned_assumption = added && p.is_assumed();
      (added ? injected : resident).push_back(p);
    }

    ebmc_propertiest::propertiest merged;
    auto next = injected.begin();
    for(auto &p : resident)
    {
      auto key = order->owner(p.identifier);
      while(next != injected.end() && owner[next->identifier] < key)
        merged.push_back(*next++);
      merged.push_back(p);
    }
    merged.insert(merged.end(), next, injected.end());

    std::size_t number = 0;
    for(auto &p : merged)
      p.number = number++;
    result.properties = std::move(merged);
  }

  result.select_property(cmdline, message_handler);
  return result;
}

/// the result of a property; moves its witness trace
resident_propertyt
result_of(ebmc_propertiest::propertyt &p, const cmdlinet &cmdline)
{
  resident_propertyt result;
  result.identifier = p.identifier;
  result.name = p.name;
  result.status = p.status;
  result.reason = p.failure_reason;
  result.certificate = p.witness_certificate;
  if(
    p.is_proved_with_bound() ||
    p.status == ebmc_propertiest::propertyt::statust::REFUTED_WITH_BOUND)
    result.bound = p.bound;
  if(p.has_witness_trace())
  {
    const auto &trace = p.witness_trace.value();
    result.failing_frame = trace.get_min_failing_timeframe();
    result.loop_start = trace.loop_start;
    // as report_results names the file
    if(cmdline.isset("vcd"))
      result.witness_path =
        cmdline.get_value("vcd") + '.' + id2string(p.name) +
        (p.is_refuted() ||
             p.status ==
               ebmc_propertiest::propertyt::statust::REFUTED_WITH_BOUND
           ? "_counterexample.vcd"
           : "_witness.vcd");
  }
  result.witness_trace = std::move(p.witness_trace);
  return result;
}
} // namespace

resident_sessiont::resident_sessiont(std::unique_ptr<designt> _design)
  : design(std::move(_design))
{
}

resident_sessiont::~resident_sessiont() = default;

bool resident_sessiont::poisoned() const
{
  return is_poisoned;
}

irep_idt resident_sessiont::top() const
{
  return design->lazy ? design->lazy->top()
                      : design->transition_system.main_symbol->name;
}

std::variant<std::unique_ptr<resident_sessiont>, resident_errort>
resident_sessiont::open(
  const resident_open_optionst &options,
  message_handlert &caller_message_handler,
  const std::string &frontend)
try
{
  error_recordert recorder{caller_message_handler};
  // EBMC may cast its message handler to ui_message_handlert
  ui_message_handlert message_handler{recorder};
  messaget log{message_handler};
  try
  {
    if(options.files.empty())
      return bad_request("no input file given");

    auto new_design = std::make_unique<designt>();
    new_design->arguments = arguments(options);
    if(frontend != "ebmc")
    {
      new_design->frontend = find_typed_frontend(frontend);
      if(new_design->frontend == nullptr)
        return bad_request(frontend_selector_error());
      add(new_design->arguments, "--frontend", frontend);
    }
    new_design->live = options.live;
    auto cmdline = parse(new_design->arguments);

    if(cmdline.isset("four-state"))
      return bad_request("--four-state is unavailable in resident sessions");

    bool all_verilog = true;
    for(auto &file : options.files)
    {
      const auto dot = file.rfind('.');
      const auto ext = dot == std::string::npos ? "" : file.substr(dot);
      if(!file.empty() && file[0] == '+')
        return bad_request("unsupported input " + file);
      all_verilog = all_verilog && (ext == ".v" || ext == ".sv");
    }

    if(
      (cmdline.isset("slang-clock-mode") ||
       cmdline.isset("slang-multi-clock")) &&
      (!all_verilog || !cmdline.isset("frontend")))
      return bad_request(
        "clock mode requires Verilog input and a Slang frontend");

    if(config.set(cmdline))
      return bad_request("invalid configuration options");

    if(
      !all_verilog &&
      (options.undriven_reporter || !options.undriven_overrides.empty()))
    {
      return bad_request("undriven options need Verilog input");
    }

    if(
      options.undriven.has_value() && *options.undriven != "seq" &&
      *options.undriven != "const")
    {
      throw ebmc_errort{}.with_exit_code(2)
        << "--undriven expects const or seq";
    }

    if(options.lazy_elaboration)
    {
      if(!all_verilog || !new_design->frontend)
        return bad_request("lazy elaboration needs a typed Verilog frontend");
      if(options.prepare || options.undriven_reporter ||
         !options.undriven_overrides.empty() || options.slang_multi_clock ||
         options.slang_clock_mode == resident_open_optionst::clock_modet::multi)
        return bad_request("lazy elaboration needs an unprepared cycle model");
      new_design->lazy =
        new_design->frontend->open_lazy(cmdline, message_handler);
      if(!new_design->lazy)
        return bad_request("frontend does not support lazy elaboration");
      // Each request has a different relation, so solver frames cannot persist.
      new_design->live = false;
      return std::unique_ptr<resident_sessiont>(
        new resident_sessiont(std::move(new_design)));
    }
    std::optional<transition_systemt> transition_system;
    if(all_verilog)
    {
      verilog_ebmc_languaget language{cmdline, message_handler};
      language.elaboration = &new_design->elaboration;
      if(new_design->frontend != nullptr)
        language.typed_frontend =
          [&new_design](const cmdlinet &cmd, message_handlert &handler)
        {
          return new_design->frontend->elaborate(
            cmd, handler, &new_design->session);
        };
      verilog_undriven_reportert reporter;
      if(options.undriven_reporter)
        reporter = [&options](const std::vector<verilog_undriven_nett> &nets)
        { call_back(options.undriven_reporter, nets); };
      transition_system =
        language.transition_system(reporter, options.undriven_overrides);
    }
    else
      transition_system =
        ebmc_languagest{cmdline, message_handler}.transition_system();

    if(!transition_system.has_value())
      return bad_request("the options produce no model");

    new_design->transition_system = std::move(*transition_system);
    new_design->transition_system.main_symbol =
      &new_design->transition_system.symbol_table.lookup_ref(
        new_design->transition_system.main_symbol->name);
    if(
      new_design->elaboration && new_design->elaboration->semantics.multi_clock)
    {
      // The bound and trace options arrive with the later check request.
      cmdline.set("slang-multi-clock");
      check_verilog_semantics_options(cmdline, true);
      if(!options.slang_multi_clock)
        new_design->arguments.emplace_back("--slang-multi-clock");
    }
    if(options.prepare)
      call_back(options.prepare, new_design->transition_system);
    if(new_design->elaboration.has_value())
      new_design->order.emplace(*new_design->elaboration);

    return std::unique_ptr<resident_sessiont>(
      new resident_sessiont(std::move(new_design)));
  }
  catch(const resident_errort &error)
  {
    return error;
  }
  catch(const ebmc_errort &e)
  {
    log.error() << e.what() << messaget::eom;
    return errort{
      kindt::EBMC_ERROR,
      recorder.message_of(e.what()),
      e.exit_code().value_or(6)};
  }
  catch(const cprover_exception_baset &e)
  {
    log.error() << e.what() << messaget::eom;
    return errort{kindt::EBMC_ERROR, e.what(), CPROVER_EXIT_EXCEPTION};
  }
}
catch(const callback_exceptiont &e)
{
  std::rethrow_exception(e.exception);
}
// covers every allocation of the call
catch(const std::bad_alloc &)
{
  return out_of_memory();
}

std::variant<resident_modelt, resident_errort> resident_sessiont::model(
  const resident_check_requestt &request,
  message_handlert &message_handler)
{
  std::optional<resident_modelt> model;
  auto result = check(request, message_handler, &model);
  if(auto error = std::get_if<resident_errort>(&result))
    return std::move(*error);
  return std::move(*model);
}

std::variant<resident_check_resultt, resident_errort> resident_sessiont::check(
  const resident_check_requestt &request,
  message_handlert &caller_message_handler,
  std::optional<resident_modelt> *model)
try
{
  error_recordert recorder{caller_message_handler};
  // EBMC may cast its message handler to ui_message_handlert
  ui_message_handlert message_handler{recorder};
  typed_frontend_queryt query;
  if(design->lazy)
  {
    if(model && request.lowering)
      query = *request.lowering;
    else
    {
      using engine = resident_check_requestt::enginet;
      query.full = model || request.expression || request.properties.empty() ||
                   (!request.coi && !request.coi_seed) ||
                   (request.engine != engine::IC3 &&
                    request.engine != engine::NEW_IC3 &&
                    request.engine != engine::K_INDUCTION);
      query.properties = request.properties;
      query.cuts = request.cutpoints;
      query.cli_cuts = !request.cutpoints.empty();
      query.defer_assumptions = request.lazy_assumptions;
    }
    for(const auto &item : request.inject)
      query.inject.push_back({item.module, item.item});
  }
  auto result = [&]() -> std::variant<resident_check_resultt, resident_errort>
  {
    for(;;)
    {
      try
      {
        return run_check(request, message_handler, model, query);
      }
      catch(const expand_conet &more)
      {
        if(!design->lazy || query.full)
          return bad_request("unexpected request to expand an exact model");
        query.refine(more, message_handler);
      }
    }
  }();
  const auto state = is_poisoned ? resident_worker_statet::POISONED
                                 : resident_worker_statet::CLEAN;
  if(auto error = std::get_if<resident_errort>(&result))
  {
    error->message = recorder.message_of(error->message);
    error->state = state;
  }
  else
    std::get<resident_check_resultt>(result).state = state;
  return result;
}
// covers every allocation of the call
catch(const std::bad_alloc &)
{
  is_poisoned = true;
  return out_of_memory();
}

std::variant<resident_check_resultt, resident_errort>
resident_sessiont::run_check(
  const resident_check_requestt &request,
  message_handlert &message_handler,
  std::optional<resident_modelt> *model,
  typed_frontend_queryt &query)
{
  if(is_poisoned)
    return errort{kindt::POISONED, "an earlier check failed; reopen", {}};
  if(model != nullptr && request.deadline.has_value())
    return bad_request("deadline_ms is for checks only");

  const auto start = std::chrono::steady_clock::now();
  // honored by the solver calls of live BMC only
  if(request.deadline.has_value())
  {
    if(request.deadline->count() <= 0)
      return bad_request("deadline_ms must be positive");
    if(!design->live)
      return bad_request("deadline_ms needs the live encoding");
    if(
      request.engine != resident_check_requestt::enginet::BMC ||
      !request.bound.has_value() ||
      (request.solver.has_value() && *request.solver != "minisat" &&
       *request.solver != "yices"))
    {
      return bad_request("deadline_ms needs BMC with MiniSAT or Yices");
    }
  }

  messaget log{message_handler};
  try
  {
    // exactly the command line `ebmc <open options> <check options>`
    auto all_arguments = design->arguments;
    const auto check_arguments = arguments(request);
    all_arguments.insert(
      all_arguments.end(), check_arguments.begin(), check_arguments.end());
    auto cmdline = parse(all_arguments);
    // the expression is a value, never argument text (e.g., -p -1)
    if(request.expression.has_value())
      cmdline.set('p', *request.expression);

    if(cmdline.isset("slang-multi-clock"))
      check_verilog_semantics_options(cmdline, model != nullptr);
    if(!request.cutpoints.empty() && !design->lazy)
      return bad_request("per-request cutpoints need lazy elaboration");
    const ebmc_propertiest *cached = nullptr;
    auto transition_system = [&]
    {
      if(!design->lazy)
        return copy_model(design->transition_system);

      verilog_ebmc_languaget language{cmdline, message_handler};
      const bool inject = !request.inject.empty();
      design->order.reset();
      design->elaboration.reset();
      design->session.reset();
      if(inject)
        language.elaboration = &design->elaboration;

      auto roots = query;
      auto &cache = design->projections;
      bool reusable = false;
      if(!inject && !request.expression && query.inject.empty() && !query.full &&
         !query.predicate_only &&
         (query.cli_cuts ? request.cutpoints == query.cuts
                         : request.cutpoints.empty()) &&
         query.required.empty() && query.properties.size() == 1)
      {
        auto group = design->lazy->property_group(query.properties.front());
        if(!group.empty())
        {
          reusable = true;
          roots.properties = std::move(group);
          for(auto it = cache.begin(); it != cache.end(); ++it)
          {
            const auto &key = it->roots;
            if(it->engine == request.engine &&
               key.properties == roots.properties && key.cuts == roots.cuts &&
               key.cli_cuts == roots.cli_cuts &&
               key.defer_assumptions == roots.defer_assumptions)
            {
              cache.splice(cache.begin(), cache, it);
              log.status() << "Reusing resident cone" << messaget::eom;
              query.defer_assumptions = it->model.deferred_assumptions;
              cached = &it->predicates;
              return copy_model(it->model);
            }
          }
        }
      }
      language.typed_frontend = [&](const cmdlinet &, message_handlert &handler)
      {
        if(roots.properties != query.properties)
        {
          try
          {
            return design->lazy->lower(roots, handler, nullptr);
          }
          catch(const ebmc_errort &)
          {
            // A sibling outside the supported fragment must never prevent
            // lowering the requested assertion on its own.
            reusable = false;
          }
        }
        return design->lazy->lower(
          query, handler, inject ? &design->session : nullptr);
      };
      auto system = language.transition_system();
      if(!system)
        throw bad_request("the options produce no model");
      if(system->slot_trace)
      {
        cmdline.set("slang-multi-clock");
        check_verilog_semantics_options(cmdline, model != nullptr);
      }
      if(design->elaboration)
        design->order.emplace(*design->elaboration);
      // Two recent small cones per session. Exact fallbacks and large
      // projections are one-shot, even when requested repeatedly.
      if(reusable && system->abstract_model &&
         system->symbol_table.symbols.size() <= 16384)
      {
        if(cache.size() == 2)
          cache.pop_back();
        cache.push_front(
          {std::move(roots),
           request.engine,
           copy_model(*system),
           ebmc_propertiest::from_transition_system(*system, message_handler)});
        cached = &cache.front().predicates;
      }
      query.defer_assumptions = system->deferred_assumptions;
      return std::move(*system);
    }();

    std::optional<verilog_injectiont> injection;
    if(!request.inject.empty())
    {
      if(!design->elaboration.has_value())
        return bad_request("inject needs a single-top Verilog design");
      const auto semantics = design->elaboration->semantics;
      if(semantics.multi_clock || semantics.four_state)
        return bad_request(
          "inject does not support alternate Verilog semantics");
      std::vector<verilog_injected_itemt> items;
      for(auto &item : request.inject)
        items.push_back({item.module, item.item});
      if(design->frontend != nullptr)
        injection = design->frontend->inject(
          *design->elaboration,
          *design->order,
          items,
          design->session.get(),
          message_handler);
      else
        injection = verilog_inject_properties(
          *design->elaboration, *design->order, items, message_handler);
      verilog_inject_monitor(injection->monitor, transition_system);
      for(auto &symbol : injection->properties)
        if(transition_system.symbol_table.add(symbol))
          throw ebmc_errort{}.with_exit_code(2)
            << "property identifier `" << symbol.base_name << "' already used";
        else if(disable_iff_reads_register(transition_system, symbol.value))
          throw verilog_injection_unsupportedt{
            "the disable condition reads a register"};
    }

    ebmc_propertiest selected;
    if(cached)
    {
      // A disabled sibling can still introduce history during instrument_past.
      // Copy just this assertion and the full set of lowered assumptions.
      for(const auto &p : cached->properties)
        if(p.is_assumption() || p.name == query.properties.front())
        {
          selected.properties.push_back(p);
          selected.properties.back().number = selected.properties.size() - 1;
        }
      selected.select_property(cmdline, message_handler);
    }
    else
      selected = properties(
        cmdline,
        transition_system,
        injection,
        design->order.has_value() ? &*design->order : nullptr,
        message_handler);

    if(model != nullptr)
    {
      model->emplace(
        resident_modelt{std::move(transition_system), std::move(selected)});
      return resident_check_resultt{};
    }

    if(cmdline.isset("buechi"))
      instrument_buechi(
        transition_system, selected, ic3_requested(cmdline), message_handler);

    // every check of a session runs in its scope; off mode uses no cache
    auto &resident = design->resident;
    {
      resident.live = design->live;
      resident.cmdline = &cmdline;
      resident.phase = "bmc";
      resident.injected_properties.clear();
      if(injection.has_value())
        for(auto &symbol : injection->properties)
          resident.injected_properties.insert(symbol.name);
      resident.deadline.reset();
      if(request.deadline.has_value())
        resident.deadline = start + *request.deadline;
      resident.scope_failed = false;
      resident.expired = false;
    }
    std::optional<resident_encoding_scopet> resident_scope;
    resident_scope.emplace(resident);

    auto result =
      property_checker(cmdline, transition_system, selected, message_handler);
    resident_scope.reset();

    // The deadline bounds solving and certification; results reached
    // after it were not published. A timeout discards the live context.
    if(
      resident.expired ||
      (result.status !=
         property_checker_resultt::statust::VERIFICATION_RESULT &&
       resident.deadline.has_value() &&
       std::chrono::steady_clock::now() >= *resident.deadline))
    {
      resident.discard_primary();
      return errort{kindt::TIMEOUT, "the deadline passed", {}};
    }
    if(design->live && resident.scope_failed)
      return errort{
        kindt::ENGINE_ERROR, "the live solver did not close the query", {}};

    if(result.status == property_checker_resultt::statust::ERROR)
      return errort{
        kindt::ENGINE_ERROR,
        "the property checker reported an error",
        result.exit_code()};

    resident_check_resultt check_result;
    check_result.exit_code = result.exit_code();
    if(result.status == property_checker_resultt::statust::VERIFICATION_RESULT)
    {
      for(auto &p : result.properties)
        if(!p.is_disabled())
          check_result.properties.push_back(result_of(p, cmdline));
    }
    check_result.symbol_table = std::move(transition_system.symbol_table);
    return check_result;
  }
  catch(const resident_errort &error)
  {
    return error;
  }
  catch(const verilog_injection_unsupportedt &e)
  {
    log.error() << "unsupported injection: " << e.reason << messaget::eom;
    return bad_request("unsupported injection: " + e.reason);
  }
  catch(const ebmc_errort &e)
  {
    if(!e.what().empty())
    {
      if(e.location().is_not_nil())
        log.error().source_location = e.location();
      log.error() << "error: " << messaget::red << e.what() << messaget::reset
                  << messaget::eom;
    }
    return errort{
      kindt::EBMC_ERROR,
      e.what(),
      e.exit_code().value_or(CPROVER_EXIT_EXCEPTION)};
  }
  catch(const invalid_command_line_argument_exceptiont &e)
  {
    log.error() << e.what() << messaget::eom;
    return errort{kindt::EBMC_ERROR, e.what(), CPROVER_EXIT_USAGE_ERROR};
  }
  catch(const cprover_exception_baset &e)
  {
    log.error() << e.what() << messaget::eom;
    return errort{kindt::EBMC_ERROR, e.what(), CPROVER_EXIT_EXCEPTION};
  }
  catch(const std::bad_alloc &)
  {
    throw; // for check()
  }
  catch(const std::exception &e)
  {
    // the state after an unexpected exception is not trusted
    log.error() << e.what() << messaget::eom;
    is_poisoned = true;
    return errort{kindt::ENGINE_ERROR, e.what(), CPROVER_EXIT_EXCEPTION};
  }
  catch(const invariant_failedt &e)
  {
    log.error() << e.what() << messaget::eom;
    is_poisoned = true;
    return errort{kindt::ENGINE_ERROR, e.what(), CPROVER_EXIT_EXCEPTION};
  }
}
