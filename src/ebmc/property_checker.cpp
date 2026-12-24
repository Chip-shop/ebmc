/*******************************************************************\

Module: EBMC Property Checker

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "property_checker.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/output_file.h>
#include <util/string2int.h>

#include <new-ic3/new_ic3_engine.h>
#include <solvers/flattening/boolbv.h>
#include <trans-netlist/trans_trace_netlist.h>
#include <trans-netlist/unwind_netlist.h>
#include <trans-word-level/instantiate_word_level.h>
#include <trans-word-level/lasso.h>
#include <verilog/typed_frontend.h>
#include <verilog/verilog_frontend_attrs.h>

#include "bdd_engine.h"
#include "bmc.h"
#include "dimacs_writer.h"
#include "ebmc_error.h"
#include "ebmc_solver_factory.h"
#include "engine_heuristic.h"
#include "hwmcc_witness.h"
#include "ic3_engine.h"
#include "instrument_buechi.h"
#include "instrument_past.h"
#include "k_induction.h"
#include "netlist.h"
#include "report_results.h"
#include "resident_encoding.h"
#include "witness_lasso.h"

#include <charconv>
#include <chrono>
#include <iostream>
#include <limits>
#include <set>

void check_verilog_semantics_options(const cmdlinet &cmdline, bool inspection)
{
  const bool multi_clock = cmdline.isset("slang-multi-clock");
  const bool four_state = cmdline.isset("four-state");
  if(!multi_clock && !four_state)
    return;
  const auto mode = four_state ? "four-state" : "slang-multi-clock";
  if(typed_frontends().empty())
    throw ebmc_errort{}.with_exit_code(2)
      << "--" << mode << " requires a build with Slang";
  // Fail closed before engine dispatch or output creation.
  static const std::set<std::string> allowed{
    "slang-multi-clock",
    "slang-clock-mode",
    "slang-check-qualifiers",
    "four-state",
    "frontend",
    "bound",
    "module",
    "top",
    "systemverilog",
    "define",
    "incdir",
    "verbosity",
    "property",
    "trace",
    "numbered-trace",
    "waveform",
    "vcd",
    "json-result",
    "xml-ui",
    "show-rtl",
    "show-trans",
    "show-properties",
    "show-symbol-table",
    "show-module-hierarchy",
    "json-properties",
    "show-formula"};
  static const std::set<std::string> solvers{
    "minisat",
    "cadical",
    "ipasir",
    "yices",
    "bitwuzla",
    "boolector",
    "cvc5",
    "mathsat",
    "z3"};
  bool selected = false;
  for(const auto &option : cmdline.option_names())
  {
    if(solvers.count(option) && !(four_state && option == "ipasir"))
    {
      if(selected)
        throw ebmc_errort{}.with_exit_code(2)
          << "--" << mode << " requires a single solver";
      selected = true;
    }
    else if(!allowed.count(option))
      throw ebmc_errort{}.with_exit_code(2)
        << "--" << mode << " does not support --" << option;
  }
  if(!cmdline.get_values(mode).empty())
    throw ebmc_errort{}.with_exit_code(2)
      << "--" << mode << " takes no argument";
  if(cmdline.isset('p') || cmdline.isset('l') || cmdline.isset('y'))
    throw ebmc_errort{}.with_exit_code(2)
      << "--" << mode << " does not support -p, -l or -y";
  if(cmdline.isset("bound"))
  {
    const auto arg = cmdline.get_value("bound");
    unsigned depth;
    const auto parsed =
      std::from_chars(arg.data(), arg.data() + arg.size(), depth);
    if(
      cmdline.get_values("bound").size() != 1 || parsed.ec != std::errc{} ||
      parsed.ptr != arg.data() + arg.size())
      throw ebmc_errort{}.with_exit_code(2) << "expected one valid --bound N";
  }
  else if(
    !inspection && !cmdline.isset("show-rtl") && !cmdline.isset("show-trans") &&
    !cmdline.isset("show-properties") && !cmdline.isset("show-symbol-table") &&
    !cmdline.isset("show-module-hierarchy") &&
    !cmdline.isset("json-properties"))
    throw ebmc_errort{}.with_exit_code(2)
      << "--" << mode << " requires an explicit --bound N";
}

/// A formula written for an external solver must not silently drop a
/// property or an assumption whose abort cannot be encoded exactly.
static void reject_inexact_aborts(const ebmc_propertiest &properties)
{
  for(const auto &property : properties.properties)
    if(!property.is_disabled() && !bmc_exact_aborts(property.normalized_expr))
      throw ebmc_errort() << property.name
                          << ": abort operand completion is not supported";
}

property_checker_resultt word_level_bmc(
  const cmdlinet &cmdline,
  const transition_systemt &transition_system,
  const ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  auto solver_factory = ebmc_solver_factory(cmdline);

  bool convert_only = cmdline.isset("smt2") || cmdline.isset("outfile") ||
                      cmdline.isset("show-formula");

  try
  {
    if(cmdline.isset("max-bound"))
    {
      if(convert_only)
        throw ebmc_errort() << "please set a specific bound";

      const std::size_t max_bound =
        unsafe_string2size_t(cmdline.get_value("max-bound"));

      for(std::size_t bound = 1; bound <= max_bound; bound++)
      {
        messaget message{message_handler};
        message.status() << "Doing BMC with bound " << bound << messaget::eom;

#if 0
        const namespacet ns(transition_system.symbol_table);
        CHECK_RETURN(trans_expr.has_value());
        word_level_unwind_optionst unwind_options;
        unwind_options.add_initial_state = true;
        ::unwind(
          *trans_expr, *message_handler, solver, bound + 1, ns, unwind_options);
        result=finish_word_level_bmc(solver);
#endif
      }

      return property_checker_resultt{properties};
    }
    else
    {
      std::size_t bound;

      if(cmdline.isset("bound"))
      {
        bound = unsafe_string2unsigned(cmdline.get_value("bound"));
      }
      else
      {
        messaget message{message_handler};
        message.warning() << "using default bound 1" << messaget::eom;
        bound = 1;
      }

      if(!convert_only)
        if(properties.properties.empty())
          throw "no properties";

      bool bmc_with_assumptions = cmdline.isset("bmc-with-assumptions");
      bool cone_of_influence = cmdline.isset("coi");

      auto result = bmc(
        bound,
        convert_only,
        bmc_with_assumptions,
        cone_of_influence,
        transition_system,
        properties,
        solver_factory,
        message_handler);

      if(convert_only)
        return property_checker_resultt::success();

      return result;
    }
  }

  catch(const char *e)
  {
    messaget message{message_handler};
    message.error() << e << messaget::eom;
    return property_checker_resultt::error();
  }

  catch(const std::string &e)
  {
    messaget message{message_handler};
    message.error() << e << messaget::eom;
    return property_checker_resultt::error();
  }

  catch(int)
  {
    return property_checker_resultt::error();
  }
}

static std::size_t obligation_bit_width(const typet &type)
{
  if(type.id() == ID_bool)
    return 1;
  if(type.id() == ID_unsignedbv || type.id() == ID_signedbv)
    return to_bitvector_type(type).get_width();
  return 0;
}

static bool supported_obligation_extractbit(const extractbit_exprt &extract)
{
  const auto width = obligation_bit_width(extract.src().type());
  if(extract.type().id() != ID_bool || width == 0)
    return false;

  // The existing bit-blaster supplies an unconstrained bit for an
  // out-of-range select. Require the entire index domain to be in range.
  const auto &index = extract.index();
  if(index.is_constant())
  {
    const auto value = numeric_cast<mp_integer>(index);
    return value && *value >= 0 && *value < width;
  }

  if(index.type().id() != ID_bool && index.type().id() != ID_unsignedbv)
    return false;
  const auto index_width = obligation_bit_width(index.type());
  return index_width != 0 &&
         index_width < std::numeric_limits<std::size_t>::digits &&
         (std::size_t{1} << index_width) <= width;
}

// Translate finite Boolean/bit-vector obligations against the actual AIG
// timeframe map. Do not let the bit-blaster invent independent inputs.
static std::optional<bvt> bounded_netlist_obligations(
  const ebmc_propertiest::propertyt &property,
  const var_mapt &variables,
  const bmc_mapt &frames,
  std::size_t bound,
  const namespacet &ns,
  cnft &solver,
  message_handlert &messages)
{
  if(!bmc_supports_property(property.normalized_expr))
    return {};
  auto obligations = ::property(
    property.normalized_expr, !property.is_exists_path(), messages, bound + 1);
  if(uses_lasso_symbol(obligations))
    return {};

  std::map<irep_idt, std::pair<const var_mapt::vart *, std::size_t>> bindings;
  property.normalized_expr.visit_pre(
    [&](const exprt &sub)
    {
      if(sub.id() != ID_symbol)
        return;
      auto found = variables.map.find(sub.get(ID_identifier));
      if(found != variables.map.end())
        for(std::size_t t = 0; t <= bound; ++t)
          bindings.emplace(
            timeframe_identifier(t, found->first),
            std::make_pair(&found->second, t));
    });

  boolbvt bv{ns, solver, messages};
  std::set<irep_idt> bound_ids;
  bool supported = true;
  for(const auto &obligation : obligations)
    obligation.visit_pre(
      [&](const exprt &sub)
      {
        const auto id = sub.id();
        const auto type = sub.type().id();
        if(id == ID_symbol)
        {
          auto binding = bindings.find(sub.get(ID_identifier));
          if(
            binding == bindings.end() ||
            (type != ID_bool && type != ID_unsignedbv && type != ID_signedbv))
          {
            supported = false;
            return;
          }
          if(!bound_ids.insert(binding->first).second)
            return;
          const auto &[var, t] = binding->second;
          const bvt bits =
            type == ID_bool ? bvt{bv.convert(sub)} : bv.convert_bv(sub);
          if(bits.size() != var->bits.size())
          {
            supported = false;
            return;
          }
          for(std::size_t i = 0; i < bits.size(); ++i)
            solver.set_equal(bits[i], frames.get(t, var->bits[i]));
        }
        else if(id == ID_reduction_and)
          supported &=
            type == ID_bool &&
            obligation_bit_width(to_unary_expr(sub).op().type()) != 0;
        else if(id == ID_extractbit)
          supported &= supported_obligation_extractbit(to_extractbit_expr(sub));
        else if(
          id != ID_constant && id != ID_and && id != ID_or && id != ID_not &&
          id != ID_implies && id != ID_equal && id != ID_notequal &&
          id != ID_if && id != ID_typecast && id != ID_lt && id != ID_le &&
          id != ID_gt && id != ID_ge)
          supported = false;
      });
  if(!supported)
    return {};
  bvt literals;
  for(const auto &obligation : obligations)
    literals.push_back(bv.convert(obligation));
  return literals;
}

bool compile_bounded_netlist_property(
  const cmdlinet &cmdline,
  ebmc_propertiest::propertyt &p,
  const netlistt &netlist,
  const bmc_mapt &frames,
  std::size_t bound,
  const namespacet &ns,
  cnft &solver,
  message_handlert &messages)
{
  if(bound >= frames.get_no_timeframes())
    throw ebmc_errort{} << "property depth exceeds the netlist unwinding";
  if(p.is_disabled() || p.is_failure() || p.is_unsupported())
    return false;
  if(!bmc_exact_aborts(p.normalized_expr))
  {
    p.unsupported("abort operand completion is not supported");
    return false;
  }
  std::optional<bvt> literals;
  if(netlist_bmc_supports_property(p.normalized_expr))
  {
    const auto found = netlist.properties.find(p.identifier);
    if(found != netlist.properties.end() && found->second)
    {
      literals = unwind_property(*found->second, frames);
      literals->resize(bound + 1);
    }
  }
  else if(
    !cmdline.isset("dimacs") &&
    (p.is_assumed() || !cmdline.isset("finite-prefix")))
    literals = bounded_netlist_obligations(
      p, netlist.var_map, frames, bound, ns, solver, messages);
  if(!literals)
  {
    if(p.is_assumed())
      p.unsupported("assumption not supported by netlist BMC engine");
    else
      p.failure("property not supported by netlist BMC engine");
    return false;
  }
  p.timeframe_literals = std::move(*literals);
  for(auto l : p.timeframe_literals)
    if(p.is_assumed())
      solver.l_set_to_true(l);
    else
      solver.set_frozen(l);
  return true;
}

void solve_bounded_netlist_property(
  const cmdlinet &cmdline,
  ebmc_propertiest::propertyt &property,
  const bmc_mapt &bmc_map,
  std::size_t bound,
  const namespacet &ns,
  propt &solver,
  message_handlert &messages,
  bool record_trace)
{
  if(
    property.is_disabled() || property.is_assumed() ||
    property.is_assumption() || property.is_unsupported() ||
    property.is_failure())
    return;
  if(
    bound >= bmc_map.get_no_timeframes() ||
    property.timeframe_literals.size() != bound + 1)
    throw ebmc_errort{} << "property literals do not match the requested depth";
  messaget message{messages};
  literalt property_literal = !solver.land(property.timeframe_literals);

  bvt assumptions;
  assumptions.push_back(property_literal);

  propt::resultt prop_result = solver.prop_solve(assumptions);

  switch(prop_result)
  {
  case propt::resultt::P_SATISFIABLE:
  {
    if(!cmdline.isset("finite-prefix") && property.is_exists_path())
      property.proved();
    else
      property.refuted();
    message.result() << "SAT: counterexample found" << messaget::eom;

    if(record_trace)
      property.witness_trace =
        compute_trans_trace(property.timeframe_literals, bmc_map, solver, ns);
  }
  break;

  case propt::resultt::P_UNSATISFIABLE:
    message.result() << "UNSAT: No counterexample found within bound"
                     << messaget::eom;
    if(!cmdline.isset("finite-prefix") && property.is_exists_path())
      property.refuted_with_bound(bound);
    else
      property.proved_with_bound(bound);
    break;

  case propt::resultt::P_ERROR:
    message.error() << "Error from decision procedure" << messaget::eom;
    property.failure("netlist BMC solver error");
    return;

  default:
    message.error() << "Unexpected result from decision procedure"
                    << messaget::eom;
    property.failure("netlist BMC solver error");
    return;
  }
}

property_checker_resultt finish_bit_level_bmc(
  std::size_t bound,
  const cmdlinet &cmdline,
  const bmc_mapt &bmc_map,
  propt &solver,
  const transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  auto sat_start_time = std::chrono::steady_clock::now();

  messaget message{message_handler};
  message.status() << "Solving with " << solver.solver_text() << messaget::eom;

  for(auto &property : properties.properties)
  {
    if(property.is_disabled())
      continue;

    if(property.is_failure())
      continue;

    if(property.is_unsupported())
      continue;

    if(property.is_assumed())
      continue;

    message.status() << "Checking " << property.name << messaget::eom;

    solve_bounded_netlist_property(cmdline,property,bmc_map,bound,
      namespacet{transition_system.symbol_table},solver,message_handler);
    if(property.is_failure())
      return property_checker_resultt::error();
  }

  auto sat_stop_time = std::chrono::steady_clock::now();

  message.statistics()
    << "Solver time: "
    << std::chrono::duration<double>(sat_stop_time - sat_start_time).count()
    << messaget::eom;

  return property_checker_resultt{properties};
}

property_checker_resultt bit_level_bmc(
  cnft &solver,
  bool convert_only,
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  messaget message{message_handler};

  std::size_t bound;

  if(cmdline.isset("bound"))
  {
    bound = unsafe_string2unsigned(cmdline.get_value("bound"));
  }
  else
  {
    message.warning() << "using default bound 1" << messaget::eom;
    bound = 1;
  }

  try
  {
    if(!convert_only)
      if(properties.properties.empty())
        throw "no properties";

    // make net-list
    message.status() << "Generating Netlist" << messaget::eom;

    auto netlist =
      make_netlist(transition_system, properties, cmdline, message_handler);

    message.statistics() << "Latches: " << netlist.var_map.latches.size()
                         << ", nodes: " << netlist.number_of_nodes()
                         << messaget::eom;

    messaget message{message_handler};
    message.status() << "Unwinding Netlist" << messaget::eom;

    const auto bmc_map = bmc_mapt{netlist, bound + 1, solver};

    ::unwind(netlist, bmc_map, message, solver);

    const namespacet ns(transition_system.symbol_table);

    // convert the properties
    bool assumption_unsupported = false;

    for(auto &property : properties.properties)
    {
      if(property.is_disabled())
        continue;

      if(!compile_bounded_netlist_property(cmdline, property, netlist, bmc_map,
            bound, ns, solver, message_handler) && property.is_assumption())
        assumption_unsupported = true;
    }

    if(convert_only)
      return property_checker_resultt::success();
    else
    {
      auto result = finish_bit_level_bmc(
        bound, cmdline, bmc_map, solver, transition_system, properties, message_handler);

      // Any refuted property is really inconclusive if there are unsupported
      // assumptions, as the assumption might have proven the property.
      if(
        assumption_unsupported &&
        result.status == property_checker_resultt::statust::VERIFICATION_RESULT)
      {
        for(auto &property : result.properties)
          if(property.is_refuted() || (!cmdline.isset("finite-prefix") &&
              property.is_exists_path() && property.is_proved()))
          {
            property.inconclusive();
            // the trace may violate the assumption
            property.witness_trace.reset();
          }
      }

      return result;
    }
  }

  catch(const char *e)
  {
    messaget message{message_handler};
    message.error() << e << messaget::eom;
    return property_checker_resultt::error();
  }

  catch(const std::string &e)
  {
    messaget message{message_handler};
    message.error() << e << messaget::eom;
    return property_checker_resultt::error();
  }

  catch(int)
  {
    return property_checker_resultt::error();
  }
}

property_checker_resultt bit_level_bmc(
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  if(cmdline.isset("dimacs"))
  {
    if(cmdline.isset("outfile"))
    {
      auto outfile = output_filet{cmdline.get_value("outfile")};

      messaget message{message_handler};
      message.status() << "Writing DIMACS CNF to `" << outfile.name() << "'"
                       << messaget::eom;

      dimacs_cnf_writert dimacs_cnf_writer{outfile.stream(), message_handler};

      return bit_level_bmc(
        dimacs_cnf_writer,
        true,
        cmdline,
        transition_system,
        properties,
        message_handler);
    }
    else
    {
      dimacs_cnf_writert dimacs_cnf_writer{std::cout, message_handler};

      return bit_level_bmc(
        dimacs_cnf_writer,
        true,
        cmdline,
        transition_system,
        properties,
        message_handler);
    }
  }
  else
  {
    if(cmdline.isset("outfile"))
      throw ebmc_errort()
        << "Cannot write to outfile without file format option";

    auto satcheck = make_ebmc_sat_solver(cmdline, message_handler);

    messaget message{message_handler};
    message.status() << "Using " << satcheck->solver_text() << messaget::eom;

    return bit_level_bmc(
      *satcheck,
      false,
      cmdline,
      transition_system,
      properties,
      message_handler);
  }
}

property_checker_resultt property_checker(
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  return property_checker(
    cmdline, transition_system, properties, message_handler, {});
}

void check_coi_seed_options(
  const cmdlinet &cmdline,
  const transition_systemt *transition_system)
{
  // the engine that property_checker selects, in its order
  const bool bit_level = cmdline.isset("bdd") || cmdline.isset("show-bdds") ||
                         cmdline.isset("aig") || cmdline.isset("dimacs");
  const bool k_induction = !bit_level && cmdline.isset("k-induction");
  const bool new_ic3 = !bit_level && !k_induction && !cmdline.isset("ic3") &&
                       cmdline.isset("new-ic3");

  if(
    cmdline.isset("coi-cert-dir") &&
    (!new_ic3 || (!cmdline.isset("coi") && !cmdline.isset("coi-seed"))))
    throw ebmc_errort()
      << "--coi-cert-dir requires --new-ic3 with --coi or --coi-seed";

  // these replace the property by one of another model
  if(
    cmdline.isset("ic3-cert-dir") &&
    (!new_ic3 || cmdline.isset("liveness-to-safety") ||
     cmdline.isset("buechi")))
    throw ebmc_errort() << "--ic3-cert-dir requires --new-ic3 without "
                           "--liveness-to-safety and --buechi";

  if(!cmdline.isset("coi-seed"))
    return;

  // The seed-connected cone may drop constraints that exclude a reduced
  // trace; every refutation needs strict full-model certification.
  if(cmdline.isset("coi"))
    throw ebmc_errort() << "--coi-seed and --coi are mutually exclusive";
  if(cmdline.isset("finite-prefix"))
    throw ebmc_errort() << "--coi-seed requires strict witness certification "
                           "(no --finite-prefix)";

  // the modes that return before checking: the front ends' output modes
  // (no model), those of ebmc_parse_optionst::doit, and formula output
  for(const char *mode :
      {"preprocess",          "show-parse",       "show-modules",
       "show-module-hierarchy", "show-rtl",       "show-symbol-table",
       "modules-xml",         "json-modules",     "undriven-report",
       "diatest",             "coverage",         "interpolation-word",
       "interpolation-vmcai", "interpolation",    "compute-interpolant",
       "2pi",                 "random-traces",    "random-trace",
       "random-waveform",     "neural-liveness",  "ranking-function",
       "show-properties",     "json-properties",  "btor2",
       "smv-word-level",      "show-trans",       "verilog-rtl",
       "verilog-netlist",     "show-varmap",      "show-ldg",
       "show-netlist",        "dot-netlist",      "smv-netlist",
       "aiger",               "cegar",            "compute-ct",
       // formula output instead of a solver
       "show-formula",        "smt2",             "outfile"})
  {
    if(cmdline.isset(mode))
      throw ebmc_errort() << "--coi-seed is not supported with --" << mode;
  }

  if(!new_ic3 && !k_induction)
    throw ebmc_errort()
      << "--coi-seed is supported with --new-ic3 and --k-induction";

  if(transition_system != nullptr && !transition_system->native_verilog)
    throw ebmc_errort() << "--coi-seed requires native Verilog input";
}

property_checker_resultt property_checker(
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler,
  const witness_lasso_observert &observe_lasso)
{
  check_verilog_semantics_options(cmdline);
  if(
    cmdline.isset("four-state") !=
      transition_system.verilog_source_types.has_value() ||
    (cmdline.isset("four-state") && !cmdline.isset("bound")))
    throw ebmc_errort{}.with_exit_code(2)
      << "--four-state requires a matching model and explicit --bound";
  check_coi_seed_options(cmdline, &transition_system);

  const bool strict = !cmdline.isset("finite-prefix");
  const bool bdd = cmdline.isset("bdd") || cmdline.isset("show-bdds");
  const bool bit_bmc =
    !bdd && (cmdline.isset("aig") || cmdline.isset("dimacs"));
  const bool unbounded_engine = bdd || cmdline.isset("ic3") ||
                                cmdline.isset("new-ic3") ||
                                cmdline.isset("k-induction");
  std::optional<std::size_t> bmc_bound;

  if(strict && (bit_bmc || (cmdline.isset("bound") && !unbounded_engine)))
  {
    const std::string arg = cmdline.value_opt("bound").value_or("1");
    unsigned depth;
    const auto parsed =
      std::from_chars(arg.data(), arg.data() + arg.size(), depth);
    if(parsed.ec != std::errc{} || parsed.ptr != arg.data() + arg.size())
      throw ebmc_errort{} << "invalid BMC bound";
    bmc_bound = depth;
  }
  (void)witness_lasso_budget(cmdline, bmc_bound);
  bool use_heuristic_engine =
    !cmdline.isset("bdd") && !cmdline.isset("aig") &&
    !cmdline.isset("k-induction") && !cmdline.isset("ic3") &&
    !cmdline.isset("new-ic3") && !cmdline.isset("bound");

  if(
    strict && !bdd && !bmc_bound &&
    (use_heuristic_engine || cmdline.isset("new-ic3") ||
     cmdline.isset("k-induction")))
  {
    try
    {
      instrument_buechi(
        transition_system, properties, true, message_handler, true);
    }
    catch(const ebmc_errort &error)
    {
      // Let the native engine diagnose any remaining unsupported assumptions.
      messaget{message_handler}.warning() << error.what() << messaget::eom;
    }
  }

  if(cmdline.isset("k-induction") || use_heuristic_engine)
  {
    // The step case of k-induction can't do $past
    instrument_past(transition_system, properties);
  }

  ebmc_propertiest::propertiest frontend_unsupported;
  for(auto it = properties.properties.begin();
      it != properties.properties.end();)
  {
    auto current = it++;
    if(
      current->is_unsupported() &&
      !unsupported_property(current->original_expr).empty())
    {
      if(current->is_assumption())
        messaget{message_handler}.warning()
          << "Omitting unsupported assumption " << current->name
          << " from property checking" << messaget::eom;
      frontend_unsupported.splice(
        frontend_unsupported.end(), properties.properties, current);
    }
  }

  // whichever engine writes the formula, including the heuristic selection
  if(
    cmdline.isset("smt2") || cmdline.isset("outfile") ||
    cmdline.isset("show-formula") || cmdline.isset("dimacs"))
  {
    reject_inexact_aborts(properties);
  }

  auto result = [&]() -> property_checker_resultt
  {
    if(properties.properties.empty() && !frontend_unsupported.empty())
      return property_checker_resultt{properties};
    if(cmdline.isset("bdd") || cmdline.isset("show-bdds"))
    {
      return bdd_engine(
        cmdline, transition_system, properties, message_handler);
    }
    else if(cmdline.isset("aig") || cmdline.isset("dimacs"))
    {
      // bit-level BMC
      return bit_level_bmc(
        cmdline, transition_system, properties, message_handler);
    }
    else if(cmdline.isset("k-induction"))
    {
      return k_induction(
        cmdline, transition_system, properties, message_handler);
    }
    else if(cmdline.isset("ic3"))
    {
#ifdef _WIN32
      throw ebmc_errort() << "No support for IC3 on Windows";
#else
      return ic3_engine(
        cmdline, transition_system, properties, message_handler);
#endif
    }
    else if(cmdline.isset("new-ic3"))
    {
#ifdef _WIN32
      throw ebmc_errort() << "No support for new IC3 on Windows";
#else
      return new_ic3_engine(
        cmdline, transition_system, properties, message_handler);
#endif
    }
    else if(cmdline.isset("bound"))
    {
      // word-level BMC
      return word_level_bmc(
        cmdline, transition_system, properties, message_handler);
    }
    else
    {
      // heuristic engine selection
      return engine_heuristic(
        cmdline, transition_system, properties, message_handler);
    }
  }();

  if(result.status == property_checker_resultt::statust::VERIFICATION_RESULT)
  {
    const bool dropped_assumption = std::any_of(
      frontend_unsupported.begin(),
      frontend_unsupported.end(),
      [](const auto &p) { return p.is_assumption(); });
    result.properties.merge(
      frontend_unsupported,
      [](const auto &a, const auto &b) { return a.number < b.number; });
    // Finite-prefix bit BMC and legacy IC3 report a cover hit as REFUTED.
    using propertyt = ebmc_propertiest::propertyt;
    const bool ambiguous = !strict && (bit_bmc || cmdline.isset("ic3"));
    if(dropped_assumption)
      for(auto &p : result.properties)
      {
        // Universal proofs and cover misses survive without a witness.
        const bool negative =
          p.is_refuted() || p.status == propertyt::statust::REFUTED_WITH_BOUND;
        if(
          (negative && (!p.is_exists_path() || ambiguous)) ||
          (p.is_exists_path() && (p.is_proved() || p.is_proved_with_bound())))
          p.inconclusive();
        p.witness_trace.reset();
        p.engine_cube_trace.reset();
        p.witness_depth_hint.reset();
        p.witness_certificate = propertyt::witness_certificatet::NONE;
      }
    const namespacet ns{transition_system.symbol_table};
    certify_property_witnesses(
      cmdline,
      transition_system,
      result,
      bmc_bound,
      message_handler,
      observe_lasso);
    // a resident check publishes nothing after its deadline
    if(resident_deadline_expired())
      return result;
    report_results(cmdline, use_heuristic_engine, result, ns, message_handler);
    if(cmdline.isset("hwmcc-witness"))
      hwmcc_witness(
        cmdline, transition_system, result.properties, message_handler);
  }

  return result;
}

int property_checker_resultt::exit_code() const
{
  switch(status)
  {
  case statust::ERROR:
    return 10;

  case statust::SUCCESS:
    return 0;

  case statust::VERIFICATION_RESULT:
    // We return '0' if all properties are proved,
    // and '10' otherwise.
    return all_properties_proved() ? 0 : 10;
  }

  UNREACHABLE;
}
