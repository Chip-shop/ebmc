/*******************************************************************\

Module: Transition Systems for EBMC

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "build_transition_system.h"

#include <util/cmdline.h>
#include <util/message.h>

#ifndef _MSC_VER
#  include <aiger/aiger_ebmc_language.h>
#endif
#include <btor/btor_ebmc_language.h>
#include <smvlang/smv_ebmc_language.h>
#include <verilog/verilog_ebmc_language.h>

#ifdef HAVE_SLANG
#  include <slang-to-ebmc/slang_frontend.h>
#endif

#include "ebmc_error.h"
#include "property_checker.h"
#include "transition_system.h"

#include <filesystem>
#include <fstream>
#include <set>

static std::set<std::string> file_extensions(const cmdlinet::argst &args)
{
  std::set<std::string> result;

  for(auto &arg : args)
  {
    std::size_t ext_pos = arg.rfind('.');

    if(ext_pos != std::string::npos)
    {
      auto ext = std::string(arg, ext_pos + 1, std::string::npos);
      result.insert(ext);
    }
  }

  return result;
}

std::optional<transition_systemt> ebmc_languagest::transition_system()
{
  check_verilog_semantics_options(cmdline);
  if(cmdline.isset("slang-multi-clock") || cmdline.isset("four-state"))
  {
    const auto *mode =
      cmdline.isset("four-state") ? "--four-state" : "--slang-multi-clock";
    if(cmdline.args.empty() || cmdline.get_values("frontend").size() != 1)
      throw ebmc_errort{}.with_exit_code(2)
        << mode << " requires Verilog input and one Slang frontend";
    for(const auto &arg : cmdline.args)
    {
      auto ext = std::filesystem::path(arg).extension();
      if(ext != ".v" && ext != ".sv")
        throw ebmc_errort{}.with_exit_code(2)
          << mode << " requires Verilog sources";
    }
  }
  if(cmdline.args.empty())
  {
    throw ebmc_errort{} << "no input file given";
  }

#ifdef HAVE_SLANG
  const auto frontend = cmdline.get_value("frontend");
  if(
    cmdline.isset("frontend") && frontend != "ebmc" && frontend != "slang" &&
    frontend != "slang-strict")
    throw ebmc_errort{}.with_exit_code(2)
      << "--frontend expects ebmc, slang, or slang-strict";
  // The option is a slang lowering choice; the native frontend has no use for
  // it. A slang run that falls back to native ignores it.
  if(
    cmdline.isset("slang-default-clock") && frontend != "slang" &&
    frontend != "slang-strict")
    throw ebmc_errort{}.with_exit_code(2)
      << "--slang-default-clock requires --frontend slang or slang-strict";
#endif

  auto extensions = file_extensions(cmdline.args);
  auto ext_used = [&extensions](const char *ext)
  { return extensions.find(ext) != extensions.end(); };

#ifdef HAVE_SLANG
  if(slang_requires_lowering(cmdline))
  {
    const auto *options = cmdline.isset("slang-check-qualifiers")
                            ? "--slang-check-qualifiers requires"
                            : "clock and diagnostic options require";
    if(frontend != "slang" && frontend != "slang-strict")
      throw ebmc_errort{}.with_exit_code(2)
        << options << " --frontend slang or slang-strict";
    for(const auto &ext : extensions)
      if(ext != "v" && ext != "sv")
        throw ebmc_errort{}.with_exit_code(2) << options << " Verilog sources";
  }
#endif

  bool have_smv = ext_used("smv");

  // Cutpoints are implemented for Verilog models only.
  if(cmdline.isset("cutpoint") && !ext_used("v") && !ext_used("sv"))
    throw ebmc_errort{}.with_exit_code(2)
      << "--cutpoint requires a Verilog model";
  bool have_verilog = ext_used("v") || ext_used("sv");

#ifndef _MSC_VER
  bool have_aiger = ext_used("aig") || ext_used("aag");
#else
  bool have_aiger = false;
#endif

  bool have_btor = ext_used("btor") || ext_used("btor2");

  if(
    (have_smv ? 1 : 0) + (have_verilog ? 1 : 0) + (have_aiger ? 1 : 0) +
      (have_btor ? 1 : 0) >
    1)
  {
    throw ebmc_errort{} << "no support for mixed-language models";
  }

  if(have_smv)
  {
    return smv_ebmc_languaget{cmdline, message_handler}.transition_system();
  }
  else if(have_verilog)
  {
    auto language = verilog_ebmc_languaget{cmdline, message_handler};
#ifdef HAVE_SLANG
    if(frontend == "slang" || frontend == "slang-strict")
      language.typed_frontend =
        [](const cmdlinet &cmd, message_handlert &handler)
      {
        auto design = slang_elaborate(cmd, handler);
        // Automatic selection must enforce the slot engine restrictions
        // before any inspection output or transition system construction.
        if(
          design && design->semantics.multi_clock &&
          !cmd.isset("slang-multi-clock"))
        {
          auto effective = cmd;
          effective.set("slang-multi-clock");
          check_verilog_semantics_options(effective);
        }
        return design;
      };
#endif
    return language.transition_system();
  }
  else if(have_aiger)
  {
#ifndef _MSC_VER
    return aiger_ebmc_languaget{cmdline, message_handler}.transition_system();
#endif
  }
  else if(have_btor)
  {
    return btor_ebmc_languaget{cmdline, message_handler}.transition_system();
  }
  else
  {
    throw ebmc_errort{} << "no support for given input file extensions";
  }
}
