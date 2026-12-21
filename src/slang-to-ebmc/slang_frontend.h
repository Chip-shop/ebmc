#ifndef EBMC_SLANG_FRONTEND_H
#define EBMC_SLANG_FRONTEND_H

#include <util/cmdline.h>

#include <verilog/verilog_ebmc_language.h>
#include <verilog/verilog_inject.h>

#include <set>

// Resolve the legacy switch before choosing a model for this design.
std::string slang_clock_mode(const cmdlinet &);

// A native retry cannot enforce these explicit lowering policies.
inline bool slang_requires_lowering(const cmdlinet &cmd)
{
  return cmd.isset("four-state") || slang_clock_mode(cmd) == "multi" ||
         cmd.isset("clock-aliases") || cmd.isset("clock-gate-contract") ||
         cmd.isset("clock-gate-start-reset") ||
         cmd.isset("slang-check-qualifiers") ||
         cmd.isset("assert-diagnostic-tasks") ||
         cmd.isset("ignore-diagnostic-tasks");
}

struct slang_scopet
{
  std::map<std::string, std::string> declarations;
  std::set<std::string, std::less<>> nonconstant_initializers;
  std::string clock;
  std::optional<exprt> default_disable;
  bool mixed = false, disabled = false, invalid_default = false;
};
using slang_scopest = std::map<irep_idt, slang_scopet>;

// The typed frontend hook receives the open command by reference. Keep
// its optional output local to this open, including on exceptions.
struct slang_open_cmdlinet : cmdlinet
{
  slang_open_cmdlinet(const cmdlinet &cmd, slang_scopest &s)
    : cmdlinet(cmd), scopes(s)
  {
  }
  slang_scopest &scopes;
};

verilog_injectiont slang_inject_properties(
  const verilog_elaborationt &,
  const verilog_instance_ordert &,
  const std::vector<verilog_injected_itemt> &,
  const slang_scopest &,
  bool strict,
  message_handlert &);

std::optional<verilog_elaborationt>
slang_elaborate(const cmdlinet &, message_handlert &);

#endif
