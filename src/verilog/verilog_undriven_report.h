#ifndef CPROVER_VERILOG_VERILOG_UNDRIVEN_REPORT_H
#define CPROVER_VERILOG_VERILOG_UNDRIVEN_REPORT_H

#include <util/source_location.h>

#include <functional>
#include <map>
#include <string>
#include <vector>

struct verilog_undriven_nett
{
  std::string name;
  source_locationt location;
};

/// Called with the read-but-undriven nets and slices after building RTL.
/// The callback may throw to stop before transition relation conversion.
using verilog_undriven_reportert =
  std::function<void(const std::vector<verilog_undriven_nett> &)>;

enum class verilog_undriven_modet
{
  SEQ,
  CONST
};

/// Exact elaborated names of wholly undriven nets, including the top instance.
/// Nets connected through an inout port are not supported.
using verilog_undriven_overridest = std::map<std::string, verilog_undriven_modet>;

#endif // CPROVER_VERILOG_VERILOG_UNDRIVEN_REPORT_H
