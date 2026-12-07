/*******************************************************************\

Module: Verilog Transition Relation

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_VERILOG_VERILOG_TRANSITION_RELATION_H
#define CPROVER_VERILOG_VERILOG_TRANSITION_RELATION_H

#include <util/irep.h>

#include <set>

#include "verilog_standard.h"
#include "verilog_undriven_report.h"

class message_handlert;
class symbol_table_baset;
class transt;

/// Creates the transition relation for the given module from its
/// register-transfer level (RTL) representation. The module symbol's
/// value is set to the resulting trans expression, and the values of
/// the property symbols are set to the property conditions.
/// Throws ebmc_errort on failure.
transt verilog_transition_relation(
  symbol_table_baset &,
  const irep_idt &module_identifier,
  verilog_standardt,
  bool ignore_initial,
  bool initial_zero,
  message_handlert &,
  bool undriven_const = false,
  const verilog_undriven_reportert & = {},
  std::set<irep_idt> *bound_input_ports = nullptr,
  const verilog_undriven_overridest & = {});

#endif // CPROVER_VERILOG_VERILOG_TRANSITION_RELATION_H
