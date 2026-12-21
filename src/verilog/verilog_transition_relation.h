/*******************************************************************\

Module: Verilog Transition Relation

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_VERILOG_VERILOG_TRANSITION_RELATION_H
#define CPROVER_VERILOG_VERILOG_TRANSITION_RELATION_H

#include <util/irep.h>

#include <set>

#include "verilog_rtl.h"
#include "verilog_undriven_report.h"

#include <vector>

class message_handlert;
class symbol_table_baset;
class transt;
struct slot_trace_handlest;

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
  const verilog_undriven_overridest & = {},
  verilog_semanticst = {},
  slot_trace_handlest * = nullptr);

class verilog_rtl_propertyt;

/// Sets the values of the symbols of the given RTL properties of the
/// given module as verilog_transition_relation() does. Used by the
/// resident proof worker for properties added to an existing model.
/// Returns false when a condition needs a $ND choice, whose numbering
/// depends on the whole module. Throws ebmc_errort on failure.
bool verilog_transition_relation_appended_properties(
  symbol_table_baset &,
  const irep_idt &module_identifier,
  verilog_standardt,
  const std::vector<verilog_rtl_propertyt> &,
  message_handlert &);

#endif // CPROVER_VERILOG_VERILOG_TRANSITION_RELATION_H
