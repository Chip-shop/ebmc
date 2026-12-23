/*******************************************************************\

Module: Disable Conditions After the Clock Edge

Author: EBMC contributors

\*******************************************************************/

#ifndef CPROVER_VERILOG_SETTLE_DISABLE_IFF_H
#define CPROVER_VERILOG_SETTLE_DISABLE_IFF_H

class exprt;
class transition_systemt;

/// The condition of "disable iff" is not sampled, and an attempt starts in
/// the Observed region (1800-2017 16.12), i.e., after the registers have
/// been updated. A state of the transition system has the values before the
/// clock edge. In the disable conditions of the properties, replace each
/// signal that depends on a register by an auxiliary wire with the value
/// after the edge. Inputs hold their value over the edge.
///
/// Call this before reset logic is added. Properties with a condition that
/// can't be expressed this way are marked as unsupported.
void settle_disable_iff(transition_systemt &);

/// Does a disable condition of the property depend on a register?
bool disable_iff_reads_register(
  const transition_systemt &,
  const exprt &property);

#endif // CPROVER_VERILOG_SETTLE_DISABLE_IFF_H
