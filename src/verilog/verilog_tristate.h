/*******************************************************************\

Module: Verilog net resolution and charge storage

\*******************************************************************/

#ifndef CPROVER_VERILOG_TRISTATE_H
#define CPROVER_VERILOG_TRISTATE_H

#include <util/expr.h>

#include <functional>

class namespacet;
class symbol_table_baset;
class transt;
class verilog_rtlt;

/// The sole, whole-net driver constrains only the known bits of this symbol.
/// Record the target independently of the simplified constraint's shape.
inline constexpr char verilog_masked_sample[] = "#verilog_masked_sample";

bool is_tristate_switch(const irep_idt &);
bool is_verilog_drive_operator(const irep_idt &);
bool is_verilog_unknown_literal(const exprt &, bool release_only = false);
/// Whether an expression contains an explicit x/z. Each shared subterm is
/// visited once.
bool has_unknown_literal(const exprt &);
bool is_verilog_net_connection(const exprt &);
/// Nets with a statically sized bit representation can be resolved per bit.
bool is_tristate_net_type(const typet &);

/// Resolve before event expansion so each region can use the same pure RHS.
void verilog_resolve_nets(verilog_rtlt &, const namespacet &);

/// Sample a single driver at its net. Each unknown bit is a fresh two-state
/// input, shared by every read of that net in this time frame.
/// \p bind may replace a large intermediate value by a wire.
exprt verilog_sample_drive(
  const exprt &,
  const std::function<exprt(const typet &)> &fresh,
  const namespacet &,
  const std::function<exprt(exprt)> &bind = {});

/// The value of a two-valued expression with explicit x/z, in the aval/bval
/// encoding.
exprt verilog_four_state_value(
  const exprt &,
  const namespacet &,
  const std::function<exprt(exprt)> &bind);

void verilog_resolve_nets(
  verilog_rtlt &,
  symbol_table_baset &,
  const irep_idt &module,
  transt &,
  const std::function<exprt(exprt)> &lower);

#endif
