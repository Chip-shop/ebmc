/*******************************************************************\

Module: Transition Systems for EBMC

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_EBMC_TRANSITION_SYSTEM_H
#define CPROVER_EBMC_TRANSITION_SYSTEM_H

#include <util/mathematical_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <trans-netlist/trans_trace.h>

#include <map>
#include <optional>
#include <set>
#include <vector>

/// Request another lowering. An empty set asks for the exact model.
struct expand_conet
{
  std::set<irep_idt> symbols;
};

class transition_systemt
{
public:
  transition_systemt()
    : trans_expr{ID_trans, true_exprt(), true_exprt(), true_exprt(), typet()}
  {
  }

  symbol_tablet symbol_table;
  const symbolt *main_symbol;
  transt trans_expr; // transition system expression

  /// Interface values whose drivers were omitted by the typed frontend.
  std::set<irep_idt> abstract_symbols;
  bool abstract_model = false, deferred_assumptions = false;

  std::optional<slot_trace_handlest> slot_trace;

  /// Present only for persistent four-state storage, keyed by elaborated ID.
  std::optional<std::map<irep_idt, typet>> verilog_source_types;

  /// Native Verilog only: the input ports of module instances that a port
  /// connection binds. Empty for other inputs.
  std::set<irep_idt> verilog_bound_input_ports;

  /// Built by the native Verilog front end from source
  bool native_verilog = false;

  /// Built by the AIGER or BTOR2 front end: a bad-state property is violated
  /// by a finite initialized path on which every invariant constraint holds
  /// up to and including the bad state (AIGER 1.9 Sec. 3; BTOR2, CAV 2018,
  /// Sec. 2). No infinite extension is required.
  bool finite_safety_semantics = false;

  // true in every state of every counterexample; not in INVAR, read by new IC3
  exprt ic3_state_hint = true_exprt{};

  /// AIGER/BTOR2 only: file order of inputs, states and bad properties
  struct hwmcc_ordert
  {
    bool btor2 = false;
    std::vector<irep_idt> inputs, states, bad;
    std::set<irep_idt> initialized, has_next; // BTOR2 states with init/next
  };
  std::optional<hwmcc_ordert> hwmcc_order;

  // A complete Spot automaton always has a successor for every letter from
  // every automaton state reachable from its designated initial states.
  // Keep the actual factors so a transformed relation can't inherit the proof.
  struct complete_monitort
  {
    exprt initial;
    exprt transition;
    irep_idt state;
  };
  std::vector<complete_monitort> complete_monitors;

  void output(std::ostream &) const;

  std::vector<symbol_exprt> state_variables() const;
  std::vector<symbol_exprt> inputs() const;
};

#endif // CPROVER_EBMC_TRANSITION_SYSTEM_H
