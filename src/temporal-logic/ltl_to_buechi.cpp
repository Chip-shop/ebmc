/*******************************************************************\

Module: Property Instrumentation via Buechi Automata

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "ltl_to_buechi.h"

#include <util/arith_tools.h>
#include <util/expr_util.h>
#include <util/format_expr.h>
#include <util/mathematical_types.h>
#include <util/message.h>
#include <util/replace_expr.h>
#include <util/run.h>
#include <util/std_expr.h>
#include <util/std_types.h>
#include <util/string2int.h>

#include <ebmc/ebmc_error.h>
#include <trans-word-level/next_symbol.h>

#include "hoa.h"
#include "ltl_sva_to_string.h"
#include "rewrite_abort.h"

#include <sstream>

void buechi_transt::rename_state_symbol(const symbol_exprt &new_state_symbol)
{
  next_symbol_exprt old_next_symbol{
    state_symbol.identifier(), state_symbol.type()};
  next_symbol_exprt new_next_symbol{
    new_state_symbol.identifier(), state_symbol.type()};

  replace_mapt replace_map;
  replace_map.insert({state_symbol, new_state_symbol});
  replace_map.insert({old_next_symbol, new_next_symbol});

  replace_expr(replace_map, init);
  replace_expr(replace_map, trans);
  replace_expr(replace_map, error_signal);
  replace_expr(replace_map, liveness_signal);

  state_symbol = new_state_symbol;
}

// Lean model, in lean/buechi/Buechi:
//   Impl/Hoa.lean: Hoa.Label.eval
exprt hoa_label_to_expr(
  const hoat::labelt &label,
  const ltl_sva_to_stringt &ltl_sva_to_string,
  const hoat::ap_mapt &ap_map)
{
  std::vector<exprt> operands;
  operands.reserve(label.get_sub().size());
  for(auto &sub : label.get_sub())
    operands.push_back(hoa_label_to_expr(sub, ltl_sva_to_string, ap_map));

  if(label.id() == "t")
  {
    return true_exprt{};
  }
  else if(label.id() == "f")
  {
    return false_exprt{};
  }
  else if(label.id() == "|")
  {
    PRECONDITION(operands.size() >= 2);
    return or_exprt{std::move(operands)};
  }
  else if(label.id() == "&")
  {
    PRECONDITION(operands.size() >= 2);
    return and_exprt{std::move(operands)};
  }
  else if(label.id() == "!")
  {
    PRECONDITION(operands.size() == 1);
    return not_exprt{operands[0]};
  }
  else
  {
    // Atomic proposition, given as number. This is the numbering
    // from the "AP" header, which then maps to a string "aX", which
    // is our atom number.  These may or may not match.
    auto spot_ap_number = safe_string2size_t(label.id_string());

    auto ap_map_it = ap_map.find(spot_ap_number);
    if(ap_map_it == ap_map.end())
      throw ebmc_errort{} << "failed to find atom " << label.id()
                          << " in AP header";

    return ltl_sva_to_string.atom(ap_map_it->second);
  }
}

// an accepting state with an unconditional self-loop
// Lean model, in lean/buechi/Buechi:
//   Impl/Hoa.lean: Hoa.IsErrorState
// Lean theorems:
//   Proof/Hoa.lean: Hoa.errorStatesSound
bool is_error_state(const std::pair<hoat::state_namet, hoat::edgest> &state)
{
  if(!state.first.is_accepting())
    return false;

  for(auto &edge : state.second)
  {
    if(edge.label.id() == "t")
      for(auto &dest : edge.dest_states)
        if(dest == state.first.number)
          return true;
  }

  return false;
}

// Lean model, in lean/buechi/Buechi:
//   Impl/Hoa.lean: Hoa.IsSafetyOnly
// Lean theorems:
//   Proof/Hoa.lean: Hoa.needsLiveness_iff
/// Returns true iff all accepting states of the automaton have
/// unconditional self loops
bool is_safety_only(const hoat &hoa)
{
  for(auto &state : hoa.body)
    if(state.first.is_accepting() && !is_error_state(state))
      return false;

  return true;
}

// Lean model, in lean/buechi/Buechi:
//   Impl/Hoa.lean: Hoa.toAutomaton, Hoa.livenessSignal, Hoa.errorSignal,
//     Hoa.ErrorNumber
// Lean theorems:
//   Proof/Hoa.lean: Hoa.livenessSignal_iff, Hoa.errorSignal_iff,
//     Hoa.instrumentation_correct_hoa
buechi_transt ltl_to_buechi(
  const exprt &property,
  bool request_deterministic,
  message_handlert &message_handler)
{
  ltl_sva_to_stringt ltl_sva_to_string;

  try
  {
    // Spot has no abort operator -- eliminate accept_on and reject_on,
    // and hence "disable iff", first.
    auto without_abort = property;
    try
    {
      without_abort = rewrite_abort(property);
    }
    catch(const rewrite_abort_unsupportedt &)
    {
      // ltl_sva_to_string eliminates the aborts of bounded sequences
    }

    // Turn the skeleton of the property into a string
    auto string = ltl_sva_to_string(without_abort);

    // Run Spot's ltl2tgba
    std::ostringstream hoa_stream;

    messaget message(message_handler);

    message.debug() << "ltl2tgba property: " << string << messaget::eom;

    // State-based Buchi acceptance. Should compare with transition-based
    // acceptance.
    // Use --complete to be able to have multiple properties in one
    // model.
    std::vector<std::string> argv{
      "ltl2tgba", "--sba", "--complete", "--hoaf=1.1"};
    if(request_deterministic)
      argv.emplace_back("-D");
    argv.push_back(std::move(string));
    auto run_result = run("ltl2tgba", argv, "", hoa_stream, "");

    if(run_result != 0)
      throw ebmc_errort{} << "failed to run ltl2tgba";

    auto hoa = hoat::from_string(hoa_stream.str());

    // formatting a large automaton is costly; skip it unless it is shown
    if(message_handler.get_verbosity() >= messaget::M_DEBUG)
      message.debug() << hoa << messaget::eom;

    if(!hoa.has_buechi_acceptance())
      throw ebmc_errort{} << "expected HOA Buchi acceptance: 1 Inf(0)";

    // clean up accepting states
    hoa.buechi_acceptance_cleanup();

    auto max_state_number = hoa.max_state_number();
    auto ap_map = hoa.parse_AP();
    const bool deterministic = hoa.has_property("deterministic");
    // Ordinary assertion engines use the original relation. In particular,
    // k-induction exploits its restriction to actual automaton source states
    // even in an induction step starting from an arbitrary bit pattern.
    const bool functional = request_deterministic && deterministic;
    // A missing edge rejects the word. Give a deterministic run a private,
    // nonaccepting sink so it never restricts the design or another monitor.
    const bool needs_sink = functional && !hoa.has_property("complete");
    const auto last_state = needs_sink ? max_state_number + 1 : max_state_number;
    auto state_type = integer_range_typet{0, last_state};
    const auto buechi_state = symbol_exprt{"buechi::state", state_type};
    const auto buechi_next_state =
      next_symbol_exprt{"buechi::state", state_type};

    // construct the initial state constraint
    std::vector<exprt> init_disjuncts;

    for(auto &item : hoa.header)
      if(item.first == "Start:")
      {
        if(item.second.size() != 1)
          throw ebmc_errort() << "Start header must have one token";
        auto state_number = string2integer(item.second.front());
        init_disjuncts.push_back(
          equal_exprt{buechi_state, from_integer(state_number, state_type)});
      }

    if(functional && init_disjuncts.size() != 1)
      throw ebmc_errort{} << "expected one deterministic HOA initial state";
    auto init = disjunction(init_disjuncts);

    message.debug() << "Buechi initial state: " << format(init)
                    << messaget::eom;

    exprt liveness_signal;

    // Is safety sufficient?
    if(is_safety_only(hoa))
    {
      liveness_signal = false_exprt{};

      message.debug() << "Buechi liveness signal not required" << messaget::eom;
    }
    else
    {
      // construct the liveness signal
      std::vector<exprt> liveness_disjuncts;

      for(auto &state : hoa.body)
        if(state.first.is_accepting())
        {
          liveness_disjuncts.push_back(equal_exprt{
            buechi_state, from_integer(state.first.number, state_type)});
        }

      liveness_signal = disjunction(liveness_disjuncts);

      message.debug() << "Buechi liveness signal: " << format(liveness_signal)
                      << messaget::eom;
    }

    // construct the error signal -- true when the current automaton state
    // has an enabled edge into an accepting state with an unconditional
    // self-loop.
    std::vector<exprt> error_disjuncts;

    std::map<hoat::intt, bool> error_states;
    for(const auto &state : hoa.body)
      error_states.emplace(state.first.number, is_error_state(state));

    exprt::operandst trans_disjuncts;
    // A complete automaton already has a successor for every letter. Map
    // unused state encodings back into the automaton (important during an
    // induction step, which starts without an initial-state constraint).
    const auto fallback = functional && !needs_sink
                            ? to_equal_expr(init_disjuncts.front()).rhs()
                            : from_integer(last_state, state_type);
    exprt next_state = fallback;

    for(auto &state : hoa.body)
    {
      auto pre =
        equal_exprt{buechi_state, from_integer(state.first.number, state_type)};
      exprt successor = fallback;
      for(const auto &edge : state.second)
      {
        if(edge.dest_states.size() != 1)
          throw ebmc_errort{} << "edge must have one destination state";
        const auto destination = edge.dest_states.front();
        auto cond = hoa_label_to_expr(edge.label, ltl_sva_to_string, ap_map);
        auto it = error_states.find(destination);
        CHECK_RETURN(it != error_states.end());
        if(it->second)
          error_disjuncts.push_back(and_exprt{pre, cond});

        auto dest = from_integer(destination, state_type);
        if(functional)
        {
          if(cond.is_true())
            successor = std::move(dest);
          else
            successor = if_exprt{cond, dest, std::move(successor)};
        }
        else
          trans_disjuncts.push_back(
            and_exprt{pre, cond, equal_exprt{buechi_next_state, dest}});
      }
      if(functional)
        next_state = if_exprt{pre, std::move(successor), std::move(next_state)};
    }

    auto error_signal = disjunction(error_disjuncts);

    if(message_handler.get_verbosity() >= messaget::M_DEBUG)
      message.debug() << "Buechi error signal: " << format(error_signal)
                      << messaget::eom;

    auto trans = functional
                   ? exprt{equal_exprt{buechi_next_state, std::move(next_state)}}
                   : disjunction(trans_disjuncts);

    if(message_handler.get_verbosity() >= messaget::M_DEBUG)
      message.debug() << "Buechi transition constraint: " << format(trans)
                      << messaget::eom;

    return {
      buechi_state,
      std::move(init),
      std::move(trans),
      std::move(error_signal),
      std::move(liveness_signal),
      deterministic,
      functional || hoa.has_property("complete")};
  }
  catch(ltl_sva_to_string_unsupportedt error)
  {
    // re-throw
    throw ltl_to_buechi_unsupportedt{error.expr};
  }
}
