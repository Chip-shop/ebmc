/*******************************************************************\

Module: Output AIGER

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_EBMC_OUTPUT_AIGER_H
#define CPROVER_EBMC_OUTPUT_AIGER_H

#include <solvers/prop/literal.h>

#include <optional>
#include <string>
#include <vector>

class ebmc_propertiest;
class netlistt;

/// Validate the selected properties and write the netlist in AIGER format.
void output_aiger(
  const netlistt &,
  const ebmc_propertiest &,
  const std::string &filename);

/// Write a netlist, its reduction to a cone of influence, and the positions
/// of the latches and inputs of the latter in the former into the files
/// full.aig, red.aig and coi.map in the given directory. The map is a hint
/// for a checker that compares the two netlists. It has the lines
/// "latches I0 I1 ..." and "inputs I0 I1 ...": number k of the reduction is
/// number Ik of the full netlist, counted from 0.
void output_coi_certificate(
  const netlistt &full,
  const netlistt &reduced,
  const ebmc_propertiest &,
  const std::string &directory);

/// An inductive invariant of a netlist, as found by new IC3
struct ic3_invariantt
{
  /// over the latches; hold in the initial states that satisfy the constraints
  std::vector<bvt> clauses;
  /// The clauses are inductive only together with the property.
  bool needs_property = false;
  /// Assumed by the proof, and true whenever the property is violated
  std::optional<literalt> hint;
};

/// Write a certificate for one property as a proof bundle for vmc-check: the
/// model, the invariant, and the manifest.json that relates them, but not the
/// refutations of the proof obligations. The model is model.aig, or, with the
/// netlist \p full before the reduction to the cone of influence, the files of
/// output_coi_certificate. The invariant is
/// * inv.aig, a circuit over the latches whose outputs are all true, or
/// * strengthened.aig, the model with a property that includes the invariant
///   and is 1-inductive, if it is not inductive as a set of states: the
///   property or the constraints may involve inputs.
/// \p properties are the assumptions and the property.
void output_ic3_certificate(
  const netlistt &,
  const netlistt *full,
  const ebmc_propertiest &properties,
  const ic3_invariantt &,
  const std::string &directory);

#endif // CPROVER_EBMC_OUTPUT_AIGER_H
