/*******************************************************************\

Module: Output AIGER

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_EBMC_OUTPUT_AIGER_H
#define CPROVER_EBMC_OUTPUT_AIGER_H

#include <string>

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

#endif // CPROVER_EBMC_OUTPUT_AIGER_H
