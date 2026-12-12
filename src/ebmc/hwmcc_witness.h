/*******************************************************************\

Module: HWMCC Witnesses

\*******************************************************************/

/// \file
/// AIGER 1.9 and BTOR2 witnesses for refuted bad-state properties

#ifndef CPROVER_EBMC_HWMCC_WITNESS_H
#define CPROVER_EBMC_HWMCC_WITNESS_H

#include "ebmc_properties.h"
#include "transition_system.h"

#include <optional>
#include <string>

class cmdlinet;
class message_handlert;

/// Writes the HWMCC witness (AIGER 1.9 or BTOR2) for one refuted bad-state
/// property of a model read from an AIGER or BTOR2 file to \p path
/// ("-" for standard output). On write-failed, only a file this call created
/// is removed: a path that existed before may keep partial output.
/// \return the reason when no witness is written
std::optional<std::string> write_hwmcc_witness(
  const transition_systemt &,
  const ebmc_propertiest::propertyt &,
  const std::string &path);

/// --hwmcc-witness FILE: one witness, for the first refuted bad-state
/// property in file order, or else the one --property selects
void hwmcc_witness(
  const cmdlinet &,
  const transition_systemt &,
  const ebmc_propertiest::propertiest &,
  message_handlert &);

#endif // CPROVER_EBMC_HWMCC_WITNESS_H
