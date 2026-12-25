/*******************************************************************\

Module: Property Checking with IC3

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Prepares the model for the IC3 engine: finite arrays, the cone of
/// influence and its certificate, and state hints. The verdicts are those of
/// ic3_engine.

#ifndef CPROVER_EBMC_IC3_PROPERTY_CHECKER_H
#define CPROVER_EBMC_IC3_PROPERTY_CHECKER_H

#include "property_checker.h"

property_checker_resultt ic3_property_checker(
  const cmdlinet &,
  transition_systemt &,
  ebmc_propertiest &,
  message_handlert &);

#endif // CPROVER_EBMC_IC3_PROPERTY_CHECKER_H
