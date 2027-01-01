/*******************************************************************\

Module: Demand-driven assumption cones

\*******************************************************************/

#ifndef CPROVER_EBMC_LAZY_ASSUMPTIONS_H
#define CPROVER_EBMC_LAZY_ASSUMPTIONS_H

#include "property_checker.h"

#include <functional>

class cone_of_influence_indext;

enum class lazy_assumption_modet
{
  OFF,
  EMPTY,
  CONTAINED
};

lazy_assumption_modet lazy_assumption_mode(const cmdlinet &);

/// Check one goal at a time. The callback runs the ordinary engine on a
/// pre-reduced system and returns a trace when it finds a counterexample.
property_checker_resultt lazy_assumption_check(
  lazy_assumption_modet,
  const transition_systemt &,
  ebmc_propertiest &,
  const cone_of_influence_indext &,
  bool finite_prefix,
  bool seed_connected,
  message_handlert &,
  const std::function<property_checker_resultt(
    transition_systemt &, ebmc_propertiest &)> &);

#endif
