#ifndef CPROVER_EBMC_WITNESS_LASSO_H
#define CPROVER_EBMC_WITNESS_LASSO_H

#include <util/cmdline.h>

#include "ebmc_properties.h"

#include <functional>

class decision_proceduret;
class property_checker_resultt;
class transition_systemt;
class transt;

/// Borrowed certification data, valid only during the synchronous callback.
struct witness_lasso_viewt
{
  const transition_systemt &system;
  const transt &transition;
  const std::vector<const ebmc_propertiest::propertyt *> &assumptions;
  const ebmc_propertiest::propertyt &property;
  const decision_proceduret &solver;
  std::size_t frames;
  std::size_t loop_start;
  std::size_t bad_frame;
};

/// Observe an accepted lasso before its private model and solver are destroyed.
/// The observer may read the solver model. It does not change the query.
using witness_lasso_observert =
  std::function<void(const witness_lasso_viewt &)>;

/// Validate the policy before any unwinding (and for direct library callers).
/// An AIGER/BTOR2 bad-state property, as written: a refutation may be
/// certified by a finite prefix (AIGER 1.9 Sec. 3; BTOR2, CAV 2018, Sec. 2).
bool finite_prefix_eligible(
  const transition_systemt &,
  const ebmc_propertiest::propertyt &);

std::optional<std::size_t>
witness_lasso_budget(const cmdlinet &, std::optional<std::size_t> bmc_bound);

/// Versions for linked clients that opt into observing exact lasso models.
property_checker_resultt property_checker(
  const cmdlinet &,
  transition_systemt &,
  ebmc_propertiest &,
  message_handlert &,
  const witness_lasso_observert &);

/// When certification makes a property INCONCLUSIVE, it prints the English
/// reason as before, and one status line for tools:
///   <property>: witness-certification: inconclusive reason=<tag>
/// Each such property gets exactly one tag, for its final result. Properties
/// that were already INCONCLUSIVE or FAILURE, and certified ones, get none.
/// The tag is not always next to the English line: tags from the lasso
/// batch are printed after the whole batch, following the English lines of
/// all its properties. Match a tag to its property by the property name.
///
/// Tag                         English line (after "<property>: ")
/// no-full-model-prefix        no full-model bad prefix was established
///                             within N transitions
/// prefix-beyond-bound         bad frame N is beyond the BMC bound B
/// horizon-beyond-budget       original BMC horizon or property cannot be
///                             certified (the BMC bound exceeds the budget)
/// property-unsupported        the same line, if BMC cannot encode the
///                             property; or witness loop requires invariant
///                             monitor predicates, for a property that is
///                             not an invariant and has no horizon
/// assumption-erased           witness loop requires invariant monitor
///                             predicates (a temporal assumption was erased
///                             by a liveness-to-safety transform)
/// assumption-lowering-failed  the same line (lowering an assumption failed,
///                             reported in a warning before)
/// assumption-not-invariant    the same line (a lowered assumption is not an
///                             invariant)
/// no-witness-loop             no witness loop within N transitions
/// lasso-solver-error          witness lasso solver did not complete within
///                             the certification resource limits
/// lasso-memory-unavailable    witness lasso could not start under its
///                             address-space limit
/// lasso-memory-exhausted      witness lasso exhausted its memory budget;
///                             or the solver line above, if an SMT2 query
///                             ran out of memory under --witness-lasso-memory
/// lasso-out-of-memory         witness lasso ran out of memory; or the
///                             solver line, if an SMT2 query ran out of
///                             memory without that option
/// lasso-size-exceeded         witness lasso exceeded the solver's
///                             representable size
void certify_property_witnesses(
  const cmdlinet &,
  const transition_systemt &,
  property_checker_resultt &,
  std::optional<std::size_t> bmc_bound,
  message_handlert &,
  const witness_lasso_observert &);

#endif
