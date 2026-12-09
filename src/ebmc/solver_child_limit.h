/*******************************************************************\

Module: Address-Space Limit of External Solver Processes

\*******************************************************************/

#ifndef CPROVER_EBMC_SOLVER_CHILD_LIMIT_H
#define CPROVER_EBMC_SOLVER_CHILD_LIMIT_H

class decision_proceduret;

/// While an object of this class is alive, an external solver that this
/// thread starts gets a soft address-space limit, so that EBMC and the
/// solver together are meant to stay within L, the smaller of EBMC's own soft RLIMIT_AS
/// (which a caller such as a task runner sets, and which
/// --witness-lasso-memory lowers during witness certification) and the
/// cgroup's memory.max: the solver gets L - margin - EBMC's virtual size,
/// with margin = max(5% of L, 256 MiB), and at least 256 MiB, which the
/// margin covers. If that is negative, the solver cannot start and the solve
/// counts as out of memory. Forks of other threads, and forks outside such a
/// scope, are not affected. The limit is best effort: it uses EBMC's size at
/// the fork, so later growth of EBMC, other processes in the cgroup and
/// solvers started earlier (e.g. a long-lived session) are not accounted for,
/// and a failure to install it leaves the inherited limit.
class solver_child_limitt
{
public:
  solver_child_limitt();
  ~solver_child_limitt();
  solver_child_limitt(const solver_child_limitt &) = delete;
  solver_child_limitt &operator=(const solver_child_limitt &) = delete;

  /// Whether a solver that this scope started had no room and could not start
  bool starved() const;

private:
  bool previous;
};

/// Whether the external SMT2 solver of \p solver reported running out of
/// memory, or, in the most recent solver_child_limitt scope of this thread,
/// could not start for lack of address space.
bool solver_out_of_memory(const decision_proceduret &solver);

#endif // CPROVER_EBMC_SOLVER_CHILD_LIMIT_H
