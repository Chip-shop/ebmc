/*******************************************************************\

Module: Cone of Influence Reduction

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_TRANS_WORD_LEVEL_CONE_OF_INFLUENCE_H
#define CPROVER_TRANS_WORD_LEVEL_CONE_OF_INFLUENCE_H

#include <util/mathematical_expr.h>
#include <util/message.h>

#include <functional>
#include <memory>
#include <unordered_set>
#include <utility>
#include <vector>

/// The result of a cone-of-influence reduction
struct cone_of_influence_resultt
{
  /// The reduced transition system
  transt trans;

  /// Statistics, for reporting
  struct statisticst
  {
    std::size_t invar_constraints = 0, invar_constraints_kept = 0;
    std::size_t init_constraints = 0, init_constraints_kept = 0;
    std::size_t trans_constraints = 0, trans_constraints_kept = 0;
    std::size_t state_variables = 0, state_variables_kept = 0;
    /// The number of definitions that were treated as general
    /// constraints owing to a definitional cycle, and how many of them
    /// were kept (all of them unless seed_connected)
    std::size_t cyclic_definitions = 0, cyclic_definitions_kept = 0;
    /// The variables whose definitions are cyclic, sorted, and whether
    /// any of their definitions was kept
    std::vector<std::pair<irep_idt, bool>> cyclic_variables;

    std::size_t constraints() const
    {
      return invar_constraints + init_constraints + trans_constraints;
    }

    std::size_t constraints_kept() const
    {
      return invar_constraints_kept + init_constraints_kept +
             trans_constraints_kept;
    }
  } statistics;

  void report(messaget &) const;
};

class cone_of_influencet;

/// Immutable classification of one transition relation. Each target has
/// its own closure, which can grow when new assumptions become active.
class cone_of_influence_indext
{
  std::shared_ptr<const cone_of_influencet> index;

public:
  explicit cone_of_influence_indext(
    const transt &,
    const std::function<bool(const exprt &)> &total_rhs = {},
    const std::function<bool(const equal_exprt &)> &removable_driver = {},
    bool seed_connected = false);

  class closuret
  {
    friend class cone_of_influence_indext;
    std::shared_ptr<const cone_of_influencet> index;
    std::unordered_set<irep_idt> symbols;
    std::unordered_set<std::size_t> kept;
    std::size_t general_kept = 0;
    explicit closuret(std::shared_ptr<const cone_of_influencet>);

  public:
    /// Restoring general constraints recovers the ordinary cone without
    /// rebuilding the index or pulling in unrelated total definitions.
    void extend(const exprt::operandst &seeds, bool restore_general = false);
    bool has_dropped_general_constraints() const;
    const std::unordered_set<irep_idt> &retained() const
    {
      return symbols;
    }
    cone_of_influence_resultt result() const;
  };

  closuret closure() const
  {
    return closuret{index};
  }

  /// Only unique, acyclic definitions accepted by the backend.
  exprt::operandst definitions_of(const irep_idt &) const;
  /// Neither defined nor mentioned in a general constraint.
  bool is_free(const irep_idt &) const;
};

/// Reduce the given transition system to the cone of influence of the
/// symbols in \p seeds.
///
/// The conjuncts of the transition system's invariant, initial-state and
/// transition constraints are classified into _definitions_ and _general
/// constraints_. A definition has the shape `v == e` (in the invariant or
/// initial-state constraint) or `next(v) == e` (in the transition
/// constraint), where `v` is a symbol. All other conjuncts are general
/// constraints.
///
/// All general constraints are kept. The definitions that are kept are
/// those of the variables that the seeds or the general constraints depend
/// on, transitively. All other definitions are removed.
///
/// Soundness. Removing conjuncts yields an over-approximation: every trace
/// of the original system is a trace of the reduced one. Hence, PROVED
/// verdicts obtained on the reduced system (from BMC or k-induction) are
/// sound without further assumptions. The converse direction, i.e., that a
/// trace of the reduced system extends to a trace of the original one, is
/// what makes REFUTED verdicts and witnesses for existential properties
/// sound. The argument is as follows: the removed conjuncts are all
/// definitions of variables that are not in the cone, and these variables
/// do not occur in any kept conjunct. Given a trace of the reduced system,
/// the removed variables can be assigned by evaluating their definitions
/// in dependency order, timeframe by timeframe, provided that
///
/// 1. each removed variable has at most one definition per timeframe,
/// 2. the removed definitions are acyclic within a timeframe, and
/// 3. the right-hand side of each removed definition evaluates to a value
///    in the domain of the variable.
///
/// Definitions that violate 1 (e.g., two invariant definitions of the
/// same variable, or an invariant definition together with an
/// initial-state or next-state definition) or 2 (e.g., `a == !b` and
/// `b == a`; cycles may also go through next-state symbols, e.g.,
/// `next(a) == next(b)` and `b == !a`) are treated as general
/// constraints. For 3, we accept full-domain types (Booleans, bit-vectors,
/// and arrays and structs thereof) and range assignments whose result
/// branches are all in-range constants. The backends encode SMV range and
/// enumeration types as bit-vectors, may constrain the variable to its
/// domain, and implement a narrowing cast as a truncation, which may thus
/// yield a value outside the domain.
///
/// Assumptions must be passed as seeds, as the reduced system is
/// combined with them. Note that the argument above relies on all
/// constraints on the removed variables being definitions; this must be
/// revisited if assumptions are ever dropped as well.
/// When provided, \p total_rhs must accept a definition's right-hand side
/// before it may be removed. A rejected definition is kept as a constraint.
/// \p removable_driver can further restrict which invariant and next-state
/// equalities a backend can treat as definitions. It does not apply to INIT.
///
/// With \p seed_connected (`--coi-seed`), a general constraint is kept only
/// once it shares a current or next symbol with the cone, iterated to a
/// fixed point; symbol-free constraints are always kept. The kept conjuncts
/// remain a verbatim subset of the original ones, so the reduced system
/// still over-approximates the original and PROVED verdicts lift. The
/// converse argument above no longer holds: a dropped general constraint
/// may exclude a reduced trace. Refutations and witnesses must therefore be
/// certified on the original system.
cone_of_influence_resultt cone_of_influence(
  const transt &,
  const exprt::operandst &seeds,
  const std::function<bool(const exprt &)> &total_rhs = {},
  const std::function<bool(const equal_exprt &)> &removable_driver = {},
  bool seed_connected = false);

#endif // CPROVER_TRANS_WORD_LEVEL_CONE_OF_INFLUENCE_H
