/*******************************************************************\

Module: IC3 Solver

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Per-frame SAT solver infrastructure for IC3/PDR, operating on
/// the netlist (AIG) encoding of the transition system.

#ifndef CPROVER_NEW_IC3_IC3_SOLVER_H
#define CPROVER_NEW_IC3_IC3_SOLVER_H

#include <solvers/prop/literal.h>
#include <solvers/sat/satcheck.h>
#include <trans-netlist/netlist.h>

#include <map>
#include <memory>
#include <optional>
#include <tuple>
#include <unordered_map>
#include <vector>

/// A cube is a conjunction of literals (state variable bit assignments).
using cubet = bvt;

/// A clause is a disjunction of literals (the negation of a cube).
using clauset = bvt;

/// Negate a cube to get a clause and vice versa.
clauset negate_cube(const cubet &cube);

class cnft;
class recording_cnft;
class bmc_mapt;
class initial_model_cachet;

namespace IctMinisat
{
class Solver;
}

struct ic3_resultt
{
  enum class outcomet
  {
    PROVED,
    REFUTED
  } outcome;

  /// When REFUTED, the number of states in the counterexample trace:
  /// the trace has states at timeframes 0, ..., length - 1, and the
  /// property-violating state is at timeframe length - 1.
  /// The trace is genuine, but not guaranteed to be a shortest
  /// counterexample: obligations are processed by frame level, not by
  /// depth, so a longer chain of predecessors may reach an initial
  /// state before a minimal-length one is explored.
  std::size_t counterexample_length = 0;

  /// When REFUTED, the cubes of the obligation chain that reached an
  /// initial state, one per timeframe 0, ..., length - 1 (empty when the
  /// initial state itself is bad). Partial: unset latches are don't-cares.
  std::vector<cubet> counterexample_cubes;

  static ic3_resultt proved()
  {
    return {outcomet::PROVED, 0, {}};
  }

  static ic3_resultt
  refuted(std::size_t counterexample_length, std::vector<cubet> cubes = {})
  {
    return {outcomet::REFUTED, counterexample_length, std::move(cubes)};
  }
};

/// The IC3 solver uses per-frame SAT solvers via CNF replay.
/// The netlist is encoded once into a cnf_clause_listt, then replayed
/// into each per-frame solver. The per-frame solvers use IC3's MiniSAT,
/// whose releaseVar allows disposable activation literals without
/// unbounded solver growth, and keep their learnt clauses for the
/// whole run.
///
/// Frames are kept as deltas: a clause stored at level j holds in
/// F_i for all i <= j, and the solver for level i contains the
/// clauses of all levels >= i. F_0 additionally contains the initial
/// state constraint.
class ic3_solvert
{
public:
  ic3_solvert(
    const netlistt &,
    literalt property_literal,
    message_handlert &message_handler);

  ~ic3_solvert();

  /// Run the IC3 algorithm. Returns PROVED or REFUTED; when refuted,
  /// the result includes the length of the counterexample trace.
  ic3_resultt solve();

  /// The latch bit (symbol, bit index) and its value that a literal of
  /// a counterexample cube sets; empty for other literals.
  std::optional<std::tuple<irep_idt, std::size_t, bool>>
    latch_bit(literalt) const;

  /// After PROVED, the clauses of the frame that has converged, over the
  /// latches of the netlist. They hold in all initial states that satisfy the
  /// constraints. With needs_property(), only their conjunction with the
  /// property is inductive.
  std::vector<clauset> invariant(const netlistt &) const;
  bool needs_property() const;

  /// Keep the obligation chain so that a refutation carries its cubes.
  bool record_chain = false;

private:
  message_handlert &message_handler;

  struct frame_clauset;

  static bool subsumes(const frame_clauset &a, const frame_clauset &b);

  void initialize_base_cnf(const netlistt &, const bmc_mapt &, literalt);
  void collect_latches_and_inputs(const netlistt &, const bmc_mapt &);
  void initialize_next_property(const netlistt &, const bmc_mapt &, literalt);
  void initialize_init_solver();
  void collect_fixed_initial_values(const netlistt &, const bmc_mapt &);

  bool initial_state_is_bad();
  std::optional<ic3_resultt> block_frame(std::size_t level);
  std::optional<cubet> solve_relative(std::size_t level, const cubet &);
  std::optional<cubet> solve_bad(std::size_t level);
  bool property_is_inductive(std::size_t level);
  cubet generalize(std::size_t level, cubet cube);
  bool enumerates_values(cubet);
  bool init_intersects(const cubet &);
  bool is_blocked(const cubet &, std::size_t level);
  void add_clause(std::size_t level, const clauset &clause);
  void new_frame();
  std::size_t number_of_frames() const;
  bool propagate();

  cubet core;

  std::size_t num_queries = 0, num_lifts = 0, num_clauses_added = 0;
  std::size_t total_clauses() const;
  double average_clause_size() const;

  struct latch_infot
  {
    literalt current, next;
  };

  std::vector<latch_infot> latches;
  // the (symbol, bit index) of each latch, parallel to latches
  std::vector<std::pair<irep_idt, std::size_t>> latch_bits;
  std::unordered_map<unsigned, std::size_t> current_to_latch;

  null_message_handlert solver_message_handler;

  std::unique_ptr<recording_cnft> base_cnf;
  bvt init_units;

  // Conjunction of the invariant constraints at the current frame.
  // Asserted as a unit clause in the frame and init solvers and added
  // to every lift target, but NOT asserted in the lifting solver —
  // see the constructor.
  literalt constraint_lit = const_literal(true);

  void replay_base_cnf(cnft &dest, bool with_init);

  std::unique_ptr<satcheck_no_simplifiert> init_solver;
  std::unique_ptr<initial_model_cachet> init_model;

  std::vector<tvt> init_values;
  bool init_is_unique_state = false;

  std::unique_ptr<IctMinisat::Solver> lift_minisat;

  bvt input_lits;

  std::vector<std::unique_ptr<IctMinisat::Solver>> frame_solvers;

  std::vector<std::vector<frame_clauset>> frame_clauses;

  std::unique_ptr<IctMinisat::Solver> new_minisat_solver();

  IctMinisat::Solver &get_solver(std::size_t level);

  literalt prop_current;

  // The property in the successor state, for any inputs in that state.
  // Its gates are in next_cnf, whose variables extend those of base_cnf.
  literalt prop_next;
  std::unique_ptr<recording_cnft> next_cnf;

  // The property has been shown to hold in the frames up to this level
  // by property_is_inductive, and need not follow from their clauses.
  std::size_t inductive_level = 0;

  // Max CTG (counterexample-to-generalization) attempts per generalize call
  static constexpr std::size_t CTG_MAX = 0;
  // Max join steps (intersection with predecessor) before giving up
  static constexpr std::size_t JOIN_MAX = 3;
  // Max consecutive MIC literal-drop failures before early termination
  static constexpr std::size_t MIC_FAIL_MAX = 2;

  // Bad cubes to block in a frame before property_is_inductive is tried.
  // Clauses learned from a few cubes help later frames to converge.
  static constexpr std::size_t INDUCTIVE_CUBES = 32;
  // Conflict limit for property_is_inductive
  static constexpr int INDUCTIVE_CONFLICTS = 20000;

  static constexpr bool WITH_NEGATED_CUBE = true;

  // The cubes at which generalize gave up, by the variables of their latches.
  std::map<std::vector<unsigned>, cubet> given_up;

  std::vector<float> lit_activity;

  literalt to_next(literalt l) const;

  cubet extract_state(const IctMinisat::Solver &);

  cubet lift(
    const IctMinisat::Solver &query_solver,
    const cubet &full_state,
    const bvt &target_clause);

  bool relative_induction(
    std::size_t level,
    const cubet &cube,
    cubet *predecessor,
    bool lift_predecessor);

  void repair_init(const cubet &cube, cubet &reduced);

  bool ctg_down(std::size_t level, cubet &cand, std::size_t &ctg_budget);
};

#endif // CPROVER_NEW_IC3_IC3_SOLVER_H
