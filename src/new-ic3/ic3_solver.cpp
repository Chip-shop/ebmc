/*******************************************************************\

Module: IC3 Solver

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Per-frame SAT solver infrastructure for IC3/PDR, operating on
/// the netlist (AIG) encoding of the transition system.

#include "ic3_solver.h"

#include <util/invariant.h>

#include <ic3/minisat/minisat/core/Solver.h>
#include <solvers/sat/cnf_clause_list.h>
#include <solvers/sat/satcheck.h>
#include <trans-netlist/bmc_map.h>
#include <trans-netlist/unwind_netlist.h>

#include "initial_model_cache.h"

#include <algorithm>
#include <chrono>
#include <iomanip>
#include <limits>
#include <queue>
#include <unordered_set>

/// A cnf_clause_listt that can be instantiated (provides missing virtuals).
class recording_cnft : public cnf_clause_listt
{
public:
  explicit recording_cnft(message_handlert &mh) : cnf_clause_listt(mh)
  {
  }
  bool is_in_conflict(literalt) const override
  {
    return false;
  }
  void set_assignment(literalt, bool) override
  {
  }
};

/// A frame clause: literals sorted by literal code, plus a Bloom-style
/// signature for constant-time subsumption rejection.
struct ic3_solvert::frame_clauset
{
  clauset clause; // sorted by literalt::get()
  // Bloom signature: each literal sets bit (lit_code & 63). 64 bits
  // matches the register width on x86-64, giving a single-instruction
  // shift and a cheap early-reject in subsumes().
  uint64_t sig;

  explicit frame_clauset(clauset c) : clause(std::move(c))
  {
    std::sort(
      clause.begin(),
      clause.end(),
      [](literalt a, literalt b) { return a.get() < b.get(); });
    sig = 0;
    for(auto l : clause)
      sig |= uint64_t(1) << (l.get() & 63);
  }

  bool operator==(const frame_clauset &other) const
  {
    return clause == other.clause;
  }
};

clauset negate_cube(const cubet &cube)
{
  clauset clause;
  clause.reserve(cube.size());
  for(auto l : cube)
    clause.push_back(!l);
  return clause;
}

/// Check if clause a subsumes clause b (a ⊆ b as literal sets).
/// Both literal vectors must be sorted by literal code.
bool ic3_solvert::subsumes(
  const ic3_solvert::frame_clauset &a,
  const ic3_solvert::frame_clauset &b)
{
  if(a.clause.size() > b.clause.size())
    return false;
  if((a.sig & ~b.sig) != 0)
    return false;
  return std::includes(
    b.clause.begin(),
    b.clause.end(),
    a.clause.begin(),
    a.clause.end(),
    [](literalt x, literalt y) { return x.get() < y.get(); });
}

/// Translate a (non-constant) CBMC literal to an IC3-MiniSAT literal.
static inline IctMinisat::Lit to_minisat(literalt l)
{
  return IctMinisat::mkLit(l.var_no(), l.sign());
}

/// Add a clause of CBMC literals to an IC3-MiniSAT solver.
/// Tautologies are skipped; false literals are dropped.
static void add_minisat_clause(IctMinisat::Solver &S, const bvt &clause)
{
  IctMinisat::vec<IctMinisat::Lit> mc;
  for(auto l : clause)
  {
    if(l.is_true())
      return;
    if(!l.is_false())
      mc.push(to_minisat(l));
  }
  S.addClause(mc);
}

// ============================================================
// ic3_solvert implementation
// ============================================================

void ic3_solvert::initialize_base_cnf(
  const netlistt &netlist,
  const bmc_mapt &bmc_map,
  literalt prop_netlist_lit)
{
  {
    // We ask unwind() not to assert the in-state AIG constraints.
    // In the lifting solver they would weaken lift()'s
    // implication "cube ∧ inputs ∧ T ⇒ target" to hold only modulo the
    // constraints, admitting constraint-violating states into widened
    // cubes and hence spurious counterexample chains.
    // The transition relation T is assumed to the left-total, which
    // avoids that a state in s with no successor under i satisfies
    // s ∧ i ∧ T ⇒ cube' vacuously.
    messaget message{message_handler};
    unwind_optionst unwind_options;
    unwind_options.add_initial_state = false;
    unwind_options.add_constraints = false; // see comment above
    ::unwind(netlist, bmc_map, message, *base_cnf, unwind_options, 0);
  }

  prop_current = bmc_map.translate(0, prop_netlist_lit);

  // The initial state constraint, as unit clauses.
  for(auto n : netlist.initial)
  {
    literalt l = bmc_map.translate(0, n);
    if(!l.is_true())
      init_units.push_back(l);
  }

  // The conjunction of the invariant constraints, as a literal at the
  // current frame. It is asserted as a unit clause in the frame and
  // init solvers, weakens the property (a bad state must satisfy the
  // constraints), and is added to every lift target, so that the
  // unsatisfiable core proves "cube ∧ inputs ⊨ target ∧ constraints"
  // unconditionally: no widened cube can contain a
  // constraint-violating state. Together this makes every obligation
  // chain a genuine constraint-satisfying counterexample: the initial
  // state satisfies the constraints via the init solver, each lifted
  // cube via its lift core, each unlifted (full-state) cube via the
  // constraint unit in the frame solver that produced it, and the bad
  // state via the weakened property.
  if(!netlist.constraints.empty())
  {
    literalt c_all = const_literal(true);
    for(auto c : netlist.constraints)
      c_all = base_cnf->land(c_all, bmc_map.translate(0, c));

    if(!c_all.is_true())
    {
      constraint_lit = c_all;

      // weaken the property: bad = c_all ∧ ¬P
      prop_current = base_cnf->lor(!c_all, prop_current);
    }
  }
}

void ic3_solvert::collect_latches_and_inputs(
  const netlistt &netlist,
  const bmc_mapt &bmc_map)
{
  // Collect latch and input literals.
  for(auto v_it : netlist.var_map.sorted())
  {
    const var_mapt::vart &var = v_it->second;
    if(var.is_latch())
    {
      for(std::size_t i = 0; i < var.bits.size(); ++i)
      {
        const auto &bit = var.bits[i];
        literalt current = bmc_map.translate(0, bit.current);
        if(current.is_constant())
          continue;
        literalt next = bmc_map.translate(0, bit.next);
        current_to_latch[current.var_no()] = latches.size();
        latches.push_back({current, next});
        latch_bits.emplace_back(v_it->first, i);
      }
    }
    else if(var.is_input() || var.is_nondet())
    {
      for(const auto &bit : var.bits)
      {
        literalt current = bmc_map.translate(0, bit.current);
        if(!current.is_constant())
          input_lits.push_back(current);
      }
    }
  }

  lit_activity.resize(latches.size(), 0.0f);
}

void ic3_solvert::initialize_next_property(
  const netlistt &netlist,
  const bmc_mapt &bmc_map,
  literalt prop_netlist_lit)
{
  next_cnf = std::make_unique<recording_cnft>(message_handler);
  next_cnf->set_no_variables(base_cnf->no_variables());

  // Copy the cone of the property and the constraints, with the next-state
  // values for the latches. The nodes are in dependency order.
  bvt roots = netlist.constraints;
  roots.push_back(prop_netlist_lit);

  std::vector<bool> cone(netlist.number_of_nodes());
  const auto mark = [&cone](literalt l)
  {
    if(!l.is_constant())
      cone[l.var_no()] = true;
  };

  for(auto root : roots)
    mark(root);

  for(std::size_t n = cone.size(); n-- > 0;)
    if(cone[n] && netlist.nodes[n].is_and())
    {
      mark(netlist.nodes[n].a);
      mark(netlist.nodes[n].b);
    }

  std::vector<literalt> copy(cone.size());
  const auto next = [&copy](literalt l)
  { return l.is_constant() ? l : copy[l.var_no()] ^ l.sign(); };

  for(std::size_t n = 0; n < cone.size(); n++)
  {
    if(!cone[n])
      continue;

    const auto &node = netlist.nodes[n];
    const auto current = bmc_map.translate(0, literalt(n, false));

    if(node.is_and())
      copy[n] = next_cnf->land(next(node.a), next(node.b));
    else if(current_to_latch.count(current.var_no()) != 0)
      copy[n] = to_next(current);
    else
      copy[n] = next_cnf->new_variable();
  }

  // As prop_current, weakened by the constraints.
  prop_next = next(prop_netlist_lit);
  for(auto c : netlist.constraints)
    prop_next = next_cnf->lor(prop_next, !next(c));
}

void ic3_solvert::initialize_init_solver()
{
  // Create the initial state solver.
  init_solver =
    std::make_unique<satcheck_no_simplifiert>(solver_message_handler);
  replay_base_cnf(*init_solver, true);
  if(!constraint_lit.is_true())
    init_solver->lcnf({constraint_lit});

  std::vector<literalt::var_not> observed;
  observed.reserve(latches.size() + input_lits.size());
  for(const auto &latch : latches)
    observed.push_back(latch.current.var_no());
  for(literalt input : input_lits)
    observed.push_back(input.var_no());
  init_model =
    std::make_unique<initial_model_cachet>(*init_solver, std::move(observed));

  // Create lifting solver using IC3's MiniSAT (has releaseVar).
  lift_minisat = new_minisat_solver();
}

void ic3_solvert::collect_fixed_initial_values(
  const netlistt &netlist,
  const bmc_mapt &bmc_map)
{
  init_values.resize(latches.size(), tvt::unknown());

  // Initial conditions and invariant constraints hold in the initial
  // solver. A true AND forces both operands; stop at any other gate.
  // This computes a subset of the forced latch values without SAT probes.
  bvt pending = netlist.initial;
  pending.insert(
    pending.end(), netlist.constraints.begin(), netlist.constraints.end());
  std::vector<bool> expanded(netlist.number_of_nodes());
  while(!pending.empty())
  {
    const auto literal = pending.back();
    pending.pop_back();
    if(literal.is_constant())
      continue;

    const auto &node = netlist.get_node(literal);
    if(node.is_and())
    {
      if(!literal.sign() && !expanded[literal.var_no()])
      {
        expanded[literal.var_no()] = true;
        pending.push_back(node.a);
        pending.push_back(node.b);
      }
      continue;
    }

    const auto current = bmc_map.translate(0, literal);
    const auto index = current_to_latch.find(current.var_no());
    if(index != current_to_latch.end())
      init_values[index->second] =
        tvt(current.sign() == latches[index->second].current.sign());
  }

  // Before accepting a syntactically consistent cube, check that the
  // initial state actually exists. Otherwise use the exact SAT fallback.
  const bool all_fixed = std::none_of(
    init_values.begin(), init_values.end(), [](tvt v) { return v.is_unknown(); });
  init_is_unique_state =
    all_fixed && init_solver->prop_solve(bvt{}) == propt::resultt::P_SATISFIABLE;
}

ic3_solvert::ic3_solvert(
  const netlistt &netlist,
  literalt prop_netlist_lit,
  message_handlert &message_handler)
  : message_handler(message_handler)
{
  // Encode the netlist into CNF: one timeframe only — the next-state
  // functions are nodes in the same variable space.
  base_cnf = std::make_unique<recording_cnft>(message_handler);
  bmc_mapt bmc_map(netlist, 1, *base_cnf);
  initialize_base_cnf(netlist, bmc_map, prop_netlist_lit);
  collect_latches_and_inputs(netlist, bmc_map);
  initialize_next_property(netlist, bmc_map, prop_netlist_lit);
  initialize_init_solver();
  collect_fixed_initial_values(netlist, bmc_map);

  // F_0
  frame_clauses.emplace_back();

  messaget message{message_handler};
  message.statistics() << "IC3: " << latches.size() << " latches, "
                       << base_cnf->no_variables() << " variables, "
                       << base_cnf->no_clauses() << " clauses" << messaget::eom;
}

ic3_solvert::~ic3_solvert() = default;

std::size_t ic3_solvert::number_of_frames() const
{
  return frame_clauses.size();
}

std::size_t ic3_solvert::total_clauses() const
{
  std::size_t n = 0;
  for(const auto &f : frame_clauses)
    n += f.size();
  return n;
}

double ic3_solvert::average_clause_size() const
{
  std::size_t n = 0, lits = 0;
  for(const auto &f : frame_clauses)
    for(const auto &c : f)
    {
      n++;
      lits += c.clause.size();
    }
  return n == 0 ? 0.0 : double(lits) / double(n);
}

void ic3_solvert::replay_base_cnf(cnft &dest, bool with_init)
{
  dest.set_no_variables(base_cnf->no_variables());
  for(const auto &clause : base_cnf->get_clauses())
    dest.lcnf(clause);
  if(with_init)
    for(auto l : init_units)
      dest.lcnf({l});
}

literalt ic3_solvert::to_next(literalt l) const
{
  auto it = current_to_latch.find(l.var_no());
  PRECONDITION(it != current_to_latch.end());
  const auto &latch = latches[it->second];
  // l might be positive or negative relative to latch.current
  return latch.next ^ (l.sign() != latch.current.sign());
}

std::optional<std::tuple<irep_idt, std::size_t, bool>>
ic3_solvert::latch_bit(literalt l) const
{
  // cube literals are latch.current or its negation (extract_state)
  const auto it = current_to_latch.find(l.var_no());
  if(it == current_to_latch.end())
    return {};
  const auto &[id, bit] = latch_bits[it->second];
  return std::make_tuple(
    id, bit, l.sign() == latches[it->second].current.sign());
}

std::vector<clauset> ic3_solvert::invariant(const netlistt &netlist) const
{
  // propagate has stopped at the first level without clauses of its own
  std::size_t level = 1;
  while(!frame_clauses.at(level).empty())
    level++;

  std::vector<clauset> result;
  for(std::size_t j = level; j < frame_clauses.size(); j++)
    for(const auto &frame_clause : frame_clauses[j])
    {
      auto &clause = result.emplace_back();
      for(auto l : frame_clause.clause)
      {
        const auto bit = latch_bit(l);
        INVARIANT(bit.has_value(), "frame clauses are over the latches");
        const auto &[id, bit_nr, value] = *bit;
        clause.push_back(netlist.var_map.get_current(id, bit_nr) ^ !value);
      }
    }
  return result;
}

bool ic3_solvert::needs_property() const
{
  // Otherwise, the clauses of the last frame, and hence the invariant, imply
  // the property.
  return inductive_level + 1 == frame_clauses.size();
}

cubet ic3_solvert::extract_state(const IctMinisat::Solver &S)
{
  cubet cube;
  cube.reserve(latches.size());
  for(const auto &latch : latches)
  {
    auto val = S.modelValue(to_minisat(latch.current));
    if(val == IctMinisat::l_True)
      cube.push_back(latch.current);
    else if(val == IctMinisat::l_False)
      cube.push_back(!latch.current);
    // skip don't-care (unknown) bits — smaller cubes
  }
  return cube;
}

void ic3_solvert::new_frame()
{
  frame_clauses.emplace_back();
}

std::unique_ptr<IctMinisat::Solver> ic3_solvert::new_minisat_solver()
{
  auto S = std::make_unique<IctMinisat::Solver>();
  auto nv = base_cnf->no_variables();
  while(S->nVars() < (int)nv)
    S->newVar();
  for(const auto &clause : base_cnf->get_clauses())
    add_minisat_clause(*S, clause);
  // Restrict decisions to latch and input variables. AIG gates use
  // full Tseitin encoding, so BCP totalizes any latch+input assignment.
  for(IctMinisat::Var v = 0; v < S->nVars(); v++)
    S->setDecisionVar(v, false);
  for(const auto &latch : latches)
    S->setDecisionVar(latch.current.var_no(), true);
  for(auto l : input_lits)
    S->setDecisionVar(l.var_no(), true);
  return S;
}

IctMinisat::Solver &ic3_solvert::get_solver(std::size_t level)
{
  while(frame_solvers.size() <= level)
    frame_solvers.emplace_back();
  auto &fs = frame_solvers[level];
  if(!fs)
  {
    fs = new_minisat_solver();
    if(!constraint_lit.is_true())
      add_minisat_clause(*fs, {constraint_lit});
    if(level <= inductive_level)
      add_minisat_clause(*fs, {prop_current});
    if(level == 0)
      for(auto l : init_units)
        add_minisat_clause(*fs, {l});
    for(std::size_t j = level; j < frame_clauses.size(); j++)
      for(const auto &cl : frame_clauses[j])
        add_minisat_clause(*fs, cl.clause);
  }
  return *fs;
}

void ic3_solvert::add_clause(std::size_t level, const clauset &clause)
{
  PRECONDITION(level < frame_clauses.size());

  frame_clauset new_clause(clause);

  // Redundant if subsumed by a clause at the same or a higher level.
  for(std::size_t j = level; j < frame_clauses.size(); j++)
    for(const auto &existing : frame_clauses[j])
      if(subsumes(existing, new_clause))
        return;

  // Remove clauses the new one subsumes; they are at levels <= level,
  // where the new clause is active as well. The subsumed clauses stay
  // in already-built solvers, which is harmless.
  for(std::size_t j = 0; j <= level; j++)
  {
    auto &cls = frame_clauses[j];
    cls.erase(
      std::remove_if(
        cls.begin(),
        cls.end(),
        [&](const frame_clauset &c) { return subsumes(new_clause, c); }),
      cls.end());
  }

  for(std::size_t i = 0; i <= level && i < frame_solvers.size(); i++)
    if(frame_solvers[i])
      add_minisat_clause(*frame_solvers[i], new_clause.clause);

  frame_clauses[level].push_back(std::move(new_clause));
  num_clauses_added++;
}

bool ic3_solvert::is_blocked(const cubet &cube, std::size_t level)
{
  // The cube is blocked iff some frame clause subsumes its negation.
  frame_clauset negated(negate_cube(cube));

  for(std::size_t j = level; j < frame_clauses.size(); j++)
    for(const auto &clause : frame_clauses[j])
      if(subsumes(clause, negated))
        return true;

  return false;
}

bool ic3_solvert::initial_state_is_bad()
{
  bvt assumptions = {!prop_current};
  return init_solver->prop_solve(assumptions) == propt::resultt::P_SATISFIABLE;
}

bool ic3_solvert::init_intersects(const cubet &cube)
{
  // Syntactic check against forced initial values first.
  bool all_bits_known = init_is_unique_state;

  for(auto l : cube)
  {
    auto it = current_to_latch.find(l.var_no());
    if(it == current_to_latch.end())
    {
      all_bits_known = false;
      continue;
    }
    tvt v = init_values[it->second];
    if(v.is_unknown())
    {
      all_bits_known = false;
      continue;
    }
    const auto &latch = latches[it->second];
    bool asserts_true = l.sign() == latch.current.sign();
    if(v.is_true() != asserts_true)
      return false; // contradicts the forced initial value
  }

  if(all_bits_known)
    return true; // consistent with the unique initial state

  // A cached assignment can answer this Boolean question. A cache hit
  // does not make a model available from the native solver.
  if(init_model->matches(*init_solver, cube))
    return true;

  if(init_solver->prop_solve(cube) != propt::resultt::P_SATISFIABLE)
    return false;

  init_model->capture(
    *init_solver,
    [&](literalt literal) { return init_solver->l_get(literal); });
  return true;
}

void ic3_solvert::repair_init(const cubet &cube, cubet &reduced)
{
  if(!init_intersects(reduced))
    return;

  std::unordered_set<unsigned> in_reduced;
  for(auto l : reduced)
    in_reduced.insert(l.get());

  for(auto l : cube)
  {
    if(in_reduced.find(l.get()) != in_reduced.end())
      continue;
    reduced.push_back(l);
    if(!init_intersects(reduced))
      return;
  }

  // cube itself is disjoint from init, so we must have returned above
  UNREACHABLE;
}

cubet ic3_solvert::lift(
  const IctMinisat::Solver &query_solver,
  const cubet &full_state,
  const bvt &target_clause)
{
  auto &S = *lift_minisat;
  using namespace IctMinisat;

  // A tautological target cannot be lifted against.
  for(auto l : target_clause)
    if(l.is_true())
      return full_state;

  // Activation literal for the target clause: act -> target_clause.
  // The negated constraint is part of every target, so that the
  // unsatisfiable core also proves that the lifted cube satisfies the
  // invariant constraints — see the constructor.
  Var act_var = S.newVar();
  Lit act = mkLit(act_var, false);
  {
    vec<Lit> clause;
    clause.push(~act);
    for(auto l : target_clause)
      if(!l.is_false())
        clause.push(to_minisat(l));
    if(!constraint_lit.is_true())
      clause.push(to_minisat(!constraint_lit));
    S.addClause(clause);
  }

  // Solve with act + inputs + state as assumptions
  vec<Lit> assumptions;
  assumptions.push(act);
  for(auto l : input_lits)
  {
    auto val = query_solver.modelValue(to_minisat(l));
    if(val == l_True)
      assumptions.push(to_minisat(l));
    else if(val == l_False)
      assumptions.push(to_minisat(!l));
  }
  for(auto l : full_state)
    assumptions.push(to_minisat(l));

  num_lifts++;
  cubet result;
  if(!S.solve(assumptions))
  {
    // UNSAT — extract minimal state from conflict
    for(auto l : full_state)
    {
      if(S.conflict.has(~to_minisat(l)))
        result.push_back(l);
    }
  }

  // Release activation literal (permanently set ~act, freeing the variable)
  S.releaseVar(~act);

  return result.empty() ? full_state : result;
}

bool ic3_solvert::relative_induction(
  std::size_t level,
  const cubet &cube,
  cubet *predecessor,
  bool lift_predecessor)
{
  // A literal with constant-false next-state function makes the cube
  // trivially unreachable; the solver's conflict would be stale.
  for(auto l : cube)
    if(to_next(l).is_false())
    {
      core = {l};
      repair_init(cube, core);
      return true;
    }

  auto &S = get_solver(level);
  using namespace IctMinisat;

  vec<Lit> assumptions;
  Lit act = lit_Undef;

  if(WITH_NEGATED_CUBE)
  {
    // Activation literal for ¬cube at timeframe 0
    act = mkLit(S.newVar());
    vec<Lit> act_clause;
    act_clause.push(~act);
    for(auto l : cube)
      act_clause.push(to_minisat(!l));
    S.addClause(act_clause);
    assumptions.push(act);
  }

  for(auto l : cube)
  {
    literalt nl = to_next(l);
    if(!nl.is_true())
      assumptions.push(to_minisat(nl));
  }

  num_queries++;
  bool unsat = !S.solve(assumptions);

  if(unsat)
  {
    core.clear();
    for(auto l : cube)
    {
      literalt nl = to_next(l);
      if(!nl.is_true() && S.conflict.has(~to_minisat(nl)))
        core.push_back(l);
    }
    if(core.empty())
      core = cube;
    else
      repair_init(cube, core);
  }
  else if(predecessor != nullptr)
  {
    cubet full_state = extract_state(S);
    if(lift_predecessor)
    {
      // act -> ¬cube'
      bvt target_clause;
      target_clause.reserve(cube.size());
      for(auto l : cube)
        target_clause.push_back(!to_next(l));
      *predecessor = lift(S, full_state, target_clause);
    }
    else
      *predecessor = std::move(full_state);
  }

  if(WITH_NEGATED_CUBE)
  {
    // Release the activation literal
    S.releaseVar(~act);
  }

  return unsat;
}

std::optional<cubet>
ic3_solvert::solve_relative(std::size_t level, const cubet &cube)
{
  cubet predecessor;
  if(relative_induction(level, cube, &predecessor, true))
    return std::nullopt;
  return predecessor;
}

std::optional<cubet> ic3_solvert::solve_bad(std::size_t level)
{
  if(prop_current.is_true())
    return std::nullopt;

  auto &S = get_solver(level);

  IctMinisat::vec<IctMinisat::Lit> assumptions;
  if(!prop_current.is_false())
    assumptions.push(to_minisat(!prop_current));

  num_queries++;
  if(S.solve(assumptions))
  {
    // Lift against the property: act -> prop
    return lift(S, extract_state(S), {prop_current});
  }

  return std::nullopt;
}

/// Decides whether F_level and the property imply the property in the
/// successor state. Then the property holds in F_{level+1}, although its
/// clauses may not say so: a word-level relation such as a <= b has no
/// short CNF over the latches, and blocking the bad states one cube at a
/// time takes exponentially many clauses.
/// The answer is `false' if the conflict limit is reached.
bool ic3_solvert::property_is_inductive(std::size_t level)
{
  if(prop_next.is_true())
    return true;

  IctMinisat::Solver S;
  while(S.nVars() < (int)next_cnf->no_variables())
    S.newVar();

  for(const auto &clause : base_cnf->get_clauses())
    add_minisat_clause(S, clause);
  for(const auto &clause : next_cnf->get_clauses())
    add_minisat_clause(S, clause);
  for(std::size_t j = level; j < frame_clauses.size(); j++)
    for(const auto &cl : frame_clauses[j])
      add_minisat_clause(S, cl.clause);
  if(level == 0)
    for(auto l : init_units)
      add_minisat_clause(S, {l});

  add_minisat_clause(S, {constraint_lit});
  add_minisat_clause(S, {prop_current});
  add_minisat_clause(S, {!prop_next});

  num_queries++;
  S.setConfBudget(INDUCTIVE_CONFLICTS);
  return S.solveLimited({}) == IctMinisat::l_False;
}

bool ic3_solvert::ctg_down(
  std::size_t level,
  cubet &cand,
  std::size_t &ctg_budget)
{
  std::size_t joins = 0;

  while(true)
  {
    if(init_intersects(cand))
      return false;

    cubet predecessor;
    if(relative_induction(level, cand, &predecessor, false))
    {
      cand = core;
      return true;
    }

    // Counterexample-to-generalization: try to block the predecessor.
    // The budget is shared across the enclosing generalize call —
    // unbounded CTG blocking floods the frames with weak clauses.
    if(
      ctg_budget > 0 && level > 0 && !init_intersects(predecessor) &&
      relative_induction(level, predecessor, nullptr, false))
    {
      add_clause(
        std::min(level + 1, frame_clauses.size() - 1), negate_cube(core));
      ctg_budget--;
      continue;
    }

    // Join cand with the predecessor.
    if(++joins > JOIN_MAX)
      return false;
    std::unordered_set<unsigned> pred_lits;
    for(auto l : predecessor)
      pred_lits.insert(l.get());

    cubet joined;
    joined.reserve(cand.size());
    for(auto l : cand)
      if(pred_lits.find(l.get()) != pred_lits.end())
        joined.push_back(l);

    if(joined.empty() || joined.size() >= cand.size())
      return false; // no progress

    cand = std::move(joined);
  }
}

/// Has generalize given up before at a cube with the same latches and other
/// values? Then a few essential literals hide that the other ones can be
/// dropped, and there would be one clause for each value of a word.
bool ic3_solvert::enumerates_values(cubet cube)
{
  std::sort(cube.begin(), cube.end());
  std::vector<unsigned> variables;
  variables.reserve(cube.size());
  for(auto l : cube)
    variables.push_back(l.var_no());

  const auto entry = given_up.emplace(std::move(variables), cube);
  return entry.first->second != cube;
}

cubet ic3_solvert::generalize(std::size_t level, cubet cube)
{
  std::size_t ctg_budget = CTG_MAX;

  // Sort by activity: drop least-active literals first
  std::sort(
    cube.begin(),
    cube.end(),
    [&](literalt a, literalt b)
    {
      auto ia = current_to_latch.find(a.var_no());
      auto ib = current_to_latch.find(b.var_no());
      float aa =
        (ia != current_to_latch.end()) ? lit_activity[ia->second] : 0.0f;
      float ab =
        (ib != current_to_latch.end()) ? lit_activity[ib->second] : 0.0f;
      return aa < ab;
    });

  // MIC: try dropping each literal, with ctg_down deciding whether the
  // remainder is still relatively inductive. On success, ctg_down has
  // shrunk the candidate further via the unsatisfiable core. Literals
  // are ordered by activity, so after several consecutive failures the
  // remaining literals are unlikely to be droppable — give up early,
  // unless the clauses enumerate the values of the same latches.
  std::size_t i = 0, consecutive_fails = 0;
  while(cube.size() > 1 && i < cube.size())
  {
    if(consecutive_fails == MIC_FAIL_MAX && !enumerates_values(cube))
      break;

    cubet cand;
    cand.reserve(cube.size() - 1);
    for(std::size_t j = 0; j < cube.size(); j++)
      if(j != i)
        cand.push_back(cube[j]);

    if(ctg_down(level, cand, ctg_budget))
    {
      cube = std::move(cand); // retry at the same index
      consecutive_fails = 0;
    }
    else
    {
      i++;
      consecutive_fails++;
    }
  }

  // Bump activity for literals that survived generalization
  for(auto l : cube)
  {
    auto it = current_to_latch.find(l.var_no());
    if(it != current_to_latch.end())
      lit_activity[it->second] += 1.0f;
  }

  return cube;
}

bool ic3_solvert::propagate()
{
  for(std::size_t i = 1; i + 1 < frame_clauses.size(); i++)
  {
    // The clauses of F_i's delta; a copy, since pushing mutates the frame.
    auto clauses = frame_clauses[i];

    for(const auto &fc : clauses)
    {
      // The clause itself is in the level-i solver already, so the
      // query F_i ∧ T ∧ cube' needs no activation literal.
      auto &S = get_solver(i);
      cubet cube = negate_cube(fc.clause);

      bool trivially_unsat = false;
      IctMinisat::vec<IctMinisat::Lit> assumptions;
      for(auto l : cube)
      {
        literalt nl = to_next(l);
        if(nl.is_false())
        {
          trivially_unsat = true;
          break;
        }
        if(!nl.is_true())
          assumptions.push(to_minisat(nl));
      }

      num_queries++;
      if(trivially_unsat || !S.solve(assumptions))
      {
        // Holds at F_{i+1}: move the delta entry up. The solvers at
        // levels <= i contain the clause already; only level i+1 needs it.
        auto &cls = frame_clauses[i];
        auto it = std::find(cls.begin(), cls.end(), fc);
        if(it != cls.end())
          cls.erase(it);

        if(i + 1 < frame_solvers.size() && frame_solvers[i + 1])
          add_minisat_clause(*frame_solvers[i + 1], fc.clause);
        frame_clauses[i + 1].push_back(fc);
      }
    }

    if(frame_clauses[i].empty())
      return true; // F_i = F_{i+1}: inductive invariant found
  }

  return false;
}

// ============================================================
// Main IC3 algorithm
// ============================================================

/// A proof obligation: a cube that must be blocked at a given frame level.
struct proof_obligationt
{
  cubet cube;
  std::size_t level;
  // Number of transitions from this cube to the property-violating
  // state; used for the counterexample length when refuting.
  std::size_t depth;
  // the cube's entry in the obligation chain (bookkeeping only)
  std::size_t node;

  bool operator>(const proof_obligationt &other) const
  {
    return level > other.level;
  }
};

std::optional<ic3_resultt> ic3_solvert::block_frame(std::size_t k)
{
  messaget message{message_handler};

  std::priority_queue<
    proof_obligationt,
    std::vector<proof_obligationt>,
    std::greater<proof_obligationt>>
    obligations;
  // obligation chain, kept only when requested: each cube with the index
  // of its successor's entry
  constexpr auto root = std::numeric_limits<std::size_t>::max();
  std::vector<std::pair<cubet, std::size_t>> chain;
  const auto record = [&](const cubet &cube, std::size_t successor)
  {
    if(!record_chain)
      return root;
    chain.emplace_back(cube, successor);
    return chain.size() - 1;
  };

  // the number of bad cubes found in this frame
  std::size_t bad_cubes = 0;

  while(true)
  {
    // Try to avoid blocking many bad cubes, and again whenever their number
    // has doubled.
    if(
      bad_cubes >= INDUCTIVE_CUBES && (bad_cubes & (bad_cubes - 1)) == 0 &&
      property_is_inductive(k - 1))
    {
      for(std::size_t i = 0; i <= k && i < frame_solvers.size(); i++)
        if(frame_solvers[i])
          add_minisat_clause(*frame_solvers[i], {prop_current});
      inductive_level = k;
      return std::nullopt;
    }

    auto bad_cube = solve_bad(k);
    if(!bad_cube.has_value())
      return std::nullopt;

    bad_cubes++;

    // the queue is empty: earlier roots are blocked
    chain.clear();
    obligations.push({bad_cube.value(), k, 0, record(*bad_cube, root)});

    while(!obligations.empty())
    {
      auto [cube, level, depth, node] = obligations.top();
      obligations.pop();

      if(is_blocked(cube, level))
        continue;

      if(init_intersects(cube))
      {
        // The cube contains an initial state, and the bad state is
        // depth transitions away: depth + 1 states in total.
        message.status() << "Property refuted with counterexample of length "
                         << depth + 1 << messaget::eom;
        std::vector<cubet> cubes;
        for(auto n = node; n != root; n = chain[n].second)
          cubes.push_back(chain[n].first);
        return ic3_resultt::refuted(depth + 1, std::move(cubes));
      }

      if(level == 0)
      {
        add_clause(0, negate_cube(cube));
        continue;
      }

      auto pred = solve_relative(level - 1, cube);
      if(pred.has_value())
      {
        obligations.push(
          {pred.value(), level - 1, depth + 1, record(*pred, node)});
        obligations.push({std::move(cube), level, depth, node});
      }
      else
      {
        cubet generalized = generalize(level - 1, core);
        add_clause(level, negate_cube(generalized));

        // Re-queue at level+1 to push the blocking clause higher
        if(level + 1 <= k)
          obligations.push({std::move(cube), level + 1, depth, node});
      }
    }
  }
}

ic3_resultt ic3_solvert::solve()
{
  messaget message{message_handler};

  auto start_time = std::chrono::steady_clock::now();

  // Check: can initial states violate the property?
  if(initial_state_is_bad())
  {
    message.status() << "Property violated in initial state" << messaget::eom;
    return ic3_resultt::refuted(1);
  }

  while(true)
  {
    new_frame();
    std::size_t k = number_of_frames() - 1;

    message.progress() << "IC3: frame " << k << " (" << num_queries
                       << " queries, " << num_lifts << " lifts, "
                       << total_clauses() << " clauses, avg size "
                       << average_clause_size() << ")" << messaget::eom;

    if(auto result = block_frame(k); result.has_value())
      return *result;

    // Propagation: push clauses from F_i to F_{i+1}
    if(propagate())
    {
      auto end_time = std::chrono::steady_clock::now();
      message.status()
        << "IC3: converged at frame " << k << " in " << std::fixed
        << std::setprecision(3)
        << std::chrono::duration<double>(end_time - start_time).count()
        << " seconds (" << num_queries << " queries)" << messaget::eom;
      return ic3_resultt::proved();
    }
  }
}
