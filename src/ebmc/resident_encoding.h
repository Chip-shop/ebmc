/*******************************************************************\

Module: Resident BMC Encodings

Author: EBMC contributors

\*******************************************************************/

/// \file
/// The resident encoding of a resident session. The base of a word-level
/// BMC check, the unwound transition system and the background assumptions
/// that precede the queried properties, is converted once per key. In live
/// mode, checks then run as guarded queries on one live solver: MiniSAT
/// with assumptions, or a `yices-smt2 --incremental` process with one scope
/// per check. A query that the live context cannot take runs on a fresh
/// solver into which the base is replayed.

#ifndef CPROVER_EBMC_RESIDENT_ENCODING_H
#define CPROVER_EBMC_RESIDENT_ENCODING_H

#include <util/expr_util.h>
#include <util/mathematical_expr.h>
#include <util/message.h>
#include <util/namespace.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <solvers/flattening/boolbv.h>
#include <solvers/sat/cnf.h>
#include <solvers/smt2/smt2_dec.h>

#include <chrono>
#include <list>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

class cmdlinet;

/// Forwards to a target that is switched per check, so that state that
/// outlives a check never refers to that check's handler
class forwarding_message_handlert : public message_handlert
{
public:
  void set_target(message_handlert *_target)
  {
    target = _target;
    if(target != nullptr)
      set_verbosity(target->get_verbosity());
  }

  void print(unsigned level, const std::string &message) override
  {
    if(target != nullptr)
      target->print(level, message);
  }

  void print(unsigned level, const xmlt &xml) override
  {
    if(target != nullptr)
      target->print(level, xml);
  }

  void print(unsigned level, const jsont &json) override
  {
    if(target != nullptr)
      target->print(level, json);
  }

  void print(
    unsigned level,
    const std::string &message,
    const source_locationt &location) override
  {
    if(target != nullptr)
      target->print(level, message, location);
  }

  void flush(unsigned level) override
  {
    if(target != nullptr)
      target->flush(level);
  }

private:
  message_handlert *target = nullptr;
};

/// A CNF sink that records the operations of the base conversion and
/// forwards every operation to a backend solver that can be replaced.
/// Gates are encoded by cnft, exactly as for the backend used directly.
class resident_cnft : public cnf_solvert
{
public:
  explicit resident_cnft(message_handlert &message_handler)
    : cnf_solvert(message_handler)
  {
  }

  /// Replays the recorded operations into \p backend; numbering
  /// continues above the base.
  void attach(cnft &backend);
  void detach()
  {
    backend = nullptr;
  }

  /// Everything after this is query-local.
  void end_recording()
  {
    recording = false;
    base_variables = _no_variables;
  }

  /// the encoded payload of the base: 4 bytes per literal and variable
  std::size_t base_bytes() const
  {
    return 4 * (literals + base_variables);
  }

  /// the same measure for the literals and variables since the last attach
  std::size_t added_bytes() const
  {
    return 4 * (added + _no_variables - base_variables);
  }

  std::size_t base_variable_count() const
  {
    return base_variables;
  }

  // propt
  void lcnf(const bvt &bv) override;
  std::string solver_text() const override;
  tvt l_get(literalt a) const override;
  void set_assignment(literalt a, bool value) override;
  bool is_in_conflict(literalt l) const override;
  bool has_is_in_conflict() const override;
  bool has_assumptions() const override;
  void set_frozen(literalt) override;
  void set_time_limit_seconds(uint32_t) override;

protected:
  resultt do_prop_solve(const bvt &assumptions) override;

private:
  cnft *backend = nullptr;
  bool recording = true;
  std::size_t base_variables = 0;
  std::size_t literals = 0, added = 0;

  // the recorded base: clauses and frozen literals, in order
  struct opt
  {
    bool frozen;
    std::size_t variables; // the variable count at this operation
    bvt literals;
  };
  std::vector<opt> ops;
};

/// boolbvt with a copy constructor that rebinds the members that refer
/// to the converter itself
class resident_boolbvt : public boolbvt
{
public:
  resident_boolbvt(
    const namespacet &_ns,
    propt &_prop,
    message_handlert &_message_handler)
    : boolbvt(_ns, _prop, _message_handler)
  {
  }

  resident_boolbvt(const resident_boolbvt &other);
  resident_boolbvt &operator=(const resident_boolbvt &) = delete;

  /// true if this converter has post-processing work (arrays, quantifiers,
  /// typed equalities) or converting \p expr may create it
  bool may_defer(const exprt &expr) const
  {
    return arrays.size() != 0 || !quantifier_list.empty() || !typemap.empty() ||
           has_subexpr(
             expr,
             [this](const exprt &e)
             {
               return e.id() == ID_forall || e.id() == ID_exists ||
                      e.id() == ID_function_application ||
                      is_unbounded_array(e.type());
             });
  }
};

/// What a base encodes; compared in full on lookup. A context is never
/// shared across depths, phases or background assumptions.
struct resident_keyt
{
  transt trans;
  std::size_t frames;
  irep_idt main_module;
  std::string phase; // "bmc" or "kind-base"
  bool yices;
  std::vector<exprt> background; // normalized properties, in order

  bool operator==(const resident_keyt &other) const
  {
    return frames == other.frames && main_module == other.main_module &&
           phase == other.phase && yices == other.yices &&
           background == other.background && trans == other.trans;
  }
};

/// One resident base (one key)
struct resident_baset
{
  explicit resident_baset(resident_keyt _key) : key(std::move(_key))
  {
  }

  resident_keyt key;

  // owned, so that nothing refers to the creating check's model copy
  symbol_tablet symbol_table;
  std::unique_ptr<namespacet> ns;
  forwarding_message_handlert messages;
  // MiniSAT: the recorded clauses and the converter after the base
  std::unique_ptr<resident_cnft> sink;
  std::unique_ptr<resident_boolbvt> converter;
  // SMT2: the converted base
  std::unique_ptr<smt2_dect> smt2;
  // the timeframe handles of the background properties, in order
  std::vector<exprt::operandst> background_handles;
  bool requires_lasso_constraints = false;

  /// the encoded payload
  std::size_t bytes() const
  {
    return sink != nullptr ? sink->base_bytes() : smt2->body_size();
  }
};

/// A decision procedure that scopes everything a query asserts under its
/// activation literal. Permanent constraints become `guard => constraint`,
/// and every solve assumes the guard. Old guards stay unconstrained, so
/// they impose nothing on later queries.
class guarded_decision_proceduret : public decision_proceduret
{
public:
  guarded_decision_proceduret(decision_proceduret &_solver, exprt _guard)
    : solver(_solver), guard(std::move(_guard))
  {
  }

  void set_to(const exprt &expr, bool value) override
  {
    solver.set_to_true(implies_exprt{guard, value ? expr : not_exprt{expr}});
  }
  exprt handle(const exprt &expr) override
  {
    return solver.handle(expr);
  }
  exprt get(const exprt &expr) const override
  {
    return solver.get(expr);
  }
  void print_assignment(std::ostream &out) const override
  {
    solver.print_assignment(out);
  }
  std::string decision_procedure_text() const override
  {
    return solver.decision_procedure_text();
  }
  std::size_t get_number_of_solver_calls() const override
  {
    return solver.get_number_of_solver_calls();
  }

protected:
  resultt dec_solve(const exprt &assumption) override
  {
    return solver(
      assumption.is_nil() ? guard : exprt{and_exprt{guard, assumption}});
  }

  decision_proceduret &solver;
  exprt guard;
};

/// Bounds every solve by the check's deadline: there is no solve after it,
/// and MiniSAT (\p prop) gets the time that is left, in whole seconds, at
/// least one. It may own the solver and the base that a solver continues.
class deadline_decision_proceduret : public decision_proceduret
{
public:
  using deadlinet = std::chrono::steady_clock::time_point;

  deadline_decision_proceduret(
    decision_proceduret &_solver,
    propt *_prop,
    deadlinet _deadline)
    : solver(_solver), prop(_prop), deadline(_deadline)
  {
  }

  deadline_decision_proceduret(
    std::unique_ptr<decision_proceduret> _base,
    std::unique_ptr<decision_proceduret> _owned,
    propt *_prop,
    deadlinet _deadline)
    : base(std::move(_base)),
      owned(std::move(_owned)),
      solver(*owned),
      prop(_prop),
      deadline(_deadline)
  {
  }

  void set_to(const exprt &expr, bool value) override
  {
    solver.set_to(expr, value);
  }
  exprt handle(const exprt &expr) override
  {
    return solver.handle(expr);
  }
  exprt get(const exprt &expr) const override
  {
    return solver.get(expr);
  }
  void print_assignment(std::ostream &out) const override
  {
    solver.print_assignment(out);
  }
  std::string decision_procedure_text() const override
  {
    return solver.decision_procedure_text();
  }
  std::size_t get_number_of_solver_calls() const override
  {
    return solver.get_number_of_solver_calls();
  }
  const decision_proceduret &wrapped() const
  {
    return solver;
  }

protected:
  resultt dec_solve(const exprt &assumption) override
  {
    const auto left = std::chrono::ceil<std::chrono::seconds>(
      deadline - std::chrono::steady_clock::now());
    if(left.count() <= 0)
      return resultt::D_ERROR;
    if(prop != nullptr)
      prop->set_time_limit_seconds(static_cast<uint32_t>(left.count()));
    return solver(assumption);
  }

  // the base outlives the solver that continues it
  std::unique_ptr<decision_proceduret> base, owned;
  decision_proceduret &solver;
  propt *prop;
  deadlinet deadline;
};

/// The live solver of a session, on one base
struct live_contextt
{
  resident_baset *base = nullptr;
  // MiniSAT
  std::unique_ptr<cnft> backend;
  std::optional<resident_boolbvt> converter;
  // Yices: checks are scopes on one yices-smt2 --incremental process
  std::shared_ptr<smt2_live_sessiont> session;
  std::size_t guards = 0;
};

/// The resident bases and the live context of a session
class resident_encodingt
{
public:
  /// At most 2 bases; in live mode, the inactive ones (all but the one in
  /// use) within 256 MiB of encoded payload
  static constexpr std::size_t max_bases = 2;
  static constexpr std::size_t inactive_budget = std::size_t{256} << 20;

  /// most recently used first; the back is evicted
  std::list<resident_baset> bases;

  /// Off is for debugging: a resident check without bases. In live mode,
  /// there is at most one live context. It is replaced on a key change,
  /// after a failed query, at 32 guards, or when its growth reaches a
  /// quarter of the base (1 MiB at least).
  bool live = true;
  static constexpr std::size_t max_guards = 32;
  std::optional<live_contextt> live_context;

  // set for each check
  const cmdlinet *cmdline = nullptr;
  /// "bmc", or "kind-base" while k-induction checks its base
  std::string phase = "bmc";
  std::set<irep_idt> injected_properties;
  /// the deadline of every solver call of the check
  std::optional<std::chrono::steady_clock::time_point> deadline;
  /// set when the live solver did not close a query's scope
  bool scope_failed = false;
  /// set when the check reached its results after its deadline
  bool expired = false;

  /// drops the live context and the check's base, which is at the front
  void discard_primary();
};

/// The resident encoding of the calling thread's current check, null
/// outside a resident session
resident_encodingt *resident_encoding();

/// The commit point of a resident check's results: true, and nothing is
/// published, when its deadline has passed
bool resident_deadline_expired();

/// While alive, word-level BMC on this thread uses \p store
class resident_encoding_scopet
{
public:
  explicit resident_encoding_scopet(resident_encodingt &store);
  ~resident_encoding_scopet();
  resident_encoding_scopet(const resident_encoding_scopet &) = delete;
  resident_encoding_scopet &
  operator=(const resident_encoding_scopet &) = delete;

private:
  resident_encodingt *previous;
};

#endif // CPROVER_EBMC_RESIDENT_ENCODING_H
