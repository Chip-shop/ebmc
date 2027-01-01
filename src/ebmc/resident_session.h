/*******************************************************************\

Module: Resident Proof Sessions

Author: EBMC contributors

\*******************************************************************/

/// \file
/// A session elaborates one hardware design once and then answers
/// property checks on it. A check gives the verdicts of the command line
/// `ebmc <open options> <check options>` on the sources with the inject
/// items inserted. Only typed structures cross this interface. The
/// caller sets EBMC up as the command line does (ebmc_parse_optionst::doit):
/// it registers the languages and installs the format hooks.

#ifndef CPROVER_EBMC_RESIDENT_SESSION_H
#define CPROVER_EBMC_RESIDENT_SESSION_H

#include <util/irep.h>
#include <util/symbol_table.h>

#include <verilog/verilog_undriven_report.h>

#include "ebmc_properties.h"
#include "transition_system.h"

#include <chrono>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <variant>
#include <vector>

class message_handlert;
struct typed_frontend_queryt;

/// The design and its front end. Each field is the command-line option
/// of the same name.
struct resident_open_optionst
{
  std::vector<std::string> files;
  std::vector<std::string> include_paths;      // -I
  std::vector<std::string> defines;            // -D
  std::vector<std::string> library_files;      // -l
  std::vector<std::string> library_dirs;       // -y
  std::vector<std::string> library_extensions; // --libext
  std::optional<std::string> top, module, reset, undriven;
  bool systemverilog = false, vl2smv_extensions = false;
  bool warn_implicit_nets = false, allow_constant_oob_read = false;
  bool ignore_initial = false, initial_zero = false;
  std::optional<unsigned> verbosity;
  /// Live by default: the encoding and the solver stay resident across
  /// checks. Off is for debugging: each check gets a fresh unwinding,
  /// conversion and solver.
  bool live = true;
  /// Keep a typed design and lower a fresh cone for each request.
  bool lazy_elaboration = false;
  /// For the Verilog front end: called with the read-but-undriven nets, and
  /// the policies of individual undriven nets. Exceptions propagate.
  verilog_undriven_reportert undriven_reporter;
  verilog_undriven_overridest undriven_overrides;
  /// Runs once on the elaborated model, before any check. Exceptions
  /// propagate.
  std::function<void(transition_systemt &)> prepare;

  enum class clock_modet
  {
    auto_mode,
    single,
    multi
  } slang_clock_mode = clock_modet::auto_mode;
  bool slang_multi_clock = false; // legacy alias for multi
};

/// A module item appended before `endmodule` of a module
struct resident_inject_itemt
{
  std::string module, item;
};

/// One check. Each field is the command-line option of the same name.
struct resident_check_requestt
{
  enum class enginet
  {
    BMC,
    K_INDUCTION,
    BDD,
    IC3,
    NEW_IC3, // synonym of IC3
    OLD_IC3,
    AIG
  } engine = enginet::BMC;
  std::optional<std::size_t> bound;
  std::vector<std::string> properties; // --property
  /// a property given as an expression (-p), checked instead of the
  /// properties of the design
  std::optional<std::string> expression;
  /// a solver option, e.g., "yices", or the default
  std::optional<std::string> solver;
  bool coi = false, coi_seed = false, buechi = false, finite_prefix = false;
  bool lazy_assumptions = false;
  std::optional<std::string> lazy_assumptions_seed;
  std::optional<std::string> witness_lasso, witness_lasso_memory;
  bool trace = false, waveform = false;
  std::optional<std::string> vcd, json_result;
  std::vector<resident_inject_itemt> inject;
  std::vector<std::string> cutpoints;
  /// For model() clients that select properties and apply cuts themselves.
  /// A null pointer requests the exact model from model().
  const typed_frontend_queryt *lowering = nullptr;
  /// the deadline of the check, from its start, positive: live BMC
  /// (`bound` and the default engine) with MiniSAT or Yices. It bounds
  /// every solver call, also certification; MiniSAT in whole seconds.
  /// A check that ends after it is a TIMEOUT.
  std::optional<std::chrono::milliseconds> deadline;
};

/// The result of one property
struct resident_propertyt
{
  irep_idt identifier, name;
  using statust = ebmc_propertiest::propertyt::statust;
  statust status;
  /// the reason of an INCONCLUSIVE or FAILURE status
  std::optional<std::string> reason;
  std::optional<std::size_t> bound, failing_frame, loop_start;
  /// the VCD file of the witness, if one was written
  std::optional<std::string> witness_path;
  using certificatet = ebmc_propertiest::propertyt::witness_certificatet;
  certificatet certificate;
  /// the certified witness, in the symbols of the check
  std::optional<trans_tracet> witness_trace;
};

/// A worker after a request: usable, or poisoned by an unrecoverable
/// failure (e.g., out of memory) and to be reopened
enum class resident_worker_statet
{
  CLEAN,
  POISONED
};

struct resident_check_resultt
{
  /// the exit code of the command line
  int exit_code;
  std::vector<resident_propertyt> properties;
  resident_worker_statet state = resident_worker_statet::CLEAN;
  /// the symbols of the check's model, which the witnesses refer to
  symbol_tablet symbol_table;
};

/// The model and the properties of a check, before any solving
struct resident_modelt
{
  transition_systemt model;
  ebmc_propertiest properties;
};

/// A request that failed as a whole. ENGINE_ERROR leaves the worker clean
/// when the backend reports the failure, and poisons it after an
/// unexpected exception.
struct resident_errort
{
  enum class kindt
  {
    BAD_REQUEST,   // malformed, or an option outside the whitelist
    EBMC_ERROR,    // the command line fails, with this message and code
    TIMEOUT,       // the deadline passed; the live context is discarded
    OUT_OF_MEMORY, // the session is poisoned
    ENGINE_ERROR,  // the whole check failed, e.g., the live solver failed
                   // to close it
    POISONED       // a check after an unrecoverable failure
  } kind;
  std::string message;
  std::optional<int> exit_code;
  resident_worker_statet state = resident_worker_statet::CLEAN;
};

class resident_sessiont
{
public:
  /// Elaborates the design. Messages go to \p message_handler. The front end
  /// is given as a value of --frontend; all but "ebmc" must be registered,
  /// see typed_frontend.h.
  static std::variant<std::unique_ptr<resident_sessiont>, resident_errort> open(
    const resident_open_optionst &,
    message_handlert &message_handler,
    const std::string &frontend = "ebmc");

  ~resident_sessiont();

  /// Runs one check; its messages go to \p message_handler
  std::variant<resident_check_resultt, resident_errort>
  check(const resident_check_requestt &request, message_handlert &handler)
  {
    return check(request, handler, nullptr);
  }

  /// The model and properties that check() would solve, with the inject
  /// items, without solving; a request with a deadline is a bad request
  std::variant<resident_modelt, resident_errort>
  model(const resident_check_requestt &, message_handlert &);

  /// After an unrecoverable failure every check is refused
  bool poisoned() const;

  /// the top module
  irep_idt top() const;

  struct designt;

private:
  explicit resident_sessiont(std::unique_ptr<designt>);
  // with a model, stops before solving and stores the model there
  std::variant<resident_check_resultt, resident_errort> check(
    const resident_check_requestt &,
    message_handlert &,
    std::optional<resident_modelt> *model);
  std::variant<resident_check_resultt, resident_errort> run_check(
    const resident_check_requestt &,
    message_handlert &,
    std::optional<resident_modelt> *model,
    typed_frontend_queryt &);
  std::unique_ptr<designt> design;
  bool is_poisoned = false;
};

#endif // CPROVER_EBMC_RESIDENT_SESSION_H
