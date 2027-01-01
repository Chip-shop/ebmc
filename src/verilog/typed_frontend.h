/*******************************************************************\

Module: Front Ends that Produce Type-Checked Verilog

Author: EBMC contributors

\*******************************************************************/

/// \file
/// The interface between EBMC and a Verilog front end that parses and type
/// checks a design itself. EBMC finds front ends in a registry, by the value
/// of --frontend. A program that links one registers it before it parses
/// the command line. Without any, EBMC has no --frontend option.
///
/// The result of a front end is a verilog_elaborationt. The attributes on
/// its symbols and expressions are in verilog_frontend_attrs.h.

#ifndef CPROVER_VERILOG_TYPED_FRONTEND_H
#define CPROVER_VERILOG_TYPED_FRONTEND_H

#include "verilog_ebmc_language.h"
#include "verilog_inject.h"

#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

class cmdlinet;
class message_handlert;

/// What a front end keeps of an open design for inject(). EBMC only
/// stores it.
class typed_frontend_sessiont
{
public:
  virtual ~typed_frontend_sessiont() = default;
};

/// Roots for lowering one query. Cut hints never replace driver validation.
struct typed_frontend_queryt
{
  std::vector<std::string> properties, cuts;
  std::vector<verilog_injected_itemt> inject;
  std::set<irep_idt> required;
  bool full = false, defer_assumptions = false, cli_cuts = false;
  /// Start an uncut reachability probe with only its predicate and controls.
  bool predicate_only = false;

  /// Restore deferred predicates and demanded drivers before exact replay.
  void refine(const struct expand_conet &, message_handlert &);
};

/// Owns the analyzed design. Each lowering owns its symbols and injection
/// scopes, and must not mutate a previous result.
class typed_frontend_designt
{
public:
  virtual ~typed_frontend_designt() = default;
  virtual irep_idt top() const = 0;
  /// Sibling assertions that can be lowered together on the same drivers.
  /// An empty result opts out of caching, e.g. for external memory images.
  virtual std::vector<std::string> property_group(const std::string &) const
  {
    return {};
  }
  virtual verilog_elaborationt lower(
    const typed_frontend_queryt &,
    message_handlert &,
    std::unique_ptr<typed_frontend_sessiont> *) const = 0;
};

class typed_frontendt
{
public:
  virtual ~typed_frontendt() = default;

  /// the name in messages, e.g., "slang"
  virtual std::string name() const = 0;

  /// the values of --frontend that select this front end
  virtual std::vector<std::string> selectors() const
  {
    return {name()};
  }

  /// The options of this front end, as an option string of cmdlinet, without
  /// --frontend. This must include (slang-multi-clock) and (four-state),
  /// which EBMC sets or reads for every front end.
  virtual std::string options() const = 0;

  /// the help text of options(), for help_formatter()
  virtual std::string help() const = 0;

  /// Translates options of this front end into EBMC's own ones, before EBMC
  /// checks them. Called for every front end, selected or not. Throws
  /// ebmc_errort.
  virtual void resolve_options(cmdlinet &) const
  {
  }

  /// Rejects a wrong use of the options of this front end, e.g., together
  /// with another front end. Called for every front end, selected or not,
  /// before any input is read. Throws ebmc_errort.
  virtual void check_options(const cmdlinet &) const
  {
  }

  /// Parses and type checks the input files. An empty result requests the
  /// native front end instead. If \p session is given, the design stays open
  /// for inject(): the front end may store there what it needs for that.
  /// Throws ebmc_errort.
  virtual std::optional<verilog_elaborationt> elaborate(
    const cmdlinet &,
    message_handlert &,
    std::unique_ptr<typed_frontend_sessiont> *session) = 0;

  /// Optional reusable alternative to elaborating every instance.
  virtual std::unique_ptr<typed_frontend_designt>
  open_lazy(const cmdlinet &, message_handlert &)
  {
    return {};
  }

  /// As verilog_inject_properties(), for a design opened by this front end.
  /// \p session is null if elaborate() stored none, e.g., since it requested
  /// the native front end.
  virtual verilog_injectiont inject(
    const verilog_elaborationt &,
    const verilog_instance_ordert &,
    const std::vector<verilog_injected_itemt> &,
    const typed_frontend_sessiont *session,
    message_handlert &) = 0;
};

/// Adds a front end, which must outlive all uses of EBMC. Does nothing if
/// this object is registered already.
void register_typed_frontend(typed_frontendt &);

/// the registered front ends, in the order of registration
const std::vector<typed_frontendt *> &typed_frontends();

/// The front end that a value of --frontend selects, or null for the native
/// one ("ebmc"), an empty value and unknown values.
typed_frontendt *find_typed_frontend(const std::string &selector);

/// all values of --frontend, starting with "ebmc"
std::vector<std::string> frontend_selectors();

/// "--frontend expects ...", for an unknown value of --frontend
std::string frontend_selector_error();

/// Checks what EBMC relies on in the result of a front end: the top module
/// and the signals of the clock gate exist, symbols are filed under their
/// name, and symbol attributes have known values on the right symbols. A
/// failure is a bug in the front end. Throws ebmc_errort.
void validate_elaboration(const verilog_elaborationt &);

#endif // CPROVER_VERILOG_TYPED_FRONTEND_H
