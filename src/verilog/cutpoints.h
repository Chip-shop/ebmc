/*******************************************************************\

Module: Cutpoints

Author: Crisp E47

\*******************************************************************/

/// \file
/// Cutpoints turn declared nets of an elaborated design into free inputs.
/// The driver of each selected net is removed from the transition
/// relation, and the net takes a fresh value in every frame. Everything
/// else is kept, so every trace of the original design is a trace of
/// the cut design: a proof on the cut design holds on the original, and
/// a counterexample on the cut design proves nothing about it.

#ifndef CPROVER_VERILOG_CUTPOINTS_H
#define CPROVER_VERILOG_CUTPOINTS_H

#include <util/irep.h>
#include <util/source_location.h>

#include <string>
#include <vector>

class message_handlert;
class transition_systemt;

/// One cut net.
struct cutpointt
{
  /// the identifier of the symbol in the transition system
  irep_idt identifier;
  /// the canonical name, as in property and VCD names, e.g. "top.u.net"
  std::string name;
  /// the number of bits of the declared type
  std::size_t width = 0;
  /// whether the net was a state variable before the cut
  enum class kindt
  {
    STATE,
    NET
  } kind = kindt::NET;
  /// the first pattern, in argument order, that matched the net
  std::string pattern;

  /// "<name>:<width> state" or "<name>:<width> net"
  std::string to_string() const;
};

/// A pattern that can't be applied. The transition system is unchanged.
class cutpoint_errort
{
public:
  enum class reasont
  {
    NO_MATCH,         // the pattern matches no declared net
    TOP_LEVEL_INPUT,  // an input port of the top module
    CLOCK_OR_RESET,   // one of the caller's protected names
    NO_FIXED_WIDTH,   // e.g. a string or a dynamic array
    AMBIGUOUS_DRIVER, // the driver can't be removed exactly
    BAD_PATTERN       // empty pattern or empty name component
  };

  reasont reason;
  std::string pattern;
  std::string net;
  source_locationt location;
  std::string message;
};

/// Cuts the nets that the patterns match, in place.
/// Call it after the transition system is built from the elaboration and
/// before reset logic and properties are added. Do not call it for a
/// system built from a goto-vv object with a clock gate contract: the
/// contract's generated state is not marked in the symbol table, and a
/// cut could change the contract. The CLI refuses that case.
/// A pattern matches canonical names. Unless its first component is
/// literally the name of a top-level module, that name and a dot are
/// prepended, so "*.q" means the q of each child scope of the top. '*'
/// matches any run of characters other than '.', '?' matches one such
/// character, and all other characters are literal.
/// \param protected_names: canonical names that must not be cut, e.g.
///   the clock and the reset of the caller
/// \return one record per cut net, sorted by canonical name in byte
///   order, each net once
/// \throws cutpoint_errort for the first pattern, in argument order,
///   that can't be applied; the transition system is then unchanged
std::vector<cutpointt> apply_cutpoints(
  transition_systemt &,
  const std::vector<std::string> &patterns,
  const std::vector<std::string> &protected_names,
  message_handlert &);

#endif // CPROVER_VERILOG_CUTPOINTS_H
