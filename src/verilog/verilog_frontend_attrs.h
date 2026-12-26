/*******************************************************************\

Module: Attributes of the Type-Checked Verilog Symbol Table

Author: EBMC contributors

\*******************************************************************/

/// \file
/// The attributes that a front end attaches to the type-checked symbols,
/// types and expressions it hands to verilog_rtl(). Together with the
/// symbol table they are the interface between a front end and the rest
/// of EBMC. Use these accessors, never the attribute names: a misspelled
/// name is silently ignored.
///
/// The names start with '#', so irept comparison and hashing ignore them.

#ifndef CPROVER_VERILOG_VERILOG_FRONTEND_ATTRS_H
#define CPROVER_VERILOG_VERILOG_FRONTEND_ATTRS_H

#include <util/expr.h>
#include <util/type.h>

#include <optional>

// Unknown results in two-state mode.
//
// A select or division whose result may be X. The RTL makes the unknown
// bits explicit.

inline void set_free_x_read(exprt &expr)
{
  expr.set("#free_x_read", true);
}

inline bool is_free_x_read(const exprt &expr)
{
  return expr.get_bool("#free_x_read");
}

inline void clear_free_x_read(exprt &expr)
{
  expr.remove("#free_x_read");
}

// The reader converts the value to two states, so unknown bits read as
// zero. Set on a free X read, or on a symbol that may hold one.

inline void set_zero_x_read(exprt &expr)
{
  expr.set("#zero_x_read", true);
}

inline bool is_zero_x_read(const exprt &expr)
{
  return expr.get_bool("#zero_x_read");
}

inline void clear_zero_x_read(exprt &expr)
{
  expr.remove("#zero_x_read");
}

// A value that the front end leaves free, chosen at each evaluation. Unlike an
// x, it is one of the values of its type, e.g., when it is a condition.

inline exprt free_choice(typet type)
{
  return exprt{ID_nondet_symbol, std::move(type)};
}

inline bool is_free_choice(const exprt &expr)
{
  return expr.id() == ID_nondet_symbol && expr.get(ID_identifier).empty();
}

// A logical operator that evaluates its second operand only when needed
// (1800-2017 11.4.7). Scalar bitwise operators use the same expression IDs.

inline void set_short_circuit(exprt &expr)
{
  expr.set("#verilog_short_circuit", true);
}

inline bool is_short_circuit(const exprt &expr)
{
  return expr.get_bool("#verilog_short_circuit");
}

// The bitwise operator (~ & | ^ ~^) that a Boolean operator on scalars was
// written as. Its operands, unlike those of a logical operator, are
// context-determined (1800-2017 Table 11-21).

inline void set_scalar_bitwise(exprt &expr, const irep_idt &bitwise_id)
{
  expr.set("#verilog_scalar_bitwise", bitwise_id);
}

/// empty if the expression is not a bitwise operator on scalars
inline const irep_idt &scalar_bitwise(const exprt &expr)
{
  return expr.get("#verilog_scalar_bitwise");
}

// A packed array, struct or union that is signed when it is used as a vector
// (1800-2017 7.2.1, 7.3.1 and 7.4.1).

inline void set_packed_signed(typet &type)
{
  type.set("#verilog_packed_signed", true);
}

inline bool is_packed_signed(const typet &type)
{
  return type.get_bool("#verilog_packed_signed");
}

inline void clear_packed_signed(typet &type)
{
  type.remove("#verilog_packed_signed");
}

// A call of $isunknown (1800-2017 20.9) whose argument may hold x/z that
// two-valued storage has lost, so that the answer is not known.

inline void set_undecided_isunknown(exprt &call)
{
  call.set("#undecided_isunknown", true);
}

inline bool is_undecided_isunknown(const exprt &call)
{
  return call.get_bool("#undecided_isunknown");
}

// An operand of ===, ==?, $countbits or a case statement that may hold x/z
// bits that two-valued storage has lost.

inline void set_lost_unknowns(exprt &expr)
{
  expr.set("#lost_unknowns", true);
}

inline bool has_lost_unknowns(const exprt &expr)
{
  return expr.get_bool("#lost_unknowns");
}

// A free choice of the x/z bits that such an operand may hold. A property
// that reads it is not refuted by a counterexample.

inline void set_undecided_unknowns(exprt &expr)
{
  expr.set("#undecided_unknowns", true);
}

inline bool is_undecided_unknowns(const exprt &expr)
{
  return expr.get_bool("#undecided_unknowns");
}

inline void clear_undecided_unknowns(exprt &expr)
{
  expr.remove("#undecided_unknowns");
}

// A call of a sampled value function that reads the default sampled value
// (1800-2017 16.9.3) before the first clock ticks. The calls that the Slang
// front end generates read zero.

inline void set_reads_default_sampled_value(exprt &call)
{
  call.set("#default_sampled_value", true);
}

inline bool reads_default_sampled_value(const exprt &call)
{
  return call.get_bool("#default_sampled_value");
}

// An argument of an otherwise ignored system task that has side effects

inline void set_evaluated_argument(exprt &expr)
{
  expr.set("#evaluated_argument", true);
}

inline bool is_evaluated_argument(const exprt &expr)
{
  return expr.get_bool("#evaluated_argument");
}

// The conversion of an operand to the type of its context. If that context
// turns out to be an operand of a larger one, the operand itself is
// converted again (1800-2017 11.8.2).

inline void set_context_conversion(exprt &expr)
{
  expr.set("#verilog_context_conversion", true);
}

inline bool is_context_conversion(const exprt &expr)
{
  return expr.get_bool("#verilog_context_conversion");
}

// The body of a let declaration, on the value of its symbol.

inline void set_let_body(exprt &value)
{
  value.set("#verilog_let_body", true);
}

inline bool is_let_body(const exprt &value)
{
  return value.get_bool("#verilog_let_body");
}

inline void clear_let_body(exprt &value)
{
  value.remove("#verilog_let_body");
}

// The literal of a constant as written in the source, for display.

inline void set_literal_spelling(exprt &expr, const irep_idt &text)
{
  expr.set("#verilog_value", text);
}

/// empty if the constant has no recorded spelling
inline const irep_idt &literal_spelling(const irept &expr)
{
  return expr.get("#verilog_value");
}

inline void clear_literal_spelling(exprt &expr)
{
  expr.remove("#verilog_value");
}

// The net type of a declaration, on the type of its symbol: ID_tri0,
// ID_wand, ID_supply0 and so on. Empty for variables and plain wires. A
// four-state front end may record ID_wire.

inline void set_net_kind(typet &type, const irep_idt &kind)
{
  type.set("#net_kind", kind);
}

inline const irep_idt &net_kind(const typet &type)
{
  return type.get("#net_kind");
}

// A formal choice, on the type of its symbol: "anyconst" is chosen once,
// "anyseq" in every step. Empty for all other symbols.

inline void set_formal_choice(typet &type, const irep_idt &choice)
{
  type.set("#verilog_any", choice);
}

inline const irep_idt &formal_choice(const typet &type)
{
  return type.get("#verilog_any");
}

// The source text of a property, on its condition, for display.

inline void set_property_source(exprt &condition, const irep_idt &text)
{
  condition.set("#source", text);
}

inline const irep_idt &property_source(const exprt &condition)
{
  return condition.get("#source");
}

// The region in which a deferred immediate assertion reports, on its
// statement (1800-2017 16.4). Event slots only.

enum class deferred_reportt
{
  OBSERVED, // assert #0
  FINAL     // assert final
};

inline void set_deferred_report(exprt &statement, deferred_reportt report)
{
  statement.set(
    "#deferred", report == deferred_reportt::FINAL ? "final" : "observed");
}

inline std::optional<deferred_reportt> deferred_report(const exprt &statement)
{
  const auto &report = statement.get("#deferred");
  if(report.empty())
    return {};
  return report == "final" ? deferred_reportt::FINAL
                           : deferred_reportt::OBSERVED;
}

// A property that the front end could not lower, with the reason. Its value
// must not be used. The front end marks the type of the property symbol;
// EBMC repeats the reason on the expression of the reported property.

inline void set_unsupported_property(irept &irep, const irep_idt &reason)
{
  irep.set("#slang_unsupported", reason);
}

/// the reason, or empty for a supported property
inline const irep_idt &unsupported_property(const irept &irep)
{
  return irep.get("#slang_unsupported");
}

// An unsupported property that is an assumption. Without it, refutations
// may be spurious.

inline void set_unsupported_assumption(typet &type)
{
  type.set("#slang_assumption", true);
}

inline bool is_unsupported_assumption(const typet &type)
{
  return type.get_bool("#slang_assumption");
}

#endif // CPROVER_VERILOG_VERILOG_FRONTEND_ATTRS_H
