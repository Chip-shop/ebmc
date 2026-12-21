/*******************************************************************\

Module: Verilog Lowering

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_VERILOG_LOWERING_H
#define CPROVER_VERILOG_LOWERING_H

#include <util/mp_arith.h>
#include <util/type.h>

#include <map>
#include <optional>

class exprt;
class symbol_table_baset;
class typecast_exprt;

exprt verilog_lowering(exprt);
/// Persistent storage uses packed words, including at symbol leaves.
exprt verilog_four_state_lowering(exprt);
/// Lower one operator whose operands have already been lowered.
exprt verilog_lowering_node(exprt);
typet verilog_lowering(typet);

exprt verilog_lowering_cast(typecast_exprt);

/// Lower one bit-select of a vector that is assigned to, whose operands have
/// already been lowered: the extractbit without the range check of a read.
/// The position is narrowed, so an out-of-range index aliases a valid bit;
/// the caller must guard the write on the original index (index_in_range).
exprt verilog_lower_bit_select_lvalue(exprt bit_select);

/// The type checker needs the Verilog types of the symbols in the symbol
/// table, e.g. verilog_real for a variable declared as real. The back-ends
/// read the types of symbols from the symbol table, and need the lowered
/// types. This lowers the types of the Verilog symbols that are still
/// Verilog-specific after elaboration (the real types, chandle and event)
/// once type checking is complete.
void verilog_lower_symbol_types(
  symbol_table_baset &,
  std::map<irep_idt, typet> *source_types = nullptr);

/// Convert an aggregate-typed (struct/union/packed-array) expression to
/// its packed bit-vector representation, following the SystemVerilog
/// packed layout (1800-2017 7.2.1: the first struct member and, for
/// packed arrays, the most significant index occupy the most-significant
/// bits). Non-aggregate expressions are returned unchanged.
exprt to_bitvector(const exprt &);

/// Whether the given Verilog index of an array element or a vector bit
/// lies in the declared range low, ..., high, or an empty optional if
/// every value of the type of the index does. The comparison is done in a
/// signed type that is wide enough for the index and the bounds of the
/// range, as for the reads of unpacked array elements.
std::optional<exprt> index_in_range(
  const exprt &index,
  const mp_integer &low,
  const mp_integer &high);

#endif
