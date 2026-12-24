/*******************************************************************\

Module: Verilog Lowering

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "verilog_lowering.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/expr_util.h>
#include <util/floatbv_expr.h>
#include <util/ieee_float.h>
#include <util/namespace.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>
#include <util/symbol_table_base.h>

#include <ebmc/ebmc_error.h>

#include "aval_bval_encoding.h"
#include "convert_literals.h"
#include "verilog_bits.h"
#include "verilog_expr.h"
#include "verilog_initializer.h"
#include "verilog_types.h"

#include <algorithm>
#include <optional>
#include <unordered_map>

/// Lowers
/// * the three Verilog real types to floatbv;
/// * Verilog integer to signedbv[32]
typet verilog_lowering(typet type)
{
  if(type.id() == ID_verilog_real || type.id() == ID_verilog_realtime)
  {
    return ieee_float_spect::double_precision().to_type();
  }
  else if(type.id() == ID_verilog_shortreal)
  {
    return ieee_float_spect::single_precision().to_type();
  }
  else if(type.id() == ID_verilog_integer)
  {
    return signedbv_typet{32};
  }
  else if(
    type.id() == ID_verilog_signedbv || type.id() == ID_verilog_unsignedbv)
  {
    return lower_to_aval_bval(type);
  }
  else if(type.id() == ID_struct || type.id() == ID_union)
  {
    const auto &fields = to_struct_union_type(std::as_const(type)).components();
    for(std::size_t i = 0; i < fields.size(); ++i)
    {
      auto lowered = verilog_lowering(fields[i].type());
      if(lowered != fields[i].type())
        to_struct_union_type(type).components()[i].type() = std::move(lowered);
    }
    return type;
  }
  else if(type.id() == ID_array)
  {
    const auto &element = to_array_type(std::as_const(type)).element_type();
    auto lowered = verilog_lowering(element);
    if(lowered != element)
      to_array_type(type).element_type() = std::move(lowered);
    return type;
  }
  else if(type.id() == ID_verilog_chandle)
  {
    return to_verilog_chandle_type(type).encoding();
  }
  else if(type.id() == ID_verilog_event)
  {
    return to_verilog_event_type(type).encoding();
  }
  else
    return type;
}

void verilog_lower_symbol_types(
  symbol_table_baset &symbol_table,
  std::map<irep_idt, typet> *source_types)
{
  for(auto it = symbol_table.begin(); it != symbol_table.end(); it++)
  {
    const auto &symbol = it->second;

    // Parameters are substituted by their value, and types are not
    // variables.
    if(symbol.mode != ID_Verilog || symbol.is_macro || symbol.is_type)
      continue;

    auto &type = symbol.type;
    if(source_types)
    {
      if(type.id() == ID_module)
      {
        auto &module = it.get_writeable_symbol();
        for(auto &port : to_module_type(module.type).ports())
          port.type() = verilog_lowering(port.type());
        if(module.value.id() == ID_trans)
          module.value.type() = module.type;
        continue;
      }
      auto lowered = verilog_lowering(type);
      if(lowered != type)
      {
        // Trace renderers have only a namespace. Share the immutable source
        // type with the identifier map without changing solver type equality.
        const auto &original =
          source_types->emplace(symbol.name, type).first->second;
        lowered.add("#verilog_source_type") = original;
        it.get_writeable_symbol().type = std::move(lowered);
        continue;
      }
    }

    if(
      type.id() == ID_verilog_real || type.id() == ID_verilog_shortreal ||
      type.id() == ID_verilog_realtime || type.id() == ID_verilog_chandle ||
      type.id() == ID_verilog_event)
    {
      // Remember the Verilog type, e.g. for showing values in traces.
      auto lowered = verilog_lowering(type);
      lowered.set(ID_C_verilog_type, type.id());
      it.get_writeable_symbol().type = std::move(lowered);
    }
  }
}

exprt extract(
  const exprt &src,
  const mp_integer &offset,
  const typet &dest_type)
{
  if(src.type().id() == ID_bool)
  {
    // turn into bitvector of size 1
    return extract(typecast_exprt{src, unsignedbv_typet{1}}, offset, dest_type);
  }

  PRECONDITION(src.type().id() != ID_array);
  PRECONDITION(src.type().id() != ID_struct);
  PRECONDITION(src.type().id() != ID_union);

  auto src_width = to_bitvector_type(src.type()).get_width();
  auto dest_width = dest_type.id() == ID_bv
                      ? mp_integer{to_bv_type(dest_type).get_width()}
                      : verilog_bits(dest_type);

  // first add padding, if src is too small
  exprt padded_src;
  auto padding_width = dest_width + offset - src_width;

  if(padding_width > 0)
  {
    auto padded_width_int =
      numeric_cast_v<std::size_t>(src_width + padding_width);
    padded_src = concatenation_exprt{
      {unsignedbv_typet{numeric_cast_v<std::size_t>(padding_width)}.zero_expr(),
       src},
      bv_typet{padded_width_int}};
  }
  else // large enough
    padded_src = src;

  // now extract
  if(dest_type.id() == ID_bool)
  {
    return extractbit_exprt{padded_src, from_integer(offset, integer_typet{})};
  }
  else
  {
    return extractbits_exprt{
      padded_src, from_integer(offset, integer_typet{}), dest_type};
  }
}

/// Like verilog_bits_opt, but also gives the width of a bv_typet.
/// verilog_bits_opt gives no width for bv_typet, as it is not a Verilog
/// type. But to_bitvector converts a packed struct, union or array into
/// a value of type bv_typet, e.g., the concatenation of the members.
static std::optional<mp_integer> bitvector_bits_opt(const typet &type)
{
  if(type.id() == ID_bv)
    return to_bv_type(type).get_width();
  else
    return verilog_bits_opt(type);
}

struct concatenation_slicet
{
  const exprt &operand;
  mp_integer offset;
};

static std::optional<concatenation_slicet> concatenation_slice(
  const exprt &src,
  const mp_integer &offset,
  const mp_integer &width)
{
  if(src.id() != ID_concatenation || offset < 0 || width <= 0)
    return {};
  auto lower = bitvector_bits_opt(src.type());
  if(!lower || offset + width > *lower)
    return {};

  // Concatenation operands are ordered from most to least significant.
  std::optional<concatenation_slicet> slice;
  for(const auto &op : src.operands())
  {
    const auto op_width = bitvector_bits_opt(op.type());
    if(!op_width || *op_width <= 0)
      return {};
    const auto upper = *lower;
    *lower -= *op_width;
    if(*lower <= offset && offset + width <= upper)
      slice.emplace(concatenation_slicet{op, offset - *lower});
  }
  return *lower == 0 ? slice : std::nullopt;
}

static bool is_plain_bitvector(const typet &type)
{
  return type.id() == ID_bool || type.id() == ID_signedbv ||
         type.id() == ID_unsignedbv ||
         (type.id() == ID_bv && !is_aval_bval(type));
}

static exprt lower_concatenation_extract(exprt expr)
{
  const auto &src = std::as_const(expr).operands()[0];
  const auto &index = std::as_const(expr).operands()[1];
  if(
    src.id() != ID_concatenation || !is_plain_bitvector(src.type()) ||
    !is_plain_bitvector(expr.type()) ||
    !std::all_of(
      src.operands().begin(),
      src.operands().end(),
      [](const exprt &operand) { return is_plain_bitvector(operand.type()); }))
    return expr;

  const auto offset = numeric_cast<mp_integer>(index);
  if(!offset)
    return expr;
  const auto width = bitvector_bits_opt(expr.type());
  const auto slice = concatenation_slice(src, *offset, *width);
  if(!slice)
    return expr;

  // Use physical bits here. from_bitvector also interprets Verilog aggregates
  // and aval/bval encodings, which an already-lowered extract must not do.
  const auto &operand = slice->operand;
  if(slice->offset == 0 && operand.type().full_eq(expr.type()))
    return exprt(operand).with_source_location(expr);
  return extract(operand, slice->offset, expr.type()).with_source_location(expr);
}

exprt from_bitvector(
  const exprt &src,
  const mp_integer &offset,
  const typet &dest)
{
  // Take the bits from the part of the source that holds them, rather
  // than extracting each member or element from the entire source.
  // When the source is, e.g., the concatenation of the values of the
  // elements of an array, each element is then taken from its operand,
  // rather than from all of them. Encoded vectors have separate value
  // and unknown planes; their storage offsets are not Verilog bit positions.
  if(!is_aval_bval(src.type()))
  {
    const auto dest_width_opt = verilog_bits_opt(dest);
    const auto src_width_opt = bitvector_bits_opt(src.type());
    const mp_integer dest_width = dest_width_opt.value_or(0);

    if(const auto slice = concatenation_slice(src, offset, dest_width))
    {
      const auto &op = slice->operand;
      // full_eq also compares the direction and offset of ranges.
      if(slice->offset == 0 && op.type().full_eq(dest))
        return op;
      auto &op_type = op.type();
      bool op_is_aggregate = op_type.id() == ID_struct ||
                             op_type.id() == ID_union ||
                             op_type.id() == ID_array;
      return from_bitvector(
        op_is_aggregate ? to_bitvector(op) : op, slice->offset, dest);
    }
    else if(
      src.id() == ID_extractbits && dest_width != 0 &&
      !is_aval_bval(to_extractbits_expr(src).src()) &&
      src_width_opt.has_value() && offset + dest_width <= *src_width_opt)
    {
      // Only when the bits are within the extract; bits beyond it are
      // zero padding, not the bits of the source above the extract.
      auto index_opt =
        numeric_cast<mp_integer>(to_extractbits_expr(src).index());
      if(index_opt.has_value())
      {
        return from_bitvector( // rec. call
          to_extractbits_expr(src).src(),
          offset + *index_opt,
          dest);
      }
    }
    else if(src.id() == ID_if && dest_width != 0)
    {
      auto &if_expr = to_if_expr(src);
      auto true_value =
        from_bitvector(if_expr.true_case(), offset, dest); // rec. call
      auto false_value =
        from_bitvector(if_expr.false_case(), offset, dest); // rec. call
      return if_exprt{if_expr.cond(), true_value, false_value, dest};
    }
  }

  if(dest.id() == ID_struct)
  {
    const auto &struct_type = to_struct_type(dest);
    exprt::operandst field_values;
    field_values.reserve(struct_type.components().size());

    // start from the top; the first field is the most significant
    mp_integer component_offset = verilog_bits(dest);

    for(auto &component : struct_type.components())
    {
      auto width = verilog_bits(component.type());
      component_offset -= width;
      // rec. call
      field_values.push_back(
        from_bitvector(src, offset + component_offset, component.type()));
    }

    return struct_exprt{std::move(field_values), struct_type};
  }
  else if(dest.id() == ID_union)
  {
    // We use the first field of the union.
    // All fields of a SystemVerilog packed union must have the same width.
    const auto &union_type = to_union_type(dest);
    DATA_INVARIANT(
      !union_type.components().empty(),
      "union type must have at least one field");
    auto &field = union_type.components().front();

    // rec. call
    auto field_value = from_bitvector(src, offset, field.type());

    return union_exprt{field.get_name(), std::move(field_value), union_type};
  }
  else if(dest.id() == ID_array)
  {
    const auto &array_type = to_array_type(dest);
    auto &element_type = array_type.element_type();
    auto size_int =
      numeric_cast_v<std::size_t>(to_constant_expr(array_type.size()));
    exprt::operandst element_values;
    element_values.reserve(size_int);

    // For packed arrays, we take the index direction into account.
    bool is_packed =
      array_type.get(ID_C_verilog_type) == ID_verilog_packed_array;

    mp_integer element_width = verilog_bits(element_type);

    if(is_packed && array_type.get_bool(ID_C_increasing))
    {
      mp_integer element_offset = verilog_bits(dest);

      for(std::size_t index = 0; index < size_int; index++)
      {
        element_offset -= element_width;
        auto element_value =
          from_bitvector(src, offset + element_offset, element_type);
        element_values.push_back(std::move(element_value));
      }
    }
    else
    {
      mp_integer element_offset = 0;

      for(std::size_t index = 0; index < size_int; index++)
      {
        auto element_value =
          from_bitvector(src, offset + element_offset, element_type);
        element_values.push_back(std::move(element_value));
        element_offset += element_width;
      }
    }

    return array_exprt{std::move(element_values), array_type};
  }
  else if(is_aval_bval(src.type()))
  {
    if(is_four_valued(dest))
    {
      const bv_typet plane{to_bitvector_type(dest).get_width()};
      return concatenation_exprt{
        {extract(bval(src), offset, plane), extract(aval(src), offset, plane)},
        lower_to_aval_bval(dest)};
    }
    // IEEE 1800-2017 6.11.2: both X and Z become zero in a two-state field.
    return extract(
      bitand_exprt{aval(src), bitnot_exprt{bval(src)}}, offset, dest);
  }
  else if(is_four_valued(dest))
  {
    // The source is a packed bit vector. A four-state field stores
    // these known bits in its value plane and has a zero unknown plane.
    auto field = extract(
      src, offset, unsignedbv_typet{to_bitvector_type(dest).get_width()});
    return aval_bval_conversion(field, lower_to_aval_bval(dest));
  }
  else
  {
    return extract(src, offset, dest);
  }
}

/// If \p bits is the concatenation (most significant first) of extracts
/// of consecutive, adjacent ranges of one and the same source expression,
/// returns the extract of the combined range; otherwise nullopt.
static std::optional<exprt>
merge_adjacent_extracts(const exprt::operandst &bits, const typet &result_type)
{
  if(bits.empty())
    return {};

  // the source and the bit range of each operand
  std::optional<exprt> source;
  std::optional<mp_integer> top, bottom;

  for(auto &op : bits)
  {
    exprt op_source;
    mp_integer op_low, op_high;

    if(op.id() == ID_extractbits)
    {
      auto &extract = to_extractbits_expr(op);
      auto index_opt = numeric_cast<mp_integer>(extract.index());
      if(!index_opt.has_value())
        return {};
      op_source = extract.src();
      op_low = *index_opt;
      op_high = op_low + to_bitvector_type(op.type()).get_width() - 1;
    }
    else if(op.id() == ID_extractbit)
    {
      auto &extract = to_extractbit_expr(op);
      auto index_opt = numeric_cast<mp_integer>(extract.index());
      if(!index_opt.has_value())
        return {};
      op_source = extract.src();
      op_low = op_high = *index_opt;
    }
    else
      return {};

    if(!source.has_value())
    {
      source = op_source;
      top = op_high;
      bottom = op_low;
    }
    else
    {
      // most significant first: this operand must be directly below
      if(op_source != *source || op_high + 1 != *bottom)
        return {};
      bottom = op_low;
    }
  }

  auto width = *top - *bottom + 1;
  if(width != to_bitvector_type(result_type).get_width())
    return {};

  // The whole source? The source is a bit-vector of some kind (bv,
  // unsignedbv, ...); the result is given the requested type.
  if(
    *bottom == 0 && source->type().id() != ID_bool &&
    can_cast_type<bitvector_typet>(source->type()) &&
    to_bitvector_type(source->type()).get_width() == width)
  {
    if(source->type() == result_type)
      return *source;
    else
      return typecast_exprt{*source, result_type};
  }

  return extractbits_exprt{
    *source, from_integer(*bottom, integer_typet{}), result_type};
}

exprt to_bitvector(const exprt &src)
{
  const auto &src_type = src.type();

  if(
    src_type.id() == ID_struct || src_type.id() == ID_union ||
    src_type.id() == ID_array)
  {
    // Reversing a conversion: the flattening of a value that was itself
    // built from a bit-vector yields that bit-vector.
    if(src.id() == ID_typecast)
    {
      auto &op = to_typecast_expr(src).op();
      if(
        (op.type().id() == ID_unsignedbv || op.type().id() == ID_signedbv ||
         op.type().id() == ID_bv) &&
        to_bitvector_type(op.type()).get_width() == verilog_bits(src_type))
      {
        return op;
      }
    }

    // A conditional: flatten the branches, rather than selecting each
    // member or element from the conditional, which would replicate the
    // conditional once per member or element.
    if(src.id() == ID_if)
    {
      auto &if_expr = to_if_expr(src);
      auto true_bv = to_bitvector(if_expr.true_case());
      auto false_bv = to_bitvector(if_expr.false_case());
      auto type = true_bv.type();
      return if_exprt{
        if_expr.cond(),
        std::move(true_bv),
        typecast_exprt::conditional_cast(std::move(false_bv), type),
        type};
    }
  }

  if(src_type.id() == ID_struct)
  {
    const auto &struct_type = to_struct_type(src_type);
    exprt::operandst field_values;
    field_values.reserve(struct_type.components().size());

    // the first struct member is the most significant
    if(src.id() == ID_struct)
    {
      // A struct constructor: use its operands, rather than member
      // expressions on the constructor, which would replicate the entire
      // constructor once per member.
      auto &operands = src.operands();
      DATA_INVARIANT(
        operands.size() == struct_type.components().size(),
        "struct constructor must have one operand per component");
      for(auto &operand : operands)
        field_values.push_back(to_bitvector(operand)); // rec. call
    }
    else
    {
      for(auto &component : struct_type.components())
      {
        auto member = member_exprt{src, component};
        auto field_value = to_bitvector(member); // rec. call
        field_values.push_back(std::move(field_value));
      }
    }

    auto width_int = numeric_cast_v<std::size_t>(verilog_bits(src));

    // A struct that was built from a bit-vector (from_bitvector) flattens
    // back to that bit-vector.
    if(auto merged = merge_adjacent_extracts(field_values, bv_typet{width_int}))
      return *merged;

    return concatenation_exprt{std::move(field_values), bv_typet{width_int}};
  }
  else if(src_type.id() == ID_union)
  {
    const auto &union_type = to_union_type(src_type);
    DATA_INVARIANT(
      !union_type.components().empty(),
      "union type must have at least one field");
    auto &field = union_type.components().front();
    auto member = member_exprt{src, field};
    return to_bitvector(member); // rec. call
  }
  else if(src_type.id() == ID_array)
  {
    const auto &array_type = to_array_type(src_type);
    auto size_int =
      numeric_cast_v<std::size_t>(to_constant_expr(array_type.size()));
    exprt::operandst element_values;
    element_values.reserve(size_int);

    // For packed arrays, we take the index direction into account.
    // Concatenation puts the most significant first.
    bool is_packed =
      array_type.get(ID_C_verilog_type) == ID_verilog_packed_array;

    // The element indices have the index type of the Verilog array, which
    // is the type of non-constant indices and of the positions of array
    // updates. An index of type integer would make the simplification of
    // (a WITH [i:=v])[j] compare an integer-typed cast of i with j, which
    // the bit-level flattening cannot convert.
    const typet index_type =
      array_type.find(ID_offset).is_nil()
        ? typet{integer_typet{}}
        : to_verilog_array_type(array_type).index_type();

    // An array constructor: use its operands, rather than index
    // expressions on the constructor, which would replicate the entire
    // constructor once per element.
    auto element = [&src, &index_type](std::size_t index) -> exprt
    {
      if(src.id() == ID_array)
      {
        DATA_INVARIANT(
          index < src.operands().size(),
          "array constructor must have one operand per element");
        return src.operands()[index];
      }
      else
        return index_exprt{src, from_integer(index, index_type)};
    };

    if(is_packed && array_type.get_bool(ID_C_increasing))
    {
      for(std::size_t index = 0; index < size_int; index++)
        element_values.push_back(to_bitvector(element(index))); // rec. call
    }
    else
    {
      for(std::size_t index = size_int; index > 0; index--)
        element_values.push_back(to_bitvector(element(index - 1))); // rec.
    }

    auto width_int = numeric_cast_v<std::size_t>(verilog_bits(src));

    // An array that was built from a bit-vector (from_bitvector) flattens
    // back to that bit-vector.
    if(
      auto merged =
        merge_adjacent_extracts(element_values, bv_typet{width_int}))
      return *merged;

    return concatenation_exprt{std::move(element_values), bv_typet{width_int}};
  }
  else
  {
    return src;
  }
}

/// The lowered operand of a conversion to real as a two-valued number, which
/// is what floatbv_typecast takes. Bits that are x or z become zero
/// (1800-2017 6.12.2).
static exprt real_conversion_operand(const exprt &op)
{
  if(is_aval_bval(op))
    return aval_bval(typecast_exprt{op, aval_bval_underlying(op.type())});
  else if(op.is_boolean())
    return typecast_exprt{op, unsignedbv_typet{1}};
  else
    return op;
}

exprt verilog_lowering_system_function(const function_call_exprt &call)
{
  auto base_name = to_verilog_identifier_expr(call.function()).base_name();
  auto &arguments = call.arguments();

  if(base_name == "$signed" || base_name == "$unsigned")
  {
    // lower to typecast
    DATA_INVARIANT(
      arguments.size() == 1, id2string(base_name) + " takes one argument");
    return verilog_lowering_cast(typecast_exprt{arguments[0], call.type()});
  }
  else if(base_name == "$value$plusargs" || base_name == "$test$plusargs")
  {
    // IEEE 1800-2017 21.6. EBMC has no command-line plusargs; the
    // functions hence return 0, indicating that the plusarg is not found,
    // and $value$plusargs leaves its variable unchanged.
    return from_integer(0, verilog_lowering(call.type()))
      .with_source_location(call);
  }
  else if(base_name == "$rtoi")
  {
    DATA_INVARIANT(
      arguments.size(), id2string(base_name) + " takes one argument");
    // These truncate, and do not round.
    return floatbv_typecast_exprt{
      arguments[0],
      ieee_floatt::rounding_mode_expr(
        ieee_floatt::rounding_modet::ROUND_TO_ZERO),
      verilog_lowering(call.type())};
  }
  else if(base_name == "$itor")
  {
    DATA_INVARIANT(
      arguments.size(), id2string(base_name) + " takes one argument");
    // No rounding required, any 32-bit integer will fit into double.
    return floatbv_typecast_exprt{
      real_conversion_operand(arguments[0]),
      ieee_floatt::rounding_mode_expr(
        ieee_floatt::rounding_modet::ROUND_TO_ZERO),
      verilog_lowering(call.type())};
  }
  else if(base_name == "$bitstoreal")
  {
    DATA_INVARIANT(
      arguments.size(), id2string(base_name) + " takes one argument");
    // not a conversion -- this returns the given bit-pattern as a real
    return typecast_exprt{
      zero_extend_exprt{arguments[0], bv_typet{64}},
      verilog_lowering(call.type())};
  }
  else if(base_name == "$bitstoshortreal")
  {
    DATA_INVARIANT(
      arguments.size(), id2string(base_name) + " takes one argument");
    // not a conversion -- this returns the given bit-pattern as a real
    return typecast_exprt{
      zero_extend_exprt{arguments[0], bv_typet{32}},
      verilog_lowering(call.type())};
  }
  else if(base_name == "$realtobits")
  {
    DATA_INVARIANT(
      arguments.size(), id2string(base_name) + " takes one argument");
    // not a conversion -- this returns the given floating-point bit-pattern as [63:0]
    return zero_extend_exprt{
      typecast_exprt{arguments[0], bv_typet{64}}, call.type()};
  }
  else if(base_name == "$shortrealtobits")
  {
    DATA_INVARIANT(
      arguments.size(), id2string(base_name) + " takes one argument");
    // not a conversion -- this returns the given floating-point bit-pattern as [31:0]
    return zero_extend_exprt{
      typecast_exprt{arguments[0], bv_typet{32}}, call.type()};
  }
  else
    return call;
}

exprt verilog_lowering_cast(typecast_exprt expr)
{
  auto &src_type = expr.op().type();
  auto &dest_type = expr.type();

  if(src_type.id() == ID_verilog_null && dest_type.id() == ID_verilog_chandle)
  {
    return to_verilog_chandle_type(dest_type).null_expr();
  }

  if(src_type.id() == ID_verilog_null && dest_type.id() == ID_verilog_event)
  {
    return to_verilog_event_type(dest_type).null_expr();
  }

  const bool from_real =
    src_type.id() == ID_verilog_real || src_type.id() == ID_verilog_shortreal ||
    src_type.id() == ID_verilog_realtime || src_type.id() == ID_floatbv;

  if(from_real && dest_type.id() == ID_bool)
  {
    // the truth value (1800-2017 12.4), not a conversion to an integer
    return ieee_float_notequal_exprt{
      expr.op(),
      ieee_float_valuet::zero(to_floatbv_type(verilog_lowering(src_type)))
        .to_expr()};
  }

  if(from_real && is_four_valued(dest_type))
  {
    // the two-valued integer first
    const auto encoded_type = lower_to_aval_bval(dest_type);
    return aval_bval_conversion(
      verilog_lowering_cast(
        typecast_exprt{expr.op(), aval_bval_underlying(encoded_type)}),
      encoded_type);
  }

  // float to int
  if(
    from_real &&
    (dest_type.id() == ID_signedbv || dest_type.id() == ID_unsignedbv))
  {
    // 1800-2017 6.12.2 requires rounding away from zero when converting
    // to integers.
    auto rm = floatbv_rounding_mode(ieee_floatt::rounding_modet::ROUND_TO_AWAY);
    auto rti =
      floatbv_round_to_integral_exprt{expr.op(), rm}.with_source_location(
        expr.source_location());
    auto new_cast = floatbv_typecast_exprt{
      rti,
      ieee_floatt::rounding_mode_expr(
        ieee_floatt::rounding_modet::ROUND_TO_ZERO),
      verilog_lowering(dest_type)};
    return std::move(new_cast);
  }

  // float to float, int to float
  if(
    dest_type.id() == ID_verilog_real ||
    dest_type.id() == ID_verilog_shortreal ||
    dest_type.id() == ID_verilog_realtime)
  {
    // The standard does not say how to round double precision
    // to single precision floating-point.  It does not say how
    // to round integers to float.  We simply use RNA,
    // given the explicit requirement to use RNA when converting
    // float to integer.
    expr.type() = verilog_lowering(dest_type);
    auto new_cast = floatbv_typecast_exprt{
      real_conversion_operand(expr.op()),
      ieee_floatt::rounding_mode_expr(
        ieee_floatt::rounding_modet::ROUND_TO_AWAY),
      verilog_lowering(dest_type)};
    return std::move(new_cast);
  }

  if(is_aval_bval(src_type))
  {
    if(
      dest_type.id() == ID_struct || dest_type.id() == ID_union ||
      (dest_type.id() == ID_array &&
       to_verilog_array_type(dest_type).is_packed()))
    {
      auto width = numeric_cast_v<std::size_t>(verilog_bits(dest_type));
      const auto resized = aval_bval_conversion(
        expr.op(), lower_to_aval_bval(verilog_unsignedbv_typet{width}));
      return from_bitvector(resized, 0, dest_type);
    }
    // When casting a four-valued scalar to bool,
    // 'true' is defined as a "nonzero known value" (1800-2017 12.4).
    return aval_bval(expr);
  }
  else
  {
    if(
      dest_type.id() == ID_verilog_unsignedbv ||
      dest_type.id() == ID_verilog_signedbv)
    {
      auto aval_bval_type = lower_to_aval_bval(dest_type);
      return aval_bval_conversion(expr.op(), aval_bval_type);
    }
    else if(
      dest_type.id() == ID_struct || dest_type.id() == ID_union ||
      dest_type.id() == ID_array)
    {
      // from_bitvector requires a bit-vector source; a packed aggregate
      // operand must be flattened first (1800-2017 7.2.1/7.4.1).
      if(
        src_type.id() == ID_struct || src_type.id() == ID_union ||
        src_type.id() == ID_array)
      {
        return from_bitvector(to_bitvector(expr.op()), 0, dest_type);
      }
      else
        return from_bitvector(expr.op(), 0, dest_type);
    }
    else
    {
      if(
        src_type.id() == ID_struct || src_type.id() == ID_union ||
        src_type.id() == ID_array)
      {
        // 'true' is a nonzero value (1800-2017 12.4), not bit 0
        if(dest_type.id() == ID_bool)
        {
          auto width = numeric_cast_v<std::size_t>(verilog_bits(src_type));
          return typecast_exprt{
            extract(to_bitvector(expr.op()), 0, unsignedbv_typet{width}),
            dest_type};
        }

        return extract(to_bitvector(expr.op()), 0, dest_type);
      }
    }
  }

  return std::move(expr);
}

/// The value of a packed array element that is read with a constant,
/// out-of-range index (1800-2017 11.5.1): x for a four-state element,
/// 0 for a two-state element.
static exprt packed_out_of_range_element(const exprt &expr)
{
  const typet &type = expr.type();
  const auto width = numeric_cast_v<std::size_t>(verilog_bits(type));
  if(expr.get_bool("#constant_oob_read_zero"))
    return from_bitvector(from_integer(0, unsignedbv_typet{width}), 0, type);
  auto unknown = verilog_unsignedbv_typet{width}.all_x_expr();
  return from_bitvector(lower_to_aval_bval(unknown), 0, type);
}

/// The elements lsb..msb (declared indices) of the packed array \p src,
/// as a packed array of type \p result_type. The source is flattened to a
/// bit vector, and the selected sub-array is reconstructed from it.
static exprt lower_packed_array_slice(
  const exprt &src,
  const mp_integer &lsb,
  const mp_integer &msb,
  const typet &result_type)
{
  auto &src_array_type = to_verilog_array_type(src.type());
  auto &result_array_type = to_verilog_array_type(result_type);

  auto src_offset = src_array_type.offset();
  auto src_size = src_array_type.size_int();
  auto element_width = verilog_bits(src_array_type.element_type());

  // Flatten the source packed array to a bit vector.
  auto bv = to_bitvector(src);

  // Lowest internal bit of the selected sub-array, following the
  // element-to-bit mapping used by to_bitvector/from_bitvector and
  // the write side (decompose_lhs in verilog_rtl.cpp).
  mp_integer offset_in_bv;

  if(src_array_type.increasing())
    offset_in_bv = (src_size - 1 - (msb - src_offset)) * element_width;
  else
    offset_in_bv = (lsb - src_offset) * element_width;

  return from_bitvector(bv, offset_in_bv, result_array_type);
}

/// Lower a slice (part-select) of an unpacked array to a fresh array built
/// from element accesses into the source (1800-2017 7.4.3, 7.4.6). The
/// declared indices lsb..msb (with msb>=lsb) select the elements; the
/// result follows the declared range direction of the source, i.e. the
/// element order of the slice matches that of the source. The source is
/// already lowered to an array type.
static exprt lower_unpacked_array_slice(
  const exprt &src,
  const verilog_array_typet &src_array_type,
  const mp_integer &lsb,
  const mp_integer &msb,
  const typet &result_type)
{
  auto src_offset = src_array_type.offset();
  auto src_size = src_array_type.size_int();
  auto &element_type = src_array_type.element_type();
  auto index_type = src_array_type.index_type();
  auto slice_size = msb - lsb + 1;

  // The result array type. Using the Verilog array type of the slice (as
  // produced by the type checker) ensures that the result has the same
  // type as other values of the same declared unpacked array type after
  // lowering, so that e.g. an equality comparison type-checks downstream.
  // The generic lowering pass does not rewrite an array_exprt's type, so
  // the type must be set here exactly as the comparison counterpart.
  typet result_array_type = result_type;

  // Internal element index of a declared index v in the source: elements
  // are stored starting from the left index of the declared range.
  auto src_internal = [&](const mp_integer &v)
  {
    return src_array_type.increasing() ? (v - src_offset)
                                       : (src_offset + src_size - 1 - v);
  };

  // The result array stores its elements starting from its own left index.
  // Element j (j=0..slice_size-1) of the result corresponds to the Verilog
  // index lsb+j (increasing) or msb-j (decreasing); both source and result
  // share the same direction.
  exprt::operandst elements;
  elements.reserve(numeric_cast_v<std::size_t>(slice_size));

  for(mp_integer j = 0; j < slice_size; ++j)
  {
    auto v = src_array_type.increasing() ? (lsb + j) : (msb - j);
    auto internal = src_internal(v);
    elements.push_back(
      index_exprt{src, from_integer(internal, index_type), element_type});
  }

  array_exprt result{std::move(elements), to_array_type(result_array_type)};

  return std::move(result);
}

/// true iff the type is one of the Verilog real types
static bool is_verilog_real(const typet &type)
{
  return type.id() == ID_verilog_real || type.id() == ID_verilog_shortreal ||
         type.id() == ID_verilog_realtime;
}

/// Lower +, -, * and / on reals, whose operands are lowered already, to
/// the IEEE 754 operations on floatbv. 1800-2017 6.12 defines the real
/// types as IEEE 754 floating-point, and the standard does not specify a
/// rounding mode for arithmetic; we use the IEEE 754 default,
/// round-to-nearest-even.
static exprt lower_real_arithmetic(const multi_ary_exprt &expr)
{
  auto type = verilog_lowering(expr.type());

  irep_idt id;
  if(expr.id() == ID_plus)
    id = ID_floatbv_plus;
  else if(expr.id() == ID_minus)
    id = ID_floatbv_minus;
  else if(expr.id() == ID_mult)
    id = ID_floatbv_mult;
  else if(expr.id() == ID_div)
    id = ID_floatbv_div;
  else
    PRECONDITION(false);

  auto &operands = expr.operands();
  PRECONDITION(operands.size() >= 2);

  for(auto &op : operands)
  {
    DATA_INVARIANT(
      op.type() == type, "real arithmetic operands must have the result type");
  }

  auto rm =
    ieee_floatt::rounding_mode_expr(ieee_floatt::rounding_modet::ROUND_TO_EVEN);

  // Operators with more than two operands are evaluated left to right.
  exprt result = operands.front();

  for(std::size_t i = 1; i < operands.size(); i++)
    result = ieee_float_op_exprt{result, id, operands[i], rm};

  result.add_source_location() = expr.source_location();

  return result;
}

/// The result for each node visited, with the node to keep it alive. Values
/// share subexpressions: as a tree, they can be exponentially larger.
using lowering_memot =
  std::unordered_map<const void *, std::pair<exprt, exprt>>;

static exprt verilog_lowering(exprt expr, lowering_memot &memo)
{
  // lowered already
  PRECONDITION(expr.id() != ID_floatbv_typecast);

  if(expr.id() == ID_verilog_inside)
  {
    // The lowering uses wildcard equality, which needs to be further lowered
    auto &inside = to_verilog_inside_expr(expr);
    expr = inside.lower();
  }
  else if(expr.id() == ID_function_call)
  {
    const auto &call = to_function_call_expr(std::as_const(expr));
    if(call.is_system_function_call())
    {
      auto base_name = to_verilog_identifier_expr(call.function()).base_name();
      if(base_name == "$bits" || base_name == "$typename")
      {
        // Don't touch.
        // Will be expanded by elaborate_constant_system_function_call,
        // and we want the argument type as is.
        return expr;
      }
    }
  }

  // A mutable operands() access detaches a shared expression, even a leaf.
  // Keep its storage (including annotations) until a child changes.
  const auto &node = std::as_const(expr);
  for(std::size_t i = 0; i < node.operands().size(); ++i)
  {
    const exprt op = node.operands()[i];
    auto entry = memo.find(&op.read());
    if(entry == memo.end())
      entry =
        memo.emplace(&op.read(), std::make_pair(op, verilog_lowering(op, memo)))
          .first;
    const auto &lowered = entry->second.second;
    if(&lowered.read() != &op.read())
      expr.operands()[i] = lowered;
  }

  return verilog_lowering_node(std::move(expr));
}

exprt verilog_lowering(exprt expr)
{
  lowering_memot memo;
  return verilog_lowering(std::move(expr), memo);
}

static exprt numeric_index(exprt);

/// Reads and read-modify-writes use the same declared coordinates. Keep
/// the original index (including its unknown mask) until after substitution.
static exprt four_state_select(const exprt &expr)
{
  const bool write = expr.id() == ID_with;
  const auto kind = write ? expr.get(ID_statement) : expr.id();
  const auto &ops = expr.operands();
  const auto &type = write ? expr.type() : ops[0].type();
  const auto src = verilog_four_state_lowering(ops[0]);
  const auto index = verilog_four_state_lowering(
    ops[kind == ID_verilog_non_indexed_part_select ? 2 : 1]);
  const auto data = write ? verilog_four_state_lowering(ops[2]) : nil_exprt{};
  const auto &result = write ? ops[2].type() : expr.type();
  const bool array = type.id() == ID_array;
  const auto size =
    array ? to_verilog_array_type(type).size_int() : verilog_bits(type);
  const auto low = array ? to_verilog_array_type(type).offset()
                         : to_verilog_vector_type(type).offset();
  const auto high = low + size - 1;
  // Unpacked arrays start at the left bound, packed vectors at the right.
  const bool reverse = array ? to_verilog_array_type(type).is_unpacked() &&
                                 !to_verilog_array_type(type).increasing()
                             : type.get_bool(ID_C_increasing);
  const bool slice = array && kind != ID_verilog_bit_select;
  const auto count = numeric_cast_v<std::size_t>(
    slice   ? to_verilog_array_type(result).size_int()
    : array ? 1
            : verilog_bits(result));
  // Two extra bits cover unsigned promotion and a carry from adding
  // the lane displacement or subtracting a signed declaration bound.
  const auto number = numeric_index(index);
  const auto magnitude = (low < 0 ? -low : low) + size + count;
  const signedbv_typet wide{
    std::max(
      numeric_cast_v<std::size_t>(verilog_bits_opt(number.type()).value_or(1)),
      address_bits(magnitude + 1)) +
    2};
  const auto start = typecast_exprt{number, wide};
  const auto known = not_exprt{has_xz(index)};
  const auto first = from_integer(low, wide);
  const auto last = from_integer(high, wide);
  const unsignedbv_typet address_type{address_bits(size + 1)};
  std::vector<std::pair<exprt, exprt>> positions;
  positions.reserve(count);
  for(std::size_t lane = 0; lane < count; ++lane)
  {
    mp_integer delta = reverse ? count - 1 - lane : lane;
    if(kind == ID_verilog_indexed_part_select_minus)
      delta -= count - 1;
    if(number.type().id() == ID_integer)
    {
      // Check before narrowing, including constant unpacked indices.
      const auto i =
        numeric_cast_v<mp_integer>(to_constant_expr(number)) + delta;
      positions.emplace_back(
        make_boolean_expr(i >= low && i <= high),
        from_integer(reverse ? high - i : i - low, address_type));
      continue;
    }
    exprt i = start;
    if(delta != 0)
      i = plus_exprt{start, from_integer(delta, wide)};
    auto valid = and_exprt{
      known,
      binary_relation_exprt{i, ID_ge, first},
      binary_relation_exprt{i, ID_le, last}};
    auto offset = reverse ? minus_exprt{last, i} : minus_exprt{i, first};
    positions.emplace_back(valid, typecast_exprt{offset, address_type});
  }

  if(array)
  {
    const auto &element = to_verilog_array_type(type).element_type();
    exprt updated = src;
    exprt::operandst elements;
    for(std::size_t lane = 0; lane < count; ++lane)
    {
      const auto &[valid, address] = positions[lane];
      if(write)
      {
        exprt value = data;
        if(slice)
          value = index_exprt{
            data, from_integer(lane, unsignedbv_typet{address_bits(count)})};
        auto store = with_exprt{updated, address, value};
        updated =
          valid == true ? exprt{store} : if_exprt{valid, store, updated};
      }
      else
      {
        exprt value = index_exprt{src, address};
        if(valid != true)
          value = if_exprt{
            valid,
            value,
            verilog_four_state_lowering(
              *verilog_default_initializer(element, true))};
        if(!slice)
          return value;
        elements.push_back(std::move(value));
      }
    }
    if(write)
      return updated;
    return array_exprt{
      std::move(elements), to_array_type(verilog_lowering(result))};
  }

  const auto plane =
    [&](exprt bits, const exprt &replacement, bool mask) -> exprt
  {
    exprt::operandst lanes;
    for(std::size_t lane = count; lane-- != 0;)
    {
      const auto &[valid, address] = positions[lane];
      if(write)
      {
        // update_bit leaves the word unchanged at the sentinel 'size'.
        auto target =
          if_exprt{valid, address, from_integer(size, address_type)};
        exprt bit = replacement.is_boolean()
                      ? replacement
                      : extractbit_exprt{replacement, lane};
        bits = update_bit_exprt{bits, target, bit};
      }
      else
        lanes.push_back(if_exprt{
          valid,
          extractbit_exprt{bits, address},
          from_integer(mask, bool_typet{})});
    }
    if(write)
      return bits;
    if(result.id() == ID_bool)
      return lanes.front();
    return concatenation_exprt{
      std::move(lanes), is_four_valued(result) ? bv_typet{count} : result};
  };
  if(!is_aval_bval(src))
    return plane(src, data, false);
  auto a = plane(aval(src), write ? aval(data) : nil_exprt{}, false);
  auto b = plane(bval(src), write ? bval(data) : nil_exprt{}, true);
  return concatenation_exprt{{b, a}, lower_to_aval_bval(expr.type())};
}

exprt verilog_four_state_lowering(exprt expr)
{
  if(is_aval_bval(expr))
    return expr;
  if(expr.id() == ID_symbol || expr.id() == ID_next_symbol)
  {
    expr.type() = verilog_lowering(expr.type());
    return expr;
  }

  // Map declared coordinates before the source becomes a 2W-bit word.
  const auto id = expr.id();
  if(
    (id == ID_with && !expr.get(ID_statement).empty()) ||
    id == ID_verilog_indexed_part_select_plus ||
    id == ID_verilog_indexed_part_select_minus ||
    (id == ID_verilog_bit_select &&
     expr.operands()[1].type().id() != ID_integer) ||
    ((id == ID_verilog_bit_select ||
      id == ID_verilog_non_indexed_part_select) &&
     expr.operands().front().type().id() == ID_array))
    return four_state_select(expr);
  if(
    (id == ID_verilog_bit_select || id == ID_verilog_non_indexed_part_select ||
     id == ID_extractbits || id == ID_extractbit) &&
    is_four_valued(expr.operands().front()))
  {
    const auto &src = expr.operands().front();
    const auto &type = to_verilog_vector_type(src.type());
    auto offset =
      numeric_cast_v<mp_integer>(to_constant_expr(expr.operands().back()));
    if(id == ID_verilog_bit_select || id == ID_verilog_non_indexed_part_select)
    {
      offset -= type.offset();
      if(type.increasing())
        offset = verilog_bits(type) - offset - verilog_bits(expr.type());
    }
    if(offset < 0 || offset + verilog_bits(expr.type()) > verilog_bits(type))
      throw ebmc_errort{}.with_exit_code(2).with_location(
        expr.source_location())
        << "out-of-range select with --four-state";
    auto value = aval_bval_slice(
      verilog_four_state_lowering(src),
      offset,
      is_four_valued(expr) ? expr.type() : typet{verilog_unsignedbv_typet{1}});
    if(expr.type().id() == ID_bool)
      return extractbit_exprt{
        bitand_exprt{aval(value), bitnot_exprt{bval(value)}}, 0};
    return value;
  }

  if(id == ID_function_call)
  {
    // These observations can also occur in a loop guard, before the
    // transition converter runs. Count only known ones in a numeric BV
    // so the constant folder can evaluate popcount.
    const auto &call = to_function_call_expr(expr);
    const auto name = to_verilog_identifier_expr(call.function()).base_name();
    if(name != "$isunknown" && name != "$countones")
      throw ebmc_errort{}.with_exit_code(2).with_location(
        expr.source_location())
        << "unsupported four-state system function " << name;
    auto value = verilog_four_state_lowering(call.arguments().front());
    if(name == "$isunknown")
      return has_xz(value);
    if(is_aval_bval(value))
      value = typecast_exprt{
        bitand_exprt{aval(value), bitnot_exprt{bval(value)}},
        unsignedbv_typet{aval_bval_width(value.type())}};
    return popcount_exprt{std::move(value), call.type()};
  }

  for(auto &op : expr.operands())
    op = verilog_four_state_lowering(std::move(op));

  if(
    id == ID_typecast && expr.type().id() == ID_bool &&
    is_aval_bval(to_typecast_expr(expr).op()))
  {
    // Truth conversion tests all known ones. Assignment to bit is sized
    // separately and consumes only the least significant known one.
    const auto &op = to_typecast_expr(expr).op();
    auto known = bitand_exprt{aval(op), bitnot_exprt{bval(op)}};
    return notequal_exprt{known, to_bv_type(known.type()).all_zeros_expr()};
  }
  if(
    (id == ID_verilog_logical_equality ||
     id == ID_verilog_logical_inequality) &&
    expr.operands().front().type().id() == ID_floatbv)
    return verilog_lowering_node(std::move(expr));
  if(
    id == ID_verilog_logical_equality || id == ID_verilog_logical_inequality ||
    id == ID_verilog_wildcard_equality ||
    id == ID_verilog_wildcard_inequality ||
    (id == ID_verilog_case_equality && !expr.get(ID_statement).empty()))
    return four_state_equality(to_binary_expr(expr));

  if(is_four_valued(expr))
  {
    if(id == ID_bswap || id == ID_bitreverse)
    {
      // Streaming permutes logical lanes, never the two planes together.
      const auto &src = expr.operands().front();
      auto permute = [&](exprt plane) -> exprt
      {
        if(id == ID_bitreverse)
          return bitreverse_exprt{std::move(plane)};
        return bswap_exprt{std::move(plane), expr.get_size_t(ID_bits_per_byte)};
      };
      return concatenation_exprt{
        {permute(bval(src)), permute(aval(src))},
        lower_to_aval_bval(expr.type())};
    }
    if(id == ID_not || id == ID_verilog_implies || id == ID_verilog_iff)
      return four_state_logical(expr);
    if(id == ID_if && is_aval_bval(expr.operands().front()))
      return four_state_conditional(to_if_expr(expr));
    if(
      id == ID_bitnot || id == ID_bitand || id == ID_bitor || id == ID_bitxor ||
      id == ID_bitxnor || id == ID_reduction_and || id == ID_reduction_nand ||
      id == ID_reduction_or || id == ID_reduction_nor ||
      id == ID_reduction_xor || id == ID_reduction_xnor ||
      id == ID_unary_plus || id == ID_unary_minus || id == ID_plus ||
      id == ID_minus || id == ID_mult || id == ID_div || id == ID_mod ||
      id == ID_shl || id == ID_lshr || id == ID_ashr || id == ID_replication ||
      id == ID_lt || id == ID_le || id == ID_gt || id == ID_ge ||
      id == ID_and || id == ID_or)
      return verilog_lowering_node(std::move(expr));
  }
  if(id == ID_verilog_case_equality || id == ID_verilog_case_inequality)
  {
    const auto &ops = expr.operands();
    if(is_aval_bval(ops[0]) && is_aval_bval(ops[1]))
      return binary_predicate_exprt{
        ops[0],
        id == ID_verilog_case_equality ? ID_equal : ID_notequal,
        ops[1]};
  }
  if(id == ID_concatenation && is_four_valued(expr))
    for(auto &op : expr.operands())
      if(op.is_boolean())
        op = typecast_exprt{std::move(op), unsignedbv_typet{1}};

  if(
    id == ID_array_of || id == ID_with || id == ID_index || id == ID_if ||
    id == ID_struct || id == ID_member)
  {
    expr.type() = verilog_lowering(expr.type());
    return expr;
  }
  // A new operator must opt in before it can consume a packed operand.
  if(
    id != ID_constant && id != ID_typecast && id != ID_concatenation &&
    id != ID_verilog_explicit_type_cast && id != ID_zero_extend &&
    id != ID_array && id != ID_verilog_bit_select && id != ID_equal &&
    id != ID_notequal &&
    (is_four_valued(expr) ||
     std::any_of(
       expr.operands().begin(),
       expr.operands().end(),
       [](const exprt &op) { return is_aval_bval(op); })))
    throw ebmc_errort{}.with_exit_code(2).with_location(expr.source_location())
      << "unsupported four-state operator " << id;
  return verilog_lowering_node(std::move(expr));
}

/// Map the (lowered) Verilog index of a packed array element select to
/// the internal, zero-based element index used by from_bitvector.
/// The lower bound is subtracted in a signed type that holds the full
/// index value, before any narrowing, so that an index outside the
/// declared range cannot wrap around onto a valid element. Every
/// out-of-range index is mapped to the internal index `size`, which is
/// out of bounds of the internal array; the value read is then the one
/// the existing index_exprt semantics give for out-of-bounds accesses.
static exprt packed_array_internal_index(
  const verilog_array_typet &array_type,
  const exprt &verilog_index)
{
  // The index operand has already been lowered; for a four-valued index
  // this is an aval/bval encoding, from which the aval part carries the
  // numeric value (as for unpacked arrays).
  const exprt index_value =
    is_aval_bval(verilog_index.type()) ? aval(verilog_index) : verilog_index;

  const auto size = array_type.size_int();
  const auto offset = array_type.offset();

  // Holds the valid internal indices 0..size-1 and the marker `size`.
  const unsignedbv_typet internal_type{
    numeric_cast_v<std::size_t>(address_bits(size + 1))};
  const auto out_of_range = from_integer(size, internal_type);

  if(index_value.is_constant())
  {
    auto index_int = numeric_cast<mp_integer>(to_constant_expr(index_value));
    if(index_int.has_value())
    {
      const mp_integer internal = *index_int - offset;
      if(internal >= 0 && internal < size)
        return from_integer(internal, internal_type);
      else
        return out_of_range;
    }
  }

  // A signed type wide enough for the index value, the bounds and their
  // difference, so that neither the conversion nor the subtraction wraps.
  const std::size_t index_width =
    can_cast_type<bitvector_typet>(index_value.type())
      ? to_bitvector_type(index_value.type()).get_width()
      : 1;
  const mp_integer magnitude = offset < 0 ? -offset : offset;
  const signedbv_typet wide_type{
    std::max(
      index_width,
      numeric_cast_v<std::size_t>(address_bits(magnitude + size + 1))) +
    2};

  exprt internal = typecast_exprt{index_value, wide_type};
  if(offset != 0)
    internal = minus_exprt{internal, from_integer(offset, wide_type)};

  auto in_range = and_exprt{
    binary_relation_exprt{internal, ID_ge, from_integer(0, wide_type)},
    binary_relation_exprt{internal, ID_lt, from_integer(size, wide_type)}};

  return if_exprt{
    std::move(in_range), typecast_exprt{internal, internal_type}, out_of_range};
}

std::optional<exprt> index_in_range(
  const exprt &index,
  const mp_integer &low,
  const mp_integer &high)
{
  // the values of the type of the index
  auto &index_type = index.type();
  auto index_bits = verilog_bits_opt(index_type);

  if(index_bits.has_value() && *index_bits >= 1)
  {
    bool is_unsigned = index_type.id() == ID_bool ||
                       index_type.id() == ID_unsignedbv ||
                       index_type.id() == ID_verilog_unsignedbv;
    bool is_signed =
      index_type.id() == ID_signedbv || index_type.id() == ID_verilog_signedbv;

    if(is_unsigned && power(2, *index_bits) - 1 <= high && low <= 0)
      return {};

    if(
      is_signed && power(2, *index_bits - 1) - 1 <= high &&
      low <= -power(2, *index_bits - 1))
    {
      return {};
    }
  }

  std::size_t index_width =
    numeric_cast_v<std::size_t>(verilog_bits_opt(index.type()).value_or(1));
  auto bound = std::max(low < 0 ? -low : low, high < 0 ? -high : high) + 1;
  std::size_t compare_width = std::max<std::size_t>(
    index_width + 1, numeric_cast_v<std::size_t>(address_bits(bound)) + 1);
  signedbv_typet compare_type{compare_width};

  exprt wide_index = typecast_exprt{index, compare_type};

  return and_exprt{
    binary_relation_exprt{wide_index, ID_ge, from_integer(low, compare_type)},
    binary_relation_exprt{wide_index, ID_le, from_integer(high, compare_type)}};
}

/// The numeric value of an index, in its declared signed or unsigned type
static exprt numeric_index(exprt index)
{
  if(is_aval_bval(index.type()))
    return typecast_exprt{aval(index), aval_bval_underlying(index.type())};
  return index;
}

/// The bit of a vector at a Verilog index, without a range check
static extractbit_exprt vector_bit(const exprt &src, exprt index)
{
  const auto width = verilog_bits(src.type());
  const auto offset = to_verilog_vector_type(src.type()).offset();
  if(verilog_bits_opt(index.type()).has_value())
  {
    index =
      typecast_exprt{std::move(index), unsignedbv_typet{address_bits(width)}};
  }
  if(offset != 0)
    index = minus_exprt{index, from_integer(offset, index.type())};
  if(src.type().get_bool(ID_C_increasing))
    index = minus_exprt{from_integer(width - 1, index.type()), index};
  return extractbit_exprt{src, std::move(index)};
}

exprt verilog_lower_bit_select_lvalue(exprt expr)
{
  PRECONDITION(expr.id() == ID_verilog_bit_select);
  const auto &bit_select = to_verilog_bit_select_expr(expr);
  PRECONDITION(bit_select.src().type().id() != ID_array);
  return vector_bit(bit_select.src(), numeric_index(bit_select.index()));
}

exprt verilog_lowering_node(exprt expr)
{
  const exprt &node = expr;
  if(expr.id() == ID_extractbit || expr.id() == ID_extractbits)
  {
    return lower_concatenation_extract(std::move(expr));
  }
  else if(expr.id() == ID_constant)
  {
    const auto &constant_expr = to_constant_expr(node);

    if(
      node.type().id() == ID_verilog_unsignedbv ||
      node.type().id() == ID_verilog_signedbv)
    {
      // encode into aval/bval
      return lower_to_aval_bval(constant_expr);
    }
    else if(
      node.type().id() == ID_verilog_real ||
      node.type().id() == ID_verilog_realtime ||
      node.type().id() == ID_verilog_shortreal)
    {
      // turn into floatbv -- same encoding,
      // no need to change value
      expr.type() = verilog_lowering(node.type());
    }
    else if(node.type().id() == ID_string)
    {
      auto result = convert_string_literal(constant_expr.get_value());
      result.add_source_location() = expr.source_location();
      expr = std::move(result);
    }
    else if(node.type().id() == ID_verilog_chandle)
    {
      // this is 'null'
      return to_verilog_chandle_type(node.type()).null_expr();
    }
    else if(node.type().id() == ID_verilog_event)
    {
      // this is 'null'
      return to_verilog_event_type(node.type()).null_expr();
    }

    return expr;
  }
  else if(
    expr.id() == ID_struct || expr.id() == ID_union || expr.id() == ID_array)
  {
    auto lowered_type = verilog_lowering(node.type());
    if(&lowered_type.read() != &node.type().read())
      expr.type() = std::move(lowered_type);
    return expr;
  }
  else if(expr.id() == ID_symbol)
  {
    const auto &symbol_expr = to_symbol_expr(node);
    if(node.type().id() == ID_verilog_chandle)
    {
      auto &chandle_type = to_verilog_chandle_type(node.type());
      return symbol_exprt{symbol_expr.identifier(), chandle_type.encoding()};
    }
    else if(node.type().id() == ID_verilog_event)
    {
      auto &event_type = to_verilog_event_type(node.type());
      return symbol_exprt{symbol_expr.identifier(), event_type.encoding()};
    }
    else if(
      node.type().id() == ID_verilog_real ||
      node.type().id() == ID_verilog_shortreal ||
      node.type().id() == ID_verilog_realtime)
    {
      // The symbol table keeps the Verilog type; turn into floatbv.
      expr.type() = verilog_lowering(node.type());
      return expr;
    }
    else
      return expr;
  }
  else if(
    expr.id() == ID_le || expr.id() == ID_ge || expr.id() == ID_lt ||
    expr.id() == ID_gt)
  {
    const auto &relation = to_binary_relation_expr(node);
    if(
      relation.lhs().type().id() == ID_verilog_string &&
      relation.lhs().is_constant() && relation.rhs().is_constant())
    {
      const auto cmp =
        to_constant_expr(relation.lhs())
          .get_string(ID_value)
          .compare(to_constant_expr(relation.rhs()).get_string(ID_value));
      const bool result = expr.id() == ID_lt   ? cmp < 0
                          : expr.id() == ID_le ? cmp <= 0
                          : expr.id() == ID_gt ? cmp > 0
                                               : cmp >= 0;
      return make_boolean_expr(result).with_source_location(expr);
    }
    if(is_four_valued(expr))
    {
      return aval_bval(to_binary_relation_expr(expr));
    }
    else
      return expr;
  }
  else if(expr.id() == ID_concatenation)
  {
    if(
      node.type().id() == ID_verilog_unsignedbv ||
      node.type().id() == ID_verilog_signedbv)
    {
      return aval_bval_concatenation(
        to_concatenation_expr(expr).operands(),
        lower_to_aval_bval(node.type()));
    }

    return expr;
  }
  else if(expr.id() == ID_power)
  {
    auto &power_expr = to_power_expr(expr);

    // encode into aval/bval
    if(is_four_valued(node.type()))
      return aval_bval(power_expr);
    else
    {
      DATA_INVARIANT(
        power_expr.base().type() == power_expr.type(),
        "power expression type consistency");

      auto exponent_int = numeric_cast<std::size_t>(power_expr.exponent());
      if(exponent_int.has_value())
      {
        if(*exponent_int == 0)
          return from_integer(1, node.type());
        else if(*exponent_int == 1)
          return power_expr.base();
        else // >= 2
        {
          auto factors =
            exprt::operandst{exponent_int.value(), power_expr.base()};
          return mult_exprt{factors, node.type()};
        }
      }
      else
        return expr;
    }
  }
  else if(expr.id() == ID_typecast)
  {
    return verilog_lowering_cast(to_typecast_expr(expr));
  }
  else if(expr.id() == ID_verilog_explicit_type_cast)
  {
    // These act like an assignment, and hence, the type checker
    // has already converted the argument to the target type.
    auto &type_cast = to_verilog_explicit_type_cast_expr(expr);
    expr.type() = verilog_lowering(node.type());
    DATA_INVARIANT(
      type_cast.op().type() == type_cast.type(), "type cast type consistency");
    return type_cast.op();
  }
  else if(expr.id() == ID_verilog_explicit_signing_cast)
  {
    auto &signing_cast = to_verilog_explicit_signing_cast_expr(expr);
    if(is_aval_bval(signing_cast.op()))
    {
      // Change the signedness annotation in the aval/bval type.
      auto result = signing_cast.op();
      result.type().set(
        ID_C_verilog_aval_bval,
        signing_cast.is_signed() ? ID_verilog_signedbv : ID_verilog_unsignedbv);
      return result;
    }
    else
      return signing_cast.lower();
  }
  else if(expr.id() == ID_verilog_explicit_size_cast)
  {
    // These act like an assignment, and hence, the type checker
    // has already converted the argument to the target type.
    auto &size_cast = to_verilog_explicit_size_cast_expr(expr);
    expr.type() = verilog_lowering(node.type());
    DATA_INVARIANT(
      size_cast.op().type() == size_cast.type(), "size cast type consistency");
    return size_cast.op();
  }
  else if(
    expr.id() == ID_verilog_streaming_concatenation_left_to_right ||
    expr.id() == ID_verilog_streaming_concatenation_right_to_left)
  {
    auto &streaming_concatenation =
      to_verilog_streaming_concatenation_expr(expr);
    return streaming_concatenation.lower();
  }
  else if(expr.id() == ID_verilog_non_indexed_part_select)
  {
    auto &part_select = to_verilog_non_indexed_part_select_expr(expr);
    auto &src = part_select.src();

    // A non-indexed part-select on a packed array selects a range of
    // ELEMENTS (1800-2017 7.4.5/7.4.6, 11.5.1); the result is itself a
    // packed array. Lower by flattening the source to a bit vector and
    // reconstructing the selected sub-array.
    if(
      src.type().id() == ID_array &&
      src.type().get(ID_C_verilog_type) == ID_verilog_packed_array)
    {
      auto msb = numeric_cast_v<mp_integer>(
        to_constant_expr(part_select.msb())); // declared index, msb>=lsb
      auto lsb =
        numeric_cast_v<mp_integer>(to_constant_expr(part_select.lsb()));

      return lower_packed_array_slice(src, lsb, msb, part_select.type());
    }

    // A non-indexed part-select on an unpacked array selects a range of
    // ELEMENTS (1800-2017 7.4.3); the result is itself an unpacked array.
    // Build a fresh array from element accesses into the source, following
    // the declared range direction.
    if(
      src.type().id() == ID_array &&
      src.type().get(ID_C_verilog_type) == ID_verilog_unpacked_array)
    {
      auto &src_array_type = to_verilog_array_type(src.type());

      auto msb = numeric_cast_v<mp_integer>(
        to_constant_expr(part_select.msb())); // declared index, msb>=lsb
      auto lsb =
        numeric_cast_v<mp_integer>(to_constant_expr(part_select.lsb()));

      return lower_unpacked_array_slice(
        src, src_array_type, lsb, msb, part_select.type());
    }

    return part_select.lower();
  }
  else if(
    expr.id() == ID_verilog_indexed_part_select_plus ||
    expr.id() == ID_verilog_indexed_part_select_minus)
  {
    auto &part_select = to_verilog_indexed_part_select_plus_or_minus_expr(expr);
    auto &src = part_select.src();

    // An indexed part-select on a packed array selects a range of
    // ELEMENTS (1800-2017 7.4.6, 11.5.1); the result is itself a packed
    // array.
    if(
      src.type().id() == ID_array &&
      src.type().get(ID_C_verilog_type) == ID_verilog_packed_array)
    {
      // The type checker has rewritten index and width to constants and
      // computed the result type with declared offset lsb.
      auto &result_array_type = to_verilog_array_type(part_select.type());
      auto lsb = result_array_type.offset();
      auto msb = lsb + result_array_type.size_int() - 1;

      return lower_packed_array_slice(src, lsb, msb, part_select.type());
    }

    // An indexed part-select on an unpacked array selects a range of
    // ELEMENTS (1800-2017 7.4.6); the result is itself an unpacked array.
    if(
      src.type().id() == ID_array &&
      src.type().get(ID_C_verilog_type) == ID_verilog_unpacked_array)
    {
      auto &src_array_type = to_verilog_array_type(src.type());

      // The type checker has rewritten index and width to constants and
      // computed the result type with declared offset lsb.
      auto &result_array_type = to_verilog_array_type(part_select.type());
      auto lsb = result_array_type.offset();
      auto msb = lsb + result_array_type.size_int() - 1;

      return lower_unpacked_array_slice(
        src, src_array_type, lsb, msb, part_select.type());
    }

    return part_select.lower();
  }
  else if(expr.id() == ID_verilog_case_equality)
  {
    // Result is two-valued, comparing x/z as given.
    return to_verilog_case_equality_expr(expr).lower();
  }
  else if(expr.id() == ID_verilog_case_inequality)
  {
    // Result is two-valued, comparing x/z as given.
    return to_verilog_case_inequality_expr(expr).lower();
  }
  else if(
    (expr.id() == ID_verilog_logical_equality ||
     expr.id() == ID_verilog_logical_inequality) &&
    expr.operands().front().type().id() == ID_floatbv)
  {
    const auto &operands = expr.operands();
    exprt equal = ieee_float_equal_exprt{operands[0], operands[1]};
    return expr.id() == ID_verilog_logical_equality
             ? equal
             : static_cast<exprt>(not_exprt{std::move(equal)});
  }
  else if(expr.id() == ID_verilog_logical_equality)
  {
    return aval_bval(to_verilog_logical_equality_expr(expr));
  }
  else if(expr.id() == ID_verilog_logical_inequality)
  {
    return aval_bval(to_verilog_logical_inequality_expr(expr));
  }
  else if(expr.id() == ID_verilog_wildcard_equality)
  {
    return aval_bval(to_verilog_wildcard_equality_expr(expr));
  }
  else if(expr.id() == ID_verilog_wildcard_inequality)
  {
    return aval_bval(to_verilog_wildcard_inequality_expr(expr));
  }
  else if(expr.id() == ID_equal || expr.id() == ID_notequal)
  {
    const auto &binary_expr = to_binary_expr(node);
    const auto &lhs_type = binary_expr.lhs().type();

    if(
      lhs_type.id() == ID_verilog_string && binary_expr.lhs().is_constant() &&
      binary_expr.rhs().is_constant())
    {
      const bool equal = to_constant_expr(binary_expr.lhs()).get_value() ==
                         to_constant_expr(binary_expr.rhs()).get_value();
      return make_boolean_expr(expr.id() == ID_equal ? equal : !equal)
        .with_source_location(expr);
    }

    // Compare the declared elements (1800-2017 7.4.3, 7.6 and 11.4.5).
    // SMT array equality would also compare indices outside the Verilog
    // bounds. This expansion also handles unpacked array slices.
    const auto &array_kind = lhs_type.get(ID_C_verilog_type);
    if(
      lhs_type.id() == ID_array &&
      (array_kind == ID_verilog_packed_array ||
       array_kind == ID_verilog_unpacked_array) &&
      binary_expr.rhs().type() == lhs_type)
    {
      auto &array_type = to_verilog_array_type(lhs_type);
      auto size = array_type.size_int();
      auto index_type = array_type.index_type();
      auto &element_type = array_type.element_type();

      exprt::operandst conjuncts;
      conjuncts.reserve(numeric_cast_v<std::size_t>(size));

      for(mp_integer i = 0; i < size; ++i)
      {
        auto index = from_integer(i, index_type);
        index_exprt lhs_element{binary_expr.lhs(), index, element_type};
        index_exprt rhs_element{binary_expr.rhs(), index, element_type};

        // The element comparison is lowered recursively, so that nested
        // arrays and four-valued element types are handled correctly.
        conjuncts.push_back(verilog_lowering(
          equal_exprt{std::move(lhs_element), std::move(rhs_element)}));
      }

      exprt result = conjunction(conjuncts);

      if(expr.id() == ID_notequal)
        result = not_exprt{std::move(result)};

      return result;
    }

    return expr; // leave as is
  }
  else if(expr.id() == ID_not)
  {
    // encode into aval/bval
    if(is_four_valued(node.type()))
      return four_state_logical(expr);
    else
      return expr; // leave as is
  }
  else if(expr.id() == ID_bitnot)
  {
    auto &bitnot_expr = to_bitnot_expr(expr);

    // encode into aval/bval
    if(is_four_valued(node.type()))
      return aval_bval(bitnot_expr);
    else
      return expr; // leave as is
  }
  else if(expr.id() == ID_bitand)
  {
    // encode into aval/bval
    if(is_four_valued(node.type()))
      return aval_bval_bitand(to_bitand_expr(expr));
    else
      return expr; // leave as is
  }
  else if(expr.id() == ID_bitor)
  {
    // encode into aval/bval
    if(is_four_valued(node.type()))
      return aval_bval_bitor(to_bitor_expr(expr));
    else
      return expr; // leave as is
  }
  else if(expr.id() == ID_bitxor || expr.id() == ID_bitxnor)
  {
    // encode into aval/bval
    if(is_four_valued(node.type()))
      return aval_bval_xor_xnor(to_multi_ary_expr(expr));
    else
      return expr; // leave as is
  }
  else if(expr.id() == ID_replication)
  {
    auto &replication_expr = to_replication_expr(expr);

    // encode into aval/bval
    if(is_four_valued(node.type()))
      return aval_bval_replication(replication_expr);
    else
      return expr; // leave as is
  }
  else if(
    expr.id() == ID_reduction_or || expr.id() == ID_reduction_and ||
    expr.id() == ID_reduction_nor || expr.id() == ID_reduction_nand ||
    expr.id() == ID_reduction_xor || expr.id() == ID_reduction_xnor)
  {
    // encode into aval/bval
    if(is_four_valued(node.type()))
      return aval_bval_reduction(to_unary_expr(expr));
    else
      return expr; // leave as is
  }
  else if(expr.id() == ID_and || expr.id() == ID_or)
  {
    // Logical && and ||.
    // Four-valued only if the type is four-valued; otherwise the
    // operands are boolean and the expression is left as is.
    if(is_four_valued(node.type()))
    {
      PRECONDITION(expr.operands().size() == 2);
      if(expr.id() == ID_and)
        return aval_bval_logical_and(to_and_expr(expr));
      else
        return aval_bval_logical_or(to_or_expr(expr));
    }
    else
      return expr; // leave as is
  }
  else if(expr.id() == ID_verilog_iff)
  {
    auto &iff = to_verilog_iff_expr(expr);

    if(is_four_valued(iff.type()))
    {
      // encode into aval/bval
      return four_state_logical(expr);
    }
    else
    {
      auto lhs_boolean =
        typecast_exprt::conditional_cast(iff.lhs(), bool_typet{});
      auto rhs_boolean =
        typecast_exprt::conditional_cast(iff.rhs(), bool_typet{});
      return equal_exprt{lhs_boolean, rhs_boolean};
    }
  }
  else if(expr.id() == ID_verilog_implies)
  {
    auto &implies = to_verilog_implies_expr(expr);

    if(is_four_valued(implies.type()))
    {
      // encode into aval/bval
      return four_state_logical(expr);
    }
    else
    {
      auto lhs_boolean =
        typecast_exprt::conditional_cast(implies.lhs(), bool_typet{});
      auto rhs_boolean =
        typecast_exprt::conditional_cast(implies.rhs(), bool_typet{});
      return implies_exprt{lhs_boolean, rhs_boolean};
    }
  }
  else if(expr.id() == ID_function_call)
  {
    // Is it a 'system function call'?
    auto &call = to_function_call_expr(expr);
    if(call.is_system_function_call())
      return verilog_lowering_system_function(call);
    else
      return expr;
  }
  else if(expr.id() == ID_unary_minus || expr.id() == ID_unary_plus)
  {
    if(is_verilog_real(node.type()))
    {
      // turn into floatbv
      expr.type() = verilog_lowering(node.type());
      return expr;
    }
    else if(is_four_valued(expr))
    {
      return default_aval_bval_lowering(expr);
    }
    else
      return expr;
  }
  else if(expr.id() == ID_plus || expr.id() == ID_minus || expr.id() == ID_mult)
  {
    if(is_verilog_real(node.type()))
      return lower_real_arithmetic(to_multi_ary_expr(expr));
    else if(is_four_valued(expr))
      return default_aval_bval_lowering(expr);
    else
      return expr;
  }
  else if(expr.id() == ID_div || expr.id() == ID_mod)
  {
    if(expr.id() == ID_div && is_verilog_real(node.type()))
      return lower_real_arithmetic(to_multi_ary_expr(expr));
    else if(is_four_valued(expr))
      return aval_bval_div_mod(to_binary_expr(expr));
    else
      return expr;
  }
  else if(expr.id() == ID_lshr || expr.id() == ID_ashr || expr.id() == ID_shl)
  {
    if(is_four_valued(node.type()))
      return aval_bval(to_shift_expr(expr));

    // The distance is always unsigned (IEEE 1800-2017 11.4.10).
    auto &distance = to_shift_expr(expr).distance();
    if(distance.type().id() == ID_signedbv)
      distance = typecast_exprt{
        distance, unsignedbv_typet{to_signedbv_type(distance.type()).width()}};
    return expr;
  }
  else if(expr.id() == ID_zero_extend)
  {
    if(is_four_valued(node.type()))
      return aval_bval(to_zero_extend_expr(expr));
    else
      return expr;
  }
  else if(expr.id() == ID_verilog_bit_select)
  {
    // This may be an array index or a bit extraction, depending
    // on the type of the first operand.
    auto &bit_select = to_verilog_bit_select_expr(expr);
    auto &src = bit_select.src();

    if(src.type().id() == ID_array)
    {
      // Lower to array index expression
      auto &array_type = to_verilog_array_type(src.type());

      if(array_type.is_packed())
      {
        if(expr.get_bool("#constant_oob_read"))
          return packed_out_of_range_element(expr).with_source_location(expr);
        return index_exprt{
          src,
          packed_array_internal_index(array_type, bit_select.index()),
          array_type.element_type()};
      }

      auto index_type = array_type.index_type();

      // A constant index is converted here; it may have a type that is
      // not lowered otherwise, e.g., integer, when generated internally.
      exprt index = typecast_exprt{bit_select.index(), index_type};
      if(bit_select.index().is_constant())
      {
        auto index_int =
          numeric_cast<mp_integer>(to_constant_expr(bit_select.index()));
        if(index_int.has_value())
          index = from_integer(*index_int, index_type);
      }

      if(array_type.is_unpacked())
      {
        // For unpacked arrays, the internal representation stores
        // elements starting from the left index of the range.
        // We need to adjust the Verilog index to the internal index.
        auto array_size = array_type.size_int();
        auto offset = array_type.offset();

        if(array_type.increasing())
        {
          // ascending range [l:r] with l<r, e.g., [0:4]
          // internal index = verilog_index - offset
          if(offset != 0)
            index = minus_exprt{index, from_integer(offset, index_type)};
        }
        else
        {
          // descending range [l:r] with l>=r, e.g., [4:0]
          // internal index = (offset + size - 1) - verilog_index
          index = minus_exprt{
            minus_exprt{
              plus_exprt{
                from_integer(offset, index_type),
                from_integer(array_size, index_type)},
              from_integer(1, index_type)},
            index};
        }

        // Per 1800-2017 7.4.6, reading from an out-of-range index of an
        // unpacked array yields the default value of the element type (0
        // for 2-state types, 'x for 4-state types). The internal index
        // above is computed in the (narrow) index type and may have
        // wrapped around, so the range check below uses the original
        // Verilog index value, which cannot wrap.
        //
        // The index operand has already been lowered; for a four-valued
        // index this is an aval/bval encoding, from which the aval part
        // carries the numeric value.
        auto lowered_index = bit_select.index();
        exprt index_value = is_aval_bval(lowered_index.type())
                              ? aval(lowered_index)
                              : lowered_index;

        auto &element_type = array_type.element_type();

        // Default value of the element type: 'x for a four-valued
        // vector, otherwise the zero/default produced by
        // verilog_default_initializer (0 for 2-state vectors, and the
        // componentwise default for aggregates).
        auto element_default = [&]() -> std::optional<exprt>
        {
          if(
            element_type.id() == ID_verilog_unsignedbv ||
            element_type.id() == ID_verilog_signedbv)
          {
            return to_verilog_unsignedbv_type(element_type).all_x_expr();
          }
          else
            return verilog_default_initializer(element_type);
        };

        // If the index is a compile-time constant, resolve the range
        // check now: emit either the plain access or the default value.
        // This keeps the common constant-index case free of a guard.
        if(index_value.is_constant())
        {
          auto index_int =
            numeric_cast<mp_integer>(to_constant_expr(index_value));
          if(index_int.has_value())
          {
            mp_integer internal = array_type.increasing()
                                    ? (*index_int - offset)
                                    : (offset + array_size - 1 - *index_int);

            // The internal index is a constant, too: the expression above
            // is not folded, and the back end would treat it as a runtime
            // index, e.g., for each per-word initial assignment of a
            // descending memory.
            if(internal >= 0 && internal < array_size)
              return index_exprt{
                src, from_integer(internal, index_type), element_type};

            auto default_opt = element_default();
            if(default_opt.has_value())
              return std::move(*default_opt);

            // No well-typed default available; fall back to the plain
            // access.
            return index_exprt{src, index, element_type};
          }
        }

        // Perform the range check using the original Verilog index
        // value in a signed bit-vector type that is wide enough to hold
        // both the index value and the array bounds without wrapping
        // around. A fixed-width type is used (rather than unbounded
        // integers) so that the comparison is handled by the bit-vector
        // backend.
        std::size_t index_width =
          can_cast_type<bitvector_typet>(index_value.type())
            ? to_bitvector_type(index_value.type()).get_width()
            : 1;
        auto bound = array_size + (offset < 0 ? -offset : offset);
        std::size_t compare_width = std::max<std::size_t>(
          index_width + 1,
          numeric_cast_v<std::size_t>(address_bits(bound + 1)) + 1);
        signedbv_typet compare_type{compare_width};

        exprt wide_index = typecast_exprt{index_value, compare_type};

        if(array_type.increasing())
        {
          if(offset != 0)
          {
            wide_index =
              minus_exprt{wide_index, from_integer(offset, compare_type)};
          }
        }
        else
        {
          wide_index = minus_exprt{
            from_integer(offset + array_size - 1, compare_type), wide_index};
        }

        auto in_range = and_exprt{
          binary_relation_exprt{
            wide_index, ID_ge, from_integer(0, compare_type)},
          binary_relation_exprt{
            wide_index, ID_lt, from_integer(array_size, compare_type)}};

        // If we cannot construct a well-typed default for the element
        // type, fall back to the plain (unguarded) array access rather
        // than risk an ill-typed expression.
        auto default_value = element_default();
        if(default_value.has_value())
        {
          return if_exprt{
            in_range,
            index_exprt{src, index, element_type},
            std::move(*default_value)};
        }
      }
      return index_exprt{src, index, array_type.element_type()};
    }
    else
    {
      // Lower to extractbit
      auto width = verilog_bits(src.type());
      auto offset = to_verilog_vector_type(src.type()).offset();

      auto index = numeric_index(bit_select.index());
      const unsignedbv_typet position_type{address_bits(width)};
      const bool increasing = src.type().get_bool(ID_C_increasing);

      // a constant index, e.g. after loop unrolling, is resolved here
      if(!has_subexpr(index, ID_symbol))
        index = simplify_expr(index, namespacet{symbol_tablet{}});
      if(const auto value = numeric_cast<mp_integer>(index))
      {
        if(*value < offset || *value >= offset + width)
          return false_exprt{};
        const auto bit =
          increasing ? offset + width - 1 - *value : *value - offset;
        return extractbit_exprt{src, from_integer(bit, position_type)};
      }

      std::optional<exprt> in_range;
      if(verilog_bits_opt(index.type()).has_value())
        in_range = index_in_range(index, offset, offset + width - 1);
      auto bit = vector_bit(src, std::move(index));

      // 1800-2017 11.5.1: out of range, 0; also for a four-state source (Bool)
      if(in_range.has_value())
        return if_exprt{*in_range, std::move(bit), false_exprt{}};
      return std::move(bit);
    }
  }
  else if(expr.id() == ID_member)
  {
    auto &member_expr = to_member_expr(expr);
    auto &compound_type = member_expr.compound().type();

    // Lower member access on packed unions.
    if(compound_type.id() == ID_union)
    {
      auto bv = to_bitvector(member_expr.compound());
      return from_bitvector(bv, 0, member_expr.type());
    }
    else
    {
      expr.type() = verilog_lowering(node.type());
      return expr;
    }
  }
  else if(expr.id() == ID_if)
  {
    if(is_four_valued(node.type()))
      return aval_bval(to_if_expr(expr));
    else if(is_verilog_real(node.type()))
    {
      // The operands are floatbv already; the result must be, too.
      expr.type() = verilog_lowering(node.type());
      if(is_aval_bval(to_if_expr(expr).cond()))
        return four_state_conditional(to_if_expr(expr));
      return expr;
    }
    else
      return expr; // leave as is
  }
  else if(expr.id() == ID_verilog_unbased_unsized_literal)
  {
    // '0, '1, 'x, 'z
    return verilog_lowering(
      to_verilog_unbased_unsized_literal_expr(expr).expand());
  }
  else if(expr.id() == ID_verilog_based_unsized_literal)
  {
    return verilog_lowering(
      to_verilog_based_unsized_literal_expr(expr).expand());
  }
  else
    return expr; // leave as is

  UNREACHABLE;
}
