/*******************************************************************\

Module: Verilog Constant Folding

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "verilog_constant_folding.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/expr.h>
#include <util/namespace.h>
#include <util/std_expr.h>

#include "aval_bval_encoding.h"
#include "verilog_lowering.h"
#include "verilog_simplifier.h"
#include "verilog_tristate.h"
#include "verilog_types.h"

/// Lift a lowered constant back to the given four-valued Verilog type.
/// The lowered constant is an aval/bval pair of twice the width when it
/// contains x/z. Otherwise it is two-valued: a bit-vector of the same
/// width, or a Boolean, and the simplifier may have dropped the aval/bval
/// type attribute. Hence, decode by width. In line with the typing of
/// literals, a value without x/z gets the two-valued vector type.
static constant_exprt lift_four_valued(
  const constant_exprt &lowered,
  const typet &four_valued_type,
  const source_locationt &source_location)
{
  PRECONDITION(is_four_valued(four_valued_type));

  auto width = to_bitvector_type(four_valued_type).get_width();
  const auto aval_bval_type = lower_to_aval_bval(four_valued_type);
  const auto two_valued_type = two_valued_vector_type(four_valued_type);

  auto lift = [&]() -> constant_exprt
  {
    if(lowered.type().id() == ID_bool)
    {
      DATA_INVARIANT(width == 1, "Boolean constant must have width 1");
      return from_integer(lowered == true ? 1 : 0, two_valued_type);
    }

    auto lowered_width = to_bitvector_type(lowered.type()).get_width();

    if(lowered_width == 2 * width)
    {
      constant_exprt aval_bval_constant{lowered.get_value(), aval_bval_type};

      if(aval_bval_has_xz(aval_bval_constant))
        return raise_from_aval_bval(aval_bval_constant, four_valued_type);

      // the aval is the lower half
      auto aval =
        bvrep2integer(lowered.get_value(), 2 * width, false) % power(2, width);
      return constant_exprt{integer2bvrep(aval, width), two_valued_type};
    }

    DATA_INVARIANT(
      lowered_width == width, "lowered constant must have same width");
    return constant_exprt{lowered.get_value(), two_valued_type};
  };

  auto result = lift();

  // The lowering may have created new expressions without
  // source location; use the one of the original expression.
  result.add_source_location() = source_location;

  return result;
}

static exprt verilog_lift_constant(exprt, const typet &);

/// A constant on its own has a two-valued type when it has no x/z. As an
/// element of an aggregate, it has the type given by the aggregate.
static exprt with_element_type(exprt element, const typet &type)
{
  if(is_four_valued(type) && element.is_constant() && element.type() != type)
  {
    if(auto value = verilog_numeric_cast(to_constant_expr(element)))
      return verilog_from_integer(*value, type)
        .with_source_location(element.source_location());
  }
  return element;
}

static exprt lift_element(exprt lowered, const typet &type)
{
  return with_element_type(
    verilog_lift_constant(std::move(lowered), type), type);
}

/// Given a lowered expression and the Verilog type of the expression it
/// was lowered from, lift the expression back to the Verilog type if it
/// is a constant. Non-constant expressions are returned as given.
static exprt
verilog_lift_constant(exprt lowered, const typet &verilog_type_given)
{
  // The result is a value, and hence has the range [size-1:0] rather
  // than any declared range of the expression.
  auto verilog_type = verilog_type_given;
  verilog_type.remove(ID_C_offset);
  verilog_type.remove(ID_C_increasing);

  // The elements of an aggregate have the types given by the aggregate.
  if(lowered.id() == ID_struct && verilog_type.id() == ID_struct)
  {
    const auto &fields = to_struct_type(verilog_type).components();
    auto &values = lowered.operands();
    CHECK_RETURN(fields.size() == values.size());
    for(std::size_t i = 0; i < fields.size(); ++i)
      values[i] = lift_element(std::move(values[i]), fields[i].type());
    lowered.type() = verilog_type;
    return lowered;
  }
  if(lowered.id() == ID_array && verilog_type.id() == ID_array)
  {
    for(auto &value : lowered.operands())
      value = lift_element(
        std::move(value), to_array_type(verilog_type).element_type());
    lowered.type() = verilog_type;
    return lowered;
  }
  if(lowered.id() == ID_union && verilog_type.id() == ID_union)
  {
    auto &active = to_union_expr(lowered);
    const auto &field = to_struct_union_type(verilog_type)
                          .get_component(active.get_component_name());
    active.op() = lift_element(std::move(active.op()), field.type());
    active.type() = verilog_type;
    return lowered;
  }

  // Only constants are lifted.
  if(!lowered.is_constant())
    return lowered;

  if(verilog_type.id() == ID_verilog_enum)
  {
    // Lift to the base type. The value of a constant of enum type is
    // encoded as that of a constant of the base type.
    auto &enum_type = to_verilog_enum_type(verilog_type);
    enum_type.base_type().remove(ID_C_offset);
    enum_type.base_type().remove(ID_C_increasing);
    const auto &base_type = enum_type.base_type();

    auto lifted = verilog_lift_constant(std::move(lowered), base_type);

    if(!lifted.is_constant())
      return lifted;

    if(lifted.type() == base_type)
    {
      lifted.type() = verilog_type;
    }
    else if(is_four_valued(base_type))
    {
      // The value has no x/z, and has been given the two-valued type.
      auto value_opt = numeric_cast<mp_integer>(to_constant_expr(lifted));
      if(value_opt.has_value())
      {
        lifted = verilog_from_integer(*value_opt, verilog_type)
                   .with_source_location(lifted.source_location());
      }
    }

    return lifted;
  }
  // Lift four-valued constants back to their Verilog type, unless they
  // are two-valued.
  if(
    is_four_valued(verilog_type) &&
    (lowered.type().id() == ID_bool ||
     can_cast_type<bitvector_typet>(lowered.type())))
  {
    return lift_four_valued(
      to_constant_expr(lowered), verilog_type, lowered.source_location());
  }
  else if(
    (verilog_type.id() == ID_verilog_real ||
     verilog_type.id() == ID_verilog_shortreal ||
     verilog_type.id() == ID_verilog_realtime) &&
    lowered.type().id() == ID_floatbv)
  {
    // The encoding does not change, only the type does.
    lowered.type() = verilog_type;
  }
  else if(
    lowered.type().id() == ID_bool && verilog_type.id() == ID_unsignedbv)
  {
    // a single bit, which is modelled as bool
    lowered = from_integer(lowered == true_exprt{} ? 1 : 0, verilog_type)
                .with_source_location(lowered.source_location());
  }
  else if(verilog_lowering(verilog_type) == lowered.type())
  {
    // The lowering does not change the type; restore the Verilog type,
    // which may carry attributes (e.g. of an enum) that the simplifier
    // dropped.
    lowered.type() = verilog_type;
  }

  return lowered;
}

exprt verilog_elaborate_constant(exprt expr, const namespacet &ns)
{
  if(expr.id() == ID_struct || expr.id() == ID_array)
  {
    exprt folded = expr;
    bool has_xz = false;
    for(std::size_t i = 0; i < folded.operands().size(); ++i)
    {
      const auto &type =
        expr.id() == ID_struct
          ? to_struct_type(expr.type()).components()[i].type()
          : to_array_type(expr.type()).element_type();
      auto &element = folded.operands()[i];
      element =
        with_element_type(verilog_elaborate_constant(element, ns), type);
      if(!verilog_is_constant(element))
        return verilog_constant_folding(std::move(expr), ns);
      has_xz = has_xz || has_unknown_literal(element);
    }
    if(has_xz)
      return folded;
  }
  else if(
    expr.id() == ID_typecast && expr.type().id() == ID_struct &&
    has_unknown_literal(expr))
  {
    // a vector with x/z that is converted to a packed structure
    auto folded = verilog_simplifier(verilog_four_state_lowering(expr), ns);
    if(verilog_is_constant(folded))
      return verilog_lift_constant(std::move(folded), expr.type());
  }

  return verilog_constant_folding(std::move(expr), ns);
}

exprt verilog_constant_folding(exprt expr, const namespacet &ns)
{
  // This performs constant-folding on a type-checked expression
  // according to Section 11.2.1 IEEE 1800-2017.
  auto verilog_type = expr.type();
  auto source_location = expr.source_location();

  auto expr_lowered = verilog_lowering(std::move(expr));

  // simplify
  auto expr_simplified = verilog_simplifier(std::move(expr_lowered), ns);

  // An aggregate is lifted when all of its elements are constants.
  if(!verilog_is_constant(expr_simplified))
    return expr_simplified;

  // The lowering may have created new expressions without
  // source location; use the one of the original expression.
  if(expr_simplified.is_constant())
    expr_simplified.add_source_location() = source_location;

  return verilog_lift_constant(std::move(expr_simplified), verilog_type);
}
