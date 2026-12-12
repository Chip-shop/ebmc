#include <util/arith_tools.h>
#include <util/mathematical_types.h>

#include <slang/ast/types/NetType.h>
#include <slang/syntax/AllSyntax.h>

#include "slang_lowering.h"

namespace slang_to_ebmc
{
typet loweringt::type(
  const Type &t,
  SourceLocation at,
  const ValueSymbol *decl,
  bool port) const
{
  const auto &c = t.getCanonicalType();
  const auto *packed = c.as_if<PackedArrayType>();
  const auto *predefined = c.as_if<PredefinedIntegerType>();
  if(
    !predefined && !c.as_if<ScalarType>() &&
    !(packed && packed->elementType.getCanonicalType().as_if<ScalarType>()))
    gap(at, "type " + t.toString());

  const auto width = c.getBitWidth();
  auto bits = c.isSigned() ? typet{signedbv_typet{width}}
                           : typet{unsignedbv_typet{width}};
  const auto *written =
    decl ? decl->getDeclaredType()->getTypeSyntax() : nullptr;
  using K = syntax::SyntaxKind;
  const auto keyword = written ? written->kind : K::Unknown;
  const auto *header = written && written->parent
                         ? written->parent->as_if<syntax::NetPortHeaderSyntax>()
                         : nullptr;
  const bool explicit_wire =
    header && header->netType.kind == parsing::TokenKind::WireKeyword;
  const auto *implicit =
    written ? written->as_if<syntax::ImplicitTypeSyntax>() : nullptr;
  const bool inferred_parameter =
    decl && decl->kind == SymbolKind::Parameter &&
    (!written || (implicit && implicit->dimensions.empty()));
  if(packed && decl && !inferred_parameter)
  {
    auto &vector = to_verilog_vector_type(bits);
    vector.increasing(!packed->range.isDescending());
    vector.offset(packed->range.lower());
    if(keyword == K::LogicType)
      bits.set(ID_C_verilog_vector_type, ID_verilog_logic);
    else if(keyword == K::RegType)
      bits.set(ID_C_verilog_vector_type, ID_reg);
    else if(explicit_wire)
      bits.set(ID_C_verilog_vector_type, ID_wire);
    else if(keyword == K::ImplicitType || !written)
    {
      bits.set(ID_C_implicit, true);
      if(decl->kind == SymbolKind::Net && !port)
        bits.set(ID_C_verilog_vector_type, ID_wire);
    }
  }
  else if(predefined && decl && !inferred_parameter)
  {
    static const irep_idt names[] = {
      ID_verilog_shortint,
      ID_verilog_int,
      ID_verilog_longint,
      ID_verilog_byte,
      ID_integer,
      ID_verilog_time};
    bits.set(ID_C_verilog_type, names[predefined->integerKind]);
  }
  else if(!packed && decl && c.isFourState())
  {
    bits.set(ID_C_verilog_type, explicit_wire ? ID_wire : ID_verilog_logic);
    if(keyword == K::RegType)
      bits.set(ID_C_verilog_vector_type, ID_reg);
  }

  if(width == 1 && !c.isSigned() && !packed)
    bits = make_two_valued(std::move(bits));
  return bits;
}

exprt loweringt::literal(const SVInt &n, const typet &t, SourceLocation at)
  const
{
  if(n.hasUnknown())
    gap(at, "X/Z literal");
  mp_integer value = 0;
  for(unsigned i = n.getBitWidth(); i > 0; --i)
  {
    value *= 2;
    if(bool(n[int(i - 1)]))
      value += 1;
  }
  return from_integer(value, t);
}

// Native keeps the written declaration type alongside the fully typed
// declarator. Keep literal packed bounds as written, not as a new width.
std::optional<typet> loweringt::declaration_type(
  const syntax::DataTypeSyntax *written,
  bool wire_port)
{
  if(!written)
    return {};
  const auto *integer = written->as_if<syntax::IntegerTypeSyntax>();
  const auto *implicit = written->as_if<syntax::ImplicitTypeSyntax>();
  if(
    (!integer && !implicit) || (integer ? integer->signing : implicit->signing))
    return {};
  using K = syntax::SyntaxKind;
  if(
    integer && written->kind != K::RegType && written->kind != K::LogicType &&
    written->kind != K::BitType)
    return {};
  typet raw{
    implicit                      ? (wire_port ? ID_wire : ID_nil)
    : written->kind == K::RegType ? ID_reg
    : written->kind == K::BitType ? ID_verilog_bit
                                  : ID_verilog_logic};
  const auto &dimensions = integer ? integer->dimensions : implicit->dimensions;
  if(dimensions.empty())
    return raw;
  if(dimensions.size() != 1 || !dimensions[0]->specifier)
    return {};
  const auto *range =
    dimensions[0]->specifier->as_if<syntax::RangeDimensionSpecifierSyntax>();
  if(!range || range->selector->kind != K::SimpleRangeSelect)
    return {};
  const auto &bounds = range->selector->as<syntax::RangeSelectSyntax>();
  exprt values;
  for(const auto *bound : {bounds.left.get(), bounds.right.get()})
  {
    if(bound->kind != K::IntegerLiteralExpression)
      return {};
    exprt number{ID_constant};
    number.set(ID_value, std::string(bound->getFirstToken().rawText()));
    values.add_to_operands(std::move(number));
  }
  typet packed{ID_verilog_packed_array, std::move(raw)};
  packed.add(ID_range) = std::move(values);
  return packed;
}
} // namespace slang_to_ebmc
