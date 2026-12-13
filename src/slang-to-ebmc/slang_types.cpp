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
  const auto *unpacked = c.as_if<FixedSizeUnpackedArrayType>();
  if(
    unpacked ||
    (packed && packed->elementType.getCanonicalType().as_if<PackedArrayType>()))
  {
    const auto &element =
      unpacked ? unpacked->elementType : packed->elementType;
    const auto range = c.getFixedRange();
    return verilog_array_typet{
      unpacked ? ID_verilog_unpacked_array : ID_verilog_packed_array,
      type(element, at, decl, port),
      range.width(),
      range.lower(),
      !range.isDescending()};
  }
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
  if(decl && !written && decl->getParentScope())
    if(const auto *sub =
         decl->getParentScope()->asSymbol().as_if<SubroutineSymbol>();
       sub && sub->returnValVar == decl)
      written = sub->declaredReturnType.getTypeSyntax();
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

// Native retains the written range and parameter expressions alongside the
// evaluated type and value. These nodes carry the parser's lexical scope.
std::optional<exprt>
loweringt::written_constant(const syntax::ExpressionSyntax &expr) const
{
  using K = syntax::SyntaxKind;
  if(expr.kind == K::IntegerLiteralExpression)
  {
    exprt number{ID_constant};
    number.set(ID_value, std::string(expr.getFirstToken().rawText()));
    return number;
  }
  if(expr.kind == K::UnaryMinusExpression)
  {
    const auto &neg = expr.as<syntax::PrefixUnaryExpressionSyntax>();
    if(auto value = written_constant(*neg.operand))
    {
      exprt result{ID_unary_minus};
      result.add_to_operands(std::move(*value));
      return result;
    }
    return {};
  }
  const auto identifier = [&](
                            const syntax::ExpressionSyntax &id,
                            bool function) -> std::optional<exprt>
  {
    if(!current.module_source)
      return {};
    const std::string name{id.getFirstToken().valueText()};
    // A written bound names the declaring lexical scope. In particular
    // a genvar is declared in the loop header, outside its named body.
    const Symbol *declaration = nullptr;
    for(const auto *scope = current.scope; scope;
        scope = scope->asSymbol().getParentScope())
    {
      declaration = scope->find(name);
      if(declaration || scope->asSymbol().kind == SymbolKind::InstanceBody)
        break;
    }
    if(
      function && (!declaration || declaration->kind != SymbolKind::Subroutine))
      return {};
    std::string scoped = function ? name + "." : name;
    for(const auto *site = declaration ? declaration->getSyntax() : nullptr;
        site && site != current.module_source;
        site = site->parent.get())
    {
      if(const auto *block = site->as_if<syntax::GenerateBlockSyntax>();
         block && block->beginName)
        scoped = std::string(block->beginName->name.valueText()) + "." + scoped;
      if(const auto *sub = site->as_if<syntax::FunctionDeclarationSyntax>();
         sub && !function)
        scoped = std::string(sub->prototype->name->getLastToken().valueText()) +
                 "." + scoped;
    }
    exprt ref{ID_verilog_identifier};
    ref.set(ID_base_name, name);
    ref.set(
      ID_scope,
      std::string(current.module_source->header->name.valueText()) + "." +
        scoped);
    return ref;
  };
  if(expr.kind == K::IdentifierName)
    return identifier(expr, false);
  if(const auto *invoke = expr.as_if<syntax::InvocationExpressionSyntax>())
  {
    if(!invoke->arguments || invoke->left->kind != K::IdentifierName)
      return {};
    auto callee = identifier(*invoke->left, true);
    if(!callee)
      return {};
    verilog_function_callt result;
    result.function() = std::move(*callee);
    for(const auto *arg : invoke->arguments->parameters)
    {
      const auto *ordinary = arg->as_if<syntax::OrderedArgumentSyntax>();
      const auto *property =
        ordinary ? ordinary->expr->as_if<syntax::SimplePropertyExprSyntax>()
                 : nullptr;
      const auto *sequence =
        property ? property->expr->as_if<syntax::SimpleSequenceExprSyntax>()
                 : nullptr;
      if(!sequence || sequence->repetition)
        return {};
      auto value = written_constant(*sequence->expr);
      if(!value)
        return {};
      result.arguments().push_back(std::move(*value));
    }
    return result;
  }
  if(
    expr.kind == K::AddExpression || expr.kind == K::SubtractExpression ||
    expr.kind == K::MultiplyExpression)
  {
    const auto &binary = expr.as<syntax::BinaryExpressionSyntax>();
    auto lhs = written_constant(*binary.left);
    auto rhs = written_constant(*binary.right);
    if(lhs && rhs)
    {
      exprt result{
        expr.kind == K::AddExpression        ? ID_plus
        : expr.kind == K::SubtractExpression ? ID_minus
                                             : ID_mult};
      result.operands() = {std::move(*lhs), std::move(*rhs)};
      return result;
    }
  }
  return {};
}

std::optional<typet> loweringt::declaration_type(
  const syntax::DataTypeSyntax *written,
  bool wire_port) const
{
  if(!written)
    return {};
  if(written->kind == syntax::SyntaxKind::IntType)
    return typet{ID_verilog_int};
  if(written->kind == syntax::SyntaxKind::IntegerType)
    return typet{ID_verilog_integer};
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
  for(auto i = dimensions.size(); i != 0; --i)
  {
    const auto &specifier = dimensions[i - 1]->specifier;
    const auto *range =
      specifier ? specifier->as_if<syntax::RangeDimensionSpecifierSyntax>()
                : nullptr;
    if(!range || range->selector->kind != K::SimpleRangeSelect)
      return {};
    const auto &bounds = range->selector->as<syntax::RangeSelectSyntax>();
    exprt values;
    for(const auto *bound : {bounds.left.get(), bounds.right.get()})
    {
      auto value = written_constant(*bound);
      if(!value)
        return {};
      values.add_to_operands(std::move(*value));
    }
    raw = typet{ID_verilog_packed_array, std::move(raw)};
    raw.add(ID_range) = std::move(values);
  }
  return raw;
}
} // namespace slang_to_ebmc
