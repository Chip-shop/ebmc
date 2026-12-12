#include "slang_frontend.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/cmdline.h>
#include <util/mathematical_types.h>
#include <util/message.h>

#include <ebmc/ebmc_error.h>
#include <slang/analysis/AnalysisManager.h>
#include <slang/ast/ASTContext.h>
#include <slang/ast/ASTVisitor.h>
#include <slang/ast/EvalContext.h>
#include <slang/ast/types/NetType.h>
#include <slang/diagnostics/ParserDiags.h>
#include <slang/diagnostics/TextDiagnosticClient.h>
#include <slang/driver/Driver.h>
#include <slang/parsing/ParserMetadata.h>
#include <slang/syntax/AllSyntax.h>
#include <slang/syntax/SyntaxPrinter.h>
#include <slang/syntax/SyntaxTree.h>
#include <verilog/convert_literals.h>
#include <verilog/verilog_bind.h>
#include <verilog/verilog_expr.h>
#include <verilog/verilog_typecheck_base.h>
#include <verilog/verilog_types.h>

#include <algorithm>
#include <filesystem>
#include <map>
#include <set>

namespace
{
using namespace slang;
using namespace slang::ast;

struct lowering_gapt
{
  source_locationt location;
  std::string construct;
};

source_locationt location(const SourceManager &sources, SourceLocation loc)
{
  source_locationt result;
  if(loc)
  {
    const auto original = sources.getFullyOriginalLoc(loc);
    result.set_file(std::string(sources.getFileName(original)));
    result.set_line(sources.getLineNumber(original));
    result.set_column(sources.getColumnNumber(original));
  }
  return result;
}

exprt node(irep_idt id, typet type, exprt::operandst operands)
{
  exprt out(id, std::move(type));
  out.operands() = std::move(operands);
  return out;
}

exprt boolean(exprt value)
{
  if(value.type().id() == ID_bool)
    return value;
  mp_integer integer;
  if(value.is_constant() && !to_integer(to_constant_expr(value), integer))
    return integer != 0 ? exprt{true_exprt{}} : exprt{false_exprt{}};
  return typecast_exprt{std::move(value), bool_typet{}};
}

class loweringt
{
  const SourceManager &sources;
  const Compilation &compilation;
  messaget message;
  const bool strict;
  const irep_idt root = verilog_module_symbol(verilog_root_module_name());
  std::map<const Symbol *, irep_idt> identifiers;
  std::map<const syntax::SyntaxNode *, irep_idt> block_ids;
  symbol_tablet symbols;

  struct module_contextt
  {
    std::string prefix;
    const InstanceBodySymbol *scope = nullptr;
    const syntax::ModuleDeclarationSyntax *module_source = nullptr;
    const syntax::SyntaxNode *last_declaration = nullptr;
    verilog_module_exprt items;
    const Symbol *clock = nullptr;
    std::set<irep_idt> initialized_port_declarations;
    size_t assertion_counter = 0;
    bool unevaluated_branch = false;
  } current;

  std::vector<lowering_gapt> property_gaps;

  [[noreturn]] void gap(SourceLocation at, std::string what) const
  {
    throw lowering_gapt{location(sources, at), std::move(what)};
  }

  typet type(
    const Type &t,
    SourceLocation at,
    const ValueSymbol *decl = nullptr,
    bool port = false) const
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
    const auto *header =
      written && written->parent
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

  exprt literal(const SVInt &n, const typet &t, SourceLocation at) const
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

  symbolt named_symbol(irep_idt base, const typet &t, SourceLocation at) const
  {
    symbolt symbol{current.prefix + id2string(base), t, ID_Verilog};
    symbol.module = root;
    symbol.base_name = base;
    symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
    symbol.value = nil_exprt{};
    symbol.location = location(sources, at);
    return symbol;
  }

  void add(symbolt symbol)
  {
    auto at = symbol.location;
    auto name = symbol.name;
    if(!symbols.insert(std::move(symbol)).second)
      throw ebmc_errort{}.with_exit_code(2).with_location(at)
        << "duplicate Verilog identifier " << name;
  }

  void check_attributes(const Symbol &s) const
  {
    if(!compilation.getAttributes(s).empty())
      gap(s.location, "attributes on " + std::string(s.name));
  }

  std::optional<int64_t> integer_constant(const Expression &e) const
  {
    EvalContext context(*current.scope);
    const auto value = e.eval(context);
    return value.isInteger() ? value.integer().as<int64_t>() : std::nullopt;
  }

  int64_t part_select_bound(const Expression &e) const
  {
    if(const auto value = integer_constant(e))
      return *value;
    gap(e.sourceRange.start(), "nonconstant or oversized part-select bound");
  }

  void check_index(const Expression &selected, int64_t index, SourceLocation at)
    const
  {
    const auto range = selected.type->getFixedRange();
    if(index < range.lower() || index > range.upper())
      gap(at, "constant out-of-range select");
  }

  std::string spelling(const Expression &expr) const
  {
    return syntax::SyntaxPrinter{}
      .setIncludeTrivia(false)
      .print(*expr.syntax)
      .str();
  }

  exprt expression(const Expression &e, bool as_lvalue = false) const
  {
    const auto at = e.sourceRange.start();
    if(const auto *ref = e.as_if<ValueExpressionBase>())
    {
      const auto found = identifiers.find(&ref->symbol);
      if(found == identifiers.end())
        gap(at, "reference " + std::string(ref->symbol.name));
      return symbols.lookup_ref(found->second).symbol_expr();
    }
    auto t = type(*e.type, at);
    if(
      e.kind == ExpressionKind::IntegerLiteral ||
      e.kind == ExpressionKind::UnbasedUnsizedIntegerLiteral)
    {
      const auto &value = e.kind == ExpressionKind::IntegerLiteral
                            ? e.as<IntegerLiteral>().getValue()
                            : e.as<UnbasedUnsizedIntegerLiteral>().getValue();
      if(value.hasUnknown())
        gap(at, "X/Z literal");
      if(!e.syntax)
        return literal(value, t, at);
      auto text = spelling(e);
      if(text.size() > 2 && text.front() == '\'')
        text.insert(text.begin(), ' ');
      auto result = convert_integral_literal(text);
      if(result.id() == ID_verilog_unbased_unsized_literal)
        result = to_verilog_unbased_unsized_literal_expr(result).with_context(
          value.getBitWidth());
      result.set("#verilog_value", text);
      return result;
    }
    if(const auto *c = e.as_if<ConversionExpression>())
    {
      auto value = expression(c->operand(), as_lvalue);
      return typecast_exprt::conditional_cast(std::move(value), t);
    }
    if(const auto *u = e.as_if<UnaryExpression>())
    {
      using U = UnaryOperator;
      static const std::map<U, irep_idt> ids = {
        {U::Minus, ID_unary_minus},
        {U::BitwiseNot, ID_bitnot},
        {U::BitwiseAnd, ID_reduction_and},
        {U::BitwiseOr, ID_reduction_or},
        {U::BitwiseXor, ID_reduction_xor},
        {U::BitwiseNand, ID_reduction_nand},
        {U::BitwiseNor, ID_reduction_nor},
        {U::BitwiseXnor, ID_reduction_xnor}};
      auto value = expression(u->operand());
      if(u->op == U::Plus)
        return value;
      if(u->op == U::LogicalNot)
        return node(ID_not, bool_typet{}, {boolean(std::move(value))});
      if(u->op == U::BitwiseNot && value.type() == t)
      {
        const auto operand_type = value.type();
        return node(
          operand_type.id() == ID_bool ? ID_not : ID_bitnot,
          operand_type,
          {std::move(value)});
      }
      const auto id = ids.find(u->op);
      if(id == ids.end())
        gap(at, "unary operator " + std::string(toString(u->op)));
      return node(id->second, std::move(t), {std::move(value)});
    }
    if(const auto *b = e.as_if<BinaryExpression>())
    {
      using B = BinaryOperator;
      static const std::map<B, irep_idt> ids = {
        {B::Add, ID_plus},
        {B::Subtract, ID_minus},
        {B::Multiply, ID_mult},
        {B::Divide, ID_div},
        {B::Mod, ID_mod},
        {B::BinaryAnd, ID_bitand},
        {B::BinaryOr, ID_bitor},
        {B::BinaryXor, ID_bitxor},
        {B::BinaryXnor, ID_bitxnor},
        {B::Equality, ID_equal},
        {B::Inequality, ID_notequal},
        {B::CaseEquality, ID_verilog_case_equality},
        {B::CaseInequality, ID_verilog_case_inequality},
        {B::LessThan, ID_lt},
        {B::LessThanEqual, ID_le},
        {B::GreaterThan, ID_gt},
        {B::GreaterThanEqual, ID_ge},
        {B::LogicalAnd, ID_and},
        {B::LogicalOr, ID_or},
        {B::LogicalImplication, ID_verilog_implies},
        {B::LogicalShiftLeft, ID_shl},
        {B::ArithmeticShiftLeft, ID_shl},
        {B::LogicalShiftRight, ID_lshr},
        {B::ArithmeticShiftRight, ID_ashr}};
      const auto found = ids.find(b->op);
      if(found == ids.end())
        gap(at, "binary operator " + std::string(toString(b->op)));
      auto id = found->second;
      auto lhs = expression(b->left());
      auto rhs = expression(b->right());
      if(id == ID_ashr && !b->left().type->isSigned())
        id = ID_lshr;
      if(id == ID_and || id == ID_or)
      {
        lhs = boolean(std::move(lhs));
        rhs = boolean(std::move(rhs));
        return node(id, bool_typet{}, {std::move(lhs), std::move(rhs)});
      }
      if(
        id == ID_equal || id == ID_notequal || id == ID_lt || id == ID_le ||
        id == ID_gt || id == ID_ge || id == ID_verilog_implies)
        t = bool_typet{};
      if(lhs.type().id() == ID_bool && rhs.type().id() == ID_bool)
      {
        const auto bitwise = id == ID_bitand   ? ID_and
                             : id == ID_bitor  ? ID_or
                             : id == ID_bitxor ? ID_xor
                                               : irep_idt{};
        if(!bitwise.empty())
        {
          const auto operand_type = lhs.type();
          return node(bitwise, operand_type, {std::move(lhs), std::move(rhs)});
        }
      }
      if(
        lhs.type() == t &&
        (id == ID_plus || id == ID_minus || id == ID_mult || id == ID_div ||
         id == ID_mod || id == ID_bitand || id == ID_bitor || id == ID_bitxor ||
         id == ID_bitxnor || id == ID_shl || id == ID_lshr || id == ID_ashr))
        t = lhs.type();
      return node(id, std::move(t), {std::move(lhs), std::move(rhs)});
    }
    if(const auto *c = e.as_if<ConditionalExpression>())
    {
      if(c->conditions.size() != 1 || c->conditions.front().pattern)
        gap(at, "conditional pattern");
      auto &condition = *c->conditions.front().expr;
      // Do not inspect an unselected operand of a constant conditional.
      if(const auto selected = integer_constant(condition))
        return typecast_exprt::conditional_cast(
          expression(*selected ? c->left() : c->right()), t);
      auto result = if_exprt{
        boolean(expression(condition)),
        expression(c->left()),
        expression(c->right())};
      result.type() =
        result.true_case().type() == t ? result.true_case().type() : t;
      return result;
    }
    if(const auto *c = e.as_if<ConcatenationExpression>())
    {
      exprt::operandst parts;
      for(const auto *operand : c->operands())
        parts.push_back(expression(*operand, as_lvalue));
      return node(
        ID_concatenation,
        unsignedbv_typet{e.type->getBitWidth()},
        std::move(parts));
    }
    if(const auto *s = e.as_if<ElementSelectExpression>())
    {
      auto src = expression(s->value(), as_lvalue);
      const auto index = integer_constant(s->selector());
      if(!index)
        gap(at, "nonconstant bit select");
      const auto range = s->value().type->getFixedRange();
      if(*index < range.lower() || *index > range.upper())
      {
        if(!current.unevaluated_branch || as_lvalue)
          gap(at, "constant out-of-range select");
        // Native type checking replaces the invalid read in a dead
        // branch without issuing a diagnostic.
        return s->value().type->isFourState()
                 ? exprt{constant_exprt{"x", verilog_unsignedbv_typet{1}}}
                 : exprt{false_exprt{}};
      }
      return node(
        ID_verilog_bit_select,
        bool_typet{},
        {std::move(src), expression(s->selector())});
    }
    if(const auto *s = e.as_if<RangeSelectExpression>())
    {
      const auto kind = s->getSelectionKind();
      const auto id = kind == RangeSelectionKind::Simple
                        ? ID_verilog_non_indexed_part_select
                      : kind == RangeSelectionKind::IndexedUp
                        ? ID_verilog_indexed_part_select_plus
                        : ID_verilog_indexed_part_select_minus;
      auto src = expression(s->value(), as_lvalue);
      const auto right = part_select_bound(s->right());
      exprt left;
      if(kind == RangeSelectionKind::Simple)
      {
        const auto bound = part_select_bound(s->left());
        check_index(s->value(), bound, at);
        check_index(s->value(), right, at);
        left = from_integer(bound, integer_typet{});
      }
      else
      {
        const auto base = part_select_bound(s->left());
        check_index(s->value(), base, at);
        if(right <= 0)
          gap(at, "nonpositive indexed part-select width");
        const auto displacement = right - 1;
        const auto range = s->value().type->getFixedRange();
        if(
          kind == RangeSelectionKind::IndexedUp
            ? displacement > range.upper() - base
            : displacement > base - range.lower())
          gap(at, "constant out-of-range indexed part select");
        left = expression(s->left());
      }
      auto result = unsignedbv_typet{e.type->getBitWidth()};
      if(kind != RangeSelectionKind::Simple && s->value().type->isFourState())
        result.set(ID_C_verilog_vector_type, ID_verilog_logic);
      return node(
        id,
        std::move(result),
        {std::move(src),
         std::move(left),
         from_integer(right, integer_typet{})});
    }
    gap(at, "expression " + std::string(toString(e.kind)));
  }

  exprt assignment_value(const Expression &source, const typet &target) const
  {
    // A one-bit assignment takes the low bit. A Boolean expression in a
    // condition instead tests whether any bit is set.
    if(target.id() == ID_bool)
    {
      const auto *conversion = source.as_if<ConversionExpression>();
      if(
        conversion && conversion->isImplicit() &&
        conversion->operand().type->getBitWidth() > 1)
        return extractbit_exprt{
          expression(conversion->operand()), from_integer(0, integer_typet{})};
    }
    auto rhs = expression(source);
    // A context widens both self-determined operands of these Verilog
    // operations. Keep the annotations of that assignment context.
    if(
      rhs.type() == target &&
      (rhs.id() == ID_plus || rhs.id() == ID_minus || rhs.id() == ID_mult ||
       rhs.id() == ID_div || rhs.id() == ID_mod))
    {
      const auto *binary = source.as_if<BinaryExpression>();
      const auto is_widened = [&](const Expression &operand)
      {
        const auto *cast = operand.as_if<ConversionExpression>();
        return cast && cast->conversionKind != ConversionKind::Explicit &&
               cast->operand().type->getBitWidth() < source.type->getBitWidth();
      };
      if(binary && is_widened(binary->left()) && is_widened(binary->right()))
      {
        rhs.type() = target;
        for(auto &operand : rhs.operands())
          if(operand.id() == ID_typecast)
            operand.type() = target;
      }
    }
    if(rhs.id() == ID_typecast && rhs.type() == target)
      rhs.type() = target;
    return typecast_exprt::conditional_cast(rhs, target);
  }

  bool plain_nonansi_output(std::string_view name) const
  {
    if(!current.module_source)
      return false;
    for(const auto *member : current.module_source->members)
      if(const auto *port = member->as_if<syntax::PortDeclarationSyntax>())
        for(const auto *declarator : port->declarators)
          if(declarator->name.valueText() == name)
          {
            const auto *header =
              port->header->as_if<syntax::VariablePortHeaderSyntax>();
            const auto *type =
              header ? header->dataType->as_if<syntax::ImplicitTypeSyntax>()
                     : nullptr;
            return header && !header->varKeyword && type && !type->signing &&
                   type->dimensions.empty() && declarator->dimensions.empty();
          }
    return false;
  }

  void declare(const ValueSymbol &s, const PortSymbol *port, module_typet &mt)
  {
    check_attributes(s);
    const auto at = s.location;
    const auto *net = s.as_if<NetSymbol>();
    if(net)
    {
      auto [drive0, drive1] = net->getDriveStrength();
      if(
        net->netType.netKind != NetType::Wire || net->getDelay() || drive0 ||
        drive1)
        gap(at, "net " + std::string(s.name));
    }
    auto result = named_symbol(
      std::string(s.name), type(s.getType(), at, &s, port != nullptr), at);
    if(net && net->isImplicit)
      result.type = unsignedbv_typet{1};
    else if(net && !port && result.type.get(ID_C_verilog_vector_type).empty())
      result.type.set(ID_C_verilog_vector_type, ID_wire);
    result.is_lvalue = s.kind == SymbolKind::Variable;
    if(port)
    {
      if(
        port->name != s.name || (port->direction != ArgumentDirection::In &&
                                 port->direction != ArgumentDirection::Out))
        gap(at, "port " + std::string(port->name));
      if(port->getInitializer())
        gap(at, "port declaration initializer");
      if(!port->isAnsiPort && s.getInitializer())
      {
        if(
          port->direction != ArgumentDirection::Out ||
          result.type.id() != ID_bool ||
          result.type.get(ID_C_verilog_vector_type) != ID_reg ||
          !plain_nonansi_output(port->name))
          gap(at, "initializer on a port redeclaration");
        // A scalar output declaration already establishes the native type.
        // The separate reg declaration supplies lvalue status and the value.
        result.type.remove(ID_C_verilog_vector_type);
      }
      result.is_input = port->direction == ArgumentDirection::In;
      result.is_output = !result.is_input;
      result.is_lvalue &= result.is_output;
      mt.ports().emplace_back(
        result.name,
        result.base_name,
        result.type,
        result.is_input ? ID_input : ID_output);
    }
    if(const auto *p = s.as_if<ParameterSymbol>())
    {
      const auto &value = p->getValue();
      if(!value.isInteger())
        gap(at, "noninteger parameter");
      result.is_macro = true;
      result.value = literal(value.integer(), result.type, at);
      const auto *init = p->getInitializer();
      while(init && init->kind == ExpressionKind::Conversion)
      {
        const auto &conversion = init->as<ConversionExpression>();
        if(conversion.conversionKind == ConversionKind::Explicit)
          break;
        init = &conversion.operand();
      }
      if(init && init->kind == ExpressionKind::IntegerLiteral && init->syntax)
        result.value.set("#verilog_value", spelling(*init));
      else if(init && init->as_if<ValueExpressionBase>())
      {
        const auto *parameter = &init->as<ValueExpressionBase>().symbol;
        if(const auto found = identifiers.find(parameter);
           found != identifiers.end())
        {
          const auto &original = symbols.lookup_ref(found->second);
          if(original.is_macro && !original.value.get("#verilog_value").empty())
            result.value.set(
              "#verilog_value", original.value.get("#verilog_value"));
        }
      }
    }
    identifiers.emplace(&s, result.name);
    add(std::move(result));
  }

  symbolt new_property(AssertionKind kind, std::string label, SourceLocation at)
  {
    const auto *base =
      kind == AssertionKind::Assume || kind == AssertionKind::Restrict
        ? "assume"
      : kind == AssertionKind::CoverProperty ||
          kind == AssertionKind::CoverSequence
        ? "cover"
        : "assert";
    if(label.empty())
      label =
        std::string(base) + "." + std::to_string(++current.assertion_counter);
    auto symbol = named_symbol(label, bool_typet{}, at);
    symbol.is_property = true;
    return symbol;
  }

  void
  unsupported_property(symbolt &symbol, AssertionKind kind, lowering_gapt gap)
  {
    if(strict)
      throw gap;
    symbol.type.set("#slang_unsupported", gap.construct);
    if(kind == AssertionKind::Assume || kind == AssertionKind::Restrict)
      symbol.type.set("#slang_assumption", true);
    property_gaps.push_back(std::move(gap));
  }

  bool has_action(const Statement *s) const
  {
    return s && s->kind != StatementKind::Empty;
  }

  verilog_statementt
  immediate(const ImmediateAssertionStatement &a, std::string label)
  {
    const auto at = a.sourceRange.start();
    if(has_action(a.ifTrue) || has_action(a.ifFalse))
      gap(at, "assertion action");
    auto symbol = new_property(a.assertionKind, std::move(label), at);
    unsupported_property(
      symbol, a.assertionKind, {symbol.location, "immediate assertion"});
    add(std::move(symbol));
    return verilog_statementt{ID_skip};
  }

  void index_blocks()
  {
    // Native syntax IDs count per input file, including its includes.
    // Unselected definitions still contribute IDs before type checking.
    std::map<BufferID, std::size_t> next_id;
    const auto id = [&](const syntax::SyntaxNode &node)
    {
      auto loc = sources.getFullyExpandedLoc(node.sourceRange().start());
      while(const auto parent = sources.getIncludedFrom(loc.buffer()))
        loc = sources.getFullyExpandedLoc(parent);
      return std::to_string(next_id[loc.buffer()]++);
    };
    const auto visit = [&](auto &&self, const syntax::SyntaxNode &node) -> void
    {
      using syntax::SyntaxKind;
      if(node.kind == SyntaxKind::BindDirective)
        gap(node.sourceRange().start(), "bind directive");
      if(
        node.kind == SyntaxKind::SequentialBlockStatement &&
        !node.as<syntax::BlockStatementSyntax>().blockName)
        block_ids.emplace(&node, id(node));

      if(
        node.kind == SyntaxKind::HierarchicalInstance &&
        !node.as<syntax::HierarchicalInstanceSyntax>().decl)
        (void)id(node);

      for(std::uint32_t child = 0; child < node.getChildCount(); ++child)
        if(const auto *sub = node.childNode(child))
          self(self, *sub);

      if(
        node.kind == SyntaxKind::ForLoopStatement ||
        node.kind == SyntaxKind::EnumType)
        (void)id(node);
    };
    for(const auto &tree : compilation.getSyntaxTrees())
      visit(visit, tree->root());
  }

  verilog_statementt statement(const Statement &s)
  {
    const auto at = s.sourceRange.start();
    verilog_statementt result;
    if(const auto *b = s.as_if<BlockStatement>())
    {
      if(const auto *a = b->body.as_if<ImmediateAssertionStatement>())
        return immediate(
          *a, b->blockSymbol ? std::string(b->blockSymbol->name) : "");
      if(b->blockKind != StatementBlockKind::Sequential)
        gap(at, "parallel block");
      const auto *syntax =
        b->syntax ? b->syntax->as_if<syntax::BlockStatementSyntax>() : nullptr;
      if(!syntax)
      {
        if(b->blockSymbol)
          gap(at, "implicit named block");
        return statement(b->body);
      }
      result.id(ID_block);
      if(syntax->blockName)
        result.set(
          ID_base_name, std::string(syntax->blockName->name.valueText()));
      else if(const auto id = block_ids.find(syntax); id != block_ids.end())
        result.set(ID_block_id, id->second);
      else
        gap(at, "unindexed sequential block");

      if(const auto *list = b->body.as_if<StatementList>())
      {
        for(const auto *stmt : list->list)
          result.operands().push_back(statement(*stmt));
      }
      else if(!syntax->items.empty())
        result.operands().push_back(statement(b->body));

      result.add_source_location() = location(sources, at);
      return result;
    }
    if(const auto *a = s.as_if<ImmediateAssertionStatement>())
      return immediate(*a, "");
    if(const auto *stmts = s.as_if<StatementList>())
    {
      result.id(ID_block);
      for(const auto *stmt : stmts->list)
        result.operands().push_back(statement(*stmt));
    }
    else if(const auto *cond = s.as_if<ConditionalStatement>())
    {
      if(
        cond->check != UniquePriorityCheck::None ||
        cond->conditions.size() != 1 || cond->conditions.front().pattern)
        gap(at, "qualified or pattern if statement");
      const auto &test = *cond->conditions.front().expr;
      const auto constant = integer_constant(test);
      const auto branch = [&](const Statement &body, bool selected)
      {
        const bool saved = current.unevaluated_branch;
        current.unevaluated_branch |= !selected;
        auto result = statement(body);
        current.unevaluated_branch = saved;
        return result;
      };

      result.id(ID_if);
      result.operands() = {
        boolean(expression(test)),
        branch(cond->ifTrue, !constant || *constant != 0)};
      if(cond->ifFalse)
        result.operands().push_back(
          branch(*cond->ifFalse, !constant || *constant == 0));
    }
    else if(const auto *cases = s.as_if<CaseStatement>())
    {
      if(
        cases->condition != CaseStatementCondition::Normal ||
        cases->check != UniquePriorityCheck::None)
        gap(at, "qualified or wildcard case statement");
      result.id(ID_verilog_case);
      result.operands().push_back(expression(cases->expr));

      // Slang keeps the default separately. Keep its source position in the
      // typed module items, including when it precedes a matching group.
      const auto *syntax =
        s.syntax ? s.syntax->as_if<syntax::CaseStatementSyntax>() : nullptr;
      if(!syntax)
        gap(at, "case statement without source items");
      auto group = cases->items.begin();
      const auto add_item = [&](exprt values, const Statement &body)
      {
        exprt item{ID_case_item};
        item.operands() = {std::move(values), statement(body)};
        result.operands().push_back(std::move(item));
      };
      for(const auto *item : syntax->items)
      {
        if(
          item->kind == syntax::SyntaxKind::DefaultCaseItem &&
          cases->defaultCase)
          add_item(exprt{ID_default}, *cases->defaultCase);
        else if(
          item->kind == syntax::SyntaxKind::StandardCaseItem &&
          group != cases->items.end())
        {
          exprt values;
          for(const auto *label : group->expressions)
            values.operands().push_back(expression(*label));
          add_item(std::move(values), *group->stmt);
          ++group;
        }
        else
          gap(at, "mismatched case items");
      }
      if(group != cases->items.end())
        gap(at, "mismatched case items");
    }
    else if(const auto *st = s.as_if<ExpressionStatement>())
    {
      const auto *a = st->expr.as_if<AssignmentExpression>();
      if(!a || a->op || a->timingControl)
        gap(at, "procedural assignment");
      auto lhs = expression(a->left(), true);
      auto rhs = assignment_value(a->right(), lhs.type());
      result.id(
        a->isNonBlocking() ? ID_verilog_non_blocking_assign
                           : ID_verilog_blocking_assign);
      result.operands() = {std::move(lhs), std::move(rhs)};
    }
    else if(s.kind == StatementKind::Empty)
      result.id(ID_skip);
    else
      gap(at, "statement " + std::string(toString(s.kind)));
    result.add_source_location() = location(sources, at);
    return result;
  }

  const SignalEventControl &posedge(const TimingControl &timing)
  {
    const auto *event = timing.as_if<SignalEventControl>();
    const auto *named =
      event ? event->expr.as_if<NamedValueExpression>() : nullptr;
    const auto *signal = named ? &named->symbol : nullptr;
    if(
      !event || event->edge != EdgeKind::PosEdge || event->iffCondition ||
      !signal || signal->kind == SymbolKind::Parameter ||
      event->expr.type->getBitWidth() != 1 ||
      (current.clock && current.clock != signal))
      gap(timing.sourceRange.start(), "non-single-clock posedge");
    return *event;
  }

  exprt event_term(const TimingControl &timing) const
  {
    const auto *event = timing.as_if<SignalEventControl>();
    if(!event)
      gap(
        timing.sourceRange.start(),
        "timing control " + std::string(toString(timing.kind)));
    if(event->iffCondition || event->edge == EdgeKind::BothEdges)
      gap(timing.sourceRange.start(), "qualified sensitivity event");

    auto signal = expression(event->expr);
    if(event->edge == EdgeKind::None)
      return signal;
    return node(
      event->edge == EdgeKind::PosEdge ? ID_posedge : ID_negedge,
      bool_typet{},
      {std::move(signal)});
  }

  exprt legacy_event(const TimingControl &timing) const
  {
    if(timing.kind == TimingControlKind::ImplicitEvent)
      return typecast_exprt{
        exprt{ID_verilog_star_event, typet{}}, bool_typet{}};
    if(timing.syntax && timing.syntax->kind == syntax::SyntaxKind::EventControl)
      return boolean(event_term(timing));

    exprt::operandst terms;
    if(const auto *list = timing.as_if<EventListControl>())
    {
      for(const auto *event : list->events)
        terms.push_back(event_term(*event));
    }
    else
      terms.push_back(event_term(timing));
    return node(ID_verilog_event, bool_typet{}, std::move(terms));
  }

  void property(const ConcurrentAssertionStatement &a, std::string label)
  {
    const auto at = a.sourceRange.start();
    auto symbol = new_property(a.assertionKind, label, at);
    try
    {
      if(compilation.getDefaultDisable(*current.scope))
        gap(at, "default disable iff");
      const auto *timing = a.propertySpec.as_if<ClockingAssertionExpr>();
      const auto *body =
        timing ? timing->expr.as_if<SimpleAssertionExpr>() : nullptr;
      if(a.assertionKind != AssertionKind::Assert || !body || body->repetition)
        gap(at, "property " + std::string(toString(a.assertionKind)));
      const auto &event = posedge(timing->clocking);
      auto item = verilog_assert_assume_cover_module_itemt{
        ID_verilog_assert_property,
        boolean(expression(body->expr)),
        verilog_statementt{ID_verilog_action_then}};
      item.action().operands().push_back(verilog_statementt{ID_skip});
      item.identifier(symbol.name);
      if(!label.empty())
        item.set(ID_base_name, label);
      item.add_source_location() = symbol.location;
      current.items.module_items().push_back(std::move(item));
      current.clock = event.expr.getSymbolReference();
    }
    catch(const lowering_gapt &e)
    {
      unsupported_property(symbol, a.assertionKind, e);
    }
    add(std::move(symbol));
  }

  void process(const ProceduralBlockSymbol &p)
  {
    auto at = p.location;
    const auto *body = &p.getBody();
    const auto *block = body->as_if<BlockStatement>();
    const auto *assertion =
      (block ? block->body : *body).as_if<ConcurrentAssertionStatement>();
    if(p.isFromAssertion && assertion)
    {
      if(has_action(assertion->ifTrue) || has_action(assertion->ifFalse))
        gap(at, "assertion action");
      property(
        *assertion,
        block && block->blockSymbol ? std::string(block->blockSymbol->name)
                                    : "");
      return;
    }
    const bool ff = p.procedureKind == ProceduralBlockKind::AlwaysFF;
    const bool legacy = p.procedureKind == ProceduralBlockKind::Always;
    if(!ff && !legacy && p.procedureKind != ProceduralBlockKind::AlwaysComb)
      gap(at, "procedure " + std::string(toString(p.procedureKind)));
    verilog_module_itemt item{
      ff       ? ID_verilog_always_ff
      : legacy ? ID_verilog_always
               : ID_verilog_always_comb};
    if(ff || legacy)
    {
      const auto *timed = body->as_if<TimedStatement>();
      if(!timed)
        gap(
          at,
          ff ? "always_ff without event control"
             : "always without event control");
      exprt guard;
      if(ff)
      {
        const auto &event = posedge(timed->timing);
        current.clock = event.expr.getSymbolReference();
        auto edge = node(ID_posedge, bool_typet{}, {expression(event.expr)});
        guard = node(ID_verilog_event, bool_typet{}, {std::move(edge)});
      }
      else
        guard = legacy_event(timed->timing);
      verilog_statementt event_guard{ID_event_guard};
      event_guard.operands() = {std::move(guard), statement(timed->stmt)};
      item.operands().push_back(std::move(event_guard));
    }
    else
      item.operands().push_back(statement(*body));
    item.add_source_location() = location(sources, at);
    current.items.module_items().push_back(std::move(item));
  }

  // Native keeps the written declaration type alongside the fully typed
  // declarator. Keep literal packed bounds as written, not as a new width.
  static std::optional<typet> declaration_type(
    const syntax::DataTypeSyntax *written,
    bool wire_port = false)
  {
    if(!written)
      return {};
    const auto *integer = written->as_if<syntax::IntegerTypeSyntax>();
    const auto *implicit = written->as_if<syntax::ImplicitTypeSyntax>();
    if(
      (!integer && !implicit) ||
      (integer ? integer->signing : implicit->signing))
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
    const auto &dimensions =
      integer ? integer->dimensions : implicit->dimensions;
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

  void declaration(
    const symbolt &symbol,
    const irep_idt &kind,
    const Expression *initializer,
    const syntax::SyntaxNode *parent,
    const syntax::DataTypeSyntax *written,
    bool redeclared = false,
    bool wire_port = false)
  {
    verilog_declt decl;
    decl.set_class(kind);
    verilog_declaratort declarator;
    declarator.id(ID_declarator);
    declarator.identifier(symbol.name);
    declarator.set(ID_base_name, symbol.base_name);
    declarator.type() = symbol.type;
    if(initializer)
      declarator.value() = assignment_value(*initializer, symbol.type);
    declarator.add_source_location() = symbol.location;
    if(auto raw = declaration_type(written, wire_port))
    {
      decl.type() = std::move(*raw);
      auto scope = std::string(current.scope->getDefinition().name) + ".";
      if(redeclared)
        scope += id2string(symbol.base_name);
      declarator.set(ID_scope, scope);
    }
    if(parent && current.last_declaration == parent)
    {
      auto &previous = to_verilog_decl(current.items.module_items().back());
      previous.declarators().push_back(std::move(declarator));
      return;
    }
    current.last_declaration = parent;
    decl.declarators().push_back(std::move(declarator));
    current.items.module_items().push_back(std::move(decl));
  }

  void declaration_item(const ValueSymbol &s)
  {
    const auto *initializer = s.getInitializer();
    const auto &symbol = symbols.lookup_ref(identifiers.at(&s));
    const auto *net = s.as_if<NetSymbol>();
    if(
      !s.getSyntax() || (net && net->isImplicit) || symbol.is_input ||
      symbol.is_output)
    {
      if(
        initializer &&
        !current.initialized_port_declarations.count(symbol.name))
        gap(s.location, "initializer on a port redeclaration");
      return;
    }
    declaration(
      symbol,
      symbol.is_lvalue ? ID_reg : ID_wire,
      initializer,
      s.getSyntax()->parent,
      s.getDeclaredType()->getTypeSyntax());
  }

  void nonansi_port_declarations(const syntax::ModuleDeclarationSyntax &module)
  {
    if(
      !module.header->ports ||
      module.header->ports->kind != syntax::SyntaxKind::NonAnsiPortList)
      return;

    const auto port_declaration = [&](
                                    const auto &declarators,
                                    bool direction,
                                    const syntax::DataTypeSyntax *written,
                                    bool wire_port = false)
    {
      for(const auto *decl : declarators)
      {
        const auto identifier =
          current.prefix + std::string(decl->name.valueText());
        const auto *symbol = symbols.lookup(identifier);
        if(symbol && (symbol->is_input || symbol->is_output))
        {
          const Expression *initializer = nullptr;
          if(!direction && decl->initializer)
          {
            const Symbol *declared =
              current.scope->find(decl->name.valueText());
            if(
              !declared || (declared->kind != SymbolKind::Variable &&
                            declared->kind != SymbolKind::Net))
              gap(decl->sourceRange().start(), "unbound port redeclaration");
            initializer = declared->as<ValueSymbol>().getInitializer();
            if(
              !symbol->is_output || declared->getSyntax() != decl ||
              !initializer ||
              !current.initialized_port_declarations.insert(symbol->name)
                 .second)
              gap(
                decl->sourceRange().start(),
                "initializer on a port redeclaration");
          }
          declaration(
            *symbol,
            direction ? (symbol->is_input ? ID_input : ID_output)
                      : (symbol->is_lvalue ? ID_reg : ID_wire),
            initializer,
            decl->parent,
            written,
            !direction,
            wire_port);
        }
      }
    };
    for(const auto *member : module.members)
    {
      if(const auto *port = member->as_if<syntax::PortDeclarationSyntax>())
      {
        if(const auto *net = port->header->as_if<syntax::NetPortHeaderSyntax>())
          port_declaration(
            port->declarators,
            true,
            net->dataType.get(),
            net->netType.kind == parsing::TokenKind::WireKeyword);
        else if(
          const auto *var =
            port->header->as_if<syntax::VariablePortHeaderSyntax>())
          port_declaration(port->declarators, true, var->dataType.get());
        else
          gap(port->sourceRange().start(), "non-ANSI port header");
      }
      else if(const auto *net = member->as_if<syntax::NetDeclarationSyntax>())
        port_declaration(net->declarators, false, net->type.get());
      else if(const auto *var = member->as_if<syntax::DataDeclarationSyntax>())
        port_declaration(var->declarators, false, var->type.get());
    }
  }

  std::string instance_name(const InstanceSymbol &instance) const
  {
    return id2string(root) + "." + instance.getHierarchicalPath();
  }

  irep_idt module_name(const InstanceSymbol &instance) const
  {
    if(instance.isTopLevel())
      return verilog_module_symbol(std::string(instance.name));
    return instance_name(instance) + "$module";
  }

  void select_module(const InstanceSymbol &instance)
  {
    current = module_contextt{};
    current.prefix = instance_name(instance) + ".";
    current.scope = &instance.body;
    const auto *source = instance.getDefinition().getSyntax();
    current.module_source =
      source ? source->as_if<syntax::ModuleDeclarationSyntax>() : nullptr;
  }

  using modulet = std::pair<const InstanceSymbol *, module_typet>;

  void
  declare_modules(const InstanceSymbol &instance, std::vector<modulet> &modules)
  {
    check_attributes(instance);
    check_attributes(instance.getDefinition());
    if(
      !instance.isModule() || instance.name.empty() ||
      instance.body.flags.has(InstanceFlags::FromBind))
      gap(instance.location, "module instance " + std::string(instance.name));
    select_module(instance);
    // A non-ANSI port expression can select only part of an internal
    // signal, even when the external and internal names are identical.
    if(current.module_source && current.module_source->header->ports)
      if(
        const auto *ports = current.module_source->header->ports
                              ->as_if<syntax::NonAnsiPortListSyntax>())
        for(const auto *port : ports->ports)
          if(port->kind == syntax::SyntaxKind::ExplicitNonAnsiPort)
            gap(port->sourceRange().start(), "non-ANSI port expression");

    symbolt symbol{
      instance_name(instance), verilog_module_instance_typet{}, ID_Verilog};
    symbol.module = root;
    symbol.base_name = std::string(instance.name);
    symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
    symbol.value = verilog_module_instancet{module_name(instance)};
    add(std::move(symbol));

    module_typet mt;
    // The native module type retains the port list even when it is empty.
    auto &ports = mt.ports();
    ports.reserve(current.scope->getPortList().size());
    for(const auto *p : current.scope->getPortList())
    {
      const auto *port = p->as_if<PortSymbol>();
      if(port && port->getInternalExpr())
        gap(p->location, "port expression");
      if(
        !port || !port->internalSymbol ||
        !port->internalSymbol->getDeclaredType())
        gap(p->location, "port " + std::string(p->name));
      declare(port->internalSymbol->as<ValueSymbol>(), port, mt);
    }
    for(const auto &s : current.scope->members())
    {
      if(
        (s.kind == SymbolKind::Net || s.kind == SymbolKind::Variable ||
         s.kind == SymbolKind::Parameter) &&
        !identifiers.count(&s))
        declare(s.as<ValueSymbol>(), nullptr, mt);
    }
    // Native checks children in source order before registering the
    // enclosing module's properties. This order is visible in the results.
    for(const auto &s : instance.body.members())
      if(const auto *child = s.as_if<InstanceSymbol>())
        declare_modules(*child, modules);
    modules.emplace_back(&instance, std::move(mt));
  }

  void instance_parameters(
    const syntax::HierarchyInstantiationSyntax &syntax,
    const InstanceSymbol &instance,
    verilog_instt &inst)
  {
    if(!syntax.parameters || syntax.parameters->parameters.empty())
    {
      inst.add(ID_parameter_assignments) = nil_exprt{};
      return;
    }

    ASTContext context(*current.scope, LookupLocation::before(instance));
    for(const auto *parameter : syntax.parameters->parameters)
    {
      const auto *ordered =
        parameter->as_if<syntax::OrderedParamAssignmentSyntax>();
      const auto *named =
        parameter->as_if<syntax::NamedParamAssignmentSyntax>();
      const syntax::ExpressionSyntax *value_syntax = ordered
                                                       ? ordered->expr.get()
                                                     : named ? named->expr
                                                             : nullptr;
      if(!value_syntax)
        gap(parameter->getFirstToken().location(), "empty parameter override");
      const auto &bound = Expression::bind(*value_syntax, context);
      if(bound.bad())
        gap(bound.sourceRange.start(), "parameter override");
      auto value = expression(bound);
      if(value.id() == ID_symbol)
      {
        const auto &symbol =
          symbols.lookup_ref(to_symbol_expr(value).get_identifier());
        if(symbol.is_macro)
          value = symbol.value;
      }
      if(!value.is_constant())
      {
        EvalContext evaluation(*current.scope);
        const auto constant = bound.eval(evaluation);
        if(!constant.isInteger())
          gap(bound.sourceRange.start(), "noninteger parameter override");
        value =
          literal(constant.integer(), value.type(), bound.sourceRange.start());
      }
      if(named)
      {
        exprt assignment{ID_named_parameter_assignment};
        assignment.set(ID_parameter, std::string(named->name.valueText()));
        assignment.add(ID_value) = std::move(value);
        value = std::move(assignment);
      }
      inst.parameter_assignments().push_back(std::move(value));
    }
  }

  void instance_item(
    const InstanceSymbol &child,
    std::map<const syntax::SyntaxNode *, std::size_t> &groups)
  {
    const auto *source = child.getSyntax();
    const auto *instance =
      source ? source->as_if<syntax::HierarchicalInstanceSyntax>() : nullptr;
    const auto *statement =
      instance && instance->parent
        ? instance->parent->as_if<syntax::HierarchyInstantiationSyntax>()
        : nullptr;
    if(
      !statement || !instance->decl || !instance->decl->dimensions.empty() ||
      statement->type.valueText() != child.getDefinition().name)
      gap(child.location, "module instance syntax");

    auto &module_items = current.items.module_items();
    const auto [group, inserted] =
      groups.emplace(statement, module_items.size());
    if(inserted)
    {
      verilog_instt inst;
      inst.module_base_name(std::string(child.getDefinition().name));
      inst.add_source_location() =
        location(sources, statement->type.location());
      instance_parameters(*statement, child, inst);
      module_items.push_back(std::move(inst));
    }

    verilog_inst_baset::instancet item;
    item.id(ID_inst);
    item.identifier(instance_name(child));
    item.base_name(std::string(child.name));
    item.module_identifier(module_name(child));
    item.instance_array() = typet{ID_nil};
    item.add_source_location() = location(sources, child.location);

    const auto ports = child.body.getPortList();
    std::size_t index = 0;
    for(const auto *connection : instance->connections)
    {
      if(!connection->attributes.empty())
        gap(connection->sourceRange().start(), "port connection attributes");
      const auto *named =
        connection->as_if<syntax::NamedPortConnectionSyntax>();
      if(
        !named && !connection->as_if<syntax::OrderedPortConnectionSyntax>() &&
        !connection->as_if<syntax::EmptyPortConnectionSyntax>())
        gap(child.location, "wildcard port connection");
      const auto formal = [&]() -> const Symbol *
      {
        if(!named)
          return index < ports.size() ? ports[index++] : nullptr;
        const auto found = std::find_if(
          ports.begin(),
          ports.end(),
          [&](const Symbol *p) { return p->name == named->name.valueText(); });
        return found == ports.end() ? nullptr : *found;
      }();
      const auto *port = formal ? formal->as_if<PortSymbol>() : nullptr;
      if(!port || !port->internalSymbol)
        gap(child.location, "unbound port");
      const auto *binding = child.getPortConnection(*port);
      const auto *actual = binding ? binding->getExpression() : nullptr;
      const auto formal_symbol =
        symbols.lookup_ref(identifiers.at(port->internalSymbol)).symbol_expr();
      exprt value = nil_exprt{};
      if(actual)
      {
        if(port->direction == ArgumentDirection::Out)
          if(const auto *assignment = actual->as_if<AssignmentExpression>())
            actual = &assignment->left();
        value = port->direction == ArgumentDirection::In
                  ? assignment_value(*actual, formal_symbol.type())
                  : expression(*actual, true);
      }
      if(named)
      {
        value = verilog_inst_baset::named_port_connectiont{
          formal_symbol, std::move(value)};
        // The native parser creates this wrapper without a type field.
        value.remove(ID_type);
      }
      item.connections().push_back(std::move(value));
    }
    to_verilog_inst(module_items[group->second])
      .instances()
      .push_back(std::move(item));
  }

  void lower_module(const InstanceSymbol &instance, module_typet mt)
  {
    select_module(instance);
    std::map<const syntax::SyntaxNode *, std::size_t> groups;
    if(current.module_source)
      nonansi_port_declarations(*current.module_source);
    // The prepass can leave a redeclared output as the last group even
    // when an instance precedes its local sibling in the member walk.
    current.last_declaration = nullptr;
    for(const auto &s : current.scope->members())
    {
      check_attributes(s);
      switch(s.kind)
      {
      case SymbolKind::Net:
      case SymbolKind::Variable:
        declaration_item(s.as<ValueSymbol>());
        break;
      case SymbolKind::Parameter:
      case SymbolKind::Port:
      case SymbolKind::StatementBlock:
        // A block is lowered through the owning procedural statement.
        break;
      case SymbolKind::ContinuousAssign:
      {
        const auto &ca = s.as<ContinuousAssignSymbol>();
        const auto &a = ca.getAssignment().as<AssignmentExpression>();
        const auto [drive0, drive1] = ca.getDriveStrength();
        if(ca.getDelay() || drive0 || drive1)
          gap(
            s.location, "delayed or strength-qualified continuous assignment");
        auto lhs = expression(a.left(), true);
        auto rhs = assignment_value(a.right(), lhs.type());
        verilog_module_itemt item{ID_continuous_assign};
        item.operands().push_back(equal_exprt{std::move(lhs), std::move(rhs)});
        item.add_source_location() = location(sources, s.location);
        current.items.module_items().push_back(std::move(item));
        break;
      }
      case SymbolKind::ProceduralBlock:
        process(s.as<ProceduralBlockSymbol>());
        break;
      case SymbolKind::Instance:
        instance_item(s.as<InstanceSymbol>(), groups);
        break;
      case SymbolKind::EmptyMember:
        current.items.module_items().emplace_back(ID_verilog_empty_item);
        break;
      default:
        gap(s.location, "module member " + std::string(toString(s.kind)));
      }
    }

    const auto module = module_name(instance);
    const irep_idt name = std::string(instance.getDefinition().name);
    symbolt module_symbol{module, std::move(mt), ID_Verilog};
    module_symbol.module = module;
    module_symbol.base_name = name;
    module_symbol.pretty_name = name;
    module_symbol.location =
      location(sources, instance.getDefinition().location);
    module_symbol.value = std::move(current.items);
    add(std::move(module_symbol));

    // Keep the native bind bookkeeping for every named instance.
    verilog_module_sourcet empty_module{name};
    apply_bind_directives(empty_module, name, instance_name(instance), symbols);
  }

public:
  loweringt(
    const driver::Driver &driver,
    const Compilation &c,
    message_handlert &m,
    bool strict)
    : sources(driver.sourceManager), compilation(c), message(m), strict(strict)
  {
  }

  symbol_tablet run(const InstanceSymbol &top)
  {
    index_blocks();
    std::vector<modulet> modules;
    declare_modules(top, modules);
    for(auto &[instance, type] : modules)
      lower_module(*instance, std::move(type));
    for(const auto &gap : property_gaps)
    {
      auto &warning = message.warning();
      warning.source_location = gap.location;
      warning << "slang frontend: unsupported " << gap.construct
              << messaget::eom;
    }
    return std::move(symbols);
  }
};
} // namespace

std::optional<verilog_elaborationt>
slang_elaborate(const cmdlinet &cmdline, message_handlert &handler)
{
  const auto strict = cmdline.get_value("frontend") == "slang-strict";
  for(const auto *unsupported :
      {"preprocess",
       "show-parse",
       "show-modules",
       "modules-xml",
       "json-modules",
       "libdir",
       "libfile",
       "libext",
       "vl2smv-extensions",
       "allow-constant-oob-read"})
    if(cmdline.isset(unsupported))
      throw ebmc_errort{}.with_exit_code(2)
        << "slang frontend cannot honor --" << unsupported;
  if(cmdline.isset('y') || cmdline.isset('l'))
    throw ebmc_errort{}.with_exit_code(2)
      << "slang frontend cannot honor -y or -l";

  const auto is_sv =
    cmdline.isset("systemverilog") ||
    std::filesystem::path(cmdline.args.front()).extension() == ".sv";
  for(const auto &file : cmdline.args)
    if(
      !cmdline.isset("systemverilog") &&
      (std::filesystem::path(file).extension() == ".sv") != is_sv)
      throw ebmc_errort{}.with_exit_code(2)
        << "slang frontend requires one language standard across input files; "
           "use --systemverilog";

  driver::Driver driver;
  driver.addStandardArgs();
  std::vector<std::string> args{
    "ebmc",
    "--single-unit",
    "--color-diagnostics=false",
    is_sv ? "--std=1800-2023" : "--std=1364-2005"};
  if(strict)
    args.emplace_back("-Werror");
  const auto append = [&](const auto &values, const char *option)
  {
    for(const auto &value : values)
    {
      args.emplace_back(option);
      args.push_back(value);
    }
  };
  append(cmdline.get_values('D'), "-D");
  append(cmdline.get_values("define"), "-D");
  append(cmdline.get_values('I'), "-I");
  append(cmdline.get_values("incdir"), "-I");
  append(
    cmdline.get_values(cmdline.isset("module") ? "module" : "top"), "--top");
  for(const auto &file : cmdline.args)
    args.push_back(std::filesystem::absolute(file).string());

  std::vector<const char *> argv;
  for(const auto &arg : args)
    argv.push_back(arg.c_str());
  if(
    !driver.parseCommandLine(int(argv.size()), argv.data()) ||
    !driver.processOptions())
    throw ebmc_errort{}.with_exit_code(2)
      << "slang frontend could not process input options";
  // Restrict compatibility to a pedantic parser diagnostic; do not use modes
  // which accept conflicting drivers or change legal design behavior.
  if(!strict)
    driver.diagEngine.setBaselineSeverity(
      diag::DeclarationsAtStart, DiagnosticSeverity::Warning);
  if(!driver.parseAllSources())
    throw ebmc_errort{}.with_exit_code(2)
      << "slang frontend could not read the input files";
  auto compilation = driver.createCompilation();
  driver.reportCompilation(*compilation, true);
  if(driver.diagEngine.getNumErrors() == 0)
  {
    auto analysis = driver.runAnalysis(*compilation);
    driver.diagEngine.issue(analysis->getDiagnostics());
  }
  const auto diagnostics = driver.textDiagClient->getString();
  if(driver.diagEngine.getNumErrors() != 0)
    throw ebmc_errort{}.with_exit_code(2) << diagnostics;
  messaget message(handler);
  if(!diagnostics.empty())
    message.warning() << diagnostics << messaget::eom;

  try
  {
    const auto tops = compilation->getRoot().topInstances;
    if(tops.size() != 1)
      throw lowering_gapt{{}, "multiple top modules"};
    verilog_elaborationt result;
    // Native parsing interns module identifiers in source order. Irep maps
    // use that order when printing the elaborated bind targets.
    for(const auto &tree : compilation->getSyntaxTrees())
      for(const auto *member :
          tree->root().as<syntax::CompilationUnitSyntax>().members)
        if(
          const auto *module = member->as_if<syntax::ModuleDeclarationSyntax>())
          result.module_standard.emplace(
            std::string(module->header->name.valueText()),
            is_sv ? verilog_standardt::SV2023 : verilog_standardt::V2005_SMV);
    result.top_module = std::string(tops.front()->name);
    result.top_standard = result.transition_standard =
      is_sv ? verilog_standardt::SV2023 : verilog_standardt::V2005_SMV;

    result.symbol_table =
      loweringt{driver, *compilation, handler, strict}.run(*tops.front());
    return result;
  }
  catch(const lowering_gapt &e)
  {
    if(strict)
      throw ebmc_errort{}.with_exit_code(2).with_location(e.location)
        << "slang frontend: " << e.construct << " not supported";
    auto &warning = message.warning();
    warning.source_location = e.location;
    warning << "slang frontend: " << e.construct << " at "
            << e.location.get_file() << ':' << e.location.get_line()
            << " not supported; using --frontend ebmc for this design"
            << messaget::eom;
    return {};
  }
}
