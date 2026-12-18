#include <util/mathematical_types.h>

#include <ebmc/ebmc_error.h>
#include <slang/ast/ASTContext.h>
#include <slang/ast/EvalContext.h>
#include <slang/ast/symbols/AttributeSymbol.h>
#include <slang/ast/types/NetType.h>
#include <slang/syntax/AllSyntax.h>
#include <slang/syntax/SyntaxPrinter.h>
#include <slang/util/ScopeGuard.h>
#include <verilog/convert_literals.h>
#include <verilog/verilog_bind.h>
#include <verilog/verilog_tristate.h>

#include "slang_lowering.h"

#include <algorithm>

namespace slang_to_ebmc
{
symbolt
loweringt::named_symbol(irep_idt base, const typet &t, SourceLocation at) const
{
  symbolt symbol{current.prefix + id2string(base), t, ID_Verilog};
  // Generate scopes and explicit genvars belong to the typed module.
  symbol.module = t.id() == ID_named_block || t.id() == ID_verilog_genvar
                    ? current.module
                    : root;
  symbol.base_name = base;
  symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
  symbol.value = nil_exprt{};
  symbol.location = location(sources, at);
  // Undriven reports use the declaration's command-line file name.
  // Preserve source-manager names for includes and line directives.
  if(at)
  {
    const auto original = sources.getFullyOriginalLoc(at);
    const auto buffer = original.buffer();
    if(
      !sources.getIncludedFrom(buffer) &&
      sources.getFileName(original) == sources.getRawFileName(buffer))
      if(const auto it = input_paths.find(sources.getFullPath(buffer));
         it != input_paths.end())
        symbol.location.set_file(it->second);
  }
  return symbol;
}

void loweringt::add(symbolt symbol)
{
  auto at = symbol.location;
  auto name = symbol.name;
  if(!symbols.insert(std::move(symbol)).second)
    throw ebmc_errort{}.with_exit_code(2).with_location(at)
      << "duplicate Verilog identifier " << name;
}

namespace
{
// Native acts only on these declaration attributes (anyconst and anyseq mark
// the declared symbols; allconst and allseq are rejected). It ignores every
// other attribute wherever it is written.
bool native_active(std::string_view name)
{
  return name == "anyconst" || name == "anyseq" || name == "allconst" ||
         name == "allseq";
}

bool contains_aggregate_or_enum(const Type &t)
{
  const auto &c = t.getCanonicalType();
  if(c.isStruct() || c.isUnion() || c.isEnum())
    return true;
  if(const auto *packed = c.as_if<PackedArrayType>())
    return contains_aggregate_or_enum(packed->elementType);
  if(const auto *unpacked = c.as_if<FixedSizeUnpackedArrayType>())
    return contains_aggregate_or_enum(unpacked->elementType);
  return false;
}
} // namespace

void loweringt::widen(SourceLocation at, std::string what) const
{
  if(!widened && !property_depth)
    widened.emplace(at, std::move(what));
}

void loweringt::check_attributes(const Symbol &s) const
{
  for(const auto *attribute : compilation.getAttributes(s))
    if(native_active(attribute->name))
      gap(s.location, "attributes on " + std::string(s.name));
    else
      widen(attribute->location, "attribute " + std::string(attribute->name));
}

void loweringt::mark_any(const ValueSymbol &s, symbolt &symbol)
{
  // Attributes native ignores are ignored; only the active ones are lowered.
  std::vector<const AttributeSymbol *> attributes;
  for(const auto *attribute : compilation.getAttributes(s))
    if(native_active(attribute->name))
      attributes.push_back(attribute);
    else
      widen(attribute->location, "attribute " + std::string(attribute->name));
  if(attributes.empty())
    return;
  const auto *parent = s.getSyntax() ? s.getSyntax()->parent.get() : nullptr;
  if(
    !parent || (parent->kind != syntax::SyntaxKind::NetDeclaration &&
                parent->kind != syntax::SyntaxKind::DataDeclaration))
    gap(s.location, "attributes outside a net or variable declaration");

  // Slang keeps only the last occurrence of a duplicate attribute.
  // Never infer a policy from a list that lost a declaration.
  std::size_t count = 0;
  for(const auto *group : parent->as<syntax::MemberSyntax>().attributes)
    for(const auto *spec : group->specs)
      count += native_active(spec->name.valueText());
  if(count != attributes.size())
    gap(s.location, "duplicate declaration attributes");

  auto &raw = declaration_attributes.emplace(symbol.name, ID_verilog_attributes)
                .first->second;
  irep_idt any;
  for(const auto *attribute : attributes)
  {
    const auto name = std::string(attribute->name);
    const auto at = attribute->location;
    if(name == "allconst" || name == "allseq")
      gap(at, "universal attribute " + name);
    const auto *source = attribute->getSyntax();
    const auto *spec =
      source ? source->as_if<syntax::AttributeSpecSyntax>() : nullptr;
    if(!spec)
      gap(at, "declaration attribute without syntax");

    irept item{ID_verilog_attribute};
    auto &id = item.add(ID_name);
    id.id(ID_verilog_identifier);
    id.set(ID_base_name, name);
    id.set(ID_scope, current.lexical_prefix);
    if(spec->value)
    {
      const auto *expr = spec->value->expr.get();
      while(const auto *parens =
              expr->as_if<syntax::ParenthesizedExpressionSyntax>())
        expr = parens->expression.get();
      if(
        expr->kind != syntax::SyntaxKind::IntegerLiteralExpression &&
        expr->kind != syntax::SyntaxKind::IntegerVectorExpression)
        gap(at, "nonliteral " + name + " value");
      auto &value = item.add(ID_value);
      value.id(ID_constant);
      value.set(
        ID_value,
        syntax::SyntaxPrinter{}.setIncludeTrivia(false).print(*expr).str());
    }
    raw.move_to_sub(item);
    const auto &value = attribute->getValue();
    if(
      !value.isInteger() || value.integer().hasUnknown() ||
      (value.integer().isSigned() && value.integer().isNegative()) ||
      value.integer().getActiveBits() > 1)
      gap(at, "attribute value other than 0 or 1");
    if(value.integer().getActiveBits() && any != "anyseq")
      any = name;
  }
  if(!any.empty())
    symbol.type.set("#verilog_any", any);
}

bool loweringt::plain_nonansi_output(std::string_view name) const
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

void loweringt::declare(
  const ValueSymbol &s,
  const PortSymbol *port,
  module_typet &mt)
{
  const auto at = s.location;
  const auto *net = s.as_if<NetSymbol>();
  auto result =
    named_symbol(std::string(s.name), type(s.getType(), at, &s), at);
  if(!port && (net || s.kind == SymbolKind::Variable))
    mark_any(s, result);
  else
    check_attributes(s);
  if(net)
  {
    auto [drive0, drive1] = net->getDriveStrength();
    if(net->getDelay() || net->getChargeStrength() || drive0 || drive1)
      gap(at, "delayed or strength-qualified net");
    if(net->netType.netKind != NetType::Wire)
    {
      static const std::map<NetType::NetKind, irep_idt> kinds = {
        {NetType::Tri, ID_tri},
        {NetType::Tri0, ID_tri0},
        {NetType::Tri1, ID_tri1},
        {NetType::TriReg, ID_trireg},
        {NetType::UWire, ID_uwire}};
      const auto kind = kinds.find(net->netType.netKind);
      if(
        kind == kinds.end() || port || !is_tristate_net_type(result.type) ||
        aggregate(result.type))
        gap(at, "net " + std::string(s.name));
      result.type.set("#net_kind", kind->second);
    }
  }
  if(net && net->isImplicit)
    result.type = unsignedbv_typet{1};
  else if(
    net && !port && !aggregate(result.type) &&
    result.type.get(ID_C_verilog_vector_type).empty())
    result.type.set(ID_C_verilog_vector_type, ID_wire);
  result.is_lvalue = s.kind == SymbolKind::Variable;
  if(port)
  {
    const bool inout = port->direction == ArgumentDirection::InOut;
    if(
      inout && (!net || !port->isAnsiPort || result.type.id() != ID_bool ||
                result.type.get(ID_C_verilog_type) == ID_verilog_enum))
      gap(at, "non-scalar or non-ANSI inout port");
    if(
      port->name != s.name ||
      (port->direction != ArgumentDirection::In &&
       port->direction != ArgumentDirection::Out && !inout))
      gap(at, "port " + std::string(port->name));
    if(port->getInitializer())
      gap(at, "port declaration initializer");
    // A separate scalar reg declaration supplies the driver and optional
    // initializer. Its output declaration already established the type.
    if(
      !port->isAnsiPort && port->direction == ArgumentDirection::Out &&
      result.type.id() == ID_bool &&
      result.type.get(ID_C_verilog_vector_type) == ID_reg &&
      plain_nonansi_output(port->name))
      result.type.remove(ID_C_verilog_vector_type);
    else if(!port->isAnsiPort && s.getInitializer())
      gap(at, "initializer on a port redeclaration");
    result.is_input = inout || port->direction == ArgumentDirection::In;
    result.is_output = inout || port->direction == ArgumentDirection::Out;
    result.is_lvalue &= result.is_output;
    mt.ports().emplace_back(
      result.name,
      result.base_name,
      result.type,
      inout             ? ID_inout
      : result.is_input ? ID_input
                        : ID_output);
  }
  if(const auto *p = s.as_if<ParameterSymbol>())
  {
    const auto &value = p->getValue();
    if(!value.isInteger() || aggregate(result.type))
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
    const auto *written = s.getDeclaredType()->getTypeSyntax();
    const auto *implicit =
      written ? written->as_if<syntax::ImplicitTypeSyntax>() : nullptr;
    const bool untyped =
      !written ||
      (implicit && implicit->dimensions.empty() && !implicit->signing);
    // Native keeps the literal spelling only when the parameter's target type
    // matches the literal's type and is not converted through a declared
    // four-state non-enum type (which parameter_type_and_value rebuilds).
    const bool keep_spelling =
      untyped || !p->getType().isFourState() ||
      result.type.get(ID_C_verilog_type) == ID_verilog_enum;
    auto set_spelling = [&](const irep_idt &text)
    {
      if(
        keep_spelling && !text.empty() &&
        convert_integral_literal(id2string(text)).type() == result.type)
        result.value.set("#verilog_value", text);
    };
    if(init && init->kind == ExpressionKind::IntegerLiteral && init->syntax)
      set_spelling(spelling(*init));
    else if(init && init->kind == ExpressionKind::Call)
    {
      constant_call_spelling(init->as<CallExpression>(), result.value);
      const auto text = result.value.get("#verilog_value");
      if(
        !text.empty() &&
        (!keep_spelling ||
         convert_integral_literal(id2string(text)).type() != result.type))
        result.value.remove("#verilog_value");
    }
    else if(init && init->as_if<ValueExpressionBase>())
    {
      const auto *parameter = &init->as<ValueExpressionBase>().symbol;
      const auto *source = parameter->as_if<ParameterSymbol>();
      if(source && source->isFromGenvar() && untyped)
      {
        result.type.set(ID_C_verilog_type, ID_integer);
        result.value.type() = result.type;
      }
      if(const auto found = identifiers.find(parameter);
         found != identifiers.end())
      {
        const auto &original = symbols.lookup_ref(found->second);
        if(original.is_macro)
          set_spelling(original.value.get("#verilog_value"));
      }
    }
  }
  identifiers.emplace(&s, result.name);
  add(std::move(result));
}

void loweringt::declaration(
  const symbolt &symbol,
  const irep_idt &kind,
  const Expression *initializer,
  const syntax::SyntaxNode *parent,
  const syntax::DataTypeSyntax *written,
  bool redeclared,
  bool wire_port)
{
  verilog_declt decl;
  decl.set_class(kind);
  if(auto it = declaration_attributes.find(symbol.name);
     it != declaration_attributes.end())
    decl.add(ID_verilog_attributes) = it->second;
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
    auto scope = current.lexical_prefix;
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

void loweringt::declaration_item(const ValueSymbol &s)
{
  const auto &symbol = symbols.lookup_ref(identifiers.at(&s));
  const auto *net = s.as_if<NetSymbol>();
  if(!s.getSyntax() || (net && net->isImplicit))
    return;

  const auto *parent = s.getSyntax()->parent.get();
  const bool port = symbol.is_input || symbol.is_output;
  // Slang merges a non-ANSI port and its redeclaration into one symbol.
  // Emit the redeclaration here, in source order with its local siblings.
  if(
    port && (!parent || (parent->kind != syntax::SyntaxKind::DataDeclaration &&
                         parent->kind != syntax::SyntaxKind::NetDeclaration)))
    return;
  const auto kind = symbol.type.get("#net_kind");
  declaration(
    symbol,
    symbol.is_lvalue ? ID_reg
    : kind.empty()   ? ID_wire
                     : kind,
    s.getInitializer(),
    parent,
    s.getDeclaredType()->getTypeSyntax(),
    port || (current.scope->asSymbol().kind == SymbolKind::GenerateBlock &&
             redeclarations.count(s.getSyntax())));
}

void loweringt::parameter_item(const ParameterSymbol &parameter)
{
  if(parameter.isPortParam() || parameter.isFromGenvar())
    return;
  const auto &type = *parameter.getDeclaredType();
  const auto *written = type.getTypeSyntax();
  const auto *init = type.getInitializerSyntax();
  if(!written || !init)
    return;
  auto raw = declaration_type(written);
  auto value =
    parameter.isOverridden()
      ? std::optional<exprt>{symbols.lookup_ref(identifiers.at(&parameter))
                               .value}
      : written_constant(*init);
  if(!value || !raw)
    return;
  verilog_declaratort d;
  d.id(ID_parameter);
  d.type() = typet{ID_nil};
  d.set(ID_base_name, std::string(parameter.name));
  d.value() = std::move(*value);
  auto &items = current.items.module_items();
  if(current.last_declaration != written)
  {
    verilog_module_itemt item{
      parameter.isLocalParam() ? ID_local_parameter_decl : ID_parameter_decl};
    item.type() = std::move(*raw);
    items.push_back(std::move(item));
    current.last_declaration = written;
  }
  items.back().add_to_operands(std::move(d));
}

void loweringt::nonansi_port_declarations(
  const syntax::ModuleDeclarationSyntax &module)
{
  if(
    !module.header->ports ||
    module.header->ports->kind != syntax::SyntaxKind::NonAnsiPortList)
    return;

  for(const auto *member : module.members)
  {
    if(
      const auto *parameters =
        member->as_if<syntax::ParameterDeclarationStatementSyntax>())
    {
      const auto *values =
        parameters->parameter->as_if<syntax::ParameterDeclarationSyntax>();
      if(!values)
        continue;
      for(const auto *d : values->declarators)
      {
        const auto *s = current.scope->find(d->name.valueText());
        if(s && s->kind == SymbolKind::Parameter)
          parameter_item(s->as<ParameterSymbol>());
      }
      continue;
    }
    const auto *port = member->as_if<syntax::PortDeclarationSyntax>();
    if(!port)
      continue;
    const auto *net = port->header->as_if<syntax::NetPortHeaderSyntax>();
    const auto *var = port->header->as_if<syntax::VariablePortHeaderSyntax>();
    if(!net && !var)
      gap(port->sourceRange().start(), "non-ANSI port header");
    for(const auto *decl : port->declarators)
    {
      const auto *symbol =
        symbols.lookup(current.prefix + std::string(decl->name.valueText()));
      if(symbol && (symbol->is_input || symbol->is_output))
        declaration(
          *symbol,
          symbol->is_input ? ID_input : ID_output,
          nullptr,
          port,
          net ? net->dataType.get() : var->dataType.get(),
          false,
          net && net->netType.kind == parsing::TokenKind::WireKeyword);
    }
  }
}

std::string loweringt::instance_name(const InstanceSymbol &instance) const
{
  return id2string(root) + "." + instance.getHierarchicalPath();
}

irep_idt loweringt::module_name(const InstanceSymbol &instance) const
{
  if(instance.isTopLevel())
    return verilog_module_symbol(std::string(instance.name));
  return instance_name(instance) + "$module";
}

void loweringt::select_module(const InstanceSymbol &instance)
{
  current = module_contextt{};
  current.prefix = instance_name(instance) + ".";
  current.instance_prefix_length = current.prefix.size();
  current.module = module_name(instance);
  current.top = instance.isTopLevel();
  current.scope = &instance.body;
  current.lexical_prefix = std::string(instance.getDefinition().name) + ".";
  const auto *source = instance.getDefinition().getSyntax();
  current.module_source =
    source ? source->as_if<syntax::ModuleDeclarationSyntax>() : nullptr;
}

void loweringt::declare_modules(
  const InstanceSymbol &instance,
  std::vector<modulet> &modules)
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
  // Pre-register aggregate-free module-scope typedefs so non-ANSI ports can
  // reference them; aggregate and enum aliases stay in the members() pass.
  for(const auto &alias : instance.body.membersOfType<TypeAliasType>())
    if(!contains_aggregate_or_enum(alias.targetType.getType()))
      declare_typedef(alias);
  // The native module type retains the port list even when it is empty.
  auto &ports = mt.ports();
  ports.reserve(instance.body.getPortList().size());
  for(const auto *p : instance.body.getPortList())
  {
    const auto *port = p->as_if<PortSymbol>();
    if(port && port->getInternalExpr())
      gap(p->location, "port expression");
    if(
      !port || !port->internalSymbol ||
      !port->internalSymbol->getDeclaredType())
      gap(p->location, "port " + std::string(p->name));
    declare(port->internalSymbol->as<ValueSymbol>(), port, mt);
    // Follow only direct scalar input connections. Derived signals and
    // width changes cannot establish a common sampling edge.
    const auto *input = port->internalSymbol;
    if(
      port->direction == ArgumentDirection::In &&
      port->getType().getBitWidth() == 1)
    {
      if(instance.isTopLevel())
        input_origins.emplace(input, input);
      else if(const auto *binding = instance.getPortConnection(*port))
        if(const auto *actual = binding->getExpression())
          if(
            const auto *ref =
              actual->unwrapImplicitConversions().as_if<NamedValueExpression>())
            if(auto origin = input_origins.find(&ref->symbol);
               origin != input_origins.end())
              input_origins.emplace(input, origin->second);
    }
  }
  declaration_passt declarations{mt, {}};
  members(instance.body, &declarations);
  // Native checks children in source order before registering the
  // enclosing module's properties. This order is visible in the results.
  for(const auto *child : declarations.children)
    declare_modules(*child, modules);
  modules.emplace_back(&instance, std::move(mt));
}

void loweringt::instance_parameters(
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
    const auto *named = parameter->as_if<syntax::NamedParamAssignmentSyntax>();
    const syntax::ExpressionSyntax *value_syntax = ordered ? ordered->expr.get()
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
      EvalContext evaluation(current.scope->asSymbol());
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

void loweringt::switch_item(
  const PrimitiveInstanceSymbol &gate,
  std::map<const syntax::SyntaxNode *, std::size_t> &groups)
{
  const auto at = gate.location;
  const auto *syntax = gate.getSyntax();
  const auto *instance =
    syntax ? syntax->as_if<syntax::HierarchicalInstanceSyntax>() : nullptr;
  const irep_idt kind{std::string(gate.primitiveType.name)};
  const auto [drive0, drive1] = gate.getDriveStrength();
  if(!instance || !instance->parent || !is_tristate_switch(kind))
    gap(at, "primitive " + id2string(kind));
  if(drive0 || drive1 || gate.getDelay())
    gap(at, "delayed or strength-qualified switch");
  for(const auto *connection : instance->connections)
    if(!connection->attributes.empty())
      gap(at, "switch connection attributes");

  const auto anon = block_ids.find(instance);
  if(!instance->decl && anon == block_ids.end())
    gap(at, "unindexed switch instance");
  const auto base = instance->decl ? std::string(gate.name) : anon->second;
  auto symbol = named_symbol(base, typet{ID_primitive_module_instance}, at);
  symbol.value = verilog_module_instancet{verilog_module_symbol(kind)};
  add(std::move(symbol));

  verilog_inst_baset::instancet item;
  item.id(ID_inst);
  item.base_name(base);
  item.type() = bool_typet{};
  item.add_source_location() = location(sources, at);
  const auto ports = gate.getPortConnections();
  if(ports.size() != gate.primitiveType.ports.size() || ports.empty())
    gap(at, "switch terminal count");
  for(const auto *port : ports)
  {
    const bool output = item.connections().empty();
    if(output)
      if(const auto *assignment = port->as_if<AssignmentExpression>())
        port = &assignment->left();
    const auto &terminal = port->unwrapImplicitConversions();
    const auto *ref = terminal.as_if<ValueExpressionBase>();
    if(
      terminal.type->getBitWidth() != 1 ||
      (output && (!ref || ref->symbol.kind != SymbolKind::Net)))
      gap(at, "non-scalar switch terminal or non-net output");
    auto value = expression(terminal, output);
    if(
      aggregate(value.type()) ||
      value.type().get(ID_C_verilog_type) == ID_verilog_enum)
      gap(at, "aggregate or enum switch terminal");
    item.connections().push_back(std::move(value));
  }
  auto &items = current.items.module_items();
  const auto [group, inserted] =
    groups.emplace(instance->parent.get(), items.size());
  if(inserted)
  {
    verilog_inst_builtint statement;
    statement.module_base_name(kind);
    statement.add_source_location() = location(sources, at);
    items.push_back(std::move(statement));
  }
  to_verilog_inst_builtin(items[group->second])
    .instances()
    .push_back(std::move(item));
}

void loweringt::instance_item(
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
    !statement || !instance->decl ||
    statement->type.valueText() != child.getDefinition().name)
    gap(child.location, "module instance syntax");

  auto &module_items = current.items.module_items();
  const auto [group, inserted] = groups.emplace(statement, module_items.size());
  if(inserted)
  {
    verilog_instt inst;
    inst.module_base_name(std::string(child.getDefinition().name));
    inst.add_source_location() = location(sources, statement->type.location());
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
    const auto *named = connection->as_if<syntax::NamedPortConnectionSyntax>();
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
      if(port->direction != ArgumentDirection::In)
        if(const auto *assignment = actual->as_if<AssignmentExpression>())
          actual = &assignment->left();
      if(port->direction == ArgumentDirection::InOut)
      {
        const auto *ref = actual->as_if<ValueExpressionBase>();
        if(
          !ref || ref->symbol.kind != SymbolKind::Net ||
          actual->type->getBitWidth() != 1)
          gap(child.location, "non-scalar inout net binding");
      }
      value = port->direction == ArgumentDirection::In
                ? assignment_value(*actual, formal_symbol.type())
                : expression(*actual, true);
      if(
        port->direction == ArgumentDirection::InOut &&
        (value.type().id() != ID_bool ||
         value.type().get(ID_C_verilog_type) == ID_verilog_enum))
        gap(child.location, "non-scalar inout net binding");
      if(
        port->direction == ArgumentDirection::Out &&
        (aggregate(value.type()) || aggregate(formal_symbol.type()) ||
         value.type().get(ID_C_verilog_type) == ID_verilog_enum ||
         formal_symbol.type().get(ID_C_verilog_type) == ID_verilog_enum) &&
        !same_layout(value.type(), formal_symbol.type()))
        gap(
          child.location,
          value.type().id() == ID_array || formal_symbol.type().id() == ID_array
            ? "array output port conversion"
            : "aggregate or enum output port conversion");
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

void loweringt::check_generate_loop(const GenerateBlockArraySymbol &loop) const
{
  if(
    !loop.valid || !loop.loopVariable || !loop.initialExpression ||
    !loop.iterExpression)
    gap(loop.location, "incomplete generate loop");
  // Native rejects a negative assignment even when the next condition
  // is false. Slang only records indices for iterations that ran.
  const auto initial = integer_constant(*loop.initialExpression);
  if(!initial || *initial < 0)
    gap(loop.location, "invalid genvar initializer");
  if(loop.entries.empty())
    return;
  EvalContext eval(current.scope->asSymbol());
  eval.pushEmptyFrame();
  const auto *last = loop.entries.back()->getArrayIndex();
  if(!last)
    gap(loop.location, "missing generate index");
  const auto *value = eval.createLocal(loop.loopVariable, *last);
  if(
    !loop.iterExpression->eval(eval) || !value->isInteger() ||
    value->integer().hasUnknown() || value->integer().isNegative())
    gap(loop.location, "invalid terminal genvar assignment");
}

void loweringt::generate_block(
  const GenerateBlockSymbol &block,
  const std::string &name,
  declaration_passt *declarations)
{
  if(declarations)
    add(named_symbol(name, typet{ID_named_block}, block.location));
  const auto *outer = current.scope;
  const auto length = current.prefix.size();
  const auto lexical_length = current.lexical_prefix.size();
  if(const auto *syntax = block.getSyntax())
    if(const auto *body = syntax->as_if<syntax::GenerateBlockSyntax>();
       body && body->beginName)
      current.lexical_prefix +=
        std::string(body->beginName->name.valueText()) + ".";
  current.scope = &block;
  current.prefix += name + ".";
  verilog_module_exprt::module_itemst enclosing;
  enclosing.swap(current.items.module_items());
  members(block, declarations);
  if(!declarations)
  {
    verilog_generate_blockt item{name, std::move(current.items.module_items())};
    item.add_source_location() = location(sources, block.location);
    enclosing.push_back(std::move(item));
  }
  enclosing.swap(current.items.module_items());
  current.last_declaration = nullptr;
  current.prefix.resize(length);
  current.lexical_prefix.resize(lexical_length);
  current.scope = outer;
}

void loweringt::declare_enum(const EnumType &enumeration)
{
  if(identifiers.count(&enumeration))
    return;
  auto at = enumeration.location;
  if(!enumeration.getSyntax())
    gap(at, "enum without declaration");
  const auto *spec = enumeration.getSyntax()->as_if<syntax::EnumTypeSyntax>();
  if(spec)
    enum_bases[{current.prefix, spec}] = &enumeration;
  for(const auto &member : enumeration.values())
    if(member.getSyntax())
      enumerators[{current.prefix, member.getSyntax()}] = &member;
  auto raw = declaration_type(spec);
  if(!raw)
    gap(at, "enum syntax");
  auto &decl = to_verilog_enum_type(*raw);
  const auto name = current.prefix + id2string(decl.base_name());
  identifiers.emplace(&enumeration, name);
  const auto base = type(enumeration, at);
  size_t index = 0;
  for(const auto &member : enumeration.values())
  {
    check_attributes(member);
    const auto &value = member.getValue();
    if(!value.isInteger() || index >= decl.enum_names().size())
      gap(member.location, "enum value");
    auto &entry = decl.enum_names()[index++];
    auto symbol = named_symbol(std::string(member.name), base, member.location);
    if(entry.base_name() != symbol.base_name)
      gap(member.location, "expanded enumerator");
    symbol.is_file_local = true;
    symbol.is_macro = true;
    symbol.value = literal(value.integer(), base, member.location);
    // Native records the literal text only for an initializer written as a
    // literal.
    if(
      entry.value().id() == ID_constant &&
      !entry.value().get_bool("#slang_evaluated") &&
      convert_integral_literal(id2string(entry.value().get(ID_value))).type() ==
        base)
      symbol.value.set("#verilog_value", entry.value().get(ID_value));
    entry.identifier(symbol.name);
    identifiers.emplace(&member, symbol.name);
    add(std::move(symbol));
  }
  if(index != decl.enum_names().size())
    gap(at, "unresolved enumerator");
  type_symbolt symbol{name, *raw, ID_Verilog};
  symbol.module = root;
  symbol.is_file_local = true;
  symbol.location = location(sources, at);
  add(std::move(symbol));
}

void loweringt::declare_typedef(const TypeAliasType &alias)
{
  if(identifiers.count(&alias))
    return;
  const auto *decl_syntax = alias.getSyntax();
  const auto *written = alias.targetType.getTypeSyntax();
  if(
    !written || !decl_syntax ||
    decl_syntax->kind != syntax::SyntaxKind::TypedefDeclaration ||
    written->kind == syntax::SyntaxKind::TypeReference ||
    alias.getFirstForwardDecl())
    gap(alias.location, "typedef");
  check_attributes(alias);
  // Resolve same-scope chained aliases target-first regardless of visit order.
  const auto ensure_target_typedef = [&](auto &self, const Type &t) -> void
  {
    if(const auto *ta = t.as_if<TypeAliasType>())
    {
      if(ta->getParentScope() == current.scope && !identifiers.count(ta))
        declare_typedef(*ta);
    }
    else if(const auto *packed = t.as_if<PackedArrayType>())
      self(self, packed->elementType);
    else if(const auto *unpacked = t.as_if<FixedSizeUnpackedArrayType>())
      self(self, unpacked->elementType);
  };
  const auto &target = alias.targetType.getType();
  ensure_target_typedef(ensure_target_typedef, target);
  auto lowered = type(target, alias.location, nullptr, false, written);
  if(!alias.isStruct() && !alias.isUnion() && !alias.isEnum())
    widen(alias.location, "typedef");
  auto symbol =
    named_symbol(std::string(alias.name), std::move(lowered), alias.location);
  symbol.is_type = true;
  symbol.is_macro = true;
  identifiers.emplace(&alias, symbol.name);
  add(std::move(symbol));
}

// Compilation-unit typedefs (1800-2017 3.12.1). Native names them
// Verilog::$unit::<name> and resolves a type name in the module first, then
// in $unit. Each value keeps the type slang bound to it; the symbol serves
// the declarations that name the typedef.
void loweringt::declare_unit_types(const InstanceSymbol &top)
{
  // Native's parser gives the enum and each label the raw scope "$unit::".
  const auto prefix = current.prefix, lexical = current.lexical_prefix;
  current.prefix = "Verilog::$unit::";
  current.lexical_prefix = "$unit::";
  // A compilation-unit checker that the selected top never instantiates is
  // the deliberate whole-design retry trigger of the retry tests. Used
  // checkers are lowered at their instances as before.
  std::set<const Symbol *> used;
  top.visit(makeVisitor(
    [&](auto &v, const CheckerInstanceSymbol &instance)
    {
      used.insert(&instance.body.checker);
      v.visitDefault(instance);
    }));
  for(const auto *unit : compilation.getCompilationUnits())
  {
    for(const auto &checker : unit->membersOfType<CheckerSymbol>())
      if(!used.count(&checker))
        gap(checker.location, "unused compilation-unit checker");
    // Enumerators first: an enum typedef's type needs its registered enum.
    for(const auto &entry : unit->membersOfType<TransparentMemberSymbol>())
      if(const auto *member = entry.wrapped.as_if<EnumValueSymbol>())
        declare_enum(member->getType().getCanonicalType().as<EnumType>());
    for(const auto &alias : unit->membersOfType<TypeAliasType>())
    {
      widen(alias.location, "compilation-unit typedef");
      check_attributes(alias);
      auto symbol = named_symbol(
        std::string(alias.name),
        type(
          alias.targetType.getType(),
          alias.location,
          nullptr,
          false,
          alias.targetType.getTypeSyntax()),
        alias.location);
      symbol.is_type = true;
      symbol.is_macro = true;
      identifiers.emplace(&alias, symbol.name);
      add(std::move(symbol));
    }
  }
  current.prefix = prefix;
  current.lexical_prefix = lexical;
}

void loweringt::members(const Scope &scope, declaration_passt *declarations)
{
  // Each iteration reuses the same syntax, but has its own item list.
  std::map<const syntax::SyntaxNode *, std::size_t> groups;
  // Slang flattens an explicit generate region into the enclosing scope.
  // The native module retains an unnamed wrapper around those items.
  const syntax::SyntaxNode *region = nullptr;
  verilog_module_exprt::module_itemst outer;
  const auto change_region = [&](const syntax::SyntaxNode *next)
  {
    if(region == next)
      return;
    auto &items = current.items.module_items();
    if(region)
    {
      verilog_generate_blockt wrapper{irep_idt{}, std::move(items)};
      wrapper.add_source_location() =
        location(sources, region->sourceRange().start());
      outer.push_back(std::move(wrapper));
      items.swap(outer);
    }
    if(next)
      items.swap(outer);
    region = next;
    current.generate_region = next != nullptr;
    current.last_declaration = nullptr;
    groups.clear();
  };
  current.last_declaration = nullptr;
  if(declarations)
    for(const auto &entry : scope.membersOfType<TransparentMemberSymbol>())
      if(const auto *member = entry.wrapped.as_if<EnumValueSymbol>())
        declare_enum(member->getType().getCanonicalType().as<EnumType>());
  // Slang binds a default disable to its scope without retaining a
  // member. Insert the declaration at its source position exactly once.
  auto *pending = declarations ? nullptr : compilation.getDefaultDisable(scope);
  const auto *parent = scope.asSymbol().getParentScope();
  if(pending && parent && compilation.getDefaultDisable(*parent) == pending)
    pending = nullptr;
  // Validate before the first property, even for a trailing declaration.
  // A failed default affects only concurrent checks without an override.
  std::optional<exprt> condition;
  if(pending)
  {
    try
    {
      ++property_depth;
      const ScopeGuard local([&] { --property_depth; });
      const syntax::SyntaxNode *node =
        pending->unwrapImplicitConversions().syntax;
      while(node && node->kind != syntax::SyntaxKind::DefaultDisableDeclaration)
        node = node->parent;
      if(
        !node || !node->parent ||
        node->parent->kind == syntax::SyntaxKind::GenerateRegion ||
        !node->as<syntax::DefaultDisableDeclarationSyntax>().attributes.empty())
        gap(
          pending->sourceRange.start(),
          "unsupported default disable declaration");
      condition = disable_condition(*pending);
    }
    catch(const lowering_gapt &error)
    {
      if(strict)
        throw;
      current.invalid_defaults.emplace(pending, error);
      pending = nullptr;
    }
  }
  const auto emit_default = [&]()
  {
    verilog_default_disablet item;
    item.add_source_location() =
      location(sources, pending->sourceRange.start());
    item.add_to_operands(std::move(*condition));
    current.items.module_items().push_back(std::move(item));
    current.last_declaration = nullptr;
    pending = nullptr;
  };
  for(const auto &s : scope.members())
  {
    if(
      pending && s.location &&
      sources
        .isBeforeInCompilationUnit(pending->sourceRange.start(), s.location)
        .value_or(false))
    {
      change_region(nullptr);
      emit_default();
    }
    if(!declarations && scope.asSymbol().kind == SymbolKind::InstanceBody)
    {
      const auto *node = s.getSyntax();
      if(node)
      {
        while(node && node->kind != syntax::SyntaxKind::GenerateRegion)
          node = node->parent;
        change_region(node);
      }
    }
    // Net and variable attributes are checked when declaring their symbols.
    if(s.kind != SymbolKind::Net && s.kind != SymbolKind::Variable)
      check_attributes(s);
    if(const auto *entry = s.as_if<TransparentMemberSymbol>();
       entry && entry->wrapped.kind == SymbolKind::EnumValue)
      continue;
    if(const auto *loop = s.as_if<GenerateBlockArraySymbol>())
    {
      const auto name = loop->getExternalName();
      if(declarations)
      {
        check_generate_loop(*loop);
        add(named_symbol(name, typet{ID_named_block}, s.location));
      }
      for(const auto *block : loop->entries)
      {
        check_attributes(*block);
        const auto *index = block->getArrayIndex();
        if(!index || index->hasUnknown() || index->isNegative())
          gap(s.location, "invalid genvar index");
        generate_block(
          *block,
          name + "[" + index->toString(LiteralBase::Decimal, false) + "]",
          declarations);
      }
      continue;
    }
    if(const auto *block = s.as_if<GenerateBlockSymbol>())
    {
      if(!block->isUninstantiated)
        generate_block(*block, block->getExternalName(), declarations);
      continue;
    }
    if(const auto *alias = s.as_if<TypeAliasType>())
    {
      if(declarations)
        declare_typedef(*alias);
      else
        declaration(
          symbols.lookup_ref(identifiers.at(alias)),
          ID_typedef,
          nullptr,
          alias->getSyntax(),
          alias->targetType.getTypeSyntax());
      continue;
    }
    if(declarations)
    {
      if(const auto *child = s.as_if<InstanceSymbol>())
        declarations->children.push_back(child);
      else if(const auto *p = s.as_if<ProceduralBlockSymbol>())
      {
        if(p->isFromAssertion)
        {
          // Record every sampling event of the assertion, including those of
          // nested clocks, used named bodies and sampled-function clock
          // arguments. An event that is not a plain posedge records nullptr,
          // so shared_clock fails for the whole design.
          auto events = makeVisitor(
            [&](auto &v, const ClockingAssertionExpr &c)
            {
              assertion_clocks.insert(process_edge(c.clocking));
              v.visitDefault(c);
            },
            [&](auto &, const ClockingEventExpression &e)
            { assertion_clocks.insert(process_edge(e.timingControl)); });
          if(auto *a = module_assertion(*p))
            a->propertySpec.visit(events);
        }
        else if(
          p->procedureKind == ProceduralBlockKind::AlwaysFF ||
          p->procedureKind == ProceduralBlockKind::Always)
        {
          const auto *stmt = p->getBody().as_if<TimedStatement>();
          if(stmt)
          {
            const auto *event = stmt->timing.as_if<SignalEventControl>();
            if(
              (event && event->edge != EdgeKind::None) ||
              stmt->timing.kind == TimingControlKind::EventList)
            {
              auto &domain = process_clocks[current.module];
              const auto *signal = process_edge(stmt->timing);
              if(!signal || (domain.signal && domain.signal != signal))
                domain.mixed = true;
              else
                domain.signal = signal;
              // Recorded before any process is lowered, so a conflicting
              // edge counts in either source order.
              if(const auto reset = async_reset(*stmt))
              {
                if(domain.reset_clock && domain.reset_clock != reset->clock)
                  domain.reset_only = false;
                domain.reset_clock = reset->clock;
              }
              else if(!signal || (domain.plain && domain.plain != signal))
                domain.reset_only = false;
              else
                domain.plain = signal;
            }
          }
        }
      }
      else if(const auto *sub = s.as_if<SubroutineSymbol>())
        declare_subroutine(*sub);
      else if(s.kind == SymbolKind::Genvar)
        add(named_symbol(
          std::string(s.name), verilog_genvar_typet{}, s.location));
      else if(
        (s.kind == SymbolKind::Net || s.kind == SymbolKind::Variable ||
         (s.kind == SymbolKind::Parameter &&
          !s.as<ParameterSymbol>().isFromGenvar())) &&
        !identifiers.count(&s))
        declare(s.as<ValueSymbol>(), nullptr, declarations->type);
      continue;
    }
    switch(s.kind)
    {
    case SymbolKind::Property:
    case SymbolKind::Sequence:
      named_declaration(s);
      break;
    case SymbolKind::ClockingBlock:
    {
      const auto &block = s.as<ClockingBlockSymbol>();
      const auto *decl =
        s.getSyntax()
          ? s.getSyntax()->as_if<syntax::ClockingDeclarationSyntax>()
          : nullptr;
      // Data members may contribute RTL. An empty block only provides
      // timing, so relaxed mode validates the event at each property use.
      if(!decl || !decl->items.empty())
        gap(s.location, "unsupported clocking block");
      if(strict)
        clocking_block(block, false);
      auto &item =
        current.items.module_items().emplace_back(ID_verilog_clocking);
      item.add_source_location() = location(sources, s.location);
      break;
    }
    case SymbolKind::Subroutine:
      subroutine_item(s.as<SubroutineSymbol>());
      break;
    case SymbolKind::Net:
    case SymbolKind::Variable:
      declaration_item(s.as<ValueSymbol>());
      break;
    case SymbolKind::Parameter:
      if(
        scope.asSymbol().kind != SymbolKind::InstanceBody ||
        !current.module_source || !current.module_source->header->ports ||
        current.module_source->header->ports->kind !=
          syntax::SyntaxKind::NonAnsiPortList)
        parameter_item(s.as<ParameterSymbol>());
      break;
    case SymbolKind::Genvar:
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
        gap(s.location, "delayed or strength-qualified continuous assignment");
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
    case SymbolKind::PrimitiveInstance:
      switch_item(s.as<PrimitiveInstanceSymbol>(), groups);
      break;
    case SymbolKind::EmptyMember:
      current.items.module_items().emplace_back(ID_verilog_empty_item);
      break;
    default:
      gap(s.location, "module member " + std::string(toString(s.kind)));
    }
  }
  change_region(nullptr);
  if(pending)
    emit_default();
}

void loweringt::lower_module(const InstanceSymbol &instance, module_typet mt)
{
  select_module(instance);
  if(current.module_source)
    nonansi_port_declarations(*current.module_source);
  members(instance.body, nullptr);
  if(scopes)
    snapshot(instance);
  const auto module = module_name(instance);
  const irep_idt name = std::string(instance.getDefinition().name);
  symbolt module_symbol{module, std::move(mt), ID_Verilog};
  module_symbol.module = module;
  module_symbol.base_name = name;
  module_symbol.pretty_name = name;
  module_symbol.location = location(sources, instance.getDefinition().location);
  module_symbol.value = std::move(current.items);
  add(std::move(module_symbol));

  // Keep the native bind bookkeeping for every named instance.
  verilog_module_sourcet empty_module{name};
  apply_bind_directives(empty_module, name, instance_name(instance), symbols);
}

loweringt::loweringt(
  const driver::Driver &driver,
  const Compilation &c,
  message_handlert &m,
  bool strict)
  : sources(driver.sourceManager), compilation(c), message(m), strict(strict)
{
}

// Record undriven top-level integral input ports (without default values).
// A four-state top-level input is free in both front ends, whereas a port
// driven inside the design (relaxed port coercion) or defaulted is not.
void loweringt::index_top_inputs(const InstanceSymbol &top)
{
  for(const auto *p : top.body.getPortList())
  {
    const auto *port = p->as_if<PortSymbol>();
    const auto *val =
      port && port->internalSymbol
        ? port->internalSymbol->as_if<ValueSymbol>()
        : nullptr;
    if(
      port && port->direction == ArgumentDirection::In &&
      !port->getInternalExpr() && !port->getInitializer() && val &&
      !val->getInitializer() && port->getType().isIntegral())
      top_inputs.insert(val);
  }
  if(top_inputs.empty())
    return;

  std::set<const Symbol *> driven;
  std::map<const Symbol *, const Symbol *> parent_input;
  const auto mark_refs = [&](const Expression &expr)
  {
    expr.visit(makeVisitor(
      [&](auto &, const NamedValueExpression &n) { driven.insert(&n.symbol); },
      [&](auto &, const HierarchicalValueExpression &h)
      { driven.insert(&h.symbol); }));
  };
  top.visit(makeVisitor(
    [&](auto &v, const GenerateBlockSymbol &block)
    {
      if(!block.isUninstantiated)
        v.visitDefault(block);
    },
    [&](auto &v, const InstanceSymbol &instance)
    {
      for(const auto *c : instance.getPortConnections())
      {
        const auto *e = c->getExpression();
        const auto *port = c->port.as_if<PortSymbol>();
        if(!e)
          continue;
        const bool in = port && port->direction == ArgumentDirection::In;
        if(in && port->internalSymbol)
        {
          if(
            const auto *n =
              e->unwrapImplicitConversions().as_if<NamedValueExpression>())
            parent_input[port->internalSymbol] = &n->symbol;
        }
        if(!in)
          mark_refs(*e);
      }
      v.visitDefault(instance);
    },
    [&](auto &v, const PrimitiveInstanceSymbol &primitive)
    {
      for(const auto *e : primitive.getPortConnections())
        if(e)
          mark_refs(*e);
      v.visitDefault(primitive);
    },
    [&](auto &v, const AssignmentExpression &a)
    {
      mark_refs(a.left());
      v.visitDefault(a);
    },
    [&](auto &v, const UnaryExpression &u)
    {
      using U = UnaryOperator;
      if(
        u.op == U::Preincrement || u.op == U::Postincrement ||
        u.op == U::Predecrement || u.op == U::Postdecrement)
        mark_refs(u.operand());
      v.visitDefault(u);
    }));

  // Propagate internal drivers on coerced child input ports back to top inputs.
  std::vector<const Symbol *> work(driven.begin(), driven.end());
  while(!work.empty())
  {
    const Symbol *s = work.back();
    work.pop_back();
    if(auto it = parent_input.find(s);
       it != parent_input.end() && driven.insert(it->second).second)
      work.push_back(it->second);
  }
  for(const Symbol *s : driven)
    top_inputs.erase(s);
}

symbol_tablet loweringt::run(
  const InstanceSymbol &top,
  const std::vector<std::string> &files,
  slang_scopest *snapshot_scopes)
{
  scopes = snapshot_scopes;
  for(const auto &file : files)
    input_paths.emplace(std::filesystem::weakly_canonical(file), file);
  index_blocks();
  index_assertion_locals(top);
  index_zero_delay(top);
  index_top_inputs(top);
  declare_unit_types(top);
  std::vector<modulet> modules;
  declare_modules(top, modules);
  if(modules.size() == 1)
    flat_scope = &top.body;
  for(auto &[instance, type] : modules)
    lower_module(*instance, std::move(type));
  // No lost native verdict: with an unsupported property, a design that a
  // widening used to send to native still takes the whole-design fallback.
  if(widened && !property_gaps.empty())
    gap(
      widened->first,
      widened->second + " with an unsupported " +
        property_gaps.front().construct);
  for(const auto &gap : property_gaps)
  {
    auto &warning = message.warning();
    warning.source_location = gap.location;
    warning << "slang frontend: unsupported " << gap.construct << messaget::eom;
  }
  return std::move(symbols);
}
} // namespace slang_to_ebmc
