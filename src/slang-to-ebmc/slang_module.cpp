#include <util/mathematical_types.h>

#include <ebmc/ebmc_error.h>
#include <slang/ast/ASTContext.h>
#include <slang/ast/EvalContext.h>
#include <slang/ast/types/NetType.h>
#include <slang/syntax/AllSyntax.h>
#include <verilog/verilog_bind.h>

#include "slang_lowering.h"

#include <algorithm>

namespace slang_to_ebmc
{
symbolt
loweringt::named_symbol(irep_idt base, const typet &t, SourceLocation at) const
{
  symbolt symbol{current.prefix + id2string(base), t, ID_Verilog};
  symbol.module = root;
  symbol.base_name = base;
  symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
  symbol.value = nil_exprt{};
  symbol.location = location(sources, at);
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

void loweringt::check_attributes(const Symbol &s) const
{
  if(!compilation.getAttributes(s).empty())
    gap(s.location, "attributes on " + std::string(s.name));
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
  declaration(
    symbol,
    symbol.is_lvalue ? ID_reg : ID_wire,
    s.getInitializer(),
    parent,
    s.getDeclaredType()->getTypeSyntax(),
    port);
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
  current.scope = &instance.body;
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
    !statement || !instance->decl || !instance->decl->dimensions.empty() ||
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

void loweringt::lower_module(const InstanceSymbol &instance, module_typet mt)
{
  select_module(instance);
  std::map<const syntax::SyntaxNode *, std::size_t> groups;
  if(current.module_source)
    nonansi_port_declarations(*current.module_source);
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

symbol_tablet loweringt::run(const InstanceSymbol &top)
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
    warning << "slang frontend: unsupported " << gap.construct << messaget::eom;
  }
  return std::move(symbols);
}
} // namespace slang_to_ebmc
