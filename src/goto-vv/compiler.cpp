#include <slang/ast/ASTVisitor.h>
#include <slang/ast/expressions/Operator.h>
#include <slang/ast/types/NetType.h>
#include <slang/util/VersionInfo.h>

#include "lower.h"

#include <iostream>

namespace vv
{
source_locationt compilert::loc(SourceLocation l) const
{
  source_locationt out;
  if(l)
  {
    auto f = sm.getFullyOriginalLoc(l);
    out.set_file(std::string(sm.getFileName(f)));
    out.set_line(sm.getLineNumber(f));
    out.set_column(sm.getColumnNumber(f));
  }
  return out;
}
void compilert::fail(SourceLocation l, const std::string &why) const
{
  auto a = loc(l);
  throw std::runtime_error(
    id2string(a.get_file()) + ":" + id2string(a.get_line()) + ":" +
    id2string(a.get_column()) + ": " + why);
}
irept compilert::describe_type(const Type &t) const
{
  const Type &c = t.getCanonicalType();
  irept desc(std::string(toString(c.kind)));
  desc.set("four_state", t.isFourState());
  if(!t.name.empty())
    desc.set("original_name", t.getHierarchicalPath());
  if(t.location)
    desc.add(ID_C_source_location) = loc(t.location);
  if(c.isIntegral())
  {
    desc.set("width", std::to_string(c.getBitWidth()));
    desc.set("signed", c.isSigned());
  }
  if(c.hasFixedRange())
  {
    auto range = c.getFixedRange();
    desc.set("left", std::to_string(range.left));
    desc.set("right", std::to_string(range.right));
  }
  if(c.kind == SymbolKind::EnumType)
  {
    for(auto &v : c.as<EnumType>().values())
    {
      auto &member = desc.add("members").add(std::string(v.name));
      member.id("enum_member");
      member.add(ID_C_source_location) = loc(v.location);
      member.add(ID_value) = literal(v.getValue().integer(), type(c));
    }
  }
  else if(c.kind == SymbolKind::UnpackedStructType)
  {
    for(auto *field : c.as<UnpackedStructType>().fields)
    {
      irept member("field");
      member.set(ID_name, std::string(field->name));
      member.add(ID_type) = describe_type(field->getType());
      member.add(ID_C_source_location) = loc(field->location);
      desc.get_sub().push_back(std::move(member));
    }
  }
  else if(c.kind == SymbolKind::FixedSizeUnpackedArrayType)
    desc.add("element") =
      describe_type(c.as<FixedSizeUnpackedArrayType>().elementType);
  else if(c.kind == SymbolKind::PackedArrayType)
    desc.add("element") = describe_type(c.as<PackedArrayType>().elementType);
  return desc;
}
typet compilert::type(const Type &t, SourceLocation fallback) const
{
  auto &c = t.getCanonicalType();
  if(c.kind == SymbolKind::FixedSizeUnpackedArrayType)
  {
    auto &a = c.as<FixedSizeUnpackedArrayType>();
    return verilog_array_typet(
      ID_verilog_unpacked_array,
      type(a.elementType),
      a.range.width(),
      a.range.lower(),
      !a.range.isDescending());
  }
  if(c.kind == SymbolKind::UnpackedStructType)
  {
    struct_typet result;
    for(auto *field : c.as<UnpackedStructType>().fields)
      result.components().emplace_back(
        std::string(field->name), type(field->getType()));
    return result;
  }
  if(!c.isIntegral() || !c.getBitWidth())
    fail(
      c.location ? c.location : fallback, "unsupported type " + c.toString());
  auto w = c.getBitWidth();
  if(w == 1 && !c.isSigned())
    return bool_typet();
  return c.isSigned() ? typet(signedbv_typet(w)) : typet(unsignedbv_typet(w));
}

/// Whether every bit of a packed type can hold x or z: a four-state
/// vector, or a packed struct, union or array of such.
static bool uniformly_four_state(const Type &t)
{
  const Type &c = t.getCanonicalType();
  if(!c.isFourState())
    return false;
  if(const auto *s = c.as_if<PackedStructType>())
  {
    for(const auto &field : s->membersOfType<FieldSymbol>())
      if(!uniformly_four_state(field.getType()))
        return false;
  }
  else if(const auto *u = c.as_if<PackedUnionType>())
  {
    for(const auto &field : u->membersOfType<FieldSymbol>())
      if(!uniformly_four_state(field.getType()))
        return false;
  }
  else if(const auto *a = c.as_if<PackedArrayType>())
    return uniformly_four_state(a->elementType);
  return true;
}

/// Mark the four-state bits of \p result, the lowered type of \p t, the
/// way the native type checker keeps them on two-valued storage. EBMC then
/// gives an explicit x or z committed to such a bit a fresh value
/// (verilog_rtl_buildert::sample_committed_unknowns).
static void mark_four_state(typet &result, const Type &t)
{
  const Type &c = t.getCanonicalType();
  if(const auto *a = c.as_if<FixedSizeUnpackedArrayType>())
  {
    if(result.id() == ID_array)
      mark_four_state(to_array_type(result).element_type(), a->elementType);
  }
  else if(const auto *s = c.as_if<UnpackedStructType>())
  {
    if(result.id() != ID_struct)
      return;
    auto &components = to_struct_type(result).components();
    if(components.size() != s->fields.size())
      return;
    for(std::size_t i = 0; i < components.size(); ++i)
      mark_four_state(components[i].type(), s->fields[i]->getType());
  }
  else if(c.isIntegral() && uniformly_four_state(c))
    result.set(ID_C_verilog_type, ID_verilog_logic);
}

/// The type of a variable: its lowered type, with its four-state bits
/// marked as on native variables (1800-2017 6.3, 6.11).
typet compilert::storage_type(const Type &t, SourceLocation fallback) const
{
  auto result = type(t, fallback);
  mark_four_state(result, t);
  return result;
}

exprt compilert::literal(const SVInt &v, const typet &t) const
{
  if(v.hasUnknown())
  {
    std::string bits;
    for(unsigned i = v.getBitWidth(); i > 0; i--)
      bits += v[int(i - 1)].toChar();
    typet four = v.isSigned()
                   ? typet(verilog_signedbv_typet(v.getBitWidth()))
                   : typet(verilog_unsignedbv_typet(v.getBitWidth()));
    return typecast_exprt::conditional_cast(constant_exprt(bits, four), t);
  }
  mp_integer n = 0;
  for(unsigned i = v.getBitWidth(); i > 0; i--)
  {
    n *= 2;
    if(bool(v[int(i - 1)]))
      n += 1;
  }
  return from_integer(n, t);
}
symbolt &compilert::add(const Symbol &s, const typet &t, std::string id)
{
  if(id.empty())
    id = name(s);
  symbolt symbol(id, t, ID_Verilog);
  symbol.base_name = std::string(s.name);
  symbol.pretty_name = s.getHierarchicalPath();
  symbol.module = root;
  symbol.location = loc(s.location);
  if(object.symbols.add(symbol))
    fail(s.location, "duplicate symbol " + id);
  return object.symbols.get_writeable_ref(id);
}
void compilert::declare(const ValueSymbol &s, const PortSymbol *p, exprt &items)
{
  // Yosys reads these as universal quantifiers; an undriven net is weaker.
  for(auto attribute : s.getParentScope()->getCompilation().getAttributes(s))
    if(attribute->name == "allconst" || attribute->name == "allseq")
      fail(
        s.location,
        "unsupported (* " + std::string(attribute->name) + " *) on " +
          std::string(s.name) +
          ": universal quantification is not supported; expand it over the "
          "finite range instead");
  if(s.kind == SymbolKind::Net)
  {
    const auto &net = s.as<NetSymbol>();
    auto [drive0, drive1] = net.getDriveStrength();
    if(net.getDelay() || drive0 || drive1)
      fail(s.location, "unsupported delayed or strength-qualified net");
    if(
      net.netType.netKind != NetType::Wire &&
      net.netType.netKind != NetType::UWire)
      fail(s.location, "unsupported net kind " + std::string(net.netType.name));
  }
  const bool string_parameter =
    s.kind == SymbolKind::Parameter && s.getType().isString();
  auto t = string_parameter ? typet(ID_verilog_string)
           : s.kind == SymbolKind::Variable
             ? storage_type(s.getType(), s.location)
             : type(s.getType(), s.location);
  auto &symbol = add(s, t);
  // (* anyconst *) and (* anyseq *), elaborated in verilog_rtl.cpp: enabled
  // without a value or with the two-state constant 1, disabled with 0;
  // anyseq wins
  for(auto attribute : s.getParentScope()->getCompilation().getAttributes(s))
    if(attribute->name == "anyconst" || attribute->name == "anyseq")
    {
      const auto &value = attribute->getValue();
      const auto number =
        value.isInteger() ? value.integer().as<uint64_t>() : std::nullopt;
      if(!number || *number > 1)
        fail(s.location, "unsupported attribute value: expected 0 or 1");
      if(*number == 1 && symbol.type.get("#verilog_any") != "anyseq")
        symbol.type.set("#verilog_any", std::string(attribute->name));
    }
  if(signal_metadata.empty())
    object.metadata.add("signals");
  auto &info = signal_metadata[symbol.name];
  info.id("declaration");
  info.add("source_type") = describe_type(s.getType());
  info.add(ID_C_source_location) = symbol.location;
  info.set("four_state", s.getType().isFourState());
  info.set("name", s.getHierarchicalPath());
  if(s.kind == SymbolKind::Parameter)
  {
    auto &v = s.as<ParameterSymbol>().getValue();
    symbol.is_macro = true;
    if(string_parameter)
    {
      if(!v.isString())
        fail(s.location, "unsupported nonconstant string parameter");
      symbol.value = constant_exprt(v.str(), t);
    }
    else if(v.isInteger())
      symbol.value = literal(v.integer(), t);
    else
      fail(s.location, "unsupported parameter value");
    return;
  }
  symbol.is_lvalue = s.kind == SymbolKind::Variable;
  if(p)
  {
    if(
      p->direction != ArgumentDirection::In &&
      p->direction != ArgumentDirection::Out)
      fail(p->location, "unsupported port direction");
    symbol.is_input = p->direction == ArgumentDirection::In;
    symbol.is_output = !symbol.is_input;
    if(symbol.is_input)
      symbol.is_lvalue = false;
  }
  const auto *init = s.getInitializer();
  if(s.kind == SymbolKind::Net && s.getType().isIntegral())
  {
    auto width = s.getType().getBitWidth();
    std::string mask(width, init ? '1' : '0');
    for(auto *drv : am.getDrivers(s))
    {
      auto [lo, hi] = drv->getBounds();
      for(auto i = lo; i < width && i <= hi; i++)
        mask[width - 1 - i] = '1';
    }
    info.set("driven_msb_first", mask);
  }
  if(p && !init)
    return;
  exprt decl = item(ID_decl);
  decl.set(ID_class, symbol.is_lvalue ? ID_reg : ID_wire);
  exprt val = node(ID_declarator, t);
  val.set(ID_identifier, symbol.name);
  val.set(ID_base_name, symbol.base_name);
  decl.add_source_location() = symbol.location;
  val.add_source_location() = symbol.location;
  if(init)
  {
    auto v = s.kind == SymbolKind::Net ? evaluated_expr(*init) : expr(*init);
    if(s.kind == SymbolKind::Net)
    {
      auto a = item(
        ID_continuous_assign,
        {equal_exprt(symbol.symbol_expr(), std::move(v))});
      a.add_source_location() = loc(init->sourceRange.start());
      items.operands().push_back(a);
    }
    else
      val.add(ID_value) = std::move(v);
  }
  decl.operands().push_back(std::move(val));
  items.operands().push_back(std::move(decl));
}
bool compilert::in_package_function() const
{
  const auto *parent = function ? function->getParentScope() : nullptr;
  return parent && parent->asSymbol().kind == SymbolKind::Package;
}

exprt compilert::runtime_call(const CallExpression &call)
{
  const auto &callee = *std::get<const SubroutineSymbol *>(call.subroutine);
  const auto at = call.sourceRange.start();
  const auto *parent = callee.getParentScope();
  const auto declared_in = parent ? parent->asSymbol().kind : SymbolKind::Root;
  const bool package = declared_in == SymbolKind::Package;
  if(in_package_function() && !package)
    fail(at, "runtime package function requires a package function callee");
  if(
    call.thisClass() ||
    (!package && declared_in != SymbolKind::InstanceBody &&
     declared_in != SymbolKind::GenerateBlock) ||
    callee.subroutineKind != SubroutineKind::Function ||
    callee.defaultLifetime != VariableLifetime::Automatic ||
    !callee.returnValVar || !callee.getReturnType().isIntegral())
    fail(
      at,
      package
        ? "requires an automatic package function with an integral return"
        : "requires a module-local automatic function with an integral return");
  const auto &return_type = callee.getReturnType();
  if(
    package && !return_type.isSimpleBitVector() &&
    return_type.getCanonicalType().kind != SymbolKind::EnumType)
    fail(at, "runtime package function requires an integer or enum return");

  const auto formals = callee.getArguments();
  if(formals.size() != call.arguments().size())
    fail(at, "unbound runtime function arguments");
  const bool checked = checked_function(callee);
  const bool evaluated = evaluated_call == &call;
  if(
    checked &&
    (!evaluated || in_clocked_property || !locals.empty() ||
     !expanded_indices.empty()))
    fail(at, "cannot preserve evaluation path for a runtime diagnostic call");
  std::set<const Symbol *> written;
  const auto record_write = [&](const Expression &target)
  {
    target.visitSymbolReferences([&](const Expression &, const Symbol &symbol)
                                 { written.insert(&symbol); });
  };
  callee.getBody().visit(makeVisitor(
    [&](auto &visitor, const AssignmentExpression &assignment)
    {
      record_write(assignment.left());
      visitor.visitDefault(assignment);
    },
    [&](auto &visitor, const UnaryExpression &unary)
    {
      if(OpInfo::isLValue(unary.op))
        record_write(unary.operand());
      visitor.visitDefault(unary);
    }));

  auto id = name(callee);
  std::map<const VariableSymbol *, ConstantValue> constants;
  exprt::operandst arguments;
  for(std::size_t i = 0; i < formals.size(); ++i)
  {
    if(formals[i]->direction != ArgumentDirection::In)
      fail(formals[i]->location, "runtime function requires input formals");
    if(!formals[i]->getType().isIntegral())
      fail(formals[i]->location, "runtime function requires integral formals");
    const auto &actual = *call.arguments()[i];
    arguments.push_back(evaluated ? evaluated_expr(actual) : expr(actual));
    // Specialize only on immutable, known arguments. A loop bound or inner
    // function call can then use a value such as the caller's FP field width.
    if(!written.count(formals[i]))
    {
      auto value = eval_known(*call.arguments()[i]);
      if(value.isInteger() && (package || !value.integer().hasUnknown()))
      {
        // Hex strings can coalesce distinct X/Z patterns within a digit.
        const auto base =
          value.integer().hasUnknown() ? LiteralBase::Binary : LiteralBase::Hex;
        id += "$arg" + std::to_string(i) + "_" +
              value.integer().toString(base, false);
        constants.emplace(formals[i], std::move(value));
      }
    }
  }

  if(checked)
    id += "$diagnostic_call_" + std::to_string(next_diagnostic_call++);
  const auto result_type = type(callee.getReturnType(), at);
  const auto *existing = object.symbols.lookup(id);
  if(existing && existing->type.id() != ID_code)
    fail(at, "runtime function name conflicts with a bound symbol");
  if(!existing)
  {
    code_typet::parameterst parameters;
    for(const auto *formal : formals)
    {
      auto &symbol = add(
        *formal,
        type(formal->getType(), formal->location),
        id + "." + std::string(formal->name));
      symbol.is_lvalue = true;
      auto &parameter = parameters.emplace_back(symbol.type);
      parameter.set_identifier(symbol.name);
      parameter.set_base_name(symbol.base_name);
      parameter.set(ID_input, true);
    }
    auto &result = add(
      *callee.returnValVar, result_type, id + "." + std::string(callee.name));
    result.is_lvalue = true;
    const auto result_identifier = result.name;
    auto signature = code_typet(std::move(parameters), result_type);
    signature.set(ID_verilog_lifetime, ID_automatic);
    if(checked)
      signature.set("#vv_function_diagnostics", true);
    add(callee, signature, id);

    // Only the function body has its own lowering scope. Arguments already
    // refer to the caller's symbols and, in SVA, the caller's sample.
    std::optional<diagnostic_callt> caller;
    if(checked)
      caller = diagnostic_callt{
        diagnostic_call ? diagnostic_call->instance : name(*scope),
        diagnostic_call ? diagnostic_call->entry : at,
        at};
    auto saved_diagnostic_call =
      std::exchange(diagnostic_call, std::move(caller));
    const auto saved_has_diagnostic =
      std::exchange(function_has_diagnostic, false);
    const auto *saved_scope = std::exchange(scope, &callee);
    const auto *saved_function = std::exchange(function, &callee);
    auto saved_identifier = std::exchange(function_identifier, id);
    auto saved_constants =
      std::exchange(function_constants, std::move(constants));
    auto saved_locals = std::exchange(locals, {});
    auto saved_procedural = std::exchange(procedural_locals, {});
    auto saved_indices = std::exchange(expanded_indices, {});
    const auto saved_comb = std::exchange(in_always_comb, false);
    active_functions.insert(&callee);
    auto body = item(ID_block, {stmt(callee.getBody())});
    if(
      function_has_diagnostic &&
      !supplies_function_result(body, result_identifier))
      fail(
        callee.location,
        "runtime diagnostic function requires a defined return");
    active_functions.erase(&callee);
    function_has_diagnostic = saved_has_diagnostic;
    diagnostic_call = std::move(saved_diagnostic_call);
    in_always_comb = saved_comb;
    expanded_indices = std::move(saved_indices);
    procedural_locals = std::move(saved_procedural);
    locals = std::move(saved_locals);
    function_constants = std::move(saved_constants);
    function_identifier = std::move(saved_identifier);
    function = saved_function;
    scope = saved_scope;
    object.symbols.get_writeable_ref(id).value = std::move(body);
  }
  return node(
    ID_function_call,
    type(*call.type, at),
    {object.symbols.lookup_ref(id).symbol_expr(),
     item(ID_arguments, std::move(arguments))});
}

void compilert::finish_signal_metadata()
{
  if(signal_metadata.empty())
    return;

  auto &fields = object.metadata.add("signals").get_named_sub();
#if NAMED_SUB_IS_FORWARD_LIST
  // The map uses the same identifier order as the named-sub list.
  // Append in that order without searching for each insertion point.
  auto tail = fields.before_begin();
  for(auto &[id, info] : signal_metadata)
    tail = fields.emplace_after(tail, id, std::move(info));
  signal_metadata.clear();
#else
  fields = std::move(signal_metadata);
#endif
}

void compilert::module(const InstanceSymbol &i, bool top)
{
  auto previous_scope = scope;
  scope = &i;
  auto &occurrence = object.metadata.add("instances").add(name(i));
  occurrence.id("instance");
  occurrence.set("path", i.getHierarchicalPath());
  occurrence.set("definition", std::string(i.getDefinition().name));
  occurrence.add("definition_location") = loc(i.getDefinition().location);
  occurrence.add(ID_C_source_location) = loc(i.location);
  auto id = top ? "Verilog::" + std::string(i.name) : name(i) + "$module";
  auto &inst = add(i, verilog_module_instance_typet());
  inst.value = verilog_module_instancet(id);
  module_typet mt;
  exprt items = item(ID_verilog_module);
  std::map<const Symbol *, const PortSymbol *> ports;
  for(auto &s : i.body.members())
    if(s.kind == SymbolKind::Port)
    {
      auto &p = s.as<PortSymbol>();
      if(!p.internalSymbol)
        fail(p.location, "missing internal port");
      ports.emplace(p.internalSymbol, &p);
      mt.ports().emplace_back(
        name(*p.internalSymbol),
        std::string(p.name),
        type(p.getType(), p.location),
        p.direction == ArgumentDirection::In ? ID_input : ID_output);
    }
  if(clock_gate && clock_gate->sync == &i)
  {
    for(const auto &[signal, port] : ports)
      declare(signal->as<ValueSymbol>(), port, items);
    emit_clock_gate(items);
  }
  else
  {
    const clock_gate_branch_t *branch = nullptr;
    if(clock_gate)
      for(const auto &[output, entry] : clock_gate->branches)
        if(entry.instance == &i)
          branch = &entry;
    if(branch)
    {
      for(const auto &[signal, port] : ports)
        declare(signal->as<ValueSymbol>(), port, items);
      emit_clock_gate_branch(*branch, items);
    }
    else
      members(i.body, ports, items);
  }
  if(clock_gate && top)
    emit_clock_environment(items);
  symbolt mod(id, mt, ID_Verilog);
  mod.module = id;
  mod.base_name = std::string(i.getDefinition().name);
  mod.pretty_name = i.getHierarchicalPath();
  mod.value = std::move(items);
  mod.location = loc(i.location);
  scope = previous_scope;
  if(object.symbols.add(mod))
    fail(i.location, "duplicate module " + id);
}
void compilert::members(const Scope &body, const port_mapt &ports, exprt &items)
{
  const auto lower_generate_scope = [&](const GenerateBlockSymbol &block)
  {
    const auto *enclosing = scope;
    scope = &block;
    members(block, {}, items);
    scope = enclosing;
  };

  // Declare before translating initializers and statements. Expression references
  // use the bound slang symbol and its type, including forward references.
  for(auto &s : body.members())
    if(
      s.kind == SymbolKind::Variable || s.kind == SymbolKind::Net ||
      s.kind == SymbolKind::Parameter)
      declare(
        s.as<ValueSymbol>(), ports.count(&s) ? ports.at(&s) : nullptr, items);
  for(auto &s : body.members())
  {
    switch(s.kind)
    {
    case SymbolKind::GenerateBlock:
    {
      auto &block = s.as<GenerateBlockSymbol>();
      if(!block.isUninstantiated)
        lower_generate_scope(block);
      break;
    }
    case SymbolKind::GenerateBlockArray:
      for(auto *entry : s.as<GenerateBlockArraySymbol>().entries)
        lower_generate_scope(*entry);
      break;
    // A called constant function is evaluated in its elaborated instance.
    case SymbolKind::Subroutine:
    case SymbolKind::Genvar:
    case SymbolKind::Port:
    case SymbolKind::Variable:
    case SymbolKind::Parameter:
    case SymbolKind::Net:
    case SymbolKind::StatementBlock:
    case SymbolKind::WildcardImport:
    case SymbolKind::ExplicitImport:
    // Each use already has the effective Slang type from its instance.
    // A type parameter, like a typedef, has no RTL symbol or module item.
    case SymbolKind::TypeParameter:
    case SymbolKind::TypeAlias:
    case SymbolKind::EmptyMember:
      break;
    case SymbolKind::Property:
      // Slang expands the body at each reference in the assertion AST.
      break;
    case SymbolKind::TransparentMember:
      // Names hoisted from a local enum refer to its existing value symbols.
      if(s.as<TransparentMemberSymbol>().wrapped.kind != SymbolKind::EnumValue)
        fail(s.location, "unsupported transparent module member");
      break;
    case SymbolKind::Instance:
    {
      auto &child = s.as<InstanceSymbol>();
      auto cid = name(child) + "$module";
      exprt inner = item(ID_inst);
      inner.set(ID_identifier, name(child));
      inner.set(ID_base_name, std::string(child.name));
      inner.set(ID_module_identifier, cid);
      inner.add_source_location() = loc(child.location);
      for(auto *c : child.getPortConnections())
      {
        if(c->port.kind != SymbolKind::Port)
          fail(
            child.location,
            "unsupported child port " + std::string(c->port.name));
        auto &p = c->port.as<PortSymbol>();
        if(!p.internalSymbol || p.isNullPort)
          fail(child.location, "unbound child port " + std::string(p.name));
        if(
          p.direction != ArgumentDirection::In &&
          p.direction != ArgumentDirection::Out)
          fail(p.location, "unsupported port direction");
        auto *e = c->getExpression();
        // An open output has a formal and its original driver inside the
        // child, but no receiving expression in the parent.
        if(!e && p.direction == ArgumentDirection::Out)
          continue;
        auto formal = symbol_exprt(name(*p.internalSymbol), type(p.getType()));
        if(!e)
        {
          const auto ports = child.body.getPortList();
          if(std::find(ports.begin(), ports.end(), &p) == ports.end())
            fail(child.location, "unbound child port " + std::string(p.name));
          // Slang returns a value when an input default applies. Here the
          // formal itself is the undriven net, with no parent-side actual.
          formal.add_source_location() = loc(p.location);
          inner.operands().push_back(
            item(ID_verilog_named_port_connection, {formal, nil_exprt{}})
              .with_source_location(loc(child.location)));
          continue;
        }
        if(e->bad())
          fail(
            e->sourceRange.start(), "unbound child port " + std::string(p.name));
        if(e->kind == ExpressionKind::Assignment)
          e = &e->as<AssignmentExpression>().left();
        auto v =
          gated_clock(*e)
            ? symbol_exprt{name(*e->getSymbolReference()), type(*e->type)}
          : p.direction == ArgumentDirection::In ? expr(*e)
                                                 : lhs(*e);
        inner.operands().push_back(
          item(ID_verilog_named_port_connection, {formal, v}));
      }
      module(child, false);
      auto outer = item(ID_inst, {std::move(inner)});
      outer.set(ID_module, std::string(child.getDefinition().name));
      items.operands().push_back(std::move(outer));
      break;
    }
    case SymbolKind::ContinuousAssign:
    {
      auto &ca = s.as<ContinuousAssignSymbol>();
      auto &a = ca.getAssignment().as<AssignmentExpression>();
      const auto strengths = ca.getDriveStrength();
      if(strengths.first || strengths.second)
        fail(s.location, "unsupported driver strength");
      if(ca.getDelay())
        fail(s.location, "delayed continuous assign");
      const auto *target = scalar_clock_signal(&a.left());
      const auto link = clock_links.find(target);
      // A pass-through of a registered gate can carry its modeled clock to
      // another event. Other uses still go through the clock-data check.
      const bool gated_alias =
        link != clock_links.end() && link->second.driver == &ca &&
        gated_clock(a.left());
      const auto signal = [&](const ValueSymbol &value, const Expression &e)
      {
        return symbol_exprt{name(value), type(value.getType())}
          .with_source_location(loc(e.sourceRange.start()));
      };
      auto equality = gated_alias
                        ? equal_exprt{
                            signal(*target, a.left()),
                            signal(*link->second.source, a.right())}
                        : equal_exprt{lhs(a.left()), evaluated_expr(a.right())};
      auto assign = item(ID_continuous_assign, {std::move(equality)});
      assign.add_source_location() = loc(s.location);
      items.operands().push_back(std::move(assign));
      break;
    }
    case SymbolKind::ProceduralBlock:
    {
      auto &p = s.as<ProceduralBlockSymbol>();
      auto &body = p.getBody();
      if(p.procedureKind == ProceduralBlockKind::Final)
      {
        require_empty_final(body);
        break;
      }
      if(body.kind == StatementKind::Block)
      {
        auto &block = body.as<BlockStatement>();
        if(
          block.body.kind == StatementKind::ConcurrentAssertion &&
          block.blockSymbol)
        {
          property(
            block.body.as<ConcurrentAssertionStatement>(),
            *block.blockSymbol,
            items);
          break;
        }
      }
      auto kind = toString(p.procedureKind);
      irep_idt op;
      if(kind == "AlwaysFF")
        op = ID_verilog_always_ff;
      else if(kind == "AlwaysComb")
        op = ID_verilog_always_comb;
      else if(kind == "Initial")
        op = ID_initial;
      else if(kind == "Always")
        op = ID_verilog_always;
      else
      {
        auto diagnostic = "unsupported procedure " + std::string(kind);
        if(clock_gate)
          diagnostic += " in " + scope->getHierarchicalPath();
        fail(s.location, diagnostic);
      }
      // An outer @* responds to the implicit combinational sensitivity set.
      // Explicit edge controls retain their resolved signals.
      const auto *timed = body.as_if<TimedStatement>();
      exprt statement;
      const bool level_combinational =
        kind == "Always" && timed && checked_level_event(p, *timed);
      in_always_comb_procedure =
        p.procedureKind == ProceduralBlockKind::AlwaysComb;
      in_always_comb = in_always_comb_procedure || level_combinational;
      const auto *event =
        timed ? timed->timing.as_if<SignalEventControl>() : nullptr;
      in_posedge_process = (kind == "Always" || kind == "AlwaysFF") && event &&
                           event->edge == EdgeKind::PosEdge &&
                           !event->iffCondition;
      auto gated = timed ? gated_statement(p, *timed, items) : std::nullopt;
      if(gated)
        statement = std::move(*gated);
      else if(
        kind == "Always" && timed &&
        (level_combinational ||
         timed->timing.kind == TimingControlKind::ImplicitEvent))
        statement = item(
          ID_event_guard,
          {typecast_exprt(item(ID_verilog_star_event), bool_typet()),
           stmt(timed->stmt)});
      else if(
        (kind == "Always" || kind == "AlwaysFF") && timed &&
        timed->timing.kind == TimingControlKind::EventList)
        statement = clock_reset_block(*timed);
      else
        statement = stmt(body, p.procedureKind == ProceduralBlockKind::Initial);
      in_always_comb = false;
      in_always_comb_procedure = false;
      in_posedge_process = false;
      auto process = item(op, {std::move(statement)});
      process.add_source_location() = loc(s.location);
      items.operands().push_back(std::move(process));
      break;
    }
    default:
      fail(
        s.location,
        "unsupported module member " + std::string(toString(s.kind)));
    }
  }
}
} // namespace vv

int compile_design(int argc, char **argv)
{
  using namespace vv;
  if(argc < 4)
  {
    std::cerr
      << "usage: goto-vv compile OUTPUT [-mfcu|-sfcu] "
         "[--assert-diagnostic-tasks=warning,error,fatal] [--assert-case-qualifiers] "
         "[slang options] INPUT...\n";
    return 2;
  }
  try
  {
    if(
      VersionInfo::getMajor() != 11 || VersionInfo::getMinor() != 0 ||
      VersionInfo::getPatch() != 0)
      throw std::runtime_error("goto-vv schema 1 requires slang 11.0.0");
    driver::Driver driver;
    driver.addStandardArgs();
    std::optional<std::string> clock_gate_contract;
    driver.cmdLine.add(
      "--clock-gate-contract",
      clock_gate_contract,
      "Use an explicit temporary clock gate contract",
      "<file>");
    std::optional<std::string> diagnostic_tasks;
    driver.cmdLine.add(
      "--assert-diagnostic-tasks",
      diagnostic_tasks,
      "Assert when selected procedural diagnostic tasks execute",
      "warning,error,fatal");
    std::optional<bool> case_qualifiers;
    driver.cmdLine.add(
      "--assert-case-qualifiers",
      case_qualifiers,
      "Assert overlap and coverage requirements of procedural case qualifiers");
    driver.cmdLine.addRenameCommand("-mfcu,--single-unit");
    driver.cmdLine.addRenameCommand("-sfcu,--single-unit=false");
    if(
      !driver.parseCommandLine(argc - 1, argv + 1) ||
      !driver.processOptions() || !driver.parseAllSources())
      return 2;
    std::set<std::string_view> tasks;
    if(diagnostic_tasks)
    {
      std::string_view remaining = *diagnostic_tasks;
      for(;;)
      {
        const auto comma = remaining.find(',');
        const auto task = remaining.substr(0, comma);
        if(
          (task != "warning" && task != "error" && task != "fatal") ||
          !tasks.insert(task).second)
          throw std::runtime_error(
            "--assert-diagnostic-tasks expects a comma-separated selection "
            "of warning, error, and fatal");
        if(comma == std::string_view::npos)
          break;
        remaining.remove_prefix(comma + 1);
      }
    }
    auto c = driver.createCompilation();
    driver.reportCompilation(*c, true);
    if(driver.diagEngine.getNumErrors() != 0)
    {
      (void)driver.reportDiagnostics(true);
      return 2;
    }
    analysis::AnalysisManager am(
      driver.getAnalysisOptions(), driver.threadPool);
    compilert lower(driver.sourceManager, am);
    lower.assert_warnings = tasks.count("warning");
    lower.assert_errors = tasks.count("error");
    lower.assert_fatals = tasks.count("fatal");
    lower.assert_case_qualifiers = case_qualifiers.value_or(false);
    std::mutex lock;
    am.addListener(
      [&](const analysis::AnalyzedAssertion &a)
      {
        if(
          auto p =
            std::get_if<const ConcurrentAssertionStatement *>(&a.astNode))
        {
          std::lock_guard guard(lock);
          lower.clocks[*p] = a.getSemanticLeadingClock();
        }
      });
    c->freeze();
    am.analyze(*c);
    c->unfreeze();
    driver.diagEngine.issue(am.getDiagnostics());
    if(!driver.reportDiagnostics(true))
      return 2;
    auto tops = c->getRoot().topInstances;
    if(tops.size() != 1)
      throw std::runtime_error("expected a single top");
    auto &top = *tops.front();
    auto &meta = lower.object.metadata;
    meta.set("top", std::string(top.name));
    meta.set("slang_version", VersionInfo::getVersionString());
    auto &options = meta.add("compile_options");
    for(int i = 2; i < argc; i++)
      options.get_sub().emplace_back(argv[i]);
    meta.set("stage", "compiled");
    meta.set("undriven", "seq");
    meta.set("sampling", sampling);
    meta.add(ID_C_source_location) = lower.loc(top.location);
    lower.index_clock_links(top);
    if(clock_gate_contract)
    {
      lower.load_clock_gate(*clock_gate_contract, top);
      meta.set("stage", "clock-gate-compiled");
      std::cerr << lower.object.clock_gate_description() << '\n';
    }
    lower.module(top, true);
    lower.finish_signal_metadata();
    if(lower.object.metadata.find("clock_gate_contract")
         .find("independent_resets")
         .is_not_nil())
      std::cerr << lower.object.clock_gate_description() << '\n';
    lower.object.validate(false);
    lower.object.write(argv[1]);
    for(const auto &[id, property] : meta.find("properties").get_named_sub())
    {
      const auto &task = property.get("diagnostic_task");
      const bool qualifier = property.get("origin") == "case-qualifier";
      if(task.empty() && !qualifier)
        continue;
      const auto &symbol = lower.object.symbols.lookup_ref(id);
      const auto &where = symbol.location;
      std::cout << where.get_file() << ':' << where.get_line() << ':'
                << where.get_column()
                << (qualifier ? ": case qualifier assertion "
                              : ": diagnostic assertion ")
                << symbol.pretty_name;
      if(!task.empty())
        std::cout << " (" << task << ')';
      if(property.get("origin") == "function-diagnostic-task")
      {
        const auto &site = static_cast<const source_locationt &>(
          property.find("function_location"));
        std::cout << " at " << site.get_file() << ':' << site.get_line() << ':'
                  << site.get_column();
      }
      std::cout << '\n';
    }
    return 0;
  }
  catch(const std::exception &e)
  {
    std::cerr << e.what() << '\n';
    return 2;
  }
}
