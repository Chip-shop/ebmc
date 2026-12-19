#include <slang/ast/ASTContext.h>
#include <slang/ast/EvalContext.h>
#include <slang/ast/symbols/SubroutineSymbols.h>
#include <slang/syntax/AllSyntax.h>

#include "slang_lowering.h"

namespace slang_to_ebmc
{
// EBMC retains the spelling of a returned literal on a constant parameter.
// Use slang's evaluation of preceding statements to determine reachability.
// The evaluated parameter value itself always comes from getValue().
void loweringt::constant_call_spelling(const CallExpression &call, exprt &value)
  const
{
  if(call.isSystemCall())
    return;
  const auto &sub = *std::get<const SubroutineSymbol *>(call.subroutine);
  const auto &body = sub.getBody();
  const Statement *single = &body;
  const auto *list = body.as_if<StatementList>();
  const auto statements =
    list ? list->list : std::span<const Statement *const>{&single, 1};
  for(const auto *stmt : statements)
  {
    const auto *ret = stmt->as_if<ReturnStatement>();
    if(!ret)
      continue;
    if(
      !ret->expr || ret->expr->kind != ExpressionKind::IntegerLiteral ||
      !ret->expr->syntax || !sub.returnValVar)
      return;
    EvalContext eval(current.scope->asSymbol());
    std::vector<ConstantValue> args;
    for(const auto *actual : call.arguments())
      args.push_back(actual->eval(eval));
    if(
      args.size() != sub.getArguments().size() ||
      !eval.pushFrame(sub, call.sourceRange.start(), LookupLocation::max))
      gap(sub.location, "constant function arguments");
    for(size_t i = 0; i < args.size(); ++i)
      eval.createLocal(sub.getArguments()[i], std::move(args[i]));
    eval.createLocal(sub.returnValVar);
    for(const auto *prior : statements)
    {
      if(prior == stmt)
      {
        value.set("#verilog_value", spelling(*ret->expr));
        break;
      }
      if(prior->eval(eval) != Statement::EvalResult::Success)
        break;
    }
    eval.popFrame();
    return;
  }
}

// Native hierarchical_identifier appends the active named blocks to the
// full function or task identifier. The implicit return slot is the exception.
std::string loweringt::frame_suffix(const SubroutineSymbol &sub) const
{
  return std::string(sub.name) + "." +
         current.prefix.substr(current.instance_prefix_length);
}

irep_idt loweringt::local_lifetime(const VariableSymbol &var)
{
  const auto *syntax = var.getSyntax();
  const auto *data = syntax && syntax->parent
                       ? syntax->parent->as_if<syntax::DataDeclarationSyntax>()
                       : nullptr;
  if(data)
    for(const auto token : data->modifiers)
    {
      if(token.kind == parsing::TokenKind::AutomaticKeyword)
        return ID_automatic;
      if(token.kind == parsing::TokenKind::StaticKeyword)
        return ID_static;
    }
  return {};
}

bool design_indext::index_calls(const SubroutineSymbol &sub)
{
  // An edge back to a subroutine still being visited closes a cycle.
  const auto [it, first] = reaches_recursion.emplace(&sub, true);
  if(!first)
    return it->second;
  bool recursive = false;
  sub.getBody().visit(makeVisitor(
    [&](auto &visitor, const CallExpression &call)
    {
      if(!call.isSystemCall() && !call.thisClass())
        recursive |=
          index_calls(*std::get<const SubroutineSymbol *>(call.subroutine));
      visitor.visitDefault(call);
    },
    [&](auto &visitor, const ReturnStatement &stmt)
    {
      if(stmt.expr)
        value_returns.insert(&sub);
      visitor.visitDefault(stmt);
    }));
  it->second = recursive;
  return recursive;
}

void loweringt::check_recursion(const SubroutineSymbol &sub) const
{
  // The RTL builder substitutes even the unselected operands of an
  // expression. Require a statement-level base case and no fallthrough.
  const auto *branch = sub.getBody().as_if<ConditionalStatement>();
  if(!branch || !branch->ifFalse || !sub.returnValVar)
    gap(sub.location, "recursive call chain with early return");
  const auto terminal = [&](const Statement &arm)
  {
    if(const auto *ret = arm.as_if<ReturnStatement>())
      return ret->expr != nullptr;
    const auto *stmt = arm.as_if<ExpressionStatement>();
    const auto *assign =
      stmt ? stmt->expr.as_if<AssignmentExpression>() : nullptr;
    const auto *lhs =
      assign ? assign->left().as_if<NamedValueExpression>() : nullptr;
    return lhs && &lhs->symbol == sub.returnValVar &&
           !assign->isNonBlocking() && !assign->op;
  };
  if(!terminal(branch->ifTrue) || !terminal(*branch->ifFalse))
    gap(sub.location, "recursive call chain with early return");
  sub.getBody().visit(makeVisitor(
    [&](auto &, const ConditionalExpression &expr)
    { gap(expr.sourceRange.start(), "recursive conditional expression"); },
    [&](auto &visitor, const BinaryExpression &expr)
    {
      if(OpInfo::isShortCircuit(expr.op))
        gap(expr.sourceRange.start(), "recursive short-circuit expression");
      visitor.visitDefault(expr);
    }));
}

void loweringt::check_subroutine_exit(SourceLocation at) const
{
  const auto &sub = *current.subroutine;
  if(sub.returnValVar && current.unwritten_locals.count(sub.returnValVar))
    gap(at, "unassigned function result");
  for(const auto *arg : sub.getArguments())
    if(
      arg->direction == ArgumentDirection::Out &&
      current.unwritten_locals.count(arg))
      gap(at, "unassigned output argument");
}

// Register signatures before lowering any body, including mutually visible
// functions. Each instance has its own slang symbols and native prefix.
void loweringt::declare_subroutine(
  const SubroutineSymbol &sub,
  design_indext &builder)
{
  const auto *syntax = sub.getSyntax();
  const auto *decl =
    syntax ? syntax->as_if<syntax::FunctionDeclarationSyntax>() : nullptr;
  if(!decl || sub.thisVar || sub.name.empty())
    gap(sub.location, "subroutine declaration");
  const auto &proto = *decl->prototype;
  const bool task = sub.subroutineKind == SubroutineKind::Task;
  if(task && proto.lifetime)
    gap(sub.location, "explicit task lifetime");
  if(builder.index_calls(sub))
    check_recursion(sub);

  typet result{ID_verilog_void};
  if(task)
    result = empty_typet{};
  else if(sub.returnValVar)
    result = type(sub.getReturnType(), sub.location, sub.returnValVar);

  const std::string name{sub.name};
  auto symbol = named_symbol(name, code_typet{{}, result}, sub.location);
  identifiers.emplace(&sub, symbol.name);
  add(std::move(symbol));
  auto &code =
    to_code_type(symbols.get_writeable_ref(identifiers.at(&sub)).type);
  sub.getBody().visit(makeVisitor(
    [&](auto &, const VariableDeclStatement &local)
    {
      if(local_lifetime(local.symbol) == ID_static)
        code.set("verilog_has_static_locals", true);
    }));
  if(proto.lifetime)
    code.set(
      ID_verilog_lifetime,
      sub.defaultLifetime == VariableLifetime::Automatic ? ID_automatic
                                                         : ID_static);

  // Native collects ANSI formals before the return slot and old-style
  // body declarations after it. This order fixes exported netlist IDs.
  const auto length = current.prefix.size();
  const auto add_slot = [&]
  {
    if(!sub.returnValVar)
      return;
    current.prefix += name + ".";
    auto slot = named_symbol(name, result, sub.location);
    slot.is_lvalue = true;
    identifiers.emplace(sub.returnValVar, slot.name);
    add(std::move(slot));
    current.prefix.resize(length);
  };
  if(!proto.portList)
    add_slot();
  current.prefix += frame_suffix(sub);
  for(const auto *arg : sub.getArguments())
  {
    check_attributes(*arg);
    if(
      arg->direction == ArgumentDirection::Ref || arg->getMergedVariable() ||
      arg->getDefaultValue())
      gap(arg->location, "reference, redeclared or default formal");
    auto formal = named_symbol(
      std::string(arg->name),
      type(arg->getType(), arg->location, arg),
      arg->location);
    formal.is_lvalue = true;
    formal.is_input = arg->direction != ArgumentDirection::Out;
    formal.is_output = arg->direction != ArgumentDirection::In;
    auto &p = code.parameters().emplace_back(formal.type);
    p.set_base_name(formal.base_name);
    p.set_identifier(formal.name);
    p.set(ID_input, formal.is_input);
    p.set(ID_output, formal.is_output);
    identifiers.emplace(arg, formal.name);
    add(std::move(formal));
  }
  current.prefix.resize(length);
  if(proto.portList)
    add_slot();
}

void loweringt::subroutine_item(const SubroutineSymbol &sub)
{
  const auto &syntax = sub.getSyntax()->as<syntax::FunctionDeclarationSyntax>();
  const auto &proto = *syntax.prototype;
  const bool task = sub.subroutineKind == SubroutineKind::Task;
  verilog_function_or_task_declt decl{task ? ID_task : ID_function};
  decl.add_source_location() = location(sources, sub.location);
  const auto &identifier = identifiers.at(&sub);
  auto &d = decl.declarators().emplace_back();
  d.id(ID_verilog_identifier);
  d.set(ID_base_name, std::string(sub.name));
  d.set(ID_scope, current.lexical_prefix);
  d.identifier(identifier);
  if(!task)
  {
    auto &lifetime = decl.add(ID_verilog_lifetime);
    if(proto.lifetime)
      lifetime.id(
        sub.defaultLifetime == VariableLifetime::Automatic ? ID_automatic
                                                           : ID_static);
    if(!sub.returnValVar)
      decl.type() = typet{ID_verilog_void};
    else if(auto raw = declaration_type(proto.returnType.get()))
      decl.type() = std::move(*raw);
    else
      gap(sub.location, "function result type");
  }

  const auto *outer = current.scope;
  const auto length = current.prefix.size();
  const auto lexical = current.lexical_prefix.size();
  current.prefix += frame_suffix(sub);
  current.lexical_prefix += std::string(sub.name) + ".";
  current.scope = &sub;
  current.subroutine = &sub;
  if(sub.returnValVar)
    current.unwritten_locals.insert(sub.returnValVar);
  const auto args = sub.getArguments();
  if(proto.portList && proto.portList->ports.size() != args.size())
    gap(sub.location, "subroutine port list");
  if(proto.portList)
    decl.ports();
  decl.declarations();
  for(size_t i = 0; i < args.size(); ++i)
  {
    const auto &arg = *args[i];
    if(arg.direction == ArgumentDirection::Out)
      current.unwritten_locals.insert(&arg);
    const auto *written = arg.getDeclaredType()->getTypeSyntax();
    bool implicit = false;
    if(proto.portList)
    {
      const auto *port =
        proto.portList->ports[i]->as_if<syntax::FunctionPortSyntax>();
      if(!port || port->varKeyword || !port->attributes.empty())
        gap(arg.location, "subroutine port syntax");
      written = port->dataType;
      implicit = !port->direction;
    }
    verilog_declt port;
    port.set_class(
      implicit                                  ? ID_verilog_no_direction
      : arg.direction == ArgumentDirection::In  ? ID_input
      : arg.direction == ArgumentDirection::Out ? ID_output
                                                : ID_inout);
    if(!written)
      port.type() = typet{ID_nil};
    else if(auto raw = declaration_type(written))
      port.type() = std::move(*raw);
    else
      gap(arg.location, "subroutine port type");
    auto &formal = port.declarators().emplace_back();
    formal.id(ID_declarator);
    const auto *previous = outer->find(arg.name);
    const bool shadow =
      previous &&
      sources.isBeforeInCompilationUnit(previous->location, arg.location)
        .value_or(false);
    formal.set(
      ID_scope,
      shadow ? current.lexical_prefix.substr(0, lexical) + std::string(arg.name)
             : current.lexical_prefix);
    formal.set(ID_base_name, std::string(arg.name));
    if(proto.portList)
      decl.ports().push_back(std::move(port));
    else
    {
      const auto &s = symbols.lookup_ref(identifiers.at(&arg));
      formal.identifier(s.name);
      formal.type() = s.type;
      decl.declarations().push_back(std::move(port));
    }
  }

  for(const auto &member : sub.members())
  {
    check_attributes(member);
    if(
      &member == sub.returnValVar ||
      member.kind == SymbolKind::FormalArgument ||
      member.kind == SymbolKind::StatementBlock)
      continue;
    if(member.kind != SymbolKind::Variable)
      gap(
        member.location,
        "subroutine member " + std::string(toString(member.kind)));
  }

  auto &body = decl.body();
  const auto emit = [&](const Statement &stmt)
  {
    if(const auto *local = stmt.as_if<VariableDeclStatement>())
    {
      auto item = local_variable(local->symbol, false);
      decl.declarations().push_back(to_verilog_decl(item));
      return;
    }
    body.statements().push_back(statement(stmt));
  };
  const auto &bound = sub.getBody();
  if(const auto *list = bound.as_if<StatementList>())
  {
    for(const auto *stmt : list->list)
      emit(*stmt);
  }
  else
    emit(bound);
  check_subroutine_exit(sub.location);
  auto &value = symbols.get_writeable_ref(identifier).value;
  value = body;
  value.add(ID_verilog_declarations) = decl.find(ID_verilog_declarations);
  current.items.module_items().push_back(std::move(decl));
  current.unwritten_locals.clear();
  current.prefix.resize(length);
  current.lexical_prefix.resize(lexical);
  current.scope = outer;
  current.subroutine = nullptr;
  current.last_declaration = nullptr;
}

verilog_function_callt
loweringt::call(const CallExpression &expr, bool as_statement) const
{
  const auto at = expr.sourceRange.start();
  if(expr.isSystemCall() || expr.thisClass())
    gap(at, "system or method call");
  const auto *sub = std::get<const SubroutineSymbol *>(expr.subroutine);
  const auto binding = identifiers.find(sub);
  if(binding == identifiers.end())
    gap(at, "unbound subroutine " + std::string(sub->name));
  if(
    const auto *syntax =
      expr.syntax ? expr.syntax->as_if<syntax::InvocationExpressionSyntax>()
                  : nullptr)
  {
    if(
      !syntax->attributes.empty() ||
      syntax->left->kind != syntax::SyntaxKind::IdentifierName)
      gap(at, "qualified or attributed subroutine call");
    if(as_statement && syntax->arguments)
      for(const auto *arg : syntax->arguments->parameters)
        if(arg->kind != syntax::SyntaxKind::OrderedArgument)
          gap(at, "named statement argument");
  }
  // The native statement-call path has no return slot for an explicit
  // return expression. Assignment to the function name remains valid.
  if(as_statement && design.value_returns.count(sub))
    gap(at, "discarded function return expression");
  if(!current.subroutine && design.reaches_recursion.at(sub))
  {
    // Native expands calls in RTL. Admit recursion only when slang can
    // establish a finite result at this entry, retaining the original call.
    if(!sub->returnValVar || sub->hasOutputArgs())
      gap(at, "recursive task or output call");
    EvalContext eval(current.scope->asSymbol());
    const auto value = expr.eval(eval);
    if(!value.isInteger() || value.integer().hasUnknown())
      gap(at, "nonconstant recursion");
  }
  if(!as_statement && !sub->returnValVar)
    gap(at, "task or void function used as an expression");
  const auto &symbol = symbols.lookup_ref(binding->second);
  const auto &code = to_code_type(symbol.type);
  const auto args = expr.arguments();
  if(args.size() != code.parameters().size())
    gap(at, "argument count");
  verilog_function_callt result;
  result.function() = symbol.symbol_expr();
  if(!as_statement)
    result.type() = code.return_type();
  for(size_t i = 0; i < args.size(); ++i)
  {
    const auto &formal = code.parameters()[i];
    if(formal.get_bool(ID_output))
    {
      // Slang wraps output actuals as assignments. Only the destination
      // belongs in the native argument list. RTL performs copy-back.
      const auto *assignment = args[i]->as_if<AssignmentExpression>();
      if(!assignment)
        gap(at, "output argument");
      auto target = expression(assignment->left(), !formal.get_bool(ID_input));
      if(!same_layout(target.type(), formal.type()))
        gap(at, "output conversion");
      result.arguments().push_back(std::move(target));
    }
    else
      result.arguments().push_back(assignment_value(*args[i], formal.type()));
  }
  result.add_source_location() = location(sources, at);
  return result;
}
} // namespace slang_to_ebmc
