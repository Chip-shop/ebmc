/*******************************************************************\

Module: Verilog Synthesis

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <util/ebmc_util.h>

#include "verilog_expr.h"
#include "verilog_typecheck.h"

/*******************************************************************\

Function: verilog_typecheckt::verilog_interpreter

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<exprt>
verilog_typecheckt::verilog_interpreter(const verilog_statementt &statement)
{
  if(statement.id() == ID_verilog_blocking_assign)
  {
    const verilog_blocking_assignt &assign=
      to_verilog_blocking_assign(statement);

    exprt rhs = elaborate_constant_expression(assign.rhs());
    if(!rhs.is_constant())
    {
      throw errort().with_location(assign.rhs().source_location())
        << "right-hand side of assignment is not constant";
    }

    if(assign.lhs().id()==ID_symbol)
    {
      const irep_idt &identifier = to_symbol_expr(assign.lhs()).identifier();
      vars[identifier]=rhs;

#if 0
      status() << "ASSIGN " << identifier << " <- " << to_string(rhs) << eom;
#endif
    }
  }
  else if(statement.id()==ID_block)
  {
    for(const auto & s : statement.operands())
      if(auto result = verilog_interpreter(to_verilog_statement(s)))
        return result;
  }
  else if(statement.id()==ID_for)
  {
    const verilog_fort &verilog_for=to_verilog_for(statement);

    for(auto &init : verilog_for.initialization())
      if(auto result = verilog_interpreter(init))
        return result;

    while(true)
    {
      exprt cond = elaborate_constant_expression(verilog_for.condition());

      if(cond == false)
        break;
      else if(cond == true)
      {
      }
      else
      {
        mp_integer cond_i;

        if(to_integer_non_constant(cond, cond_i))
        {
          throw errort().with_location(verilog_for.source_location())
            << "for condition is not constant: " << cond.pretty();
        }

        if(cond_i==0) break;
      }

      if(auto result = verilog_interpreter(verilog_for.body()))
        return result;
      if(auto result = verilog_interpreter(verilog_for.inc_statement()))
        return result;
    }
  }
  else if(statement.id() == ID_if)
  {
    const verilog_ift &verilog_if = to_verilog_if(statement);

    exprt cond = elaborate_constant_expression(verilog_if.cond());

    bool taken;

    if(cond == true)
      taken = true;
    else if(cond == false)
      taken = false;
    else
    {
      mp_integer cond_i;

      if(to_integer_non_constant(cond, cond_i))
      {
        throw errort().with_location(verilog_if.source_location())
          << "if condition is not constant: " << cond.pretty();
      }

      taken = (cond_i != 0);
    }

    if(taken)
      return verilog_interpreter(verilog_if.then_case());
    else if(verilog_if.has_else_case())
      return verilog_interpreter(verilog_if.else_case());
  }
  else if(statement.id() == ID_return)
  {
    const auto &ret = to_verilog_return(statement);
    auto value = elaborate_constant_expression(ret.value());
    if(!value.is_constant())
      throw errort{}.with_location(ret.source_location())
        << "constant function return value is not constant";
    return value;
  }
  else if(statement.id() == ID_skip)
  {
    // null statement
  }
  else if(statement.id() == ID_verilog_case)
  {
    // 1800-2017 12.5: the first matching case item is executed,
    // otherwise the default item, if any.
    const auto &verilog_case = to_verilog_case(statement);

    auto to_int = [this](const exprt &expr, const source_locationt &location)
    {
      exprt value = elaborate_constant_expression(expr);
      mp_integer value_i;

      if(to_integer_non_constant(value, value_i))
      {
        throw errort().with_location(location)
          << "case expression is not constant: " << value.pretty();
      }

      return value_i;
    };

    const auto &case_operand = verilog_case.case_operand();
    const mp_integer operand =
      to_int(case_operand, case_operand.source_location());

    const verilog_case_itemt *default_item = nullptr;
    const verilog_case_itemt *match = nullptr;

    for(auto op_it = std::next(verilog_case.operands().begin());
        op_it != verilog_case.operands().end() && !match;
        ++op_it)
    {
      const auto &item = to_verilog_case_item(*op_it);

      if(item.is_default())
      {
        default_item = &item;
        continue;
      }

      for(auto &value : item.case_value().operands())
      {
        if(to_int(value, value.source_location()) == operand)
        {
          match = &item;
          break;
        }
      }
    }

    if(!match)
      match = default_item;

    if(match)
      verilog_interpreter(match->case_statement());
  }
  else
  {
    throw errort().with_location(statement.source_location())
      << "Don't know how to interpret statement `" << statement.id() << '\'';
  }
  return {};
}
