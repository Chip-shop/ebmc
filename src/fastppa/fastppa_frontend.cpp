/*******************************************************************\

Module: FastPPA Frontend (Verilog parsing + transition system)

Author: Kiro

\*******************************************************************/

#include "fastppa_frontend.h"

#include <util/cmdline.h>
#include <util/std_expr.h>

#include <ebmc/ebmc_error.h>
#include <verilog/verilog_ebmc_language.h>

#include <unordered_map>

/// The transition system gives the value of a variable as a list of guarded
/// assignments, e.g., !a && b ? y : a ? x : old.  The area of the guards
/// would be counted, whereas synthesis yields nested multiplexers, here
/// a ? x : b ? y : old.
class nested_conditionalst
{
public:
  exprt operator()(const exprt &expr)
  {
    if(!expr.has_operands())
      return expr;

    auto it = cache.find(expr);
    if(it != cache.end())
      return it->second;

    exprt result = expr;
    if(expr.id() == ID_if)
    {
      assignmentst assignments;
      const exprt *rest = &expr;
      for(; rest->id() == ID_if; rest = &to_if_expr(*rest).false_case())
      {
        const auto &cond = to_if_expr(*rest).cond();
        assignments.push_back(
          {cond.id() == ID_and ? cond.operands() : exprt::operandst{cond},
           (*this)(to_if_expr(*rest).true_case())});
      }
      result = nest(assignments, (*this)(*rest));
    }
    else
    {
      for(auto &op : result.operands())
        op = (*this)(op);
    }

    return cache.emplace(expr, std::move(result)).first->second;
  }

protected:
  struct assignmentt
  {
    exprt::operandst guard; // conjunction
    exprt value;
  };

  // the first one with a true guard determines the value
  using assignmentst = std::vector<assignmentt>;

  std::unordered_map<exprt, exprt, irep_hash> cache;

  static exprt nest(const assignmentst &assignments, const exprt &otherwise)
  {
    if(assignments.empty())
      return otherwise;

    if(assignments.front().guard.empty())
      return assignments.front().value;

    const exprt &first = assignments.front().guard.front();
    const exprt cond = first.id() == ID_not ? to_not_expr(first).op() : first;

    // split the leading assignments that depend on the condition
    assignmentst if_true, if_false;
    auto it = assignments.begin();
    for(; it != assignments.end() && !it->guard.empty(); it++)
    {
      const bool negated = it->guard.front() == not_exprt{cond};
      if(!negated && it->guard.front() != cond)
        break;
      (negated ? if_false : if_true)
        .push_back({{it->guard.begin() + 1, it->guard.end()}, it->value});
    }

    const exprt rest = nest({it, assignments.end()}, otherwise);

    // a single condition such as a && b, not the guard of nested ones
    if(if_true.size() == 1 && if_false.empty())
    {
      const auto &front = assignments.front();
      return if_exprt{conjunction(front.guard), front.value, rest};
    }

    return if_exprt{cond, nest(if_true, rest), nest(if_false, rest)};
  }
};

fastppa_modelt
build_fastppa_model(const cmdlinet &cmdline, message_handlert &message_handler)
{
  fastppa_modelt model;

  // Parse Verilog and build transition system
  verilog_ebmc_languaget language(cmdline, message_handler);
  auto ts_opt = language.transition_system();

  if(!ts_opt.has_value())
    throw ebmc_errort{} << "failed to build transition system";

  model.transition_system = std::move(ts_opt.value());

  auto &trans_expr = model.transition_system.trans_expr;
  for(auto &op : trans_expr.operands())
    op = nested_conditionalst{}(op);

  // Build word-level next-state functions
  const namespacet ns(model.transition_system.symbol_table);
  model.wl_trans = std::make_unique<word_level_transt>(ns);
  try
  {
    model.wl_trans->read_trans(model.transition_system.trans_expr);
  }
  catch(...)
  {
    // Combinational design — no next-state functions, that's OK
  }

  model.state_vars = model.transition_system.state_variables();

  return model;
}
