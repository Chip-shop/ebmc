/*******************************************************************\

Module: Disable Conditions After the Clock Edge

Author: EBMC contributors

\*******************************************************************/

#include "settle_disable_iff.h"

#include <util/expr_util.h>
#include <util/namespace.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/transition_system.h>
#include <temporal-logic/temporal_logic.h>
#include <temporal-logic/trivial_sva.h>
#include <trans-word-level/next_symbol.h>

#include "sva_expr.h"
#include "verilog_frontend_attrs.h"
#include "verilog_tristate.h"

#include <algorithm>
#include <map>
#include <set>
#include <vector>

namespace
{
bool is_disable_iff(const exprt &expr)
{
  return expr.id() == ID_sva_disable_iff ||
         expr.id() == ID_sva_sequence_disable_iff;
}

/// The current values that an expression reads. The operand of $past was
/// sampled at an earlier edge.
void collect_signals(const exprt &expr, std::set<irep_idt> &dest)
{
  if(expr.id() == ID_symbol)
    dest.insert(to_symbol_expr(expr).get_identifier());
  else if(expr.id() != ID_verilog_past)
    for(auto &op : expr.operands())
      collect_signals(op, dest);
}

class disable_conditionst
{
public:
  explicit disable_conditionst(const transition_systemt &);

  /// What an expression depends on, via any wires
  struct conet
  {
    bool registers = false, inputs = false, past = false;
    /// a wire has constraints other than drivers of distinct parts
    bool constrained = false;
  };
  conet cone(const exprt &) const;

  /// Is the expression a disjunction of conditions that each depend only on
  /// registers or only on inputs?
  bool
  separable(const exprt &, bool negated, std::set<irep_idt> wires = {}) const;

  /// The value after the edge, given by auxiliary wires. These are added to
  /// the symbol table of the given system; their definitions are appended to
  /// \ref definitions.
  exprt settle(exprt, transition_systemt &);

  exprt::operandst definitions;

protected:
  const namespacet ns;
  const std::set<irep_idt> bound_input_ports;
  std::map<irep_idt, exprt> registers;
  /// the equalities that drive a wire or parts of it
  std::map<irep_idt, std::vector<equal_exprt>> drivers;
  /// Single drivers that leave the unknown bits free
  std::map<irep_idt, exprt> masked_samples;
  /// the signals that other constraints relate to a signal
  std::map<irep_idt, std::set<irep_idt>> constrained;
  std::map<irep_idt, exprt> settled;
  mutable std::map<exprt, conet> cone_cache;

  void collect(const exprt &);

  bool is_free_input(const irep_idt &id) const
  {
    return ns.lookup(id).is_input && bound_input_ports.count(id) == 0;
  }
};

disable_conditionst::disable_conditionst(const transition_systemt &system)
  : ns(system.symbol_table), bound_input_ports(system.verilog_bound_input_ports)
{
  collect(system.trans_expr.trans());
  collect(system.trans_expr.invar());
}

void disable_conditionst::collect(const exprt &expr)
{
  const auto &target = expr.get(verilog_masked_sample);
  if(!target.empty() && !is_free_input(target))
  {
    if(!masked_samples.emplace(target, expr).second)
      constrained[target].insert(target);
    return;
  }

  if(expr.id() == ID_and)
  {
    for(auto &op : expr.operands())
      collect(op);
    return;
  }

  if(expr.id() == ID_equal)
  {
    auto &equality = to_equal_expr(expr);

    if(equality.lhs().id() == ID_next_symbol)
    {
      const auto &id = to_next_symbol_expr(equality.lhs()).identifier();
      // the storage of a gated $past holds a sampled value
      if(id2string(id).find("::$gated_past@") == std::string::npos)
        registers.emplace(id, equality.rhs());
      return;
    }

    // the wire, or a constant selection of it
    const exprt *root = &equality.lhs();
    while((root->id() == ID_extractbit || root->id() == ID_extractbits ||
           root->id() == ID_index) &&
          to_binary_expr(*root).op1().is_constant())
      root = &to_binary_expr(*root).op0();

    if(root->id() == ID_symbol)
    {
      auto &id = to_symbol_expr(*root).get_identifier();
      if(!is_free_input(id))
      {
        auto &others = drivers[id];
        // two drivers of the same bits restrict what they read
        for(auto &other : others)
          if(
            other.lhs() == equality.lhs() || other.lhs() == *root ||
            equality.lhs() == *root)
            constrained[id].insert(id);
        others.push_back(equality);
        return;
      }
    }
  }

  std::set<irep_idt> ids;
  collect_signals(expr, ids);
  for(auto &id : ids)
    constrained[id].insert(ids.begin(), ids.end());
}

disable_conditionst::conet disable_conditionst::cone(const exprt &expr) const
{
  auto [it, fresh] = cone_cache.try_emplace(expr);
  if(!fresh)
    return it->second;

  conet result;
  std::set<irep_idt> seen;
  std::vector<irep_idt> pending;

  const auto add = [&](const std::set<irep_idt> &ids)
  {
    for(auto &id : ids)
      if(seen.insert(id).second)
        pending.push_back(id);
  };

  const auto read = [&](const exprt &e)
  {
    std::set<irep_idt> ids;
    collect_signals(e, ids);
    add(ids);
    if(has_subexpr(e, ID_verilog_past))
      result.past = result.inputs = true;
    if(has_subexpr(e, ID_nondet_symbol))
      result.inputs = true;
  };

  read(expr);

  while(!pending.empty())
  {
    const auto id = pending.back();
    pending.pop_back();

    const auto sample = masked_samples.find(id);
    if(sample != masked_samples.end())
    {
      result.inputs = true; // even a register-only mask can leave bits free
      read(sample->second);
      if(drivers.count(id) || registers.count(id))
        result.constrained = true;
    }

    if(registers.count(id) != 0)
    {
      result.registers = true;
      continue;
    }

    const auto wire = drivers.find(id);
    if(wire == drivers.end())
      result.inputs = true;
    else
      for(auto &driver : wire->second)
        read(driver.rhs());

    const auto constraint = constrained.find(id);
    if(constraint != constrained.end() && !is_free_input(id))
    {
      result.constrained = true;
      add(constraint->second);
    }
  }

  it->second = result;
  return result;
}

bool disable_conditionst::separable(
  const exprt &expr,
  bool negated,
  std::set<irep_idt> wires) const
{
  const auto expr_cone = cone(expr);
  if(!expr_cone.registers || !expr_cone.inputs)
    return true;

  if(expr.id() == ID_symbol)
  {
    auto &id = to_symbol_expr(expr).get_identifier();
    if(masked_samples.count(id))
      return false; // the free choice and the registers are coupled
    auto &wire = drivers.at(id);
    return wire.size() == 1 && wire.front().lhs() == expr &&
           wires.insert(id).second &&
           separable(wire.front().rhs(), negated, std::move(wires));
  }

  if(expr.id() == ID_not)
    return separable(to_not_expr(expr).op(), !negated, std::move(wires));

  return expr.id() == (negated ? ID_and : ID_or) &&
         std::all_of(
           expr.operands().begin(),
           expr.operands().end(),
           [&](const exprt &op) { return separable(op, negated, wires); });
}

exprt disable_conditionst::settle(exprt expr, transition_systemt &system)
{
  if(expr.id() == ID_verilog_past)
    return expr;

  if(expr.id() != ID_symbol)
  {
    for(auto &op : expr.operands())
      op = settle(op, system);
    return expr;
  }

  const auto id = to_symbol_expr(expr).get_identifier();
  const auto entry = settled.find(id);
  if(entry != settled.end())
    return entry->second;

  const auto next = registers.find(id);
  const auto wire = drivers.find(id);
  const auto sample = masked_samples.find(id);
  if(sample != masked_samples.end() && !cone(expr).registers)
    return expr; // input-only choices hold over the edge, too
  if(
    next == registers.end() && wire == drivers.end() &&
    sample == masked_samples.end())
    return expr; // holds its value over the edge

  const symbolt &original = ns.lookup(id);
  symbolt symbol{id2string(id) + "::$settled", expr.type(), ID_Verilog};
  symbol.base_name = id2string(original.base_name) + "::$settled";
  symbol.pretty_name = id2string(original.display_name()) + "::$settled";
  symbol.module = system.main_symbol->name;
  symbol.location = original.location;
  symbol.is_auxiliary = true;
  const auto result = symbol.symbol_expr();
  if(system.symbol_table.add(symbol))
    throw ebmc_errort{}.with_location(symbol.location)
      << "symbol " << symbol.name << " exists already";

  // before the recursive calls, for wires whose parts read each other
  settled.emplace(id, result);

  if(next != registers.end())
    definitions.push_back(equal_exprt{result, next->second});
  else if(sample != masked_samples.end())
  {
    // Reuse the entire relation with the post-edge data, mask and target.
    // The new target supplies one shared choice on its unknown bits.
    auto constraint = settle(sample->second, system);
    constraint.set(verilog_masked_sample, symbol.name);
    definitions.push_back(std::move(constraint));
  }
  else
    for(auto &driver : wire->second)
    {
      auto lhs = settle(driver.lhs(), system);
      auto rhs = settle(driver.rhs(), system);
      definitions.push_back(equal_exprt{std::move(lhs), std::move(rhs)});
    }

  return result;
}
} // namespace

void settle_disable_iff(transition_systemt &system)
{
  // sorted, for a deterministic result
  std::set<irep_idt> properties;
  for(auto &[id, symbol] : system.symbol_table.symbols)
    if(symbol.is_property && has_subexpr(symbol.value, is_disable_iff))
      properties.insert(id);

  if(properties.empty())
    return;

  disable_conditionst conditions{system};

  for(auto &id : properties)
  {
    auto &symbol = system.symbol_table.get_writeable_ref(id);
    const char *reason = nullptr;

    symbol.value.visit_post(
      [&](exprt &node)
      {
        if(!is_disable_iff(node) || reason != nullptr)
          return;

        auto &condition = to_binary_expr(node).op0();
        const auto cone = conditions.cone(condition);
        if(!cone.registers)
          return;

        // Before a later edge, the inputs may have changed while the
        // registers have not. When the condition is separable, any disjunct
        // that holds there also holds after the previous or the next edge.
        const auto body = trivial_sva(to_binary_expr(node).op1());
        const bool first_cycle =
          body.id() == ID_sva_boolean || !has_temporal_operator(body);

        if(cone.constrained)
          reason = "disable iff reads a wire without a unique driver";
        else if(cone.past) // $rose(x) reads the sampled x
          reason = "disable iff reads a register and a sampled value";
        else if(!first_cycle && !conditions.separable(condition, false))
          reason = "disable iff combines registers and inputs";
        else
          condition = conditions.settle(condition, system);
      });

    if(reason != nullptr)
    {
      set_unsupported_property(symbol.type, reason);
      if(symbol.value.id() == ID_sva_assume)
        set_unsupported_assumption(symbol.type);
    }
  }

  if(!conditions.definitions.empty())
  {
    auto conjuncts = std::move(conditions.definitions);
    conjuncts.insert(conjuncts.begin(), system.trans_expr.invar());
    system.trans_expr.invar() = conjunction(std::move(conjuncts));
  }
}

bool disable_iff_reads_register(
  const transition_systemt &system,
  const exprt &property)
{
  if(!has_subexpr(property, is_disable_iff))
    return false;

  const disable_conditionst conditions{system};
  return has_subexpr(
    property,
    [&](const exprt &node)
    {
      return is_disable_iff(node) &&
             conditions.cone(to_binary_expr(node).op0()).registers;
    });
}
