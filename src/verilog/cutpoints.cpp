/*******************************************************************\

Module: Cutpoints

Author: Crisp E47

\*******************************************************************/

#include "cutpoints.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/expr_iterator.h>
#include <util/expr_util.h>
#include <util/mathematical_expr.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/std_expr.h>
#include <util/std_types.h>

#include "verilog_bits.h"
#include "verilog_types.h"

#include <ebmc/transition_system.h>

#include <algorithm>
#include <map>
#include <set>

std::string cutpointt::to_string() const
{
  return name + ':' + std::to_string(width) + ' ' +
         (kind == kindt::STATE ? "state" : "net");
}

namespace
{
const std::string root_prefix = "Verilog::$root.";

/// glob match: '*' is any run without '.', '?' one character but '.'
bool glob_match(const std::string &pattern, const std::string &name)
{
  std::size_t p = 0, n = 0;
  std::size_t star_p = std::string::npos, star_n = 0;

  while(n < name.size())
  {
    if(p < pattern.size() && pattern[p] == '*')
    {
      star_p = p++;
      star_n = n;
    }
    else if(
      p < pattern.size() &&
      (pattern[p] == name[n] || (pattern[p] == '?' && name[n] != '.')))
    {
      p++;
      n++;
    }
    else if(star_p != std::string::npos && name[star_n] != '.')
    {
      // let the star take one more character, but never a '.'
      p = star_p + 1;
      n = ++star_n;
    }
    else
      return false;
  }

  while(p < pattern.size() && pattern[p] == '*')
    p++;

  return p == pattern.size();
}

/// an array, possibly multi-dimensional, of module instances
bool is_module_instance_array(const typet &type)
{
  if(type.id() != ID_array)
    return false;
  const typet *element_type = &to_array_type(type).element_type();
  while(element_type->id() == ID_array)
    element_type = &to_array_type(*element_type).element_type();
  return element_type->id() == ID_verilog_module_instance;
}

/// declared variables and nets of the design, by canonical name
bool is_declared_net(const symbolt &symbol)
{
  if(symbol.mode != ID_Verilog)
    return false;
  if(
    symbol.is_type || symbol.is_macro || symbol.is_property ||
    symbol.is_auxiliary)
    return false;
  const auto &type = symbol.type;
  if(
    type.id() == ID_module || type.id() == ID_verilog_module_instance ||
    type.id() == ID_primitive_module_instance ||
    type.id() == ID_named_block || type.id() == ID_code ||
    type.id() == ID_verilog_genvar)
    return false;
  if(is_module_instance_array(type))
    return false;
  const auto &name = id2string(symbol.name);
  if(name.compare(0, root_prefix.size(), root_prefix) != 0)
    return false;
  // EBMC's own symbols carry '::' in their names
  if(name.find("::", root_prefix.size()) != std::string::npos)
    return false;
  return id2string(symbol.display_name()) == name.substr(root_prefix.size());
}

std::optional<std::size_t> fixed_width(const symbolt &symbol)
{
  const auto &type = symbol.type;
  if(
    is_unbounded_array_type(type) || type.id() == ID_verilog_string ||
    type.id() == ID_string || type.id() == ID_verilog_chandle ||
    type.id() == ID_verilog_event)
    return {};
  auto bits = verilog_bits_opt(type);
  if(!bits.has_value() || *bits <= 0)
    return {};
  return numeric_cast_v<std::size_t>(*bits);
}

/// the conjuncts of a constraint
exprt::operandst conjuncts(const exprt &expr)
{
  exprt::operandst result;
  if(expr.id() == ID_and)
  {
    for(auto &op : expr.operands())
    {
      auto sub = conjuncts(op);
      result.insert(result.end(), sub.begin(), sub.end());
    }
  }
  else if(!expr.is_true())
    result.push_back(expr);
  return result;
}

/// The number of bits of a lowered type, if fixed.
std::optional<mp_integer> type_bits(const typet &type)
{
  if(type.id() == ID_bool)
    return mp_integer{1};
  if(auto bv = type_try_dynamic_cast<bitvector_typet>(type))
    return mp_integer{bv->get_width()};
  if(type.id() == ID_array)
  {
    const auto &array = to_array_type(type);
    auto size = numeric_cast<mp_integer>(array.size());
    auto element = type_bits(array.element_type());
    if(!size.has_value() || !element.has_value())
      return {};
    return *size * *element;
  }
  if(type.id() == ID_struct)
  {
    mp_integer sum = 0;
    for(auto &component : to_struct_type(type).components())
    {
      auto bits = type_bits(component.type());
      if(!bits.has_value())
        return {};
      sum += *bits;
    }
    return sum;
  }
  return {};
}

/// The variable whose value the left-hand side of an equality sets:
/// the identifier, whether it is the next-state value, and the bits it
/// sets, [lower, upper), or none when they can't be determined.
struct lhs_roott
{
  irep_idt identifier;
  bool next = false;
  bool whole = true;
  std::optional<std::pair<mp_integer, mp_integer>> bits;
  /// a constant selection outside its parent's range
  bool out_of_range = false;
};

std::optional<lhs_roott> lhs_root(const exprt &conjunct)
{
  if(conjunct.id() != ID_equal)
    return {};

  // walk down to the variable, collecting the selections from the outside
  std::vector<const exprt *> path;
  const exprt *e = &to_equal_expr(conjunct).lhs();
  lhs_roott result;
  while(true)
  {
    if(e->id() == ID_typecast)
      e = &to_typecast_expr(*e).op();
    else if(
      e->id() == ID_extractbits || e->id() == ID_extractbit ||
      e->id() == ID_index || e->id() == ID_member)
    {
      result.whole = false;
      path.push_back(e);
      e = &to_multi_ary_expr(*e).op0();
    }
    else
      break;
  }

  if(e->id() == ID_symbol)
    result.identifier = to_symbol_expr(*e).get_identifier();
  else if(e->id() == ID_next_symbol)
  {
    result.identifier = e->get(ID_identifier);
    result.next = true;
  }
  else
    return {};

  // The selected bits, from the variable outwards. Each constant
  // selection must lie within the span of its parent; otherwise the
  // bits are not determined (an out-of-range index must not stand for
  // a neighbouring element).
  auto width = type_bits(e->type());
  if(!width.has_value())
    return result;
  mp_integer lower = 0, upper = *width;
  for(auto it = path.rbegin(); it != path.rend(); ++it)
  {
    const exprt &sel = **it;
    const typet &src_type = to_multi_ary_expr(sel).op0().type();
    const mp_integer span = upper - lower;
    auto src_bits = type_bits(src_type);
    if(!src_bits.has_value() || *src_bits != span)
      return result;
    if(sel.id() == ID_index)
    {
      if(src_type.id() != ID_array)
        return result;
      auto index = numeric_cast<mp_integer>(to_index_expr(sel).index());
      auto size = numeric_cast<mp_integer>(to_array_type(src_type).size());
      auto element = type_bits(to_array_type(src_type).element_type());
      if(
        !index.has_value() || !size.has_value() || !element.has_value() ||
        *index < 0 || *index >= *size || type_bits(sel.type()) != element)
      {
        result.out_of_range = index.has_value();
        return result;
      }
      lower += *index * *element;
      upper = lower + *element;
    }
    else if(sel.id() == ID_extractbits)
    {
      auto index = numeric_cast<mp_integer>(to_extractbits_expr(sel).index());
      auto bits = type_bits(sel.type());
      if(
        !index.has_value() || !bits.has_value() || *index < 0 ||
        *index + *bits > span)
      {
        result.out_of_range = index.has_value() && bits.has_value();
        return result;
      }
      lower += *index;
      upper = lower + *bits;
    }
    else if(sel.id() == ID_extractbit)
    {
      auto index = numeric_cast<mp_integer>(to_extractbit_expr(sel).index());
      if(!index.has_value() || *index < 0 || *index >= span)
      {
        result.out_of_range = index.has_value();
        return result;
      }
      lower += *index;
      upper = lower + 1;
    }
    else // member
    {
      if(src_type.id() != ID_struct)
        return result;
      const auto &name = to_member_expr(sel).get_component_name();
      // components are laid out from the last (least significant) one
      mp_integer offset = 0;
      bool found = false;
      const auto &components = to_struct_type(src_type).components();
      for(auto c = components.rbegin(); c != components.rend(); ++c)
      {
        auto bits = type_bits(c->type());
        if(!bits.has_value())
          return result;
        if(c->get_name() == name)
        {
          lower += offset;
          upper = lower + *bits;
          found = true;
          break;
        }
        offset += *bits;
      }
      if(!found)
        return result;
    }
  }

  result.bits = std::make_pair(lower, upper);
  return result;
}

/// Whether the ranges cover [0, width) exactly once.
bool disjoint_and_complete(
  std::vector<std::pair<mp_integer, mp_integer>> ranges,
  const mp_integer &width)
{
  std::sort(ranges.begin(), ranges.end());
  mp_integer next = 0;
  for(auto &range : ranges)
  {
    if(range.first != next || range.second <= range.first)
      return false;
    next = range.second;
  }
  return next == width;
}

bool mentions(const exprt &expr, const irep_idt &identifier)
{
  for(auto it = expr.depth_cbegin(); it != expr.depth_cend(); ++it)
    if(
      (it->id() == ID_symbol || it->id() == ID_next_symbol) &&
      it->get(ID_identifier) == identifier)
      return true;
  return false;
}

cutpoint_errort error(
  cutpoint_errort::reasont reason,
  const std::string &pattern,
  const symbolt *symbol,
  const std::string &what)
{
  cutpoint_errort e;
  e.reason = reason;
  e.pattern = pattern;
  if(symbol != nullptr)
  {
    e.net = id2string(symbol->display_name());
    e.location = symbol->location;
    e.message = "cutpoint '" + pattern + "': '" + e.net + "' " + what;
  }
  else
    e.message = "cutpoint '" + pattern + "': " + what;
  return e;
}
} // namespace

std::vector<cutpointt> apply_cutpoints(
  transition_systemt &transition_system,
  const std::vector<std::string> &patterns,
  const std::vector<std::string> &protected_names,
  message_handlert &)
{
  auto &symbol_table = transition_system.symbol_table;
  const symbolt &root = *transition_system.main_symbol;

  // the top-level modules: the instances directly under $root
  std::set<std::string> tops;
  for(auto &entry : symbol_table.symbols)
  {
    const symbolt &s = entry.second;
    const auto &name = id2string(s.name);
    if(
      s.type.id() == ID_verilog_module_instance &&
      name.compare(0, root_prefix.size(), root_prefix) == 0 &&
      name.find('.', root_prefix.size()) == std::string::npos)
    {
      tops.insert(name.substr(root_prefix.size()));
    }
  }

  // the input ports of the top module
  std::set<irep_idt> top_inputs;
  if(root.type.id() == ID_module)
  {
    for(auto &port : to_module_type(root.type).ports())
      if(port.input())
        top_inputs.insert(port.identifier());
  }

  const std::set<std::string> protected_set(
    protected_names.begin(), protected_names.end());

  // The variables of the transition relation. This uses only the
  // relation, names and symbol fields that a compiled goto-vv object
  // keeps, e.g. not is_type.
  auto &trans = transition_system.trans_expr;
  std::set<irep_idt> in_relation;
  auto collect = [&in_relation](const exprt &expr)
  {
    for(auto it = expr.depth_cbegin(); it != expr.depth_cend(); ++it)
      if(it->id() == ID_symbol || it->id() == ID_next_symbol)
        in_relation.insert(it->get(ID_identifier));
  };
  collect(trans);
  // and the nets that only properties read
  for(auto &entry : symbol_table.symbols)
    if(entry.second.is_property)
      collect(entry.second.value);

  // The declared nets, by canonical name. Inputs of the top module and
  // protected names are candidates even when nothing reads them, so
  // that they get their own error rather than NO_MATCH.
  std::map<std::string, const symbolt *> nets;
  for(auto &entry : symbol_table.symbols)
  {
    if(!is_declared_net(entry.second))
      continue;
    auto name = id2string(entry.second.display_name());
    if(
      in_relation.count(entry.first) || top_inputs.count(entry.first) ||
      protected_set.count(name))
    {
      nets.emplace(std::move(name), &entry.second);
    }
  }

  // the constraints
  const auto init = conjuncts(trans.init());
  const auto invar = conjuncts(trans.invar());
  const auto next = conjuncts(trans.trans());

  std::map<std::string, cutpointt> records;
  std::set<std::size_t> drop_init, drop_invar, drop_next;

  for(auto &pattern : patterns)
  {
    if(pattern.empty() || pattern.front() == '.' || pattern.back() == '.' ||
       pattern.find("..") != std::string::npos)
    {
      throw error(
        cutpoint_errort::reasont::BAD_PATTERN, pattern, nullptr,
        "empty name component");
    }

    // Relative to the top module, unless the first component is
    // literally the name of a top-level module (no wildcard there).
    std::string full = pattern;
    {
      auto dot = pattern.find('.');
      auto first = pattern.substr(0, dot);
      bool absolute = dot != std::string::npos && tops.count(first) != 0;
      if(!absolute)
      {
        if(tops.size() != 1)
          throw error(
            cutpoint_errort::reasont::BAD_PATTERN, pattern, nullptr,
            "must start with the name of a top-level module");
        full = *tops.begin() + '.' + pattern;
      }
    }

    std::size_t matches = 0;

    for(auto &[name, symbol] : nets)
    {
      if(!glob_match(full, name))
        continue;

      matches++;

      if(records.count(name))
        continue; // reported with the first pattern

      if(protected_set.count(name))
        throw error(
          cutpoint_errort::reasont::CLOCK_OR_RESET, pattern, symbol,
          "is a protected clock or reset");

      if(top_inputs.count(symbol->name))
        throw error(
          cutpoint_errort::reasont::TOP_LEVEL_INPUT, pattern, symbol,
          "is an input of the top module");

      auto width = fixed_width(*symbol);
      if(!width.has_value())
        throw error(
          cutpoint_errort::reasont::NO_FIXED_WIDTH, pattern, symbol,
          "has no fixed width");

      // find the driver
      const auto &id = symbol->name;
      std::vector<std::size_t> invar_defs, next_defs;

      // The definitions: one equation for the whole variable, or
      // equations for parts of it that cover every bit exactly once.
      std::vector<lhs_roott> invar_roots, next_roots;

      for(std::size_t i = 0; i < invar.size(); i++)
      {
        if(invar[i].id() == "verilog-primitive-module" && mentions(invar[i], id))
          throw error(
            cutpoint_errort::reasont::AMBIGUOUS_DRIVER, pattern, symbol,
            "is connected to a gate primitive");
        auto root_opt = lhs_root(invar[i]);
        if(!root_opt.has_value() || root_opt->identifier != id)
          continue;
        if(root_opt->next)
          throw error(
            cutpoint_errort::reasont::AMBIGUOUS_DRIVER, pattern, symbol,
            "has a next-state value in the invariant");
        invar_defs.push_back(i);
        invar_roots.push_back(*root_opt);
      }

      for(std::size_t i = 0; i < next.size(); i++)
      {
        auto root_opt = lhs_root(next[i]);
        if(!root_opt.has_value() || root_opt->identifier != id)
          continue;
        if(!root_opt->next)
          throw error(
            cutpoint_errort::reasont::AMBIGUOUS_DRIVER, pattern, symbol,
            "is constrained in the transition relation");
        next_defs.push_back(i);
        next_roots.push_back(*root_opt);
      }

      if(invar_defs.empty() && next_defs.empty())
        throw error(
          cutpoint_errort::reasont::AMBIGUOUS_DRIVER, pattern, symbol,
          "has no driver in the transition relation");

      if(!invar_defs.empty() && !next_defs.empty())
        throw error(
          cutpoint_errort::reasont::AMBIGUOUS_DRIVER, pattern, symbol,
          "has both a combinational and a next-state driver");

      const auto &roots = invar_defs.empty() ? next_roots : invar_roots;
      const bool any_whole = std::any_of(
        roots.begin(), roots.end(), [](const lhs_roott &r) { return r.whole; });

      if(any_whole && roots.size() != 1)
        throw error(
          cutpoint_errort::reasont::AMBIGUOUS_DRIVER, pattern, symbol,
          "has more than one driver in the transition relation");

      if(!any_whole)
      {
        std::vector<std::pair<mp_integer, mp_integer>> ranges;
        for(auto &r : roots)
        {
          if(!r.bits.has_value())
            throw error(
              cutpoint_errort::reasont::AMBIGUOUS_DRIVER, pattern, symbol,
              r.out_of_range
                ? "has a driver of an element or bit outside its range"
                : "has a driver of bits that are not constant");
          ranges.push_back(*r.bits);
        }
        auto total = type_bits(symbol->type);
        if(
          !total.has_value() ||
          !disjoint_and_complete(std::move(ranges), *total))
        {
          throw error(
            cutpoint_errort::reasont::AMBIGUOUS_DRIVER, pattern, symbol,
            "has drivers of parts that overlap or leave bits undriven");
        }
      }

      drop_invar.insert(invar_defs.begin(), invar_defs.end());
      drop_next.insert(next_defs.begin(), next_defs.end());

      for(std::size_t i = 0; i < init.size(); i++)
      {
        auto root_opt = lhs_root(init[i]);
        if(root_opt.has_value() && root_opt->identifier == id)
          drop_init.insert(i);
      }

      cutpointt record;
      record.identifier = id;
      record.name = name;
      record.width = *width;
      record.kind = symbol->is_state_var ? cutpointt::kindt::STATE
                                         : cutpointt::kindt::NET;
      record.pattern = pattern;
      records.emplace(name, std::move(record));
    }

    if(matches == 0)
      throw error(
        cutpoint_errort::reasont::NO_MATCH, pattern, nullptr,
        "matches no declared net");
  }

  // all patterns apply: change the transition system
  auto keep = [](const exprt::operandst &ops, const std::set<std::size_t> &drop)
  {
    exprt::operandst result;
    for(std::size_t i = 0; i < ops.size(); i++)
      if(!drop.count(i))
        result.push_back(ops[i]);
    return conjunction(result);
  };

  trans.init() = keep(init, drop_init);
  trans.invar() = keep(invar, drop_invar);
  trans.trans() = keep(next, drop_next);

  std::vector<cutpointt> result;
  for(auto &entry : records)
  {
    symbolt &symbol = symbol_table.get_writeable_ref(entry.second.identifier);
    // a fresh value in every frame
    symbol.is_input = true;
    // a cut port no longer has a binding
    transition_system.verilog_bound_input_ports.erase(symbol.name);
    symbol.is_state_var = false;
    result.push_back(std::move(entry.second));
  }

  return result;
}
