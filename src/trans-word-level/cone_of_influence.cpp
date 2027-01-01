/*******************************************************************\

Module: Cone of Influence Reduction

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "cone_of_influence.h"

#include <util/arith_tools.h>
#include <util/expr_util.h>
#include <util/graph.h>
#include <util/mathematical_types.h>
#include <util/std_expr.h>
#include <util/std_types.h>

#include "next_symbol.h"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>

/*******************************************************************\

   Class: cone_of_influencet

 Purpose: Implementation of the cone-of-influence reduction

\*******************************************************************/

class cone_of_influencet
{
public:
  cone_of_influencet(
    const transt &,
    const std::function<bool(const exprt &)> &,
    const std::function<bool(const equal_exprt &)> &,
    bool);

  // Own a cheap shared copy. Conjunct references point into this relation.
  const transt trans;
  std::function<bool(const exprt &)> total_rhs;
  std::function<bool(const equal_exprt &)> removable_driver;
  std::unordered_map<irep_idt, std::vector<std::size_t>> general_by_symbol;
  std::vector<std::size_t> unconditional, conditional;
  cone_of_influence_resultt::statisticst statistics;

  typedef std::unordered_set<irep_idt> symbol_sett;

  enum class sectiont
  {
    INVAR,
    INIT,
    TRANS
  };

  /// The kind of a definition:
  /// INVAR: v == e, holds in every timeframe
  /// INIT: v == e, holds in timeframe 0
  /// NEXT: next(v) == e, defines v in timeframes 1, 2, ...
  enum class kindt
  {
    INVAR,
    INIT,
    NEXT
  };

  struct conjunctt
  {
    sectiont section;
    const exprt &expr;

    /// A definition is kept only if the variable is in the cone.
    /// A general constraint is always kept.
    bool definitional = false;
    irep_idt variable;
    kindt kind = kindt::INVAR;

    /// the current-state symbols and the next-state symbols
    /// that this conjunct depends on
    symbol_sett current_symbols, next_symbols;

    conjunctt(sectiont _section, const exprt &_expr)
      : section(_section), expr(_expr)
    {
    }
  };

  std::vector<conjunctt> conjuncts;

  /// The definitions of a variable, as indices into \ref conjuncts
  struct definitionst
  {
    std::vector<std::size_t> invar, init, next;
  };

  std::unordered_map<irep_idt, definitionst> definitions;

  void collect_conjuncts(sectiont, const exprt &);
  void classify(conjunctt &);
  void find_definitions();
  void demote_conflicting_definitions();
  std::size_t demote_cyclic_definitions(std::vector<irep_idt> &variables);
  void demote(const irep_idt &variable);

  static void
  collect_symbols(const exprt &, symbol_sett &current, symbol_sett &next);

  static bool has_full_domain(const typet &);
};

/*******************************************************************\

Function: cone_of_influencet::collect_symbols

  Inputs: an expression

 Outputs: the identifiers of the symbols and next-state symbols
          in the expression

 Purpose:

\*******************************************************************/

void cone_of_influencet::collect_symbols(
  const exprt &expr,
  symbol_sett &current,
  symbol_sett &next)
{
  const auto collect = [&](const exprt &node)
  {
    if(node.id() == ID_symbol)
      current.insert(to_symbol_expr(node).identifier());
    else if(node.id() == ID_next_symbol)
      next.insert(to_next_symbol_expr(node).identifier());
  };
  if(expr.type().id() != ID_range)
    return expr.visit_pre(collect);

  // The monitor decision DAG can have exponentially many paths.
  std::unordered_set<const irept::dt *> seen;
  std::vector<const exprt *> pending{&expr};
  while(!pending.empty())
  {
    const auto &node = *pending.back();
    pending.pop_back();
    if(!seen.insert(&node.read()).second)
      continue;
    collect(node);
    for(const auto &op : node.operands())
      pending.push_back(&op);
  }
}

/*******************************************************************\

Function: cone_of_influencet::collect_conjuncts

  Inputs:

 Outputs:

 Purpose: flatten a conjunction into \ref conjuncts

\*******************************************************************/

void cone_of_influencet::collect_conjuncts(sectiont section, const exprt &expr)
{
  if(expr.id() == ID_and)
  {
    for(auto &op : expr.operands())
      collect_conjuncts(section, op);
  }
  else if(expr == true)
  {
    // skip
  }
  else
  {
    conjuncts.emplace_back(section, expr);
    classify(conjuncts.back());
  }
}

/*******************************************************************\

Function: cone_of_influencet::has_full_domain

  Inputs: a type

 Outputs: true if every value of the solver's encoding of the type
          is a value of the type

 Purpose: A definition v == e can only be dropped if it can always
          be satisfied, which requires e to evaluate to a value in
          the domain of v. For types whose domain is the full set of
          bit patterns (bit-vectors, Booleans) this is trivially the
          case. For range or enumeration types, the backend may
          constrain v to its domain while e, e.g., a narrowing cast,
          may evaluate to a bit pattern outside it. We are
          conservative and consider only the former types.

\*******************************************************************/

bool cone_of_influencet::has_full_domain(const typet &type)
{
  if(
    type.id() == ID_bool || type.id() == ID_unsignedbv ||
    type.id() == ID_signedbv || type.id() == ID_bv ||
    type.id() == ID_verilog_unsignedbv || type.id() == ID_verilog_signedbv)
  {
    return true;
  }
  else if(type.id() == ID_array)
  {
    return has_full_domain(to_array_type(type).element_type());
  }
  else if(type.id() == ID_struct)
  {
    for(auto &component : to_struct_type(type).components())
      if(!has_full_domain(component.type()))
        return false;
    return true;
  }
  else
    return false;
}

// A deterministic safety monitor maps every encoding (including unused
// codes in an induction step) to a legal state. Check the actual leaves
// after rewriting, without trusting the name or a narrowing cast.
static bool in_range(const equal_exprt &equality)
{
  const auto &type = equality.lhs().type();
  if(type.id() != ID_range)
    return false;

  std::unordered_set<const irept::dt *> seen;
  std::vector<const exprt *> pending{&equality.rhs()};
  while(!pending.empty())
  {
    const auto &value = *pending.back();
    pending.pop_back();
    if(!seen.insert(&value.read()).second)
      continue;
    if(value.type() != type)
      return false;
    if(value.id() == ID_if)
    {
      pending.push_back(&to_if_expr(value).true_case());
      pending.push_back(&to_if_expr(value).false_case());
    }
    else
    {
      const auto number = numeric_cast<mp_integer>(value);
      if(!number || !to_integer_range_type(type).includes(*number))
        return false;
    }
  }
  return true;
}

/*******************************************************************\

Function: cone_of_influencet::classify

  Inputs:

 Outputs:

 Purpose: determine whether a conjunct is a candidate definition,
          and collect the symbols it depends on

\*******************************************************************/

void cone_of_influencet::classify(conjunctt &conjunct)
{
  const exprt &expr = conjunct.expr;

  if(
    expr.id() == ID_equal &&
    (has_full_domain(to_equal_expr(expr).lhs().type()) ||
     in_range(to_equal_expr(expr))))
  {
    auto &lhs = to_equal_expr(expr).lhs();
    auto &rhs = to_equal_expr(expr).rhs();

    if(lhs.id() == ID_symbol && conjunct.section == sectiont::INVAR)
    {
      conjunct.definitional = true;
      conjunct.variable = to_symbol_expr(lhs).identifier();
      conjunct.kind = kindt::INVAR;
    }
    else if(lhs.id() == ID_symbol && conjunct.section == sectiont::INIT)
    {
      conjunct.definitional = true;
      conjunct.variable = to_symbol_expr(lhs).identifier();
      conjunct.kind = kindt::INIT;
    }
    else if(lhs.id() == ID_symbol && conjunct.section == sectiont::TRANS)
    {
      // The SMV front-end places current-state assignments into
      // the transition constraint. These are instantiated in every
      // timeframe, and are thus invariant definitions, provided
      // that the rhs does not depend on the next state.
      conjunct.definitional = true;
      conjunct.variable = to_symbol_expr(lhs).identifier();
      conjunct.kind = kindt::INVAR;
    }
    else if(lhs.id() == ID_next_symbol && conjunct.section == sectiont::TRANS)
    {
      conjunct.definitional = true;
      conjunct.variable = to_next_symbol_expr(lhs).identifier();
      conjunct.kind = kindt::NEXT;
    }

    if(
      conjunct.definitional && (!total_rhs || total_rhs(rhs)) &&
      (conjunct.kind == kindt::INIT || !removable_driver ||
       removable_driver(to_equal_expr(expr))))
    {
      collect_symbols(rhs, conjunct.current_symbols, conjunct.next_symbols);

      // Definitions of the current state must not depend on the next state.
      if(conjunct.kind == kindt::NEXT || conjunct.next_symbols.empty())
        return;

      // Otherwise, this is a general constraint,
      // and the lhs is a dependency, too.
      conjunct.definitional = false;
      conjunct.current_symbols.insert(conjunct.variable);
      return;
    }
  }

  // general constraint
  conjunct.definitional = false;
  collect_symbols(expr, conjunct.current_symbols, conjunct.next_symbols);
}

/*******************************************************************\

Function: cone_of_influencet::find_definitions

  Inputs:

 Outputs:

 Purpose: populate the \ref definitions map

\*******************************************************************/

void cone_of_influencet::find_definitions()
{
  definitions.clear();

  for(std::size_t i = 0; i < conjuncts.size(); i++)
  {
    auto &conjunct = conjuncts[i];

    if(!conjunct.definitional)
      continue;

    auto &entry = definitions[conjunct.variable];

    switch(conjunct.kind)
    {
    case kindt::INVAR:
      entry.invar.push_back(i);
      break;
    case kindt::INIT:
      entry.init.push_back(i);
      break;
    case kindt::NEXT:
      entry.next.push_back(i);
      break;
    }
  }
}

/*******************************************************************\

Function: cone_of_influencet::demote

  Inputs:

 Outputs:

 Purpose: turn all definitions of the given variable into general
          constraints

\*******************************************************************/

void cone_of_influencet::demote(const irep_idt &variable)
{
  auto d_it = definitions.find(variable);
  if(d_it == definitions.end())
    return;

  for(auto list : {&d_it->second.invar, &d_it->second.init, &d_it->second.next})
  {
    for(auto index : *list)
    {
      auto &conjunct = conjuncts[index];
      conjunct.definitional = false;
      // The general constraint depends on the variable, too.
      if(conjunct.kind == kindt::NEXT)
        conjunct.next_symbols.insert(variable);
      else
        conjunct.current_symbols.insert(variable);
    }
  }

  definitions.erase(d_it);
}

/*******************************************************************\

Function: cone_of_influencet::demote_conflicting_definitions

  Inputs:

 Outputs:

 Purpose: Variables with multiple definitions of the same kind, or
          with an invariant definition in addition to an initial-state
          or next-state definition, are over-constrained. We cannot
          drop their definitions; they are treated as general
          constraints.

\*******************************************************************/

void cone_of_influencet::demote_conflicting_definitions()
{
  std::vector<irep_idt> to_demote;

  for(auto &entry : definitions)
  {
    auto &d = entry.second;

    bool conflict = d.invar.size() > 1 || d.init.size() > 1 ||
                    d.next.size() > 1 ||
                    (!d.invar.empty() && (!d.init.empty() || !d.next.empty()));

    if(conflict)
      to_demote.push_back(entry.first);
  }

  for(auto &variable : to_demote)
    demote(variable);
}

/*******************************************************************\

Function: cone_of_influencet::demote_cyclic_definitions

  Inputs:

 Outputs: the number of definitions demoted

 Purpose: Definitions that depend on each other within the same
          timeframe (e.g., a == !b and b == a) may be unsatisfiable,
          and hence cannot be dropped. We find the cycles and treat
          the definitions on them as general constraints.

          We distinguish timeframe 0 from the later timeframes, since
          the initial-state definitions only apply to timeframe 0,
          and the next-state definitions only to later timeframes.

\*******************************************************************/

std::size_t cone_of_influencet::demote_cyclic_definitions(
  std::vector<irep_idt> &cyclic_variables)
{
  // one node per variable with a definition
  std::vector<irep_idt> variables;
  std::unordered_map<irep_idt, grapht<>::node_indext> node_map;

  for(auto &entry : definitions)
  {
    node_map[entry.first] = variables.size();
    variables.push_back(entry.first);
  }

  // timeframe 0: INIT and INVAR definitions
  grapht<> graph_0;
  // timeframe >0: NEXT and INVAR definitions
  grapht<> graph_1;

  graph_0.resize(variables.size());
  graph_1.resize(variables.size());

  auto add_edges = [this, &node_map](
                     grapht<> &graph,
                     grapht<>::node_indext from,
                     const std::vector<std::size_t> &conjunct_indices,
                     bool next)
  {
    for(auto index : conjunct_indices)
    {
      auto &conjunct = conjuncts[index];
      auto &symbols = next ? conjunct.next_symbols : conjunct.current_symbols;
      for(auto &symbol : symbols)
      {
        auto to_it = node_map.find(symbol);
        if(to_it != node_map.end())
          graph.add_edge(from, to_it->second);
      }
    }
  };

  for(auto &entry : definitions)
  {
    auto from = node_map[entry.first];
    auto &d = entry.second;
    add_edges(graph_0, from, d.init, false);
    add_edges(graph_0, from, d.invar, false);
    add_edges(graph_1, from, d.next, true);
    add_edges(graph_1, from, d.invar, false);
  }

  // Find the variables that are on a cycle.
  std::unordered_set<irep_idt> cyclic;

  for(auto graph : {&graph_0, &graph_1})
  {
    if(graph->empty())
      continue;

    std::vector<grapht<>::node_indext> scc_nr;
    auto no_sccs = graph->SCCs(scc_nr);

    std::vector<std::size_t> scc_size(no_sccs, 0);
    for(auto nr : scc_nr)
      scc_size[nr]++;

    for(grapht<>::node_indext n = 0; n < variables.size(); n++)
    {
      // nontrivial SCC, or self-loop
      if(scc_size[scc_nr[n]] > 1 || graph->has_edge(n, n))
        cyclic.insert(variables[n]);
    }
  }

  std::size_t count = 0;

  for(auto &variable : cyclic)
  {
    auto &d = definitions[variable];
    count += d.invar.size() + d.init.size() + d.next.size();
    demote(variable);
    cyclic_variables.push_back(variable);
  }

  std::sort(
    cyclic_variables.begin(),
    cyclic_variables.end(),
    [](const irep_idt &a, const irep_idt &b)
    { return id2string(a) < id2string(b); });

  return count;
}

cone_of_influencet::cone_of_influencet(
  const transt &relation,
  const std::function<bool(const exprt &)> &total,
  const std::function<bool(const equal_exprt &)> &removable,
  bool seed_connected)
  : trans(relation), total_rhs(total), removable_driver(removable)
{
  collect_conjuncts(sectiont::INVAR, trans.invar());
  collect_conjuncts(sectiont::INIT, trans.init());
  collect_conjuncts(sectiont::TRANS, trans.trans());
  total_rhs = {};
  removable_driver = {};
  find_definitions();
  demote_conflicting_definitions();
  std::vector<irep_idt> cyclic;
  statistics.cyclic_definitions = demote_cyclic_definitions(cyclic);
  for(auto &variable : cyclic)
    statistics.cyclic_variables.emplace_back(variable, false);

  symbol_sett states;
  for(std::size_t i = 0; i < conjuncts.size(); ++i)
  {
    const auto &c = conjuncts[i];
    switch(c.section)
    {
    case sectiont::INVAR:
      ++statistics.invar_constraints;
      break;
    case sectiont::INIT:
      ++statistics.init_constraints;
      break;
    case sectiont::TRANS:
      ++statistics.trans_constraints;
      break;
    }
    if(c.expr.id() == ID_equal)
    {
      const auto &lhs = to_equal_expr(c.expr).lhs();
      if(lhs.id() == ID_next_symbol)
        states.insert(to_next_symbol_expr(lhs).identifier());
    }
    if(c.definitional)
      continue;
    if(!seed_connected || (c.current_symbols.empty() && c.next_symbols.empty()))
      unconditional.push_back(i);
    else
      conditional.push_back(i);
    for(const auto *symbols : {&c.current_symbols, &c.next_symbols})
      for(const auto &symbol : *symbols)
        general_by_symbol[symbol].push_back(i);
  }
  statistics.state_variables = states.size();
}

cone_of_influence_indext::cone_of_influence_indext(
  const transt &trans,
  const std::function<bool(const exprt &)> &total_rhs,
  const std::function<bool(const equal_exprt &)> &removable_driver,
  bool seed_connected)
  : index(std::make_shared<cone_of_influencet>(
      trans, total_rhs, removable_driver, seed_connected))
{
}

bool cone_of_influence_indext::is_free(const irep_idt &id) const
{
  return !index->definitions.count(id) && !index->general_by_symbol.count(id);
}

exprt::operandst
cone_of_influence_indext::definitions_of(const irep_idt &id) const
{
  exprt::operandst result;
  const auto it = index->definitions.find(id);
  if(it != index->definitions.end())
  {
    const auto &d = it->second;
    for(const auto *list : {&d.invar, &d.init, &d.next})
      for(auto i : *list)
        result.push_back(index->conjuncts[i].expr);
  }
  return result;
}

cone_of_influence_indext::closuret::closuret(
  std::shared_ptr<const cone_of_influencet> data)
  : index(std::move(data))
{
  extend({});
}

bool cone_of_influence_indext::closuret::has_dropped_general_constraints() const
{
  return general_kept != index->unconditional.size() + index->conditional.size();
}

void cone_of_influence_indext::closuret::extend(
  const exprt::operandst &seeds,
  bool restore_general)
{
  std::vector<irep_idt> worklist;
  const auto add = [&](const auto &ids)
  {
    for(const auto &id : ids)
      if(symbols.insert(id).second)
        worklist.push_back(id);
  };
  const auto keep = [&](const auto &indices)
  {
    for(auto i : indices)
      if(kept.insert(i).second)
      {
        const auto &c = index->conjuncts[i];
        if(!c.definitional)
          ++general_kept;
        add(c.current_symbols);
        add(c.next_symbols);
      }
  };

  if(kept.empty())
    keep(index->unconditional);
  if(restore_general)
    keep(index->conditional);
  for(const auto &seed : seeds)
  {
    cone_of_influencet::symbol_sett current, next;
    cone_of_influencet::collect_symbols(seed, current, next);
    add(current);
    add(next);
  }
  while(!worklist.empty())
  {
    auto id = worklist.back();
    worklist.pop_back();
    const auto g = index->general_by_symbol.find(id);
    if(g != index->general_by_symbol.end())
      keep(g->second);
    const auto d = index->definitions.find(id);
    if(d != index->definitions.end())
    {
      keep(d->second.invar);
      keep(d->second.init);
      keep(d->second.next);
    }
  }
}

cone_of_influence_resultt cone_of_influence_indext::closuret::result() const
{
  using sectiont = cone_of_influencet::sectiont;
  exprt::operandst invar, init, trans;
  auto stats = index->statistics;
  std::unordered_set<irep_idt> cyclic, states;
  for(auto &entry : stats.cyclic_variables)
    if((entry.second = symbols.count(entry.first) != 0))
      cyclic.insert(entry.first);

  // Preserve source order and therefore backend variable order.
  std::vector<std::size_t> ordered(kept.begin(), kept.end());
  std::sort(ordered.begin(), ordered.end());
  for(auto i : ordered)
  {
    const auto &c = index->conjuncts[i];
    if(cyclic.count(c.variable))
      ++stats.cyclic_definitions_kept;
    if(c.expr.id() == ID_equal)
    {
      const auto &lhs = to_equal_expr(c.expr).lhs();
      if(lhs.id() == ID_next_symbol)
        states.insert(to_next_symbol_expr(lhs).identifier());
    }
    switch(c.section)
    {
    case sectiont::INVAR:
      invar.push_back(c.expr);
      break;
    case sectiont::INIT:
      init.push_back(c.expr);
      break;
    case sectiont::TRANS:
      trans.push_back(c.expr);
      break;
    }
  }
  stats.state_variables_kept = states.size();
  stats.invar_constraints_kept = invar.size();
  stats.init_constraints_kept = init.size();
  stats.trans_constraints_kept = trans.size();
  return {
    transt{
      ID_trans,
      conjunction(std::move(invar)),
      conjunction(std::move(init)),
      conjunction(std::move(trans)),
      index->trans.type()},
    std::move(stats)};
}

cone_of_influence_resultt cone_of_influence(
  const transt &trans,
  const exprt::operandst &seeds,
  const std::function<bool(const exprt &)> &total_rhs,
  const std::function<bool(const equal_exprt &)> &removable_driver,
  bool seed_connected)
{
  auto cone = cone_of_influence_indext{
    trans, total_rhs, removable_driver, seed_connected}.closure();
  cone.extend(seeds);
  return cone.result();
}

/*******************************************************************\

Function: cone_of_influence_resultt::report

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void cone_of_influence_resultt::report(messaget &message) const
{
  auto &s = statistics;

  message.statistics() << "Cone of influence: " << s.state_variables_kept
                       << " of " << s.state_variables << " state variables, "
                       << s.constraints_kept() << " of " << s.constraints()
                       << " constraints"
                       << " (invar " << s.invar_constraints_kept << '/'
                       << s.invar_constraints << ", init "
                       << s.init_constraints_kept << '/' << s.init_constraints
                       << ", trans " << s.trans_constraints_kept << '/'
                       << s.trans_constraints << ')' << messaget::eom;

  if(s.cyclic_definitions != 0)
  {
    if(s.cyclic_definitions_kept == s.cyclic_definitions)
      message.statistics() << "Cone of influence: " << s.cyclic_definitions
                           << " definitions are cyclic and were kept"
                           << messaget::eom;
    else
      message.statistics()
        << "Cone of influence: " << s.cyclic_definitions
        << " definitions are cyclic, " << s.cyclic_definitions_kept
        << " of them were kept" << messaget::eom;
  }
}
