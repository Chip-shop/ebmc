/*******************************************************************\

Module: Add Property Items to an Elaborated Verilog Model

Author: EBMC contributors

\*******************************************************************/

#include "verilog_inject.h"

#include <util/expr_iterator.h>
#include <util/namespace.h>
#include <util/symbol_table.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/transition_system.h>
#include <trans-word-level/next_symbol.h>

#include "verilog_ebmc_language.h"
#include "verilog_expr.h"
#include "verilog_parser.h"
#include "verilog_rtl.h"
#include "verilog_transition_relation.h"
#include "verilog_typecheck.h"

#include <algorithm>
#include <functional>
#include <set>
#include <sstream>

verilog_instance_ordert::verilog_instance_ordert(
  const verilog_elaborationt &elaboration)
{
  const namespacet ns(elaboration.symbol_table);

  // the instance items of a module, recursively through generate
  // blocks, in item order, as process_module_instantiations visits them
  std::function<void(const verilog_module_itemt &)> visit_item;
  std::function<void(const irep_idt &, const irep_idt &)> visit_instance;

  visit_item = [&](const verilog_module_itemt &item)
  {
    if(item.id() == ID_inst)
    {
      for(auto &instance : to_verilog_inst(item).instances())
        visit_instance(instance.identifier(), instance.module_identifier());
    }
    else if(item.id() == ID_generate_block)
    {
      for(auto &sub : to_verilog_generate_block(item).module_items())
        visit_item(sub);
    }
    else if(item.id() == ID_set_genvars)
    {
      visit_item(to_verilog_set_genvars(item).module_item());
    }
  };

  visit_instance = [&](const irep_idt &instance, const irep_idt &module)
  {
    const symbolt &module_symbol = ns.lookup(module);
    for(auto &item : to_verilog_module_expr(module_symbol.value).module_items())
      visit_item(item);
    // the type checker finishes the module after its submodules
    index.emplace(id2string(instance), instances.size());
    instances.emplace_back(instance, module);
  };

  const symbolt &root = ns.lookup(verilog_root_module_identifier());
  for(auto &item : to_verilog_module_expr(root.value).module_items())
    visit_item(item);
}

std::size_t
verilog_instance_ordert::owner(const irep_idt &property_identifier) const
{
  // the longest instance identifier that is a prefix, followed by '.'
  std::string id = id2string(property_identifier);
  for(auto pos = id.rfind('.'); pos != std::string::npos && pos != 0;
      pos = id.rfind('.', pos - 1))
  {
    auto it = index.find(id.substr(0, pos));
    if(it != index.end())
      return it->second;
  }
  return instances.size(); // outside any instance: last
}

namespace
{
/// Type checks one module item in the context of a module instance,
/// as typecheck_design_element does after the other items.
class appended_item_typecheckt : public verilog_typecheckt
{
public:
  using verilog_typecheckt::verilog_typecheckt;

  void typecheck_item(
    const symbolt &module_symbol,
    const irep_idt &instance,
    verilog_module_itemt &item)
  {
    module_identifier = module_symbol.name;
    module_instance = instance;
    convert_module_item(item);
    module_identifier = irep_idt{};
  }
};

verilog_assert_assume_cover_module_itemt parse_item(
  const verilog_injected_itemt &item,
  verilog_standardt standard,
  message_handlert &message_handler)
{
  // The CLI preprocesses the item with the rest of its file.
  if(item.text.find('`') != std::string::npos)
    throw verilog_injection_unsupportedt{
      "the item uses a compiler directive or macro"};

  // The item is parsed on its own, without the scopes of its file:
  // names that the file declares as types or packages are unknown.
  std::istringstream in(
    "module __ebmc_injected_item;\n" + item.text + "\nendmodule\n");
  verilog_scopest scopes;
  verilog_parsert verilog_parser{standard, scopes, message_handler};
  verilog_parser.set_file("<injected item>");
  verilog_parser.in = &in;
  verilog_parser.grammar = verilog_parsert::LANGUAGE;
  verilog_scanner_init();

  if(verilog_parser.parse())
    throw verilog_injection_unsupportedt{"the item does not parse on its own"};

  auto &items = verilog_parser.parse_tree.items;
  if(items.size() != 1 || items.front().id() != ID_verilog_module)
    throw verilog_injection_unsupportedt{"expected a single module item"};

  auto &module_items = to_verilog_module_source(items.front()).module_items();
  if(module_items.size() != 1)
    throw verilog_injection_unsupportedt{"expected a single module item"};

  auto &module_item = module_items.front();
  if(
    module_item.id() != ID_verilog_assert_property &&
    module_item.id() != ID_verilog_assume_property &&
    module_item.id() != ID_verilog_cover_property)
  {
    throw verilog_injection_unsupportedt{
      "only assert, assume and cover property items are supported"};
  }

  auto &property = to_verilog_assert_assume_cover_module_item(module_item);
  // The CLI numbers unlabeled items by their position in the module.
  if(property.base_name().empty())
    throw verilog_injection_unsupportedt{"the item has no label"};

  return property;
}
} // namespace

verilog_injectiont verilog_inject_properties(
  const verilog_elaborationt &elaboration,
  const verilog_instance_ordert &order,
  const std::vector<verilog_injected_itemt> &items,
  message_handlert &message_handler)
{
  // parse the items
  std::vector<verilog_assert_assume_cover_module_itemt> parsed;
  for(auto &item : items)
  {
    auto standard_it = elaboration.module_standard.find(item.module);
    if(standard_it == elaboration.module_standard.end())
      throw verilog_injection_unsupportedt{
        "module '" + id2string(item.module) + "' not found"};
    parsed.push_back(parse_item(item, standard_it->second, message_handler));
  }

  symbol_tablet symbol_table = elaboration.symbol_table;
  const namespacet ns(symbol_table);

  // the instances of each module
  std::vector<std::size_t> per_item_instances(items.size(), 0);

  verilog_injectiont result;
  std::vector<verilog_rtl_propertyt> rtl_properties;

  // in the order in which the type checker finishes the instances
  for(std::size_t i = 0; i < order.instances.size(); i++)
  {
    const auto &instance = order.instances[i].first;
    const symbolt &module_symbol = ns.lookup(order.instances[i].second);

    std::vector<verilog_assert_assume_cover_module_itemt> checked;

    // The CLI type checks each instance with a new type checker.
    appended_item_typecheckt typecheck(
      elaboration.top_standard,
      elaboration.warn_implicit_nets,
      symbol_table,
      message_handler,
      elaboration.allow_constant_oob_read);

    for(std::size_t k = 0; k < items.size(); k++)
    {
      if(module_symbol.base_name != items[k].module)
        continue;

      auto item = parsed[k];

      try
      {
        typecheck.typecheck_item(module_symbol, instance, item);
      }
      catch(const typecheckt::errort &e)
      {
        messaget log{message_handler};
        if(!e.what().empty())
        {
          log.error().source_location = e.source_location();
          log.error() << e.what() << messaget::eom;
        }
        log.error() << "CONVERSION ERROR" << messaget::eom;
        throw ebmc_errort{}.with_exit_code(2);
      }

      per_item_instances[k]++;
      checked.push_back(std::move(item));
    }

    if(checked.empty())
      continue;

    try
    {
      auto properties = verilog_rtl_appended_properties(
        symbol_table,
        verilog_root_module_identifier(),
        module_symbol,
        checked,
        elaboration.transition_standard,
        message_handler);

      for(auto &property : properties)
      {
        rtl_properties.push_back(std::move(property));
        result.owners.push_back(i);
      }
    }
    catch(const verilog_rtl_appended_unsupportedt &e)
    {
      throw verilog_injection_unsupportedt{e.reason};
    }
  }

  for(std::size_t k = 0; k < items.size(); k++)
    if(per_item_instances[k] == 0)
      throw verilog_injection_unsupportedt{
        "module '" + id2string(items[k].module) + "' has no instance"};

  if(!verilog_transition_relation_appended_properties(
       symbol_table,
       verilog_root_module_identifier(),
       elaboration.transition_standard,
       rtl_properties,
       message_handler))
  {
    throw verilog_injection_unsupportedt{"the item uses $ND"};
  }

  for(auto &property : rtl_properties)
    result.properties.push_back(symbol_table.lookup_ref(property.identifier));

  return result;
}

void verilog_inject_monitor(
  const verilog_injectiont::monitort &monitor,
  transition_systemt &system)
{
  const auto refuse = [](const std::string &reason)
  { throw verilog_injection_unsupportedt{"monitor " + reason}; };

  // the new symbols, and whether each is a register
  std::map<irep_idt, bool> fresh;
  for(auto &symbol : monitor.symbols)
  {
    if(symbol.is_input || symbol.is_property || system.symbol_table.add(symbol))
      refuse("redeclares " + id2string(symbol.base_name));
    fresh.emplace(symbol.name, symbol.is_state_var);
  }

  // A value reads the current state of declared signals. Returns the new
  // wires among them.
  const auto reads = [&](const exprt &value, bool constant)
  {
    std::set<irep_idt> wires;
    for(auto it = value.depth_begin(); it != value.depth_end(); ++it)
    {
      if(it->id() == ID_next_symbol || it->id() == ID_nondet_symbol)
        refuse("reads a next state or a choice");
      if(it->id() != ID_symbol)
        continue;
      const auto &id = to_symbol_expr(*it).get_identifier();
      const auto *symbol = system.symbol_table.lookup(id);
      if(constant || symbol == nullptr || symbol->type != it->type())
        refuse("reads " + id2string(id));
      if(auto found = fresh.find(id); found != fresh.end() && !found->second)
        wires.insert(id);
    }
    return wires;
  };

  // Each conjunct is the only definition of a new symbol of its kind.
  std::set<std::pair<irep_idt, irep_idt>> defined;
  const auto define =
    [&](const exprt &conjunct, const irep_idt &lhs, bool is_register)
    -> const irep_idt &
  {
    if(conjunct.id() != ID_equal || to_equal_expr(conjunct).lhs().id() != lhs)
      refuse("constraint is not a definition");
    const auto &id = to_equal_expr(conjunct).lhs().get(ID_identifier);
    const auto found = fresh.find(id);
    if(found == fresh.end() || found->second != is_register)
      refuse("drives " + id2string(id));
    const auto &type = system.symbol_table.lookup_ref(id).type;
    if(to_equal_expr(conjunct).lhs().type() != type ||
       to_equal_expr(conjunct).rhs().type() != type)
      refuse("type mismatch for " + id2string(id));
    if(!defined.emplace(lhs, id).second)
      refuse("defines " + id2string(id) + " twice");
    return id;
  };

  std::map<irep_idt, std::set<irep_idt>> wires;
  for(auto &conjunct : monitor.invar)
  {
    const auto &wire = define(conjunct, ID_symbol, false);
    wires[wire] = reads(to_equal_expr(conjunct).rhs(), false);
  }
  for(auto &conjunct : monitor.init)
  {
    define(conjunct, ID_symbol, true);
    reads(to_equal_expr(conjunct).rhs(), true);
  }
  for(auto &conjunct : monitor.trans)
  {
    define(conjunct, ID_next_symbol, true);
    reads(to_equal_expr(conjunct).rhs(), false);
  }

  for(const auto &[id, reg] : fresh)
    if(!defined.count({reg ? ID_next_symbol : ID_symbol, id}))
      refuse("has no single driver: " + id2string(id));

  // The wires have an evaluation order: remove those that read no other
  // remaining wire until none is left.
  for(bool removed = true; removed;)
  {
    removed = false;
    for(auto it = wires.begin(); it != wires.end();)
      if(std::none_of(
           it->second.begin(),
           it->second.end(),
           [&](const irep_idt &id) { return wires.count(id) != 0; }))
      {
        it = wires.erase(it);
        removed = true;
      }
      else
        ++it;
  }
  if(!wires.empty())
    refuse(
      "has a combinational cycle through " + id2string(wires.begin()->first));

  const auto add = [](exprt &part, const exprt::operandst &conjuncts)
  {
    if(conjuncts.empty())
      return;
    exprt::operandst all{part};
    all.insert(all.end(), conjuncts.begin(), conjuncts.end());
    part = conjunction(all);
  };
  add(system.trans_expr.invar(), monitor.invar);
  add(system.trans_expr.init(), monitor.init);
  add(system.trans_expr.trans(), monitor.trans);
}
