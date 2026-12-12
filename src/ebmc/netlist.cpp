/*******************************************************************\

Module: Netlists for EBMC

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "netlist.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/mathematical_types.h>

#include <trans-netlist/netlist.h>
#include <trans-netlist/trans_to_netlist.h>
#include <trans-netlist/trans_to_netlist_simple.h>

#include "instrument_past.h"

// largest array encoded bit by bit (2^16-bit models: 7 GB, no verdict)
static const std::size_t finite_array_bits = std::size_t{1} << 15;

static std::optional<std::size_t> scalar_width(const typet &type)
{
  if(type.id() == ID_bool)
    return 1;
  if(type.id() == ID_unsignedbv || type.id() == ID_signedbv)
    return to_bitvector_type(type).get_width();
  return {};
}

/// An unbounded array with a w-bit unsigned index has exactly 2^w elements.
static bool finite_array(typet &type)
{
  if(type.id() != ID_array || to_array_type(type).size().id() != ID_infinity)
    return false;
  const auto &array = to_array_type(type);
  const typet &index = array.size().type();
  const auto w = scalar_width(index), e = scalar_width(array.element_type());
  if(
    (index.id() != ID_unsignedbv && index.id() != ID_bool) || !w || !e ||
    *w > 16 || (*e << *w) > finite_array_bits)
  {
    return false;
  }
  typet finite = array_typet{
    array.element_type(), from_integer(power(2, *w), integer_typet{})};
  type = std::move(finite);
  return true;
}

bool has_finite_arrays(const transition_systemt &transition_system)
{
  for(const auto &[name, symbol] : transition_system.symbol_table.symbols)
  {
    typet type = symbol.type;
    if(finite_array(type))
      return true;
  }
  return false;
}

void finite_arrays(
  transition_systemt &transition_system,
  ebmc_propertiest &properties)
{
  // nothing to lower: leave the shared expressions alone
  if(!has_finite_arrays(transition_system))
    return;
  auto &symbols = transition_system.symbol_table;
  const auto lower = [](exprt &expr)
  { expr.visit_pre([](exprt &node) { finite_array(node.type()); }); };
  std::vector<irep_idt> names;
  for(const auto &[name, symbol] : symbols.symbols)
    names.push_back(name);
  for(const auto &name : names)
  {
    symbolt &symbol = symbols.get_writeable_ref(name);
    finite_array(symbol.type);
    // the module's relation is lowered once, as trans_expr below
    if(symbol.value.id() != ID_trans)
      lower(symbol.value);
  }
  lower(transition_system.trans_expr);
  for(auto &property : properties.properties)
  {
    lower(property.original_expr);
    lower(property.normalized_expr);
  }
}

netlistt make_netlist(
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  const cmdlinet &cmdline,
  message_handlert &message_handler)
{
  instrument_past(transition_system, properties);

  return make_netlist(
    transition_system.symbol_table,
    transition_system.main_symbol->name,
    transition_system.trans_expr,
    properties.make_property_map(),
    cmdline,
    message_handler);
}

netlistt make_netlist(
  symbol_table_baset &symbol_table,
  const irep_idt &module,
  const transt &trans,
  const std::map<irep_idt, exprt> &properties,
  const cmdlinet &cmdline,
  message_handlert &message_handler,
  const std::unordered_set<irep_idt> *retained_symbols)
{
  netlistt netlist;

  if(cmdline.isset("simple-netlist"))
  {
    convert_trans_to_netlist_simple(
      symbol_table,
      module,
      trans,
      properties,
      netlist,
      message_handler,
      retained_symbols);
  }
  else
  {
    convert_trans_to_netlist(
      symbol_table,
      module,
      trans,
      properties,
      netlist,
      message_handler,
      retained_symbols);
  }

  // check that the AIG is in dependency order
  netlist.check_ordering();

  return netlist;
}
