/*******************************************************************\

Module: Front Ends that Produce Type-Checked Verilog

Author: EBMC contributors

\*******************************************************************/

#include "typed_frontend.h"

#include <ebmc/ebmc_error.h>
#include <ebmc/transition_system.h>

#include "verilog_frontend_attrs.h"
#include "verilog_typecheck_base.h"

#include <algorithm>
#include <set>

void typed_frontend_queryt::refine(
  const expand_conet &request,
  message_handlert &handler)
{
  if(full)
    throw ebmc_errort{} << "exact lowering returned an abstract model";
  const auto previous = required.size();
  required.insert(request.symbols.begin(), request.symbols.end());
  full = !defer_assumptions && required.size() == previous;
  defer_assumptions = false;
  messaget{handler}.statistics()
    << "Lazy elaboration: " << (full ? "exact replay" : "refining") << ", "
    << required.size() - previous << " new driver roots" << messaget::eom;
}

// Constructed on first use, so that static objects may register.
static std::vector<typed_frontendt *> &registry()
{
  static std::vector<typed_frontendt *> frontends;
  return frontends;
}

void register_typed_frontend(typed_frontendt &frontend)
{
  auto &frontends = registry();
  if(
    std::find(frontends.begin(), frontends.end(), &frontend) == frontends.end())
    frontends.push_back(&frontend);
}

const std::vector<typed_frontendt *> &typed_frontends()
{
  return registry();
}

typed_frontendt *find_typed_frontend(const std::string &selector)
{
  for(auto *frontend : registry())
    for(const auto &value : frontend->selectors())
      if(value == selector)
        return frontend;
  return nullptr;
}

std::vector<std::string> frontend_selectors()
{
  std::vector<std::string> result{"ebmc"};
  for(const auto *frontend : registry())
    for(auto &value : frontend->selectors())
      result.push_back(std::move(value));
  return result;
}

std::string frontend_selector_error()
{
  const auto selectors = frontend_selectors();
  auto result = "--frontend expects " + selectors.front();
  for(std::size_t i = 1; i < selectors.size(); i++)
    result += (i + 1 == selectors.size() ? ", or " : ", ") + selectors[i];
  return result;
}

static ebmc_errort invalid(const irep_idt &identifier)
{
  return ebmc_errort{} << "invalid result of the Verilog front end: "
                       << identifier << ' ';
}

static void validate_symbol(const irep_idt &identifier, const symbolt &symbol)
{
  static const std::set<irep_idt> net_kinds{
    irep_idt{},
    ID_supply0,
    ID_supply1,
    ID_tri,
    ID_tri0,
    ID_tri1,
    ID_triand,
    ID_trior,
    ID_trireg,
    ID_uwire,
    ID_wand,
    ID_wire,
    ID_wor};

  if(symbol.name != identifier)
    throw invalid(identifier) << "names the symbol " << symbol.name;
  if(net_kinds.count(net_kind(symbol.type)) == 0)
    throw invalid(identifier)
      << "has the unknown net type " << net_kind(symbol.type);
  if(const auto &choice = formal_choice(symbol.type);
     !choice.empty() && choice != "anyconst" && choice != "anyseq")
    throw invalid(identifier) << "has the unknown formal choice " << choice;

  // An unsupported mark elsewhere would be lost, and with it the warning
  // that the results do not cover the property.
  const bool unsupported = !unsupported_property(symbol.type).empty();
  if(unsupported && !symbol.is_property)
    throw invalid(identifier) << "is unsupported but not a property";
  if(is_unsupported_assumption(symbol.type) && !unsupported)
    throw invalid(identifier) << "is an omitted assumption without a reason";
}

void validate_elaboration(const verilog_elaborationt &design)
{
  const auto &symbols = design.symbol_table.symbols;

  const auto top = symbols.find(verilog_module_symbol(design.top_module));
  if(top == symbols.end() || top->second.type.id() != ID_module)
    throw invalid(design.top_module) << "is not a top module";

  if(design.clock_gate.has_value())
    for(const auto &signal :
        {design.clock_gate->test,
         design.clock_gate->reset_n,
         design.clock_gate->due})
      if(symbols.count(signal) == 0)
        throw invalid(signal) << "of the clock gate does not exist";

  for(const auto &[identifier, symbol] : symbols)
    validate_symbol(identifier, symbol);
}
