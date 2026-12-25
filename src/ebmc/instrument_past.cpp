/*******************************************************************\

Module: $past Instrumentation

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "instrument_past.h"

#include <util/arith_tools.h>
#include <util/expr_iterator.h>
#include <util/replace_expr.h>

#include <verilog/verilog_expr.h>

#include "ebmc_error.h"

#include <optional>
#include <set>

// The set is ordered to get a stable numbering
using past_sett = std::set<verilog_past_exprt>;

// A constant in-range lane read commutes with $past, including the default
// before frame zero. Sample only the consumed lanes so their history state
// has scalar initial values. Keep aggregate and unchecked reads unchanged.
static std::optional<verilog_past_exprt>
sample_packed_lane(const index_exprt &read)
{
  const auto &array = read.array();
  if(
    (array.id() != ID_verilog_past && array.id() != ID_index) ||
    array.type().get(ID_C_verilog_type) != ID_verilog_packed_array)
    return {};

  const auto index = numeric_cast<mp_integer>(read.index());
  const auto size = numeric_cast<mp_integer>(to_array_type(array.type()).size());
  if(!index || !size || *index < 0 || *index >= *size)
    return {};

  std::optional<verilog_past_exprt> sample;
  if(array.id() == ID_verilog_past)
    sample = to_verilog_past_expr(array);
  else
    sample = sample_packed_lane(to_index_expr(array));

  if(sample)
  {
    auto lane = read;
    lane.array() = sample->what();
    return verilog_past_exprt{std::move(lane), sample->ticks()};
  }
  return {};
}

static void sample_packed_lanes(exprt &expr)
{
  replace_mapt replacements;
  for(auto it = expr.depth_begin(); it != expr.depth_end(); ++it)
    if(it->id() == ID_index && it->type().id() != ID_array)
      if(auto sampled = sample_packed_lane(to_index_expr(*it)))
        replacements.emplace(*it, std::move(*sampled));
  if(!replacements.empty())
    replace_expr(replacements, expr);
}

void collect_past(const exprt &expr, past_sett &past_set)
{
  for(auto it = expr.depth_begin(); it != expr.depth_end(); ++it)
  {
    if(it->id() == ID_verilog_past)
      past_set.insert(to_verilog_past_expr(*it));
  }
}

void collect_past(
  const transition_systemt &transition_system,
  past_sett &past_set)
{
  collect_past(transition_system.trans_expr, past_set);
}

void collect_past(const ebmc_propertiest &properties, past_sett &past_set)
{
  for(auto &property : properties.properties)
  {
    collect_past(property.normalized_expr, past_set);
  }
}

/// Adds missing $past(x, y) when $past(x, z) with z>y exists.
void complete_past_set(past_sett &past_set)
{
  past_sett new_entries;

  for(const auto &past_expr : past_set)
  {
    auto ticks_int_opt = numeric_cast<mp_integer>(past_expr.ticks());
    if(!ticks_int_opt.has_value())
      throw ebmc_errort() << "$past with non-constant number of ticks";

    // A frontend retry can bypass the slang depth check. Bound the
    // expansion here too, before allocating a register for every tick.
    if(*ticks_int_opt > 4096)
      throw ebmc_errort{}.with_exit_code(2)
        << "$past depth exceeds 4096 cycles";

    for(mp_integer i = 1; i < *ticks_int_opt; ++i)
    {
      auto new_past_expr = past_expr;
      new_past_expr.ticks() = from_integer(i, new_past_expr.ticks().type());
      new_entries.insert(new_past_expr);
    }
  }

  // now merge in the new entries
  past_set.insert(new_entries.begin(), new_entries.end());
}

replace_mapt
model_past(const past_sett &past_set, transition_systemt &transition_system)
{
  replace_mapt past_map;
  std::size_t number = 0;

  for(auto &past_expr : past_set)
  {
    auto ticks_int_opt = numeric_cast<mp_integer>(past_expr.ticks());
    if(!ticks_int_opt.has_value())
      throw ebmc_errort() << "$past with non-constant number of ticks";

    if(*ticks_int_opt == 0)
    {
      past_map[past_expr] = past_expr.what();
    }
    else if(*ticks_int_opt >= 1)
    {
      // The caller can reuse a transition system for several property batches.
      const auto suffix = "@" + integer2string(*ticks_int_opt);
      irep_idt identifier;
      do
      {
        identifier = "ebmc::$past" + std::to_string(++number) + suffix;
      } while(transition_system.symbol_table.has_symbol(identifier));

      const symbol_exprt symbol_expr(identifier, past_expr.type());

      // add to symbol table
      {
        symbolt symbol{
          identifier, past_expr.type(), transition_system.main_symbol->mode};
        symbol.is_state_var = true;
        symbol.module = transition_system.main_symbol->module;
        CHECK_RETURN(!transition_system.symbol_table.add(std::move(symbol)));
      }

      past_map[past_expr] = symbol_expr;
    }
  }

  // Now generate constraints
  exprt::operandst init_conjuncts;

  for(auto &past_expr : past_set)
  {
    auto ticks_int_opt = numeric_cast<mp_integer>(past_expr.ticks());
    if(!ticks_int_opt.has_value())
      throw ebmc_errort() << "$past with non-constant number of ticks";

    if(*ticks_int_opt >= 1)
    {
      auto symbol_expr = past_map[past_expr];

      // These start with zero
      init_conjuncts.push_back(
        equal_exprt{symbol_expr, past_expr.default_value()});
    }
  }

  if(!init_conjuncts.empty())
    transition_system.trans_expr.init() = and_exprt{
      transition_system.trans_expr.init(), conjunction(init_conjuncts)};

  exprt::operandst trans_conjuncts;

  for(auto &past_expr : past_set)
  {
    auto ticks_int_opt = numeric_cast<mp_integer>(past_expr.ticks());
    if(!ticks_int_opt.has_value())
      throw ebmc_errort() << "$past with non-constant number of ticks";

    if(*ticks_int_opt >= 1)
    {
      auto symbol_expr = past_map[past_expr];

      exprt next_symbol_expr = to_symbol_expr(symbol_expr);
      next_symbol_expr.id(ID_next_symbol);

      exprt rhs;

      if(*ticks_int_opt == 1)
        rhs = past_expr.what();
      else
      {
        auto new_past_expr = past_expr;
        new_past_expr.ticks() =
          from_integer(*ticks_int_opt - 1, new_past_expr.ticks().type());
        // Must be in map, guaranteed by complete_past_set
        auto map_entry = past_map.find(new_past_expr);
        CHECK_RETURN(map_entry != past_map.end());
        rhs = map_entry->second;
      }

      // With a gate, the value only advances at ticks at which the
      // gate holds, 1800-2017 16.9.3.
      if(past_expr.has_gate())
        rhs = if_exprt{past_expr.gate(), rhs, symbol_expr};

      trans_conjuncts.push_back(equal_exprt{next_symbol_expr, rhs});
    }
  }

  if(!trans_conjuncts.empty())
    transition_system.trans_expr.trans() = and_exprt{
      transition_system.trans_expr.trans(), conjunction(trans_conjuncts)};

  return past_map;
}

void instrument_past_model(
  const replace_mapt &past_map,
  transition_systemt &transition_system)
{
  replace_expr(past_map, transition_system.trans_expr);
}

void instrument_past_model(
  const replace_mapt &past_map,
  ebmc_propertiest &properties)
{
  for(auto &property : properties.properties)
  {
    replace_expr(past_map, property.normalized_expr);
  }
}

void instrument_past(
  transition_systemt &transition_system,
  ebmc_propertiest &properties)
{
  sample_packed_lanes(transition_system.trans_expr);
  for(auto &property : properties.properties)
    sample_packed_lanes(property.normalized_expr);

  past_sett past_set;
  collect_past(transition_system, past_set);
  collect_past(properties, past_set);

  complete_past_set(past_set);

  auto past_map = model_past(past_set, transition_system);

  instrument_past_model(past_map, transition_system);
  instrument_past_model(past_map, properties);
}

bool has_past(
  const transition_systemt &transition_system,
  const ebmc_propertiest &properties)
{
  past_sett past_set;
  collect_past(transition_system, past_set);
  collect_past(properties, past_set);

  return !past_set.empty();
}
