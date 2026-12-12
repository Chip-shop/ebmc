/*******************************************************************\

Module: HWMCC Witnesses

\*******************************************************************/

#include "hwmcc_witness.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/cmdline.h>
#include <util/message.h>
#include <util/std_expr.h>

#include <algorithm>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>

/// MSB first; none for a value that is not a Boolean or bit-vector constant
static std::optional<std::string> bits(const exprt &value, const typet &type)
{
  if(type.id() == ID_bool && (value.is_true() || value.is_false()))
    return value.is_true() ? "1" : "0";
  const auto bv = type_try_dynamic_cast<bitvector_typet>(type);
  if(!bv || !value.is_constant() || value.type() != type)
    return {};
  const std::size_t width = bv->get_width();
  std::string result(width, '0');
  for(std::size_t i = 0; i < width; i++)
    if(get_bvrep_bit(to_constant_expr(value).get_value(), width, i))
      result[width - 1 - i] = '1';
  return result;
}

/// The explicit elements of an array value, by index bits; false unless
/// btorsim's default of 0 covers all others
static bool array_elements(
  const exprt &value,
  const array_typet &type,
  std::map<std::string, std::string> &elements)
{
  if(value.is_nil())
    return true;
  if(value.id() == ID_array_of)
  {
    const auto element =
      bits(to_array_of_expr(value).what(), type.element_type());
    return element && element->find('1') == std::string::npos;
  }
  const bool with = value.id() == ID_with;
  if(with && !array_elements(to_with_expr(value).old(), type, elements))
    return false;
  if(!with && value.id() != ID_array_list)
    return false;
  // with: old, index, value, ...; array_list: index, value, ...
  for(std::size_t i = with ? 1 : 0; i + 1 < value.operands().size(); i += 2)
  {
    const auto index = bits(value.operands()[i], type.size().type());
    const auto element = bits(value.operands()[i + 1], type.element_type());
    if(!index || !element)
      return false;
    elements[*index] = *element;
  }
  return true;
}

std::optional<std::string> write_hwmcc_witness(
  const transition_systemt &system,
  const ebmc_propertiest::propertyt &property,
  const std::string &path)
{
  if(!system.hwmcc_order)
    return "unsupported-language";
  const auto &order = *system.hwmcc_order;
  const auto bad =
    std::find(order.bad.begin(), order.bad.end(), property.identifier);
  if(bad == order.bad.end())
    return "not-safety";
  if(!property.is_refuted())
    return "not-refuted";
  // e.g. --finite-prefix skips certification
  if(
    property.witness_certificate ==
    ebmc_propertiest::propertyt::witness_certificatet::NONE)
    return "not-certified";
  const auto &trace = property.witness_trace;
  const auto last = trace && !trace->states.empty()
                      ? trace->get_min_failing_timeframe()
                      : std::optional<std::size_t>{};
  if(!last)
    return "no-trace";
  // btorsim cannot simulate arrays of arrays
  for(const auto *ids : {&order.inputs, &order.states})
    for(const auto &id : *ids)
    {
      const typet &type = system.symbol_table.lookup_ref(id).type;
      if(
        type.id() == ID_array &&
        to_array_type(type).element_type().id() == ID_array)
        return "array-value-unsupported";
    }

  // the inputs and states in the frames up to the bad state; a lasso
  // suffix is not written
  std::map<irep_idt, std::vector<const exprt *>> values;
  for(const auto &id : order.inputs)
    values[id].resize(*last + 1, nullptr);
  for(const auto &id : order.states)
    values[id].resize(*last + 1, nullptr);
  for(std::size_t t = 0; t <= *last; t++)
    for(const auto &assignment : trace->states[t].assignments)
      if(assignment.lhs.id() == ID_symbol)
      {
        const auto it =
          values.find(to_symbol_expr(assignment.lhs).identifier());
        if(it != values.end())
          it->second[t] = &assignment.rhs;
      }
  const auto value = [&values](std::size_t t, const irep_idt &id) -> exprt
  {
    const exprt *v = values.at(id)[t];
    return v ? *v : nil_exprt{};
  };

  std::ostringstream out;
  const auto property_line = 'b' + std::to_string(bad - order.bad.begin());
  if(!order.btor2)
  {
    out << "1\n" << property_line << '\n';
    // x leaves an unassigned latch to its reset value
    for(const auto &latch : order.states)
    {
      const auto v = value(0, latch);
      const auto b = bits(v, bool_typet{});
      if(!b && !v.is_nil())
        return "value-unsupported";
      out << (b ? *b : "x");
    }
    out << '\n';
    for(std::size_t t = 0; t <= *last; t++)
    {
      for(const auto &input : order.inputs)
      {
        const auto v = value(t, input);
        const auto b = bits(v, bool_typet{});
        if(!b && !v.is_nil())
          return "value-unsupported";
        out << (b ? *b : "0");
      }
      out << '\n';
    }
  }
  else
  {
    const auto line = [&](std::size_t index, const irep_idt &id, std::size_t t)
      -> std::optional<std::string>
    {
      const auto v = value(t, id);
      const typet &type = system.symbol_table.lookup_ref(id).type;
      // unassigned: outside the trace's cone, so btorsim's 0 is as good
      if(v.is_nil())
        return {};
      if(type.id() != ID_array)
      {
        const auto b = bits(v, type);
        if(!b)
          return "value-unsupported";
        out << index << ' ' << *b << '\n';
        return {};
      }
      std::map<std::string, std::string> elements;
      if(!array_elements(v, to_array_type(type), elements))
        return "array-value-unsupported";
      for(const auto &[i, element] : elements)
        out << index << " [" << i << "] " << element << '\n';
      return {};
    };
    out << "sat\n" << property_line << '\n';
    for(std::size_t t = 0; t <= *last; t++)
    {
      // #0: the states without init; #t: the states without next, which
      // btorsim otherwise resets to 0
      out << '#' << t << '\n';
      for(std::size_t i = 0; i < order.states.size(); i++)
        if(
          t == 0 ? !order.initialized.count(order.states[i])
                 : !order.has_next.count(order.states[i]))
          if(const auto reason = line(i, order.states[i], t))
            return reason;
      out << '@' << t << '\n';
      for(std::size_t i = 0; i < order.inputs.size(); i++)
        if(const auto reason = line(i, order.inputs[i], t))
          return reason;
    }
  }
  out << ".\n";
  if(!out)
    return "write-failed";

  if(path == "-")
  {
    std::cout << out.str() << std::flush;
    return std::cout ? std::optional<std::string>{} : "write-failed";
  }
  // remove a partial output only if this call created the file
  std::error_code error;
  const bool existed =
    std::filesystem::exists(std::filesystem::symlink_status(path, error));
  std::ofstream file(path);
  const bool opened = file.is_open();
  file << out.str();
  file.close();
  if(!file)
  {
    if(opened && !existed)
      std::remove(path.c_str());
    return "write-failed";
  }
  return {};
}

void hwmcc_witness(
  const cmdlinet &cmdline,
  const transition_systemt &system,
  const ebmc_propertiest::propertiest &properties,
  message_handlert &message_handler)
{
  const ebmc_propertiest::propertyt *chosen = nullptr;
  for(const auto &id :
      system.hwmcc_order ? system.hwmcc_order->bad : std::vector<irep_idt>{})
  {
    const auto it = std::find_if(
      properties.begin(),
      properties.end(),
      [&id](const ebmc_propertiest::propertyt &property)
      { return property.identifier == id && property.is_refuted(); });
    if(it != properties.end())
    {
      chosen = &*it;
      break;
    }
  }
  // --property disables all others
  if(!chosen && cmdline.isset("property"))
  {
    for(const auto &property : properties)
      if(!property.is_disabled())
      {
        chosen = &property;
        break;
      }
  }

  const auto path = cmdline.get_value("hwmcc-witness");
  const std::optional<std::string> reason =
    chosen               ? write_hwmcc_witness(system, *chosen, path)
    : system.hwmcc_order ? "not-refuted"
                         : "unsupported-language";
  messaget message{message_handler};
  if(reason)
    message.result() << "HWMCC witness not written: " << *reason
                     << messaget::eom;
  else
    message.result() << "HWMCC witness for " << chosen->name << " written to "
                     << path << messaget::eom;
}
