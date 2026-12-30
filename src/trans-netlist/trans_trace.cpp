/*******************************************************************\

Module: Extracting Counterexamples

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "trans_trace.h"

#include <util/c_types.h>
#include <util/ebmc_util.h>
#include <util/expr_util.h>
#include <util/json_irep.h>
#include <util/pointer_offset_size.h>
#include <util/prefix.h>
#include <util/std_expr.h>
#include <util/xml.h>

#include <goto-programs/xml_expr.h>

#include <langapi/language_util.h>

#include <verilog/aval_bval_encoding.h>
#include <verilog/verilog_types.h>

#include "instantiate_netlist.h"

#include <algorithm>
#include <cassert>
#include <ctime>
#include <iostream>
#include <string>

#include "../trans-word-level/instantiate_word_level.h"

/*******************************************************************\

Function: trans_tracet::get_max_failing_timeframe

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<std::size_t> trans_tracet::get_max_failing_timeframe() const
{
  std::optional<std::size_t> max = {};

  for(std::size_t t = 0; t < states.size(); t++)
  {
    if(states[t].property_failed)
      max=t;
  }

  return max;
}

/*******************************************************************\

Function: trans_tracet::get_min_failing_timeframe

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<std::size_t> trans_tracet::get_min_failing_timeframe() const
{
  for(std::size_t t = 0; t < states.size(); t++)
    if(states[t].property_failed)
      return t;

  return {};
}

/*******************************************************************\

Function: bvrep2binary

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::string bvrep2binary(const constant_exprt &expr)
{
  const auto &value = expr.get_value();
  std::size_t width = to_bitvector_type(expr.type()).get_width();
  std::string result;
  result.reserve(width);
  for(std::size_t dest_index = 0; dest_index < width; dest_index++)
    result.push_back(
      get_bvrep_bit(value, width, width - dest_index - 1) ? '1' : '0');
  return result;
}

static const typet &source_type(const typet &type)
{
  const auto &original = type.find("#verilog_source_type");
  return original.is_nil() ? type : static_cast<const typet &>(original);
}

static std::string source_digits(const typet &type, const exprt &rhs)
{
  if((type.id() == ID_array || type.id() == ID_struct) && rhs.id() == type.id())
  {
    std::string digits;
    size_t index = 0;
    auto elements = rhs.operands();
    if(is_stored_right_to_left(type))
      std::reverse(elements.begin(), elements.end());
    for(const auto &element : elements)
    {
      const auto &component =
        type.id() == ID_array
          ? to_array_type(type).element_type()
          : to_struct_type(type).components().at(index++).type();
      auto part = source_digits(component, element);
      if(part == "?")
        return part;
      digits += part;
    }
    return digits;
  }
  if(type.id() == ID_bool && rhs.is_constant())
    return rhs.is_true() ? "1" : "0";
  if(
    (type.id() == ID_unsignedbv || type.id() == ID_signedbv) &&
    rhs.is_constant())
    return bvrep2binary(to_constant_expr(rhs));
  if(is_four_valued(type))
  {
    if(
      !rhs.is_constant() || !can_cast_type<bitvector_typet>(rhs.type()) ||
      to_bitvector_type(rhs.type()).get_width() !=
        2 * to_bitvector_type(type).get_width())
      return "?";
    // SMT backends can return a bare BV without Verilog annotations.
    auto word = to_constant_expr(rhs);
    word.type() = lower_to_aval_bval(type);
    return id2string(raise_from_aval_bval(word, type).get_value());
  }
  return "?";
}

std::string
trans_tracet::statet::assignmentt::value_string(const namespacet &ns) const
{
  if(lhs.type().find("#verilog_source_type").is_not_nil())
  {
    const auto &type = source_type(lhs.type());
    auto digits = source_digits(type, rhs);
    if(type.get(ID_C_verilog_type) == ID_verilog_enum && digits != "?")
      return from_expr(
        ns, lhs.get(ID_identifier), constant_exprt{digits, type});
    return digits;
  }
  return rhs.is_nil() ? "?" : from_expr(ns, lhs.get(ID_identifier), rhs);
}

/*******************************************************************\

Function: show_trans_state

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void show_trans_state(
  std::size_t timeframe,
  const trans_tracet::statet &state,
  const namespacet &ns)
{
  std::cout << "Transition system state " << timeframe << "\n";
  std::cout << "----------------------------------------------------\n";

  for(const auto & a : state.assignments)
  {
    assert(a.lhs.id()==ID_symbol);

    const symbolt &symbol=ns.lookup(to_symbol_expr(a.lhs));

    if(symbol.is_auxiliary)
      continue;

    std::cout << "  " << symbol.display_name() << " = ";

    const exprt &rhs=a.rhs;

    std::cout << a.value_string(ns);

    if(
      !is_aval_bval(symbol.type) &&
      (rhs.type().id() == ID_unsignedbv || rhs.type().id() == ID_signedbv))
    {
      std::size_t width=to_bitvector_type(rhs.type()).get_width();

      if(width >= 2 && width <= 32 && rhs.id() == ID_constant)
      {
        std::cout << " ("
                  << integer2binary(
                       numeric_cast_v<mp_integer>(to_constant_expr(rhs)), width)
                  << ')';
      }
    }
    else if(rhs.type().id() == ID_bv && !is_aval_bval(symbol.type))
    {
      std::size_t width = to_bv_type(rhs.type()).get_width();

      if(width>=2 && width<=32 &&
         rhs.id()==ID_constant)
      {
        std::cout << " (" << bvrep2binary(to_constant_expr(rhs)) << ')';
      }
    }

    std::cout << '\n';
  }

  std::cout << '\n' << std::flush;
}

/*******************************************************************\

Function: show_trans_trace

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static void show_slots(
  const trans_tracet &trace,
  const namespacet &ns,
  std::ostream &out,
  bool numbered)
{
  for(std::size_t t = 0; t < trace.slots.size(); ++t)
  {
    const auto &slot = trace.slots[t];
    out << "Slot " << t;
    if(slot.property_failed)
      out << " (decision)";
    out << '\n';
    for(const auto &event : trace.slot_edges[t])
      out << "  " << event << '\n';
    auto show = [&](char region, const trans_tracet::statet &state)
    {
      for(const auto &a : state.assignments)
      {
        const auto &symbol = ns.lookup(to_symbol_expr(a.lhs));
        if(symbol.is_auxiliary)
          continue;
        if(region != 'L')
          out << "  " << region << '.';
        out << symbol.display_name();
        if(numbered)
          out << '@' << t;
        out << " = " << a.value_string(ns) << '\n';
      }
    };
    show('S', trace.slots[t ? t - 1 : 0]);
    // Retain the original numbered assignments for Active-region replay.
    if(numbered)
    {
      out << "Active (L)\n";
      show('L', trace.states[t]);
      out << "Settled (O)\n";
    }
    show('O', slot);
  }
}

void show_trans_trace(
  const trans_tracet &trace,
  messaget &message,
  const namespacet &ns,
  std::ostream &out)
{
  PRECONDITION(!trace.states.empty());

  if(!trace.slots.empty())
    return show_slots(trace, ns, out, false);

  auto l = trace.last_timeframe_to_show();

  for(std::size_t t = 0; t <= l; t++)
    show_trans_state(t, trace.states[t], ns);
}

/*******************************************************************\

Function: xml

  Inputs:

 Outputs:

 Purpose: Transform trans_tracet to XML

\*******************************************************************/

xmlt xml(const trans_tracet &trace, const namespacet &ns)
{
  PRECONDITION(!trace.states.empty());

  auto last_time_frame = trace.last_timeframe_to_show();

  xmlt dest = xmlt{"trans_trace"};

  if(trace.slots.empty() && trace.loop_start)
    dest.set_attribute("loop_start", *trace.loop_start);
  dest.new_element("mode").data=trace.mode;

  for(std::size_t t = 0; t <= last_time_frame; t++)
  {
    assert(t<trace.states.size());

    xmlt &xml_state=dest.new_element("state");
    const trans_tracet::statet &state = trace.display_states()[t];

    xml_state.new_element("timeframe").data=std::to_string(t); // will go away
    xml_state.set_attribute("timeframe", t);

    for(const auto & a : state.assignments)
    {
      xmlt &xml_assignment=xml_state.new_element("assignment");

      assert(a.lhs.id()==ID_symbol);
      const symbolt &symbol=ns.lookup(to_symbol_expr(a.lhs));

      std::string value_string = a.value_string(ns);
      std::string type_string =
        from_type(ns, symbol.name, source_type(symbol.type));

      if(a.rhs.is_nil())
        value_string="?";
      else
        xml_assignment.new_element("value_expression").new_element(xml(a.rhs, ns));

      xml_assignment.new_element("identifier").data=id2string(symbol.name);
      xml_assignment.new_element("base_name").data=id2string(symbol.base_name);
      xml_assignment.new_element("display_name").data=id2string(symbol.display_name());
      xml_assignment.new_element("value").data=value_string;
      xml_assignment.new_element("type").data=type_string;
      xml_assignment.new_element("mode").data=id2string(symbol.mode);

      #if 0
      if(a.location.is_not_nil())
      {
        xmlt &xml_location=xml_assignment.new_element();

        convert(a.location, xml_location);
        xml_location.name="location";
      }
      #endif
    }
  }

  return dest;
}

/*******************************************************************\

Function: json

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

jsont json(const trans_tracet &trace, const namespacet &ns)
{
  json_objectt json_trace;

  if(trace.slots.empty() && trace.loop_start)
    json_trace["loop_start"] = json_numbert(std::to_string(*trace.loop_start));
  json_trace["mode"] = json_stringt(trace.mode);
  json_arrayt &json_states = json_trace["states"].make_array();

  for(auto &state : trace.display_states())
  {
    json_arrayt json_assignments;

    for(const auto &a : state.assignments)
    {
      json_objectt json_assignment;

      DATA_INVARIANT(a.lhs.id() == ID_symbol, "assignment lhs must be symbol");
      const symbolt &symbol = ns.lookup(to_symbol_expr(a.lhs));

      if(symbol.is_auxiliary)
        continue; // drop

      std::string lhs_string = from_expr(ns, symbol.name, a.lhs);

      std::string value_string =
        a.rhs.is_nil() && !is_aval_bval(symbol.type) ? "" : a.value_string(ns);

      std::string type_string =
        from_type(ns, symbol.name, source_type(symbol.type));

      json_assignment["lhs"] = json_stringt(lhs_string);
      json_assignment["identifier"] = json_stringt(id2string(symbol.name));
      json_assignment["base_name"] = json_stringt(id2string(symbol.base_name));
      json_assignment["display_name"] =
        json_stringt(id2string(symbol.display_name()));
      json_assignment["value"] = json_stringt(value_string);
      json_assignment["lhs_type"] = json_stringt(type_string);
      json_assignment["mode"] = json_stringt(id2string(symbol.mode));
      json_assignment["state_var"] = jsont::json_boolean(symbol.is_state_var);

      if(a.location.is_not_nil())
        json_assignment["location"] = json(a.location);

      json_assignments.push_back(std::move(json_assignment));
    }

    json_states.push_back(std::move(json_assignments));

    if(state.property_failed)
      break; // done
  }

  return std::move(json_trace);
}

/*******************************************************************\

Function: show_trans_trace_xml

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void show_trans_trace_xml(
  const trans_tracet &trace,
  messaget &,
  const namespacet &ns,
  std::ostream &out)
{
  xml(trace, ns).output(out);
}

/*******************************************************************\

Function: show_trans_trace_json

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void show_trans_trace_json(
  const trans_tracet &trace,
  messaget &,
  const namespacet &ns,
  std::ostream &out)
{
  out << json(trace, ns);
}

/*******************************************************************\

Function: vcd_width

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static mp_integer vcd_width(
  const typet &type,
  const namespacet &ns)
{
  if(type.id() == ID_struct_tag)
    return vcd_width(ns.follow_tag(to_struct_tag_type(type)), ns);
  if(type.id() == ID_union_tag)
    return vcd_width(ns.follow_tag(to_union_tag_type(type)), ns);
  if(is_aval_bval(type))
    return aval_bval_width(type);
  if(is_four_valued(type))
    return to_bitvector_type(type).get_width();
  if(
    type.id() == ID_unsignedbv || type.id() == ID_signedbv ||
    type.id() == ID_bv || type.id() == ID_fixedbv || type.id() == ID_floatbv ||
    type.id() == ID_pointer)
  {
    return to_bitvector_type(type).get_width();
  }
  else if(type.id()==ID_array)
  {
    auto &array_type = to_array_type(type);
    mp_integer sub = vcd_width(array_type.element_type(), ns);

    // get size
    const exprt &size = array_type.size();

    // constant?
    mp_integer i;

    if(to_integer_non_constant(size, i))
      return -1; // we cannot distinguish the elements

    return sub*i;
  }
  else if(type.id()==ID_struct)
  {
    const struct_typet &struct_type=to_struct_type(type);
    const struct_typet::componentst &components=
      struct_type.components();

    mp_integer result=0;

    for(const auto & it : components)
    {
      const typet &subtype=it.type();
      mp_integer sub_size = vcd_width(subtype, ns);
      if(sub_size==-1) return -1;
      result+=sub_size;
    }

    return result;
  }
  else if(type.id() == ID_union && !to_union_type(type).components().empty())
  {
    // the first component gives the value, see as_vcd_binary
    return vcd_width(to_union_type(type).components().front().type(), ns);
  }
  else if(type.id()==ID_bool)
    return 1;
  else if(type.id()==ID_integer)
    return 32; // no better idea.
  else
    return -1;
}

/*******************************************************************\

Function: as_vcd_binary

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static std::string as_vcd_binary(
  const exprt &expr,
  const namespacet &ns)
{
  const auto &type = expr.type();

  if(expr.id()==ID_constant)
  {
    if(type.id() == ID_bool)
      return expr.is_true() ? "1" : "0";
    if(is_four_valued(type))
      return id2string(to_constant_expr(expr).get_value());
    if(type.id() == ID_bv || type.id() == ID_fixedbv || type.id() == ID_floatbv)
    {
      // numeric_cast does not interpret these; output the bits
      auto width = to_bitvector_type(type).get_width();
      auto i = bvrep2integer(to_constant_expr(expr).get_value(), width, false);
      return integer2binary(i, width);
    }
    else if(
      type.id() == ID_unsignedbv || type.id() == ID_signedbv ||
      type.id() == ID_pointer || type.id() == ID_integer)
    {
      mp_integer i = numeric_cast_v<mp_integer>(to_constant_expr(expr));
      auto width = numeric_cast_v<std::size_t>(vcd_width(type, ns));
      return integer2binary(i, width);
    }
  }
  else if(expr.id()==ID_array)
  {
    std::string result;

    auto elements = expr.operands();
    if(is_stored_right_to_left(type))
      std::reverse(elements.begin(), elements.end());

    for(const auto &element : elements)
      result += as_vcd_binary(element, ns);

    return result;
  }
  else if(expr.id()==ID_struct)
  {
    std::string result;

    forall_operands(it, expr)
      result+=as_vcd_binary(*it, ns);

    return result;
  }
  else if(expr.id()==ID_union)
  {
    return as_vcd_binary(to_union_expr(expr).op(), ns);
  }
  else if(expr.id() == ID_typecast)
  {
    // the SMT backends give the value of a union as a cast of its bits
    const auto &op = to_typecast_expr(expr).op();
    if(vcd_width(op.type(), ns) == vcd_width(type, ns))
      return as_vcd_binary(op, ns);
  }

  // build "xxx"

  mp_integer width=vcd_width(type, ns);

  if(width>=0)
  {
    std::string result;

    for(; width!=0; --width)
      result+='x';

    return result;
  }

  return "";
}

/*******************************************************************\

Function: vcd_identifier

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static std::string
vcd_identifier(std::string result, std::set<std::string> &used)
{
  if(has_prefix(result, "verilog::") || has_prefix(result, "Verilog::"))
    result.erase(0, 9);
  else if(has_prefix(result, "smv::"))
    result.erase(0, 5);

  // Keep readable codes where possible. Reserve ! for unique replacements.
  if(
    result.empty() || result.front() == '!' ||
    std::any_of(result.begin(), result.end(), [](unsigned char c) {
      return c < '!' || c > '~';
    }) ||
    !used.insert(result).second)
  {
    result = "!" + std::to_string(used.size());
    used.insert(result);
  }
  return result;
}

struct vcd_signalt
{
  const symbolt &symbol;
  std::string code;
};

using vcd_signalst = std::map<irep_idt, vcd_signalt>;

static std::string vcd_name(std::string name)
{
  // The space terminating a Verilog escaped identifier is not part of it.
  name.erase(name.find_last_not_of(" \t\r\n") + 1);
  return name;
}

/*******************************************************************\

Function: show_trans_state_vcd

  Inputs:

 Outputs:

 Purpose: dumps the counterexample state in vcd format to be
          viewed in modelsim or any other simulator

\*******************************************************************/

static void show_trans_state_vcd(
  std::size_t timeframe,
  const trans_tracet::statet &previous_state,
  const trans_tracet::statet &current_state,
  const vcd_signalst &signals,
  const namespacet &ns,
  std::ostream &out)
{
  out << "#" << timeframe << '\n';

  // build map for previous state
  std::map<irep_idt, exprt> previous_values;

  for(const auto & a : previous_state.assignments)
    previous_values[a.lhs.get(ID_identifier)]=a.rhs;

  // now dump current state
  for(const auto & a : current_state.assignments)
  {
    assert(a.lhs.id()==ID_symbol);

    const auto it = signals.find(to_symbol_expr(a.lhs).identifier());
    if(it == signals.end() || it->second.code.empty() || a.rhs.is_nil())
      continue;

    const auto &[symbol, code] = it->second;
    if(timeframe != 0 && previous_values[symbol.name] == a.rhs)
      continue;

    if(symbol.type.find("#verilog_source_type").is_not_nil())
    {
      const auto digits = source_digits(source_type(symbol.type), a.rhs);
      if(digits == "?")
        continue;
      if(digits.size() == 1)
        out << digits;
      else
        out << 'b' << digits << ' ';
      out << code << '\n';
    }
    else if(a.lhs.type().id() == ID_bool)
    {
      // booleans are special -- no space!

      if(a.rhs == true)
        out << '1' << code << '\n';
      else if(a.rhs == false)
        out << '0' << code << '\n';
      else
        out << 'x' << code << '\n';
    }
    else
    {
      out << 'b' << as_vcd_binary(a.rhs, ns) << ' '
          << code << '\n';
    }
  }
}

/*******************************************************************\

Function: vcd_suffix

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static std::string vcd_suffix(
  const typet &type,
  const namespacet &ns)
{
  if(type.id()==ID_unsignedbv ||
     type.id()==ID_signedbv ||
     type.id()==ID_bv ||
     type.id()==ID_fixedbv ||
     type.id()==ID_floatbv ||
     type.id()==ID_verilog_signedbv ||
     type.id()==ID_verilog_unsignedbv)
  {
    mp_integer width=vcd_width(type, ns);
    if(is_four_valued(type) && width == 1 && type.get(ID_C_offset).empty())
      return "";
    mp_integer offset=string2integer(type.get_string(ID_C_offset));

    mp_integer left_bound, right_bound;

    left_bound = offset;
    right_bound = left_bound+width-1;

    if(!type.get_bool(ID_C_increasing))
      std::swap(left_bound, right_bound);

    return "["+integer2string(left_bound)+":"+integer2string(right_bound)+"]";
  }
  else if(
    type.id() == ID_array &&
    type.get(ID_C_verilog_type) != ID_verilog_packed_array)
  {
    // get size
    auto &array_type = to_array_type(type);
    const exprt &size = array_type.size();

    // constant?
    mp_integer i;

    if(to_integer_non_constant(size, i))
      return ""; // we cannot distinguish the elements

    mp_integer left_bound, right_bound;
    left_bound=0;
    right_bound=left_bound+i-1;

    return "[" + integer2string(left_bound) + ":" +
           integer2string(right_bound) + "]" +
           vcd_suffix(array_type.element_type(), ns);
  }
  else if(type.id()==ID_bool)
    return "";
  else if(type.id()==ID_integer)
    return "";
  else
  {
    // Packed arrays and structs are one vector (1800-2017 21.7.5),
    // with bit 0 on the right (7.2.1, 7.4.1).
    return "[" + integer2string(vcd_width(type, ns) - 1) + ":0]";
  }
}

/*******************************************************************\

Function: vcd_hierarchy_rec

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static void vcd_hierarchy_rec(
  const namespacet &ns,
  vcd_signalst &ids,
  std::set<std::string> &used,
  const std::string &prefix,
  std::ostream &out,
  std::size_t depth,
  bool top = true)
{
  std::set<std::string> sub_modules;

  for(auto &[id, signal] : ids)
  {
    // Declare names outside the module under their full name once.
    const bool local = has_prefix(id2string(id), prefix);
    if(!local && !top)
      continue;
    std::string reference = id2string(id);
    if(local)
    {
      reference.erase(0, prefix.size());
      // Dots inside an escaped identifier are literal.
      const auto start =
        has_prefix(reference, "\\") ? reference.find_first_of(" \t\r\n") : 0;
      const auto dot = reference.find('.', start);
      if(dot != std::string::npos)
      {
        sub_modules.insert(reference.substr(0, dot));
        continue;
      }
    }

    auto &[symbol, code] = signal;
    std::string signal_class;

    if(symbol.type.id()==ID_integer)
      signal_class="integer";
    else if(symbol.is_state_var)
      signal_class="reg";
    else
      signal_class="wire";

    mp_integer width=vcd_width(symbol.type, ns);

    std::string suffix = vcd_suffix(source_type(symbol.type), ns);

    if(width >= 1)
    {
      code = vcd_identifier(id2string(symbol.display_name()), used);
      out << std::string(depth * 2, ' ') << "$var " << signal_class << " "
          << width << " " << code << " "
          << vcd_name(reference) << (suffix.empty() ? "" : " ")
          << suffix << " $end" << '\n';
    }
  }

  // now do sub modules
  for(const auto & identifier : sub_modules)
  {
    out << std::string(depth*2, ' ')
        << "$scope module " << vcd_name(identifier) << " $end\n";

    // recursive call
    vcd_hierarchy_rec(
      ns, ids, used, prefix + identifier + ".", out, depth + 1, false);

    out << std::string(depth*2, ' ')
        << "$upscope $end\n";
  }
}

/*******************************************************************\

Function: show_trans_trace_vcd

  Inputs:

 Outputs:

 Purpose: dumps the counterexample trace in vcd format to be
          viewed in modelsim or any other simulator

\*******************************************************************/

void show_trans_trace_vcd(
  const trans_tracet &trace,
  messaget &message,
  const namespacet &ns,
  std::ostream &out)
{
  time_t t;
  time(&t);
  out << "$date\n  " << ctime(&t) << "$end" << '\n';

  out << "$timescale\n  1ns\n$end" << '\n';

  if(trace.states.empty()) return;

  if(trace.slots.empty() && trace.loop_start)
    out << "$comment witness loop " << *trace.loop_start << " -> "
        << trace.states.size() - 1 << " (equal endpoints) $end\n";

  const auto &states = trace.display_states();
  const auto &state = states.front();
  if(!trace.slots.empty())
    out << "$comment Logical time: #0 initial levels, one tick per settled "
           "slot $end\n";

  if(trace.total_extension)
    out << "$comment finite witness with proved total extension $end\n";
  if(state.assignments.empty() && (trace.loop_start || trace.total_extension))
  {
    out << "$scope module ebmc $end\n$var wire 1 ! property_failed $end\n"
           "$upscope $end\n$enddefinitions $end\n";
    for(std::size_t t = 0; t <= trace.last_timeframe_to_show(); ++t)
      out << '#' << t << '\n' << trace.states[t].property_failed << "!\n";
    return;
  }
  if(state.assignments.empty() && !trace.slots.empty())
  {
    out << "$enddefinitions $end\n";
    for(std::size_t t = 0; t < trace.slots.size(); ++t)
      out << '#' << t << '\n';
    return;
  }
  // Resolve each signal once, including signals first assigned after #0.
  vcd_signalst ids;
  const symbolt *module = nullptr;
  std::set<irep_idt> seen;
  for(const auto &frame : states)
    for(const auto &a : frame.assignments)
    {
      const auto &id = to_symbol_expr(a.lhs).identifier();
      if(!seen.insert(id).second)
        continue;
      const symbolt *symbol;
      if(ns.lookup(id, symbol))
        message.warning() << "Unknown VCD signal " << id << messaget::eom;
      else if(!symbol->is_auxiliary)
      {
        ids.emplace(id, vcd_signalt{*symbol, {}});
        if(!module && ns.lookup(symbol->module, module))
          message.warning() << "Unknown VCD module for " << id << messaget::eom;
      }
    }

  std::set<std::string> used;
  const bool scoped = module && module->base_name != "$root";
  if(scoped)
    out << "$scope module " << vcd_name(id2string(module->display_name()))
        << " $end\n";

  // SMV's flattened symbols use "module::var::name".
  std::string prefix;
  if(module)
    prefix = id2string(module->name) + (module->mode == "SMV" ? "::var::" : ".");
  vcd_hierarchy_rec(ns, ids, used, prefix, out, scoped ? 1 : 0);
  if(scoped)
    out << "$upscope $end\n";

  out << "$enddefinitions $end\n";

  auto l = trace.last_timeframe_to_show();

  for(std::size_t t = 0; t <= l; t++)
  {
    show_trans_state_vcd(t, states[t ? t - 1 : 0], states[t], ids, ns, out);
    if(!trace.slots.empty())
      for(const auto &event : trace.slot_edges[t])
        out << "$comment " << event << " $end\n";
  }
}

/*******************************************************************\

Function: show_trans_state_numbered

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void show_trans_state_numbered(
  std::size_t timeframe,
  const trans_tracet::statet &state,
  const namespacet &ns)
{
  for(const auto &a : state.assignments)
  {
    DATA_INVARIANT(
      a.lhs.id() == ID_symbol, "trace assignment lhs must be symbol");

    const symbolt &symbol = ns.lookup(to_symbol_expr(a.lhs));

    std::cout << symbol.display_name() << '@' << timeframe << " = ";

    std::cout << a.value_string(ns);

    std::cout << '\n';
  }
}

/*******************************************************************\

Function: show_trans_trace_numbered

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void show_trans_trace_numbered(
  const trans_tracet &trace,
  messaget &message,
  const namespacet &ns,
  std::ostream &out)
{
  PRECONDITION(!trace.states.empty());

  if(!trace.slots.empty())
    return show_slots(trace, ns, out, true);

  auto l = trace.last_timeframe_to_show();

  for(std::size_t t = 0; t <= l; t++)
    show_trans_state_numbered(t, trace.states[t], ns);
}
