/*******************************************************************\

Module: Output AIGER

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "output_aiger.h"

#include <util/irep_hash.h>
#include <util/json.h>
#include <util/output_file.h>
#include <util/prefix.h>

#include <solvers/prop/literal_expr.h>
#include <trans-netlist/netlist.h>

#include "ebmc_error.h"
#include "ebmc_properties.h"

#include <algorithm>
#include <filesystem>
#include <limits>
#include <map>
#include <memory>
#include <ostream>
#include <set>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

extern "C"
{
#include <aiger-1.9/aiger.h>
}

/// Convert a literalt to an AIGER literal.
/// AIGER uses variable 0 for the constant FALSE.
/// CBMC variables start at 0, so we map var_no v to AIGER variable v+1.
static unsigned to_aiger_lit(literalt l)
{
  if(l.is_false())
    return aiger_false;
  if(l.is_true())
    return aiger_true;
  return ((l.var_no() + 1) << 1) | (l.sign() ? 1u : 0u);
}

/// Sanitize a string for use as an AIGER symbol name. The AIGER
/// symbol-table format is "<type><pos> <name>\n" where the name
/// extends to the end of the line: the reader (aiger.c) consumes
/// characters up to '\n', and the writer asserts the name is
/// non-empty. Spaces are therefore fine (and can occur, e.g., in
/// VHDL extended identifiers), but an embedded newline would
/// corrupt the symbol table, a carriage return would pollute
/// round-trips, and an empty name would trip the writer's
/// assertion. Replace control characters by '_' and map an empty
/// name to "_".
static std::string aiger_symbol_name(const std::string &src)
{
  std::string result = src;
  for(auto &ch : result)
    if(static_cast<unsigned char>(ch) < ' ')
      ch = '_';
  if(result.empty())
    result = "_";
  return result;
}

/// Get the body literal for an invariant property (G/AG/sva_always).
/// Returns {} if the property is not a supported invariant form.
static std::optional<literalt>
invariant_literal(const std::optional<exprt> &netlist_expr)
{
  if(!netlist_expr.has_value())
    return {};

  auto &expr = netlist_expr.value();

  // Must be G(...), AG(...), or sva_always(...)
  if(expr.id() != ID_G && expr.id() != ID_AG && expr.id() != ID_sva_always)
  {
    return {};
  }

  auto &body = to_unary_expr(expr).op();

  if(body.id() != ID_literal)
    return {};

  return to_literal_expr(body).get_literal();
}

struct aiger_initialt
{
  std::map<unsigned, unsigned> resets;
  // the conjuncts that are not given by the resets
  bvt guarded;
};

// A conjunction of signed latch literals can be represented by native resets.
// Keep any remaining relation, including a contradiction, as a first-frame
// constraint.
static aiger_initialt classify_initial(const netlistt &netlist)
{
  aiger_initialt result;
  bvt pending = netlist.initial;
  std::unordered_set<unsigned> expanded;
  while(!pending.empty())
  {
    const auto literal = pending.back();
    pending.pop_back();
    if(literal.is_true())
      continue;

    if(literal.is_false())
      result.guarded.push_back(literal);
    else if(netlist.var_map.latches.count(literal.var_no()) != 0)
    {
      const unsigned reset = literal.sign() ? aiger_false : aiger_true;
      const auto entry = result.resets.emplace(literal.var_no(), reset).first;
      if(entry->second != reset)
        result.guarded.push_back(literal);
    }
    else if(!literal.sign() && netlist.get_node(literal).is_and())
    {
      if(expanded.insert(literal.var_no()).second)
      {
        const auto &node = netlist.get_node(literal);
        pending.push_back(node.a);
        pending.push_back(node.b);
      }
    }
    else
      result.guarded.push_back(literal);
  }
  return result;
}

static unsigned fresh_aiger_literal(const aiger &model)
{
  if(model.maxvar >= (std::numeric_limits<unsigned>::max() >> 1))
    throw ebmc_errort{} << "AIGER: no room for initial-state guard literals";
  return (model.maxvar + 1) << 1;
}

static void add_initial_guard(aiger *aig, const bvt &initial)
{
  const auto started = fresh_aiger_literal(*aig);
  aiger_add_latch(aig, started, aiger_true, nullptr);
  aiger_add_reset(aig, started, aiger_false);

  for(auto literal : initial)
  {
    // started || literal holds unconditionally from frame 1 onward.
    const auto violated = fresh_aiger_literal(*aig);
    aiger_add_and(aig, violated, started ^ 1, to_aiger_lit(!literal));
    aiger_add_constraint(aig, violated ^ 1, nullptr);
  }
}

using aiger_ptrt = std::unique_ptr<aiger, decltype(&aiger_reset)>;

static aiger_ptrt
make_aiger(const netlistt &netlist, const ebmc_propertiest &properties)
{
  aiger_ptrt model(aiger_init(), aiger_reset);
  auto *aig = model.get();

  // The netlist stores normalized expressions without the assume wrapper.
  for(const auto &property : properties.properties)
  {
    if(property.is_disabled())
      continue;

    auto entry = netlist.properties.find(property.identifier);
    auto literal = entry == netlist.properties.end()
                     ? std::nullopt
                     : invariant_literal(entry->second);
    if(!literal.has_value() || property.is_exists_path())
      throw ebmc_errort{}.with_location(property.location)
        << "AIGER: unsupported "
        << (property.is_assumption() ? "assumption" : "property") << " '"
        << property.name << "' (expected always with a non-temporal operand)";

    const auto name = aiger_symbol_name(id2string(property.identifier));
    if(property.is_assumption())
      aiger_add_constraint(aig, to_aiger_lit(*literal), name.c_str());
    else
      aiger_add_bad(aig, to_aiger_lit(!*literal), name.c_str());
  }

  // Add inputs
  for(auto var_no : netlist.var_map.inputs)
  {
    unsigned lit = to_aiger_lit(literalt{var_no, false});
    // Name the input from the reverse map (e.g. "a[3]"), so
    // downstream gate-level tools can check operand ordering.
    auto it = netlist.var_map.reverse_map.find(var_no);
    if(it != netlist.var_map.reverse_map.end())
    {
      std::string name = aiger_symbol_name(
        id2string(it->second.id) + '[' + std::to_string(it->second.bit_nr) +
        ']');
      aiger_add_input(aig, lit, name.c_str());
    }
    else
      aiger_add_input(aig, lit, nullptr);
  }

  // Non-deterministic variables, e.g., wires without a driver, are
  // AIGER inputs as well. They differ from inputs in that they are
  // chosen in every state, which is what AIGER inputs are.
  for(auto var_no : netlist.var_map.nondets)
    aiger_add_input(aig, to_aiger_lit(literalt{var_no, false}), nullptr);

  // Add latches
  const auto initial = classify_initial(netlist);
  for(auto var_no : netlist.var_map.latches)
  {
    unsigned lit = to_aiger_lit(literalt{var_no, false});
    // Find the 'next' literal for this latch from the var_map
    auto it = netlist.var_map.reverse_map.find(var_no);
    PRECONDITION(it != netlist.var_map.reverse_map.end());
    literalt next = netlist.var_map.get_next(it->second);
    unsigned next_lit = to_aiger_lit(next);
    const auto name = aiger_symbol_name(
      id2string(it->second.id) + '[' + std::to_string(it->second.bit_nr) + ']');
    aiger_add_latch(aig, lit, next_lit, name.c_str());
    const auto reset = initial.resets.find(var_no);
    // An AIGER reset equal to the latch literal leaves its value free.
    aiger_add_reset(
      aig, lit, reset == initial.resets.end() ? lit : reset->second);
  }

  // Add AND gates
  for(literalt::var_not i = 0; i < netlist.number_of_nodes(); i++)
  {
    const auto &node = netlist.nodes[i];
    if(node.is_and())
    {
      unsigned lhs = to_aiger_lit(literalt{i, false});
      unsigned rhs0 = to_aiger_lit(node.a);
      unsigned rhs1 = to_aiger_lit(node.b);
      aiger_add_and(aig, lhs, rhs0, rhs1);
    }
  }

  // Add constraints
  for(auto l : netlist.constraints)
    if(!l.is_true())
      aiger_add_constraint(aig, to_aiger_lit(l), nullptr);

  for(auto l : netlist.transition)
  {
    unsigned lit = to_aiger_lit(l);
    aiger_add_constraint(aig, lit, nullptr);
  }

  if(!initial.guarded.empty())
    add_initial_guard(aig, initial.guarded);

  // Add module outputs. These are circuit outputs in the AIGER
  // sense (e.g. the product bits of a multiplier), as consumed by
  // gate-level tools such as AMulet. Emitted per bit, LSB first,
  // named "id[bit]". Note the bit's current literal may be negated;
  // to_aiger_lit preserves the sign.
  for(const auto &map_it : netlist.var_map.sorted())
  {
    const auto &id = map_it->first;
    const auto &var = map_it->second;
    if(!var.is_output())
      continue;
    for(std::size_t bit_nr = 0; bit_nr < var.bits.size(); bit_nr++)
    {
      unsigned lit = to_aiger_lit(var.bits[bit_nr].current);
      std::string name =
        aiger_symbol_name(id2string(id) + '[' + std::to_string(bit_nr) + ']');
      aiger_add_output(aig, lit, name.c_str());
    }
  }

  return model;
}

static void
write_aiger(aiger &model, aiger_mode mode, const std::string &filename)
{
  output_filet output_file{filename};
  auto &out = output_file.stream();
  auto put_fn = [](char ch, void *s) -> int
  {
    auto *os = static_cast<std::ostream *>(s);
    os->put(ch);
    return os->good() ? static_cast<unsigned char>(ch) : EOF;
  };

  if(!aiger_write_generic(&model, mode, &out, put_fn))
    throw ebmc_errort{} << "failed to write " << filename;
}

void output_aiger(
  const netlistt &netlist,
  const ebmc_propertiest &properties,
  const std::string &filename)
{
  const auto model = make_aiger(netlist, properties);
  write_aiger(*model, aiger_ascii_mode, filename);
}

/// The variables of the AIGER inputs of a netlist, in order
static std::vector<literalt::var_not> aiger_inputs(const var_mapt &var_map)
{
  std::vector<literalt::var_not> result(
    var_map.inputs.begin(), var_map.inputs.end());
  result.insert(result.end(), var_map.nondets.begin(), var_map.nondets.end());
  return result;
}

/// Finds the node of a netlist for each node of its reduction to a cone of
/// influence. Both are converted from the same expressions, hence a property,
/// next-state function or constraint has the same structure in both. The
/// properties, latches and inputs have names. The nondeterministic values do
/// not, and are found by following the pairs down to the inputs.
class corresponding_nodest
{
public:
  corresponding_nodest(const netlistt &_full, const netlistt &_reduced)
    : full(_full), reduced(_reduced), nodes(reduced.nodes.size())
  {
    follow(named_literals());

    // Some values, e.g., those of memory reads, may occur in constraints only.
    for(auto pairs = constraints(); !pairs.empty(); pairs = constraints())
      follow(std::move(pairs));
  }

  std::optional<literalt::var_not> operator()(literalt::var_not var_no) const
  {
    return nodes[var_no];
  }

private:
  const netlistt &full, &reduced;
  std::vector<std::optional<literalt::var_not>> nodes;

  // first the literal of the full netlist
  using pairst = std::vector<std::pair<literalt, literalt>>;

  void follow(pairst todo)
  {
    while(!todo.empty())
    {
      const auto [a, b] = todo.back();
      todo.pop_back();
      if(
        a.is_constant() || b.is_constant() || a.sign() != b.sign() ||
        nodes[b.var_no()].has_value())
        continue;

      nodes[b.var_no()] = a.var_no();
      const auto &a_node = full.get_node(a), &b_node = reduced.get_node(b);
      if(a_node.is_and() && b_node.is_and())
      {
        todo.emplace_back(a_node.a, b_node.a);
        todo.emplace_back(a_node.b, b_node.b);
      }
    }
  }

  /// The latches and inputs are last, and are hence followed first.
  pairst named_literals() const
  {
    pairst result, sources;
    for(const auto &[id, expr] : reduced.properties)
    {
      const auto entry = full.properties.find(id);
      if(entry == full.properties.end())
        continue;
      const auto a = invariant_literal(entry->second);
      const auto b = invariant_literal(expr);
      if(a.has_value() && b.has_value())
        result.emplace_back(*a, *b);
    }

    for(const auto &[id, var] : reduced.var_map.map)
    {
      const auto entry = full.var_map.map.find(id);
      // the converter numbers the inputs for undriven signals
      if(
        (!var.is_latch() && !var.is_input()) ||
        entry == full.var_map.map.end() ||
        has_prefix(id2string(id), "convert::"))
        continue;

      for(std::size_t i = 0; i < var.bits.size(); i++)
      {
        const auto &bit = var.bits[i], &full_bit = entry->second.bits.at(i);
        sources.emplace_back(full_bit.current, bit.current);
        if(var.is_latch())
          result.emplace_back(full_bit.next, bit.next);
      }
    }

    result.insert(result.end(), sources.begin(), sources.end());
    return result;
  }

  /// The constraints of a netlist by the hash of their structure, in which
  /// only the inputs in \p known are told apart.
  static std::map<std::size_t, bvt> by_structure(
    const netlistt &netlist,
    const std::vector<std::optional<literalt::var_not>> &known)
  {
    std::vector<std::size_t> hash(netlist.nodes.size());
    const auto of = [&hash](literalt l) -> std::size_t
    {
      return l.is_constant() ? l.is_true()
                             : hash_combine(hash[l.var_no()], l.sign());
    };
    // in dependency order
    for(std::size_t n = 0; n < hash.size(); n++)
    {
      const auto &node = netlist.nodes[n];
      hash[n] = node.is_and()          ? hash_combine(of(node.a), of(node.b))
                : known[n].has_value() ? hash_combine(2, *known[n])
                                       : 3;
    }

    bvt constraints = netlist.constraints;
    const auto initial = classify_initial(netlist).guarded;
    constraints.insert(constraints.end(), initial.begin(), initial.end());
    std::map<std::size_t, bvt> result;
    for(const auto l : constraints)
      result[of(l)].push_back(l);
    return result;
  }

  /// Pairs of constraints of the same structure that have not been followed.
  /// Those of the same structure are in the same order. When the reduction
  /// lacks some of them, the choice may be wrong, hence these come last.
  pairst constraints() const
  {
    std::vector<std::optional<literalt::var_not>> full_known(full.nodes.size());
    for(const auto &node : nodes)
      if(node.has_value())
        full_known[*node] = *node;
    const auto full_constraints = by_structure(full, full_known);

    pairst result, unclear;
    for(const auto &[hash, literals] : by_structure(reduced, nodes))
    {
      const auto entry = full_constraints.find(hash);
      if(entry == full_constraints.end())
        continue;
      const auto &others = entry->second;
      auto &pairs = others.size() == literals.size() ? result : unclear;
      for(std::size_t i = 0; i < std::min(others.size(), literals.size()); i++)
      {
        const auto l = literals[i];
        if(!l.is_constant() && !nodes[l.var_no()].has_value())
          pairs.emplace_back(others[i], l);
      }
    }
    return result.empty() ? unclear : result;
  }
};

/// Write a line with the index in \p full of each element of \p reduced.
static void output_places(
  std::ostream &out,
  const std::string &name,
  const std::vector<literalt::var_not> &full,
  const std::vector<literalt::var_not> &reduced,
  const corresponding_nodest &nodes)
{
  std::map<literalt::var_not, std::size_t> unused;
  for(std::size_t i = 0; i < full.size(); i++)
    unused.emplace(full[i], i);

  std::vector<std::optional<std::size_t>> places;
  for(const auto var_no : reduced)
  {
    const auto node = nodes(var_no);
    const auto place = node.has_value() ? unused.find(*node) : unused.end();
    places.emplace_back();
    if(place != unused.end())
    {
      places.back() = place->second;
      unused.erase(place);
    }
  }

  out << name;
  for(auto &place : places)
  {
    // An input that no signal depends on can be any of the others.
    if(!place.has_value())
    {
      if(unused.empty())
        throw ebmc_errort{} << "no counterpart for the reduced " << name;
      place = unused.begin()->second;
      unused.erase(unused.begin());
    }
    out << ' ' << *place;
  }
}

static std::filesystem::path make_directory(const std::string &directory)
{
  std::error_code error;
  const std::filesystem::path path{directory};
  std::filesystem::create_directories(path, error);
  if(error)
    throw ebmc_errort{} << "failed to create " << directory << ": "
                        << error.message();
  return path;
}

void output_coi_certificate(
  const netlistt &full,
  const netlistt &reduced,
  const ebmc_propertiest &properties,
  const std::string &directory)
{
  const auto full_model = make_aiger(full, properties);
  const auto reduced_model = make_aiger(reduced, properties);

  const auto path = make_directory(directory);
  output_filet map_file{(path / "coi.map").string()};
  auto &map = map_file.stream();
  const corresponding_nodest nodes(full, reduced);
  const auto &latches = full.var_map.latches;
  const auto &reduced_latches = reduced.var_map.latches;
  output_places(
    map,
    "latches",
    {latches.begin(), latches.end()},
    {reduced_latches.begin(), reduced_latches.end()},
    nodes);
  // the latch of add_initial_guard
  if(reduced_model->num_latches > reduced_latches.size())
    map << ' ' << latches.size();
  map << '\n';
  output_places(
    map,
    "inputs",
    aiger_inputs(full.var_map),
    aiger_inputs(reduced.var_map),
    nodes);
  map << '\n';

  // This renumbers the variables, but keeps the order of latches and inputs.
  write_aiger(*full_model, aiger_binary_mode, (path / "full.aig").string());
  write_aiger(*reduced_model, aiger_binary_mode, (path / "red.aig").string());
}

static unsigned
add_conjunction(aiger *aig, const std::vector<unsigned> &conjuncts)
{
  unsigned result = aiger_true;
  for(const auto conjunct : conjuncts)
    if(result == aiger_true)
      result = conjunct;
    else
    {
      const auto both = fresh_aiger_literal(*aig);
      aiger_add_and(aig, both, result, conjunct);
      result = both;
    }
  return result;
}

/// The clauses, and the property if it is needed, as a circuit whose inputs
/// are the latches of the model. Returns {} if this is not an inductive set of
/// states that contains all resets.
static std::optional<aiger_ptrt> make_invariant(
  const netlistt &netlist,
  const aiger &model,
  literalt property,
  const ic3_invariantt &invariant)
{
  // The proof may use the hint and, for the property in the next state, the
  // constraints there, which can depend on inputs.
  if(
    invariant.hint.has_value() ||
    (invariant.needs_property && model.num_constraints != 0))
    return {};

  // A reset state need not satisfy the constraints.
  const auto resets = classify_initial(netlist).resets;
  const auto holds_in_reset = [&resets](literalt l)
  {
    const auto reset = resets.find(l.var_no());
    return reset != resets.end() &&
           reset->second == (l.sign() ? aiger_false : aiger_true);
  };
  for(const auto &clause : invariant.clauses)
    if(std::none_of(clause.begin(), clause.end(), holds_in_reset))
      return {};

  aiger_ptrt result(aiger_init(), aiger_reset);
  auto *aig = result.get();

  // for the nodes of the netlist
  std::map<literalt::var_not, unsigned> literals;
  const auto translate = [&literals](literalt l)
  {
    return l.is_constant() ? to_aiger_lit(l)
                           : literals.at(l.var_no()) ^ (l.sign() ? 1u : 0u);
  };

  for(const auto var_no : netlist.var_map.latches)
  {
    literals[var_no] = fresh_aiger_literal(*aig);
    aiger_add_input(aig, literals[var_no], nullptr);
  }
  // the latch of add_initial_guard
  if(model.num_latches > literals.size())
    aiger_add_input(aig, fresh_aiger_literal(*aig), nullptr);

  if(invariant.needs_property && !property.is_constant())
  {
    // The nodes are in dependency order.
    std::set<literalt::var_not> cone{property.var_no()};
    for(auto n = cone.rbegin(); n != cone.rend(); ++n)
      if(const auto &node = netlist.nodes[*n]; node.is_and())
        for(const auto l : {node.a, node.b})
          if(!l.is_constant())
            cone.insert(l.var_no());

    for(const auto n : cone)
      if(const auto &node = netlist.nodes[n]; node.is_and())
        literals[n] =
          add_conjunction(aig, {translate(node.a), translate(node.b)});
      else if(literals.count(n) == 0)
        return {}; // an input
    aiger_add_output(aig, translate(property), nullptr);
  }

  for(const auto &clause : invariant.clauses)
  {
    std::vector<unsigned> cube;
    for(const auto l : clause)
      cube.push_back(translate(!l));
    aiger_add_output(aig, add_conjunction(aig, cube) ^ 1, nullptr);
  }

  return result;
}

/// Add the violation of the invariant to the bad states of the model.
static void strengthen(aiger *aig, const ic3_invariantt &invariant)
{
  std::vector<unsigned> clauses;
  for(const auto &clause : invariant.clauses)
  {
    std::vector<unsigned> cube;
    for(const auto l : clause)
      cube.push_back(to_aiger_lit(!l));
    clauses.push_back(add_conjunction(aig, cube) ^ 1);
  }

  auto &bad = aig->bad[0].lit;
  const auto violated = add_conjunction(
    aig,
    {to_aiger_lit(invariant.hint.value_or(const_literal(true))),
     add_conjunction(aig, clauses) ^ 1});
  bad = add_conjunction(aig, {bad ^ 1, violated ^ 1}) ^ 1;
}

/// The place of the strengthened model in the model: it has the same latches,
/// inputs and constraints. In a binary AIGER file, the inputs have the first
/// variables, followed by the latches.
static jsont strengthened_obligation(const aiger &model)
{
  const auto numbers = [](unsigned first, unsigned count, unsigned step)
  {
    json_arrayt result;
    for(unsigned i = 0; i < count; i++)
      result.push_back(json_numbert(std::to_string(first + i * step)));
    return result;
  };

  json_objectt witness;
  witness["k"] = json_numbert("1");

  json_objectt result;
  result["id"] = json_stringt("strengthened");
  result["hop"] = json_numbert("0");
  result["circuit"] = json_stringt("strengthened.aig");
  result["proofs"] = json_stringt("strengthened");
  result["inputs"] = numbers(2, model.num_inputs, 2);
  result["latches"] = numbers(2 * (model.num_inputs + 1), model.num_latches, 2);
  result["now"] = numbers(0, model.num_constraints, 1);
  result["deps"] = json_arrayt();
  result["witness"] = std::move(witness);
  return std::move(result);
}

void output_ic3_certificate(
  const netlistt &netlist,
  const netlistt *full,
  const ebmc_propertiest &properties,
  const ic3_invariantt &invariant,
  const std::string &directory)
{
  const auto path = make_directory(directory);
  const auto model = make_aiger(netlist, properties);
  PRECONDITION(model->num_bad == 1);

  json_objectt manifest;
  manifest["format"] = json_stringt("vmc-bundle-v1");
  if(full != nullptr)
  {
    output_coi_certificate(*full, netlist, properties, directory);
    manifest["top"] = json_stringt("full.aig");
    json_objectt coi;
    coi["circuit"] = json_stringt("red.aig");
    coi["map"] = json_stringt("coi.map");
    manifest["coi"] = std::move(coi);
  }
  else
  {
    write_aiger(*model, aiger_binary_mode, (path / "model.aig").string());
    manifest["top"] = json_stringt("model.aig");
  }

  // the property, as in make_aiger
  std::optional<literalt> property;
  for(const auto &p : properties.properties)
    if(!p.is_disabled() && !p.is_assumption())
      property = invariant_literal(netlist.properties.at(p.identifier));

  json_arrayt obligations;
  if(auto states = make_invariant(netlist, *model, *property, invariant))
  {
    write_aiger(**states, aiger_binary_mode, (path / "inv.aig").string());
    manifest["invariant"] = json_stringt("inv.aig");
  }
  else
  {
    obligations.push_back(strengthened_obligation(*model));
    // a new model, as writing one renumbers its variables
    const auto strengthened = make_aiger(netlist, properties);
    strengthen(strengthened.get(), invariant);
    write_aiger(
      *strengthened, aiger_binary_mode, (path / "strengthened.aig").string());
  }
  manifest["obligations"] = std::move(obligations);

  output_filet manifest_file{(path / "manifest.json").string()};
  manifest_file.stream() << manifest << '\n';
}
