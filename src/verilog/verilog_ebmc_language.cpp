/*******************************************************************\

Module: Verilog Language Interface

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Verilog Language Interface

#include "verilog_ebmc_language.h"

#include <util/cmdline.h>
#include <util/expr_iterator.h>
#include <util/get_module.h>
#include <util/output_file.h>
#include <util/std_expr.h>
#include <util/symbol.h>
#include <util/unicode.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/show_modules.h>
#include <ebmc/transition_system.h>
#include <langapi/mode.h>
#include <trans-word-level/next_symbol.h>
#include <trans-word-level/show_module_hierarchy.h>

#include "cutpoints.h"
#include "settle_disable_iff.h"
#include "top_level_modules.h"
#include "typed_frontend.h"
#include "verilog_bind.h"
#include "verilog_elaborate_compilation_unit.h"
#include "verilog_language.h"
#include "verilog_lowering.h"
#include "verilog_parser.h"
#include "verilog_preprocessor.h"
#include "verilog_rtl.h"
#include "verilog_transition_relation.h"
#include "verilog_typecheck.h"
#include "verilog_types.h"

#include <fstream>
#include <iostream>
#include <unordered_set>

verilog_standardt
verilog_ebmc_languaget::standard(const std::filesystem::path &path) const
{
  // Is the standard given explicitly?
  std::optional<verilog_standardt> explicit_standard;

  for(auto &option : cmdline.option_names())
  {
    auto option_standard = verilog_standard_from_string(option);
    if(option_standard.has_value())
    {
      if(explicit_standard.has_value())
        throw ebmc_errort{}.with_exit_code(1)
          << "more than one Verilog standard given on the command line";
      explicit_standard = option_standard;
    }
  }

  if(explicit_standard.has_value())
  {
    // Upgrade Verilog (but not SystemVerilog) to the SMV variant.
    if(
      *explicit_standard < verilog_standardt::SV2005 &&
      cmdline.isset("vl2smv-extensions"))
      return verilog_standardt::V2005_SMV;
    else
      return *explicit_standard;
  }
  else if(cmdline.isset("systemverilog"))
    return default_sv_standard;
  else
  {
    auto standard = default_standard(path);

    // Upgrade Verilog (but not SystemVerilog) to the SMV variant.
    if(
      standard < verilog_standardt::SV2005 &&
      cmdline.isset("vl2smv-extensions"))
      return verilog_standardt::V2005_SMV;
    else
      return standard;
  }
}

void verilog_ebmc_languaget::preprocess(
  const std::filesystem::path &path,
  std::ostream &out,
  verilog_macro_tablet &macros)
{
  std::ifstream infile{path};

  if(!infile)
    throw ebmc_errort{}.with_exit_code(1)
      << "failed to open input file " << path;

  // -D
  auto &d_list = cmdline.get_values('D');
  auto &define_list = cmdline.get_values("define");

  // Merge -D defines with +define+ defines
  std::list<std::string> initial_defines;
  initial_defines.insert(initial_defines.end(), d_list.begin(), d_list.end());
  initial_defines.insert(
    initial_defines.end(), define_list.begin(), define_list.end());

  // -I
  auto &I_paths = cmdline.get_values('I');
  auto &incdir_paths = cmdline.get_values("incdir");

  // Collect +incdir+ paths and merge with -I paths
  std::list<std::string> all_include_paths;
  all_include_paths.insert(
    all_include_paths.end(), I_paths.begin(), I_paths.end());
  all_include_paths.insert(
    all_include_paths.end(), incdir_paths.begin(), incdir_paths.end());

  verilog_preprocessort preprocessor(
    infile,
    out,
    message_handler,
    path.u8string(),
    all_include_paths,
    initial_defines,
    standard(path),
    &macros);

  try
  {
    preprocessor.preprocessor();
  }
  catch(int e)
  {
    throw ebmc_errort{}.with_exit_code(1);
  }
}

void verilog_ebmc_languaget::preprocess()
{
  if(cmdline.args.size() != 1)
    throw ebmc_errort{}.with_exit_code(1)
      << "please give exactly one file to preprocess";

  const auto file_name = widen_if_needed(cmdline.args.front());

  verilog_macro_tablet macros;
  preprocess(file_name, std::cout, macros);
}

verilog_parse_treet verilog_ebmc_languaget::parse(
  const std::filesystem::path &path,
  verilog_scopest &scopes,
  verilog_macro_tablet &macros)
{
  std::stringstream preprocessed;
  preprocess(path, preprocessed, macros);

  verilog_parsert verilog_parser{standard(path), scopes, message_handler};

  verilog_parser.set_file(path.u8string());
  verilog_parser.in = &preprocessed;
  verilog_parser.grammar = verilog_parsert::LANGUAGE;

  verilog_scanner_init();

  if(verilog_parser.parse())
    throw ebmc_errort{}.with_exit_code(1);

  verilog_parser.parse_tree.build_item_map();

  return std::move(verilog_parser.parse_tree);
}

void verilog_ebmc_languaget::show_parse(
  const std::filesystem::path &path,
  verilog_macro_tablet &macros)
{
  messaget message{message_handler};

  message.status() << "Parsing " << path << messaget::eom;

  verilog_scopest scopes;
  auto parse_tree = parse(path, scopes, macros);

  parse_tree.show(std::cout);
}

void verilog_ebmc_languaget::show_parse()
{
  verilog_macro_tablet macros;
  for(auto &arg : cmdline.args)
    show_parse(widen_if_needed(arg), macros);
}

verilog_ebmc_languaget::parse_treest verilog_ebmc_languaget::parse()
{
  parse_treest parse_trees;
  verilog_scopest scopes;
  verilog_macro_tablet macros;

  for(auto &arg : cmdline.args)
    parse_trees.push_back(parse(arg, scopes, macros));

  // Parse library files specified with -l and +libfile+
  for(auto &lib_file : cmdline.get_values('l'))
    parse_trees.push_back(parse(lib_file, scopes, macros));

  for(auto &lib_file : cmdline.get_values("libfile"))
    parse_trees.push_back(parse(lib_file, scopes, macros));

  return parse_trees;
}

static void show_typed_rtl(
  const symbol_tablet &symbol_table,
  const irep_idt &module,
  verilog_standardt standard,
  message_handlert &message_handler,
  verilog_semanticst semantics = {})
{
  auto rtl = verilog_rtl(
    symbol_table,
    module,
    standard,
    message_handler,
    verilog_undriven_modet::SEQ,
    {},
    {},
    semantics);
  symbol_tablet auxiliary_symbol_table;
  for(auto &symbol : rtl.auxiliary_symbols)
    auxiliary_symbol_table.add(symbol);
  const namespacet ns(symbol_table, auxiliary_symbol_table);
  rtl.output(ns, std::cout);
}

/// elaborates a given top-level module
void verilog_ebmc_languaget::elaborate_top_level_module(
  modulet &module,
  symbol_tablet &symbol_table)
{
  messaget log(message_handler);

  // type check the module
  log.status() << "Type-checking " << module.identifier << messaget::eom;

  const bool warn_implicit_nets = cmdline.isset("warn-implicit-nets");

  if(verilog_typecheck(
       symbol_table,
       module.identifier,
       module.parse_tree.standard,
       warn_implicit_nets,
       message_handler,
       cmdline.isset("allow-constant-oob-read")))
  {
    log.error() << "CONVERSION ERROR" << messaget::eom;
    throw ebmc_errort{}.with_exit_code(2);
  }

  // The RTL representation follows type checking and precedes synthesis.
  if(cmdline.isset("show-rtl"))
    show_typed_rtl(
      symbol_table,
      module.identifier,
      module.parse_tree.standard,
      message_handler);

  // The transition relation is created from the RTL
  // representation when the $root module is converted.
}

/// elaborate the entire module hierarchy,
/// top-down, starting from the given top-level modules
void verilog_ebmc_languaget::elaborate_module_hierarchy(
  const parse_treest &parse_trees,
  const std::vector<irep_idt> &top_level_modules,
  symbol_tablet &symbol_table)
{
  std::map<irep_idt, modulet> module_map;

  // set up the module map
  for(auto &parse_tree : parse_trees)
  {
    std::set<std::string> module_identifiers;
    parse_tree.modules_provided(module_identifiers);

    for(auto &module_identifier : module_identifiers)
    {
      auto identifier = module_identifier;
      module_map.emplace(identifier, modulet{module_identifier, parse_tree});
    }
  }

  // Create module instance symbols for the top-level modules under $root,
  // so that $root.module hierarchical identifiers can be resolved
  // while type checking.
  auto root_identifier = verilog_module_symbol(verilog_root_module_name());

  for(auto &top_level_module : top_level_modules)
  {
    auto module_identifier = verilog_module_symbol(top_level_module);

    auto instance_identifier =
      id2string(root_identifier) + "." + id2string(top_level_module);

    symbolt instance_symbol{
      instance_identifier, verilog_module_instance_typet{}, ID_Verilog};
    instance_symbol.base_name = top_level_module;
    instance_symbol.pretty_name = top_level_module;
    instance_symbol.module = root_identifier;
    instance_symbol.value = verilog_module_instancet{module_identifier};

    auto add_result_instance = symbol_table.add(instance_symbol);
    CHECK_RETURN(!add_result_instance);
  }

  // now elaborate the top-level modules
  for(auto &top_level_module : top_level_modules)
  {
    auto m_it = module_map.find(verilog_module_symbol(top_level_module));
    CHECK_RETURN(m_it != module_map.end());

    elaborate_top_level_module(m_it->second, symbol_table);
  }
}

/// Create a $root module instance containing the given top-level modules,
/// and adds it to the given symbol table.
void verilog_ebmc_languaget::create_root_module(
  const std::vector<irep_idt> &top_level_modules,
  symbol_tablet &symbol_table)
{
  auto root_identifier = verilog_module_symbol(verilog_root_module_name());
  verilog_module_exprt::module_itemst root_items;

  for(auto top_level_module : top_level_modules)
  {
    auto module_identifier = verilog_module_symbol(top_level_module);

    // The module instance symbol for the top-level module
    // was already added before type checking.
    auto instance_identifier =
      id2string(root_identifier) + "." + id2string(top_level_module);

    // Build a verilog_instt module item for the instantiation
    verilog_instt inst;
    inst.module_base_name(top_level_module);
    verilog_inst_baset::instancet instance_expr;
    instance_expr.base_name(top_level_module);
    instance_expr.identifier(instance_identifier);
    instance_expr.module_identifier(module_identifier);
    inst.instances().push_back(std::move(instance_expr));

    root_items.push_back(std::move(inst));
  }

  // Create the $root module symbol with the inst items

  symbolt root_symbol{root_identifier, module_typet{}, ID_Verilog};
  root_symbol.base_name = verilog_root_module_name();
  root_symbol.pretty_name = verilog_root_module_name();
  root_symbol.module = root_identifier;
  root_symbol.value = verilog_module_exprt({std::move(root_items)});

  // Create the ports for the $root module
  auto &root_ports = to_module_type(root_symbol.type).ports();

  for(auto top_level_module : top_level_modules)
  {
    auto module_identifier = verilog_module_symbol(top_level_module);
    auto &top_symbol = symbol_table.lookup_ref(module_identifier);
    for(auto &top_port : to_module_type(top_symbol.type).ports())
      root_ports.push_back(top_port);
  }

  auto add_result_root = symbol_table.add(root_symbol);
  CHECK_RETURN(!add_result_root);
}

// Only the explicit modes pay for the final handoff checks. This also
// catches properties whose procedural site disappeared during folding.
static void validate_semantics(const transition_systemt &system)
{
  const auto &symbols = system.symbol_table;
  const auto &trans = system.trans_expr;
  const bool four_state = system.verilog_source_types.has_value();
  std::set<irep_idt> initialized, updated;
  auto check = [&](const exprt &root, const source_locationt &where)
  {
    if(root.type().id() != ID_bool)
      throw ebmc_errort{}.with_exit_code(2).with_location(where)
        << "expected a Boolean property or constraint";
    // The immutable operand lists identify shared nodes. Structural
    // comparisons repeatedly traverse the same aval/bval subgraphs.
    std::unordered_set<const exprt::operandst *> visited;
    for(auto it = root.depth_begin(); it != root.depth_end();)
    {
      if(!visited.insert(&it->operands()).second)
      {
        it.next_sibling_or_parent();
        continue;
      }
      if(it->id() == ID_symbol || it->id() == ID_next_symbol)
      {
        const auto *symbol = symbols.lookup(it->get(ID_identifier));
        if(!symbol || symbol->type != it->type())
          throw ebmc_errort{}.with_exit_code(2).with_location(where)
            << "inconsistent transition type for " << it->get(ID_identifier);
      }
      if(four_state && it->id() == ID_nondet_symbol)
        throw ebmc_errort{}.with_exit_code(2).with_location(where)
          << "unexpected nondeterminism with --four-state";
      if(
        it->id() == ID_posedge || it->id() == ID_negedge ||
        it->id() == ID_verilog_event || it->id() == ID_event_guard ||
        (it->id() == ID_if && to_if_expr(*it).cond().type().id() != ID_bool))
        throw ebmc_errort{}.with_exit_code(2).with_location(where)
          << "unlowered event or non-Boolean guard";
      ++it;
    }
  };
  for(const auto &part : trans.operands())
    check(part, system.main_symbol->location);
  // Count only assignments at the root of the image. A case comparison
  // nested in an initializer may itself lower to an equality.
  auto record_init = [&](const exprt &eq)
  {
    if(eq.id() == ID_equal && to_equal_expr(eq).lhs().id() == ID_symbol)
    {
      const auto id = to_equal_expr(eq).lhs().get(ID_identifier);
      if(!initialized.insert(id).second && four_state)
        throw ebmc_errort{}.with_exit_code(2)
          << "duplicate initial equation for " << id;
    }
  };
  if(trans.init().id() == ID_and)
    for(const auto &eq : trans.init().operands())
      record_init(eq);
  else
    record_init(trans.init());
  for(auto it = trans.trans().depth_begin(); it != trans.trans().depth_end();
      ++it)
    if(
      it->id() == ID_next_symbol &&
      !updated.insert(it->get(ID_identifier)).second)
      throw ebmc_errort{}.with_exit_code(2)
        << "duplicate next-state equation for " << it->get(ID_identifier);
  for(const auto &[id, symbol] : symbols.symbols)
  {
    if(symbol.is_property)
    {
      // Directive wrappers have SVA property type. Their predicates must
      // be Boolean after event lowering.
      const exprt *predicate = &symbol.value;
      while(predicate->id() == ID_sva_always ||
            predicate->id() == ID_sva_assume || predicate->id() == ID_sva_cover)
        predicate = &predicate->operands().front();
      check(*predicate, symbol.location);
    }
    if(
      symbol.is_state_var &&
      (!updated.count(id) ||
       ((four_state || symbol.is_auxiliary) && !initialized.count(id))))
      throw ebmc_errort{}.with_exit_code(2).with_location(symbol.location)
        << "missing state equation for " << id;
  }
}

/// Create the transition system from the $root module instance.
/// Returns the transition system.
transition_systemt verilog_ebmc_languaget::create_transition_system(
  verilog_standardt standard,
  symbol_tablet &&symbol_table,
  bool undriven_const,
  const verilog_undriven_reportert &report_undriven,
  const verilog_undriven_overridest &overrides,
  verilog_semanticst semantics)
{
  auto root_identifier = verilog_module_symbol(verilog_root_module_name());

  // set up the transition system
  transition_systemt transition_system;
  transition_system.symbol_table = std::move(symbol_table);
  transition_system.main_symbol =
    transition_system.symbol_table.lookup(root_identifier);

  const bool ignore_initial = cmdline.isset("ignore-initial");
  const bool initial_zero = cmdline.isset("initial-zero");

  // Create the transition relation for $root from its RTL
  // representation, which expands the top-level module instance.
  try
  {
    if(
      semantics.multi_clock &&
      (elaboration || cmdline.isset("trace") ||
       cmdline.isset("numbered-trace") || cmdline.isset("waveform") ||
       cmdline.isset("vcd") || cmdline.isset("json-result") ||
       cmdline.isset("xml-ui")))
      transition_system.slot_trace.emplace();
    transition_system.trans_expr = verilog_transition_relation(
      transition_system.symbol_table,
      root_identifier,
      standard,
      ignore_initial,
      initial_zero,
      message_handler,
      undriven_const,
      report_undriven,
      &transition_system.verilog_bound_input_ports,
      overrides,
      semantics,
      transition_system.slot_trace ? &*transition_system.slot_trace : nullptr);
    transition_system.native_verilog = true;
  }
  catch(ebmc_errort &)
  {
    messaget log{message_handler};
    log.error() << "CONVERSION ERROR" << messaget::eom;
    throw;
  }

  // The RTL and the transition relation are built from the Verilog types
  // of the symbols, and lower them as needed. The back-ends use the types
  // of the symbols in the symbol table, and need the lowered types.
  verilog_lower_symbol_types(
    transition_system.symbol_table,
    semantics.four_state ? &transition_system.verilog_source_types.emplace()
                         : nullptr);
  if(semantics.four_state)
    transition_system.trans_expr.type() = transition_system.main_symbol->type;
  if(semantics.multi_clock || semantics.four_state)
    validate_semantics(transition_system);

  return transition_system;
}

/// extract the list of modules from the Verilog parse trees
static show_modulest
show_modules(const verilog_ebmc_languaget::parse_treest &parse_trees)
{
  show_modulest result;

  irep_idt mode = ID_Verilog;

  for(auto &parse_tree : parse_trees)
  {
    for(const auto &item : parse_tree.items)
    {
      if(item.id() == ID_verilog_module || item.id() == ID_verilog_checker)
      {
        auto &verilog_module = to_verilog_module_source(item);
        auto base_name = verilog_module.base_name();
        auto identifier = verilog_module_symbol(base_name);
        result.modules.emplace_back(
          identifier, base_name, mode, verilog_module.source_location());
      }
    }
  }

  return result;
}

/// This elaborates compilation-unit items, creates a fresh
/// symbol table, and adds all items into the symbol table.
/// Elaboration of modules is deferred.
/// Returns the symbol table.
symbol_tablet verilog_ebmc_languaget::elaborate_compilation_units(
  const parse_treest &parse_trees)
{
  symbol_tablet symbol_table;

  const bool warn_implicit_nets = cmdline.isset("warn-implicit-nets");

  for(auto &parse_tree : parse_trees)
    verilog_elaborate_compilation_unit(
      parse_tree,
      warn_implicit_nets,
      symbol_table,
      message_handler,
      cmdline.isset("allow-constant-oob-read"));

  return symbol_table;
}

/// Collect all module base names that are instantiated by the given
/// parse trees, recursively descending into generate blocks.
static void collect_module_dependencies_rec(
  const verilog_module_itemt &module_item,
  std::set<irep_idt> &deps)
{
  if(module_item.id() == ID_inst)
  {
    deps.insert(to_verilog_inst(module_item).module_base_name());
  }
  else if(module_item.id() == ID_verilog_bind_directive)
  {
    deps.insert(to_verilog_bind_directive(module_item)
                  .instantiation()
                  .module_base_name());
  }
  else if(module_item.id() == ID_generate_block)
  {
    for(auto &sub_item : to_verilog_generate_block(module_item).module_items())
      collect_module_dependencies_rec(sub_item, deps);
  }
  else if(module_item.id() == ID_generate_if)
  {
    auto &generate_if = to_verilog_generate_if(module_item);
    collect_module_dependencies_rec(generate_if.then_case(), deps);
    if(generate_if.has_else_case())
      collect_module_dependencies_rec(generate_if.else_case(), deps);
  }
  else if(module_item.id() == ID_generate_for)
  {
    collect_module_dependencies_rec(
      to_verilog_generate_for(module_item).body(), deps);
  }
  else if(module_item.id() == ID_verilog_case_generate)
  {
    for(auto &item : to_verilog_case_generate(module_item).items())
      collect_module_dependencies_rec(item.block(), deps);
  }
}

static std::set<irep_idt> collect_all_dependencies(
  const verilog_ebmc_languaget::parse_treest &parse_trees)
{
  std::set<irep_idt> deps;

  for(auto &parse_tree : parse_trees)
    for(auto &item : parse_tree.items)
      if(
        item.id() == ID_verilog_module || item.id() == ID_verilog_program ||
        item.id() == ID_verilog_checker)
      {
        for(auto &module_item : to_verilog_module_source(item).items())
          collect_module_dependencies_rec(module_item, deps);
      }
      else if(item.id() == ID_verilog_bind_directive)
      {
        deps.insert(to_verilog_bind_directive(static_cast<const exprt &>(item))
                      .instantiation()
                      .module_base_name());
      }

  return deps;
}

static std::set<irep_idt>
collect_all_provided(const verilog_ebmc_languaget::parse_treest &parse_trees)
{
  std::set<irep_idt> provided;

  for(auto &parse_tree : parse_trees)
    for(auto &item : parse_tree.items)
      if(
        item.id() == ID_verilog_module || item.id() == ID_verilog_checker ||
        item.id() == ID_verilog_interface)
      {
        provided.insert(to_verilog_module_source(item).base_name());
      }

  return provided;
}

void verilog_ebmc_languaget::resolve_library_modules(parse_treest &parse_trees)
{
  std::list<std::string> library_dirs;

  for(auto &dir : cmdline.get_values('y'))
    library_dirs.push_back(dir);

  for(auto &dir : cmdline.get_values("libdir"))
    library_dirs.push_back(dir);

  // Get file extensions from +libext+, or default to .v and .sv
  auto &libext_values = cmdline.get_values("libext");
  std::vector<std::string> extensions;

  if(!libext_values.empty())
  {
    for(auto &ext : libext_values)
      extensions.push_back(ext);
  }
  else
  {
    extensions.push_back(".v");
    extensions.push_back(".sv");
  }

  messaget log{message_handler};

  // Iteratively resolve library dependencies until no new
  // unresolved modules are found.
  while(true)
  {
    auto provided = collect_all_provided(parse_trees);
    auto dependencies = collect_all_dependencies(parse_trees);

    // Determine which dependencies are unresolved
    std::set<irep_idt> unresolved;
    for(auto &dep : dependencies)
      if(provided.find(dep) == provided.end())
        unresolved.insert(dep);

    if(unresolved.empty())
      break;

    bool found_any = false;

    for(auto &module_name : unresolved)
    {
      bool found = false;

      for(auto &dir : library_dirs)
      {
        for(auto &ext : extensions)
        {
          auto path =
            std::filesystem::path{dir} / (id2string(module_name) + ext);

          if(std::filesystem::exists(path))
          {
            log.status() << "Library: parsing " << path << messaget::eom;

            verilog_scopest scopes;
            verilog_macro_tablet macros;
            parse_trees.push_back(parse(path, scopes, macros));
            found = true;
            found_any = true;
            break;
          }
        }

        if(found)
          break;
      }
    }

    // If no new files were found in this iteration, stop.
    if(!found_any)
      break;
  }
}

void verilog_ebmc_languaget::create_reset_logic(
  const std::string &reset_constraint_string,
  transition_systemt &transition_system)
{
  auto language = get_language_from_mode(transition_system.main_symbol->mode);
  exprt reset_constraint;
  const namespacet ns{transition_system.symbol_table};

  if(language->to_expr(
       reset_constraint_string,
       id2string(transition_system.main_symbol->module),
       reset_constraint,
       ns,
       message_handler))
  {
    throw ebmc_errort{} << "failed to parse reset constraint";
  }

  // must be boolean, and we lower it
  auto reset_constraint_lowered = verilog_lowering(
    typecast_exprt::conditional_cast(reset_constraint, bool_typet{}));

  // The reset holds in the initial state, and not in any later state.
  // The reset signal is typically an input, whose next-state value is
  // not part of the state; a netlist cannot constrain it. Hence an
  // auxiliary state variable records whether the initial state has been
  // left, and the reset is constrained in each state by an invariant.
  // The initial state constraint does not mention the reset, since some
  // engines do not relate inputs in the initial state constraint to the
  // inputs of the first transition.
  const symbolt &main_symbol = *transition_system.main_symbol;

  auxiliary_symbolt reset_done_symbol{
    id2string(main_symbol.name) + "::reset_done",
    bool_typet{},
    main_symbol.mode};
  reset_done_symbol.module = main_symbol.name;
  reset_done_symbol.is_state_var = true;

  const auto reset_done = reset_done_symbol.symbol_expr();

  if(transition_system.symbol_table.add(std::move(reset_done_symbol)))
    throw ebmc_errort{} << "symbol " << reset_done.get_identifier()
                        << " exists already";

  transt new_trans_expr = transition_system.trans_expr;

  // the initial state has not been left yet
  new_trans_expr.init() =
    and_exprt{new_trans_expr.init(), not_exprt{reset_done}};

  // all later states have left the initial state
  new_trans_expr.trans() = and_exprt{
    new_trans_expr.trans(),
    equal_exprt{next_symbol_exprt{reset_done}, true_exprt{}}};

  // the reset holds exactly until the initial state has been left
  new_trans_expr.invar() = and_exprt{
    new_trans_expr.invar(),
    equal_exprt{reset_constraint_lowered, not_exprt{reset_done}}};

  transition_system.trans_expr = new_trans_expr;
}

void verilog_ebmc_languaget::apply_cutpoint_options(
  transition_systemt &transition_system)
{
  std::vector<std::string> protected_names;
  if(cmdline.isset("reset"))
  {
    auto language = get_language_from_mode(transition_system.main_symbol->mode);
    exprt reset_expr;
    const namespacet ns{transition_system.symbol_table};
    null_message_handlert null_handler;
    if(!language->to_expr(
         cmdline.get_value("reset"),
         id2string(transition_system.main_symbol->module),
         reset_expr,
         ns,
         null_handler))
    {
      // create_reset_logic diagnoses an expression that does not parse
      for(auto it = reset_expr.depth_cbegin(); it != reset_expr.depth_cend();
          ++it)
      {
        if(it->id() == ID_symbol)
        {
          const symbolt *symbol;
          if(!ns.lookup(to_symbol_expr(*it).get_identifier(), symbol))
            protected_names.push_back(id2string(symbol->display_name()));
        }
      }
    }
  }

  messaget message{message_handler};

  try
  {
    auto cuts = apply_cutpoints(
      transition_system,
      [this]
      {
        const auto &values = cmdline.get_values("cutpoint");
        return std::vector<std::string>(values.begin(), values.end());
      }(),
      protected_names,
      message_handler);

    for(auto &cut : cuts)
      message.status() << "Cutpoint: " << cut.to_string() << messaget::eom;
  }
  catch(const cutpoint_errort &error)
  {
    throw ebmc_errort{}.with_location(error.location).with_exit_code(2)
      << error.message;
  }
}

std::optional<transition_systemt> verilog_ebmc_languaget::transition_system()
{
  return transition_system({});
}

static void report_undriven_nets(
  const symbol_tablet &symbols,
  verilog_standardt standard,
  message_handlert &message_handler)
{
  verilog_rtl(
    symbols,
    verilog_module_symbol(verilog_root_module_name()),
    standard,
    message_handler,
    verilog_undriven_modet::SEQ,
    [](const auto &report)
    {
      for(const auto &net : report)
        std::cout << "UNDRIVEN\t" << net.name << '\t'
                  << net.location.get_file() << ':' << net.location.get_line()
                  << '\n';
    });
}

std::optional<transition_systemt> verilog_ebmc_languaget::transition_system(
  const verilog_undriven_reportert &report_undriven,
  const verilog_undriven_overridest &overrides)
{
  messaget message(message_handler);
  auto typed = typed_frontend == nullptr
                 ? std::optional<verilog_elaborationt>{}
                 : typed_frontend(cmdline, message_handler);
  if(typed)
    validate_elaboration(*typed);

  if(
    !typed &&
    (cmdline.isset("slang-multi-clock") || cmdline.isset("four-state")))
    throw ebmc_errort{}.with_exit_code(2)
      << (cmdline.isset("four-state") ? "--four-state" : "--slang-multi-clock")
      << " requires typed Slang elaboration";

  //
  // preprocessing
  //
  if(cmdline.isset("preprocess"))
  {
    preprocess();
    return {};
  }

  //
  // parsing
  //
  if(cmdline.isset("show-parse"))
  {
    show_parse();
    return {};
  }

  auto parse_trees = typed ? parse_treest{} : parse();

  // resolve library directories (-y)
  if(cmdline.isset('y') || cmdline.isset("libdir"))
    resolve_library_modules(parse_trees);

  if(cmdline.isset("show-modules"))
  {
    show_modules(parse_trees).plain_text(std::cout);
    return {};
  }

  if(cmdline.isset("modules-xml"))
  {
    auto filename = cmdline.get_value("modules-xml");
    auto out_file = output_filet{filename};
    show_modules(parse_trees).xml(out_file.stream());
    return {};
  }

  if(cmdline.isset("json-modules"))
  {
    auto out_file = output_filet{cmdline.get_value("json-modules")};
    show_modules(parse_trees).json(out_file.stream());
    return {};
  }

  //
  // copy the parse trees into the symbol table;
  // this also registers the compilation-unit level
  // bind directives (IEEE 1800-2017 23.11)
  //
  auto symbol_table = typed ? std::move(typed->symbol_table)
                            : elaborate_compilation_units(parse_trees);

  //
  // determine the top-level modules
  //
  auto library_count =
    cmdline.get_values('l').size() + cmdline.get_values("libfile").size();
  auto top_level_modules =
    typed ? std::vector<irep_idt>{typed->top_module}
          : ::top_level_modules(parse_trees, cmdline, library_count);

  //
  // elaborate the module hierarchy
  //

  message.status() << "Converting" << messaget::eom;

  if(typed)
  {
    if(cmdline.isset("show-rtl"))
      show_typed_rtl(
        symbol_table,
        verilog_module_symbol(typed->top_module),
        typed->transition_standard,
        message_handler,
        typed->semantics);
  }
  else
    elaborate_module_hierarchy(parse_trees, top_level_modules, symbol_table);

  // check that the bind directives with an instance target have been applied
  check_bind_directives(symbol_table);

  // --show-rtl is handled between type checking and synthesis
  if(cmdline.isset("show-rtl"))
    return {};

  const auto standard =
    typed ? typed->transition_standard : parse_trees.front().standard;

  // Create the $root module instance
  create_root_module(top_level_modules, symbol_table);

  if(cmdline.isset("show-symbol-table"))
  {
    std::cout << symbol_table;
    return {};
  }

  if(cmdline.isset("show-module-hierarchy"))
  {
    auto root_identifier = verilog_module_symbol(verilog_root_module_name());
    auto &root_symbol = symbol_table.lookup_ref(root_identifier);
    show_module_hierarchy(symbol_table, root_symbol, std::cout);
    return {};
  }

  if(cmdline.isset("undriven-report"))
  {
    report_undriven_nets(symbol_table, standard, message_handler);
    return {};
  }

  const auto semantics = typed ? typed->semantics : verilog_semanticst{};
  auto boundary = typed ? std::move(typed->abstract_symbols) : std::set<irep_idt>{};
  if(elaboration != nullptr && top_level_modules.size() == 1)
  {
    auto result = typed ? std::move(*typed) : verilog_elaborationt{};
    result.symbol_table = symbol_table;
    result.transition_standard = standard;
    result.top_module = top_level_modules.front();
    result.top_standard = result.transition_standard;
    for(auto &parse_tree : parse_trees)
      for(const auto &item : parse_tree.items)
        if(item.id() == ID_verilog_module)
        {
          auto base_name = to_verilog_module_source(item).base_name();
          result.module_standard.emplace(base_name, parse_tree.standard);
          if(base_name == result.top_module)
            result.top_standard = parse_tree.standard;
        }
    result.warn_implicit_nets = cmdline.isset("warn-implicit-nets");
    result.allow_constant_oob_read = cmdline.isset("allow-constant-oob-read");
    elaboration->emplace(std::move(result));
  }

  // generate the transition system from $root
  auto transition_system = create_transition_system(
    standard,
    std::move(symbol_table),
    cmdline.get_value("undriven") == "const",
    report_undriven,
    overrides,
    semantics);

  if(typed)
  {
    transition_system.abstract_symbols = std::move(boundary);
    transition_system.deferred_assumptions = typed->deferred_assumptions;
    transition_system.abstract_model = typed->abstract_model ||
      typed->deferred_assumptions || !transition_system.abstract_symbols.empty();
    if(typed->clock_gate)
      typed->clock_gate->apply(transition_system);
  }

  // --cutpoint given? Cut before the reset logic.
  if(cmdline.isset("cutpoint"))
    apply_cutpoint_options(transition_system);

  settle_disable_iff(transition_system);

  // --reset given?
  if(cmdline.isset("reset"))
    create_reset_logic(cmdline.get_value("reset"), transition_system);

  // done with the transition system
  return transition_system;
}

void clock_gate_environmentt::apply(transition_systemt &system) const
{
  auto signal = [&](const irep_idt &id)
  { return system.symbol_table.lookup_ref(id).symbol_expr(); };
  auto reset = not_exprt{signal(reset_n)};
  // The contract restricts the model even when a verification engine or a
  // property selection treats the labelled assumptions as individual checks.
  system.trans_expr.invar() = and_exprt{
    system.trans_expr.invar(),
    not_exprt{signal(test)},
    implies_exprt{signal(due), reset}};
  if(start_reset)
    system.trans_expr.init() = and_exprt{system.trans_expr.init(), reset};
}
