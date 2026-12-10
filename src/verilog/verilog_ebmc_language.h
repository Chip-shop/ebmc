/*******************************************************************\

Module: Verilog Language Interface

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// SMV Language Interface

#ifndef EBMC_VERILOG_LANGUAGE_H
#define EBMC_VERILOG_LANGUAGE_H

#include <util/symbol_table.h>

#include <ebmc/ebmc_language.h>

#include "verilog_parse_tree.h"
#include "verilog_undriven_report.h"
#include "vv_object.h"

#include <filesystem>
#include <iosfwd>
#include <map>
#include <optional>
#include <string>
#include <vector>

class symbol_tablet;
class verilog_macro_tablet;
class verilog_scopest;

/// The type-checked module hierarchy that a transition system was built
/// from, for adding property items to the model later.
struct verilog_elaborationt
{
  /// the symbol table after type checking, before RTL construction
  symbol_tablet symbol_table;
  /// the standard of the first parse tree, used for the RTL and the
  /// transition relation
  verilog_standardt transition_standard;
  /// the single top-level module and the standard of its file, which
  /// is used to type check the hierarchy below it
  irep_idt top_module;
  verilog_standardt top_standard;
  /// the standard of the file of each module, by base name
  std::map<irep_idt, verilog_standardt> module_standard;
  bool warn_implicit_nets = false;
  bool allow_constant_oob_read = false;
};

class verilog_ebmc_languaget : public ebmc_languaget
{
public:
  // An empty result requests a fresh native parse and elaboration.
  using elaboratort = std::optional<verilog_elaborationt> (*)(
    const cmdlinet &,
    message_handlert &);
  elaboratort typed_frontend = nullptr;

  /// When set, transition_system() stores the type-checked hierarchy
  /// here, for a design with a single top-level module.
  std::optional<verilog_elaborationt> *elaboration = nullptr;

  verilog_ebmc_languaget(
    const cmdlinet &_cmdline,
    message_handlert &_message_handler)
    : ebmc_languaget(_cmdline, _message_handler)
  {
  }

  // produce the transition system, and return it
  std::optional<transition_systemt> transition_system() override;
  std::optional<transition_systemt> receive(vv_objectt);

  /// Build the transition system and report floating reads from the same RTL.
  std::optional<transition_systemt>
  transition_system(
    const verilog_undriven_reportert &,
    const verilog_undriven_overridest & = {});

  /// a Verilog parse tree forest
  using parse_treet = verilog_parse_treet;
  using parse_treest = std::list<parse_treet>;

protected:
  void preprocess(
    const std::filesystem::path &,
    std::ostream &,
    verilog_macro_tablet &);
  void preprocess();
  verilog_parse_treet parse(
    const std::filesystem::path &,
    verilog_scopest &,
    verilog_macro_tablet &);
  void show_parse(const std::filesystem::path &, verilog_macro_tablet &);
  void show_parse();

  parse_treest parse();

  void resolve_library_modules(parse_treest &);

  void copy_parse_tree(const parse_treet &, symbol_tablet &);

  class modulet
  {
  public:
    irep_idt identifier;
    const parse_treet &parse_tree;
    modulet(irep_idt _identifier, const parse_treet &_parse_tree)
      : identifier(_identifier), parse_tree(_parse_tree)
    {
    }
  };

  symbol_tablet elaborate_compilation_units(const parse_treest &);

  void elaborate_module_hierarchy(
    const parse_treest &,
    const std::vector<irep_idt> &top_level_modules,
    symbol_tablet &);

  void elaborate_module(modulet &, symbol_tablet &);

  void create_root_module(
    const std::vector<irep_idt> &top_level_modules,
    symbol_tablet &);

  transition_systemt create_transition_system(
    verilog_standardt,
    symbol_tablet &&,
    bool undriven_const,
    const verilog_undriven_reportert &,
    bool record_port_bindings = false,
    const verilog_undriven_overridest & = {});

  void create_reset_logic(const std::string &, transition_systemt &);

  /// --cutpoint: cut the given nets. The signals of the effective reset
  /// expression (if any) and the given identifiers are protected.
  void apply_cutpoint_options(
    transition_systemt &,
    const std::optional<std::string> &reset,
    const std::vector<irep_idt> &protected_identifiers);
};

#endif // EBMC_VERILOG_LANGUAGE_H
