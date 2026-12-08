/*******************************************************************\

Module: Add Property Items to an Elaborated Verilog Model

Author: EBMC contributors

\*******************************************************************/

/// \file
/// Adds labeled concurrent property items to a model that was already
/// type checked and converted, with the result the CLI gives when the
/// item text is the last item of the module, before its endmodule.
/// Used by the resident proof worker.

#ifndef CPROVER_VERILOG_VERILOG_INJECT_H
#define CPROVER_VERILOG_VERILOG_INJECT_H

#include <util/symbol.h>

#include <map>
#include <string>
#include <vector>

struct verilog_elaborationt;
class message_handlert;

/// One item: its text and the base name of the module that gets it.
struct verilog_injected_itemt
{
  irep_idt module;
  std::string text;
};

/// An item the resident worker can't add with the CLI's result.
class verilog_injection_unsupportedt
{
public:
  std::string reason;
};

/// The module instances of a type-checked hierarchy, in the order in
/// which the type checker finishes them (children before parents, in
/// item order). The CLI creates the property symbols in this order.
class verilog_instance_ordert
{
public:
  explicit verilog_instance_ordert(const verilog_elaborationt &);

  /// instance identifier and its module symbol, in post order
  std::vector<std::pair<irep_idt, irep_idt>> instances;

  /// The post-order index of the innermost instance that contains the
  /// given property identifier.
  std::size_t owner(const irep_idt &property_identifier) const;

private:
  std::map<std::string, std::size_t> index;
};

struct verilog_injectiont
{
  /// the new property symbols, with their values set as the
  /// transition relation conversion sets them, in creation order
  std::vector<symbolt> properties;
  /// the post-order index of the instance of each property
  std::vector<std::size_t> owners;
};

/// Type checks the items in every instance of their module, builds
/// their RTL form and converts them. The given elaboration is not
/// changed. Throws ebmc_errort with exit code 2 after printing the
/// diagnostic, as the CLI does for a conversion error, and
/// verilog_injection_unsupportedt when the CLI result can't be
/// reproduced this way.
verilog_injectiont verilog_inject_properties(
  const verilog_elaborationt &,
  const verilog_instance_ordert &,
  const std::vector<verilog_injected_itemt> &,
  message_handlert &);

#endif // CPROVER_VERILOG_VERILOG_INJECT_H
