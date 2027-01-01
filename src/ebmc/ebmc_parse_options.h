/*******************************************************************\

Module: Command Line Parsing

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef EBMC_PARSEOPTIONS_H
#define EBMC_PARSEOPTIONS_H

#include <util/parse_options.h>
#include <util/ui_message.h>

#include "ebmc_version.h"

/// the options that do not depend on a typed front end; see ebmc_options()
#define EBMC_OPTIONS                                                           \
  "(diameter)(ediameter)"                                                      \
  "(diatest)(statebits):(bound):(max-bound):"                                  \
  "(show-parse)(show-varmap)(show-symbol-table)(show-netlist)"                 \
  "(show-ldg)(show-modules)(show-module-hierarchy)"                            \
  "(show-rtl)"                                                                 \
  "(show-trans)(show-bdds)(show-formula)"                                      \
  "(show-traces)"                                                              \
  "(modules-xml):"                                                             \
  "(show-properties)(property):p:(trace)(waveform)(numbered-trace)"            \
  "(dimacs)(module):(top):"                                                    \
  "(po)(cegar)(k-induction)(joint-induction)"                                  \
  "(witness-lasso):(witness-lasso-memory):"                                    \
  "(finite-prefix)(2pi)(bound2):"                                              \
  "(outfile):(xml-ui)(verbosity):(gui)"                                        \
  "(json-modules):(json-properties):(json-result):"                            \
  "(neural-liveness)(neural-engine):"                                          \
  "(reset):(ignore-initial)(initial-zero)"                                     \
  "(version)(verilog-rtl)(verilog-netlist)"                                    \
  "(compute-interpolant)(interpolation)(interpolation-vmcai)"                  \
  "(ic3)(new-ic3)(old-ic3)(property):(constr)(h)(new-mode)"                    \
  "(aiger)(btor2)"                                                             \
  "(interpolation-word)(interpolator):(bdd)"                                   \
  "(ranking-function):"                                                        \
  "(smt2)(bitwuzla)(boolector)(cvc5)(mathsat)(yices)(z3)"                      \
  "(minisat)(cadical)(ipasir)"                                                 \
  "(aig)(stop-induction)(stop-minimize)(start):(coverage)(naive)"              \
  "(simple-netlist)"                                                           \
  "(compute-ct)(dot-netlist)(smv-netlist)(smv-word-level)"                     \
  "(vcd):(hwmcc-witness):"                                                     \
  "(random-traces)(trace-steps):(random-seed):(traces):"                       \
  "(random-trace)(random-waveform)(trace-assumptions)"                         \
  "(bmc-with-assumptions)"                                                     \
  "(coi)(coi-seed)(coi-cert-dir):"                                             \
  "(coi-lazy-assumptions)(coi-lazy-assumptions-seed):(lazy-elaboration)"       \
  "(liveness-to-safety)(buechi)"                                               \
  "f:"                                                                         \
  "I:(incdir):D:(define):"                                                     \
  "I:(incdir):D:"                                                              \
  "l:(libfile):"                                                               \
  "y:(libdir):(libext):"                                                       \
  "(preprocess)E(systemverilog)(vl2smv-extensions)"                            \
  "(1800-2023)(1800-2017)(1800-2012)(1800-2009)(1800-2005)"                    \
  "(1364-2005)(1364-2001)(1364-2001-noconfig)(1364-1995)"                      \
  "(warn-implicit-nets)(allow-constant-oob-read)"                              \
  "(undriven):(undriven-report)"                                               \
  "(cutpoint):"                                                                \
  "(lean-frontend)"                                                            \
  "(tla-config):(tla-int-width):(tla-strict)"                                  \
  "(resident-worker)(resident-encoding):"

/// all command-line options, with those of the registered typed front ends
std::string ebmc_options();

/// The main function of EBMC. A program that links a typed front end calls
/// this after it registered the front end.
int ebmc_main(int argc, const char **argv);

class ebmc_parse_optionst:public parse_options_baset
{
public:
  virtual int doit();
  virtual void help();

  ebmc_parse_optionst(int argc, const char **argv)
    : parse_options_baset(
        ebmc_options(),
        argc,
        argv,
        std::string("EBMC ") + EBMC_VERSION),
      ui_message_handler(cmdline, std::string("EBMC ") + EBMC_VERSION)
  {
  }

  virtual ~ebmc_parse_optionst() { }

protected:
  void register_languages();
  void plus_arg(const std::string &);

  void log_version_and_architecture(
    const std::string_view &front_end,
    const std::string_view &version);

  ui_message_handlert ui_message_handler;
};

#endif
