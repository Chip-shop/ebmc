/*******************************************************************\

Module: EBMC's Factory for Word-Level Solvers

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef EBMC_SOLVER_FACTORY_H
#define EBMC_SOLVER_FACTORY_H

#include <util/cmdline.h>
#include <util/message.h>
#include <util/namespace.h>
#include <util/output_file.h>

#include <solvers/decision_procedure.h>
#include <solvers/prop/prop.h>
#include <solvers/smt2/smt2_dec.h>

#include <fstream>
#include <memory>

/// Replace the constant arrays in \p expr by the list of their elements
exprt finite_arrays(const exprt &expr);

/// An SMT2 converter that enumerates the cells of constant arrays when the
/// solver has no syntax for them. The converter would otherwise define such
/// an array with a quantifier, which the logic QF_AUFBV does not allow. Z3
/// gets no logic and accepts the quantifier, which is much faster for large
/// arrays, so it only gets the cells if \p always is set.
template <typename Base, bool always = false>
class finite_array_smt2t : public Base
{
public:
  using Base::Base;

  exprt handle(const exprt &expr) override
  {
    return Base::handle(finite(expr));
  }

  void set_to(const exprt &expr, bool value) override
  {
    Base::set_to(finite(expr), value);
  }

private:
  exprt finite(const exprt &expr) const
  {
    return this->use_as_const || (!always && !this->emit_set_logic)
             ? expr
             : finite_arrays(expr);
  }
};

class ebmc_solvert final
{
public:
  explicit ebmc_solvert(std::unique_ptr<decision_proceduret> p)
    : decision_procedure_ptr(std::move(p))
  {
  }

  ebmc_solvert(
    std::unique_ptr<propt> p1,
    std::unique_ptr<decision_proceduret> p2)
    : prop_ptr(std::move(p1)), decision_procedure_ptr(std::move(p2))
  {
  }

  ebmc_solvert(
    std::unique_ptr<output_filet> p1,
    std::unique_ptr<decision_proceduret> p2)
    : output_file_ptr(std::move(p1)), decision_procedure_ptr(std::move(p2))
  {
  }

  decision_proceduret &decision_procedure() const
  {
    PRECONDITION(decision_procedure_ptr);
    return *decision_procedure_ptr;
  }

  // the objects are deleted in the opposite order they appear below
  std::unique_ptr<output_filet> output_file_ptr;
  std::unique_ptr<propt> prop_ptr;
  std::unique_ptr<decision_proceduret> decision_procedure_ptr;
};

using ebmc_solver_factoryt =
  std::function<ebmc_solvert(const namespacet &, message_handlert &)>;

class cnft;

std::unique_ptr<cnft>
make_ebmc_sat_solver(const cmdlinet &, message_handlert &);

/// the SMT2 decision procedure of the factory for an external solver
std::unique_ptr<smt2_dect>
make_ebmc_smt2_dec(smt2_convt::solvert, const namespacet &, message_handlert &);

ebmc_solver_factoryt ebmc_solver_factory(const cmdlinet &);

#endif // EBMC_SOLVER_FACTORY_H
