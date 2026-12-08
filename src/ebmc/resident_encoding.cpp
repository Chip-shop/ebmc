/*******************************************************************\

Module: Resident BMC Encodings

Author: EBMC contributors

\*******************************************************************/

#include "resident_encoding.h"

#include <util/invariant.h>

#include <new>

static thread_local resident_encodingt *current_store = nullptr;

resident_encodingt *resident_encoding()
{
  return current_store;
}

bool resident_deadline_expired()
{
  auto store = current_store;
  if(
    store == nullptr || !store->deadline.has_value() ||
    std::chrono::steady_clock::now() < *store->deadline)
  {
    return false;
  }
  store->expired = true;
  return true;
}

void resident_encodingt::discard_primary()
{
  if(live_context.has_value() && live_context->base->sink != nullptr)
    live_context->base->sink->detach();
  live_context.reset();
  if(!bases.empty())
    bases.pop_front();
}

resident_encoding_scopet::resident_encoding_scopet(resident_encodingt &store)
  : previous(current_store)
{
  current_store = &store;
}

resident_encoding_scopet::~resident_encoding_scopet()
{
  current_store = previous;
}

// ----------------------------------------------------------------------

void resident_cnft::attach(cnft &_backend)
{
  PRECONDITION(!recording);
  backend = &_backend;
  // Replay the base exactly as the backend would have received it: the
  // variable count at each operation, then the operation.
  for(const auto &op : ops)
  {
    backend->set_no_variables(op.variables);
    if(op.frozen)
      backend->set_frozen(op.literals.front());
    else
      backend->lcnf(op.literals);
  }
  // continue numbering above the base
  _no_variables = base_variables;
  backend->set_no_variables(_no_variables);
  added = 0;
}

void resident_cnft::lcnf(const bvt &bv)
{
  if(recording)
  {
    literals += bv.size();
    ops.push_back({false, _no_variables, bv});
  }
  else
    added += bv.size();
  if(backend != nullptr)
  {
    backend->set_no_variables(_no_variables);
    backend->lcnf(bv);
  }
}

std::string resident_cnft::solver_text() const
{
  return backend != nullptr ? backend->solver_text()
                            : std::string("resident CNF recorder");
}

tvt resident_cnft::l_get(literalt a) const
{
  PRECONDITION(backend != nullptr);
  return backend->l_get(a);
}

void resident_cnft::set_assignment(literalt a, bool value)
{
  PRECONDITION(backend != nullptr);
  backend->set_no_variables(_no_variables);
  backend->set_assignment(a, value);
}

bool resident_cnft::is_in_conflict(literalt l) const
{
  PRECONDITION(backend != nullptr);
  return backend->is_in_conflict(l);
}

bool resident_cnft::has_is_in_conflict() const
{
  return backend != nullptr && backend->has_is_in_conflict();
}

bool resident_cnft::has_assumptions() const
{
  return backend == nullptr || backend->has_assumptions();
}

void resident_cnft::set_frozen(literalt a)
{
  if(recording)
  {
    ops.push_back({true, _no_variables, bvt{a}});
  }
  if(backend != nullptr)
  {
    backend->set_no_variables(_no_variables);
    backend->set_frozen(a);
  }
}

void resident_cnft::set_time_limit_seconds(uint32_t limit)
{
  if(backend != nullptr)
    backend->set_time_limit_seconds(limit);
}

propt::resultt resident_cnft::do_prop_solve(const bvt &assumptions)
{
  PRECONDITION(backend != nullptr);
  backend->set_no_variables(_no_variables);
  return backend->prop_solve(assumptions);
}

// ----------------------------------------------------------------------

resident_boolbvt::resident_boolbvt(const resident_boolbvt &other)
  : boolbvt(other)
{
  // The copied 'functions' refers to 'other'. Hardware models do not
  // produce function applications; rebuild it empty for this converter.
  functions.~functionst();
  new(&functions) functionst(*this);
}
