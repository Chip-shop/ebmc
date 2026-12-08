/*******************************************************************\

Module: Resident Proof Worker, the JSON-lines face

Author: EBMC contributors

\*******************************************************************/

#ifndef CPROVER_EBMC_RESIDENT_WORKER_H
#define CPROVER_EBMC_RESIDENT_WORKER_H

class cmdlinet;

/// `ebmc --resident-worker`: one request per line on stdin, one response
/// per line on stdout. Returns the exit code.
int resident_worker(const cmdlinet &);

#endif // CPROVER_EBMC_RESIDENT_WORKER_H
