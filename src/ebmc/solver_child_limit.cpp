/*******************************************************************\

Module: Address-Space Limit of External Solver Processes

\*******************************************************************/

#include "solver_child_limit.h"

#include <solvers/prop/prop_conv_solver.h>
#include <solvers/smt2/smt2_dec.h>

#include "resident_encoding.h"

#ifdef __linux__
#  include <fcntl.h>
#  include <pthread.h>
#  include <sys/resource.h>
#  include <unistd.h>

#  include <algorithm>
#  include <cstdint>
#  include <cstdio>
#  include <cstring>
#  include <limits>
#  include <mutex>

namespace
{
constexpr std::uint64_t mib = 1024 * 1024;
constexpr std::uint64_t unlimited = std::numeric_limits<std::uint64_t>::max();

// whether this thread is in a solver_child_limitt scope
thread_local bool armed = false;
// the limit for the child of the fork in progress
thread_local rlim_t pending = RLIM_INFINITY;
// whether a fork of this thread's current scope found no room for a solver
thread_local bool starved = false;

// The number after \p key in the file \p path, or `unlimited` if there is
// none (e.g. "max"). This runs inside fork handlers, so it does not allocate.
std::uint64_t read_number(const char *path, const char *key)
{
  char buffer[4096];
  const int fd = open(path, O_RDONLY | O_CLOEXEC);
  if(fd < 0)
    return unlimited;
  const ssize_t size = read(fd, buffer, sizeof(buffer) - 1);
  close(fd);
  if(size <= 0)
    return unlimited;
  buffer[size] = '\0';
  const char *p = buffer;
  if(key != nullptr)
  {
    p = std::strstr(buffer, key);
    if(p == nullptr)
      return unlimited;
    p += std::strlen(key);
  }
  while(*p == ' ' || *p == '\t')
    ++p;
  if(*p < '0' || *p > '9')
    return unlimited;
  std::uint64_t value = 0;
  while(*p >= '0' && *p <= '9')
    value = value * 10 + static_cast<std::uint64_t>(*p++ - '0');
  return value;
}

// the smallest cgroup v2 memory.max on the path of this process's cgroup
std::uint64_t cgroup_memory_max()
{
  char line[4096];
  const int fd = open("/proc/self/cgroup", O_RDONLY | O_CLOEXEC);
  if(fd < 0)
    return unlimited;
  const ssize_t size = read(fd, line, sizeof(line) - 1);
  close(fd);
  if(size <= 0)
    return unlimited;
  line[size] = '\0';
  char *group = std::strstr(line, "0::");
  if(group == nullptr)
    return unlimited;
  group += 3;
  group[std::strcspn(group, "\n")] = '\0';
  std::uint64_t limit = unlimited;
  char path[4200];
  for(std::size_t length = std::strlen(group);;)
  {
    std::snprintf(
      path, sizeof(path), "/sys/fs/cgroup%.*s/memory.max", int(length), group);
    limit = std::min(limit, read_number(path, nullptr));
    if(length == 0)
      break;
    while(length > 0 && group[length - 1] != '/')
      --length;
    if(length > 0)
      --length;
  }
  return limit;
}

void prepare()
{
  pending = RLIM_INFINITY;
  if(!armed)
    return;
  std::uint64_t limit = cgroup_memory_max();
  rlimit own;
  if(getrlimit(RLIMIT_AS, &own) == 0 && own.rlim_cur != RLIM_INFINITY)
    limit = std::min<std::uint64_t>(limit, own.rlim_cur);
  if(limit == unlimited)
    return;
  const std::uint64_t margin = std::max(limit / 20, 256 * mib);
  const std::uint64_t kib = read_number("/proc/self/status", "VmSize:");
  const std::uint64_t used = kib == unlimited ? limit : kib * 1024;
  if(limit <= margin + used)
  {
    // no room: the solver cannot even start (exec fails), and the solve is
    // reported as out of memory
    starved = true;
    pending = static_cast<rlim_t>(mib);
    return;
  }
  // at least 256 MiB, which the margin (>= 256 MiB) keeps within the limit
  pending = static_cast<rlim_t>(std::max(limit - margin - used, 256 * mib));
}

void parent()
{
  pending = RLIM_INFINITY;
}

void child()
{
  if(pending == RLIM_INFINITY)
    return;
  rlimit limit;
  if(getrlimit(RLIMIT_AS, &limit) != 0)
    return;
  // the soft limit only, so that the child may still raise it, and never
  // above the inherited one; a failure leaves the inherited limit (best effort)
  limit.rlim_cur = std::min({pending, limit.rlim_cur, limit.rlim_max});
  setrlimit(RLIMIT_AS, &limit);
}

std::once_flag handlers;
// whether the fork handlers are registered; if not, no scope arms
bool registered = false;
} // namespace

solver_child_limitt::solver_child_limitt() : previous(armed)
{
  std::call_once(
    handlers, [] { registered = pthread_atfork(prepare, parent, child) == 0; });
  armed = registered;
  ::starved = false;
}

bool solver_child_limitt::starved() const
{
  return ::starved;
}

solver_child_limitt::~solver_child_limitt()
{
  armed = previous;
}
#else
solver_child_limitt::solver_child_limitt() : previous(false)
{
}

solver_child_limitt::~solver_child_limitt()
{
}

bool solver_child_limitt::starved() const
{
  return false;
}
#endif

bool solver_out_of_memory(const decision_proceduret &solver)
{
#ifdef __linux__
  if(starved)
    return true;
#endif
  const decision_proceduret *procedure = &solver;
  if(auto bounded = dynamic_cast<const deadline_decision_proceduret *>(procedure))
    procedure = &bounded->wrapped();
  // the in-process reduction catches its own allocation failure
  if(auto prop = dynamic_cast<const prop_conv_solvert *>(procedure))
    return prop->out_of_memory();
  const auto *smt2 = dynamic_cast<const smt2_dect *>(procedure);
  return smt2 != nullptr && smt2->solver_out_of_memory();
}
