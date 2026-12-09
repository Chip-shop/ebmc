/*******************************************************************\

Module: Address-Space Limit of External Solver Processes, Unit Tests

\*******************************************************************/

#include <ebmc/solver_child_limit.h>
#include <testing-utils/use_catch.h>

#ifdef __linux__
#  include <sys/resource.h>
#  include <sys/wait.h>
#  include <unistd.h>

#  include <cstdint>
#  include <fstream>
#  include <string>

/// The soft and hard RLIMIT_AS of a child forked now, read in the child.
static rlimit child_limit()
{
  int fds[2];
  REQUIRE(pipe(fds) == 0);
  const pid_t pid = fork();
  REQUIRE(pid >= 0);
  if(pid == 0)
  {
    rlimit limit{};
    getrlimit(RLIMIT_AS, &limit);
    (void)!write(fds[1], &limit, sizeof(limit));
    _exit(0);
  }
  close(fds[1]);
  rlimit limit{};
  REQUIRE(read(fds[0], &limit, sizeof(limit)) == sizeof(limit));
  close(fds[0]);
  int status;
  waitpid(pid, &status, 0);
  return limit;
}

// Lowers this process's soft address-space limit, as a task runner does, and
// restores it on scope exit, even when an assertion fails
struct soft_limitt
{
  explicit soft_limitt(rlim_t soft)
  {
    REQUIRE(getrlimit(RLIMIT_AS, &saved) == 0);
    rlimit lowered = saved;
    lowered.rlim_cur = soft;
    if(saved.rlim_max != RLIM_INFINITY && lowered.rlim_cur > saved.rlim_max)
      lowered.rlim_cur = saved.rlim_max;
    REQUIRE(setrlimit(RLIMIT_AS, &lowered) == 0);
    current = lowered;
  }
  ~soft_limitt()
  {
    setrlimit(RLIMIT_AS, &saved);
  }
  rlimit saved, current;
};

// this process's virtual size in bytes
static std::uint64_t vm_size()
{
  std::ifstream status("/proc/self/status");
  for(std::string key; status >> key;)
  {
    std::uint64_t kib;
    if(key == "VmSize:" && status >> kib)
      return kib * 1024;
  }
  return 0;
}

TEST_CASE(
  "an external solver started in a solver_child_limitt scope is limited",
  "[core][ebmc][solver_child_limit]")
{
  const std::uint64_t mib = 1024 * 1024;

  SECTION("outside a scope, a child keeps the limit of this process")
  {
    soft_limitt soft(static_cast<rlim_t>(64 * 1024 * mib));
    const auto limit = child_limit();
    REQUIRE(limit.rlim_cur == soft.current.rlim_cur);
    REQUIRE(limit.rlim_max == soft.current.rlim_max);
  }

  SECTION("in a scope, a child gets a lower soft limit and the same hard limit")
  {
    soft_limitt soft(static_cast<rlim_t>(64 * 1024 * mib));
    rlimit limit;
    {
      solver_child_limitt scope;
      limit = child_limit();
      REQUIRE_FALSE(scope.starved());
    }
    REQUIRE(limit.rlim_cur < soft.current.rlim_cur);
    REQUIRE(limit.rlim_cur >= static_cast<rlim_t>(256 * mib));
    REQUIRE(limit.rlim_max == soft.current.rlim_max);
    // after the scope, forks are unaffected again
    REQUIRE(child_limit().rlim_cur == soft.current.rlim_cur);
  }

  SECTION("without room for a solver, the child cannot start and it counts")
  {
    // less than the 256 MiB margin above this process's size
    soft_limitt soft(static_cast<rlim_t>(vm_size() + 128 * mib));
    rlimit limit;
    {
      solver_child_limitt scope;
      limit = child_limit();
      REQUIRE(scope.starved());
    }
    REQUIRE(limit.rlim_cur <= static_cast<rlim_t>(mib));
    REQUIRE(limit.rlim_max == soft.current.rlim_max);
  }
}
#endif
