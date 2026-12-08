#include <cstdlib>
#include <cstring>
#include <dlfcn.h>
#include <execinfo.h>
#include <new>
#include <unistd.h>

static bool fired = false;
static thread_local bool looking = false;

void *operator new(std::size_t size)
{
  if(size == 513 && !fired && !looking)
  {
    looking = true;
    void *frames[16];
    const auto count = backtrace(frames, 16);
    for(int i = 0; i < count; i++)
    {
      Dl_info info{};
      if(dladdr(frames[i], &info) && info.dli_sname &&
         std::strstr(info.dli_sname, "basic_stringbuf") &&
         std::strstr(info.dli_sname, "overflow"))
      {
        fired = true;
        looking = false;
        static constexpr char note[] = "serialization allocation failed\n";
        write(2, note, sizeof(note) - 1);
        throw std::bad_alloc{};
      }
    }
    looking = false;
  }
  if(void *memory = std::malloc(size != 0 ? size : 1))
    return memory;
  throw std::bad_alloc{};
}
