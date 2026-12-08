/* A stand-in for yices-smt2: a live session (--incremental) appends the
   descriptors it has at exec to $FD_PROBE_LOG, a one-shot run its stdin;
   then the probe runs $FD_PROBE_EXEC with the same arguments. */
#include <dirent.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

int main(int argc, char **argv)
{
  int fds[64], n = 0;
  DIR *dir = opendir("/proc/self/fd");
  struct dirent *entry;
  if(dir == NULL)
    return 1;
  while((entry = readdir(dir)) != NULL && n < 64)
    if(entry->d_name[0] != '.' && atoi(entry->d_name) != dirfd(dir))
      fds[n++] = atoi(entry->d_name);
  closedir(dir);
  FILE *log = fopen(getenv("FD_PROBE_LOG"), "a");
  if(log == NULL)
    return 1;
  if(argc < 2 || strcmp(argv[1], "--incremental") != 0)
  {
    char stdin_path[256];
    ssize_t length = readlink("/proc/self/fd/0", stdin_path, 255);
    stdin_path[length > 0 ? length : 0] = 0;
    fprintf(log, "one-shot stdin: %s\n", stdin_path);
    fclose(log);
    execv(getenv("FD_PROBE_EXEC"), argv);
    return 1;
  }
  fputs("fds:", log);
  for(int fd = 0; fd < 1024; fd++)
    for(int i = 0; i < n; i++)
      if(fds[i] == fd)
        fprintf(log, " %d", fd);
  fputc('\n', log);
  fclose(log);
  execv(getenv("FD_PROBE_EXEC"), argv);
  return 1;
}
