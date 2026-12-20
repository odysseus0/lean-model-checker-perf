#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/ioctl.h>
#include <sys/syscall.h>
#include <linux/perf_event.h>
static int fds[16]; static const char *nm[16]; static int ne;
static void openall(const char *spec){ char *s=strdup(spec); for(char*t=strtok(s,",");t&&ne<16;t=strtok(NULL,",")){ struct perf_event_attr a; memset(&a,0,sizeof a); a.size=sizeof a; a.disabled=1; a.exclude_kernel=1; a.exclude_hv=1; if(!strcmp(t,"cycles")){a.type=PERF_TYPE_HARDWARE;a.config=PERF_COUNT_HW_CPU_CYCLES;} else if(!strcmp(t,"instructions")){a.type=PERF_TYPE_HARDWARE;a.config=PERF_COUNT_HW_INSTRUCTIONS;} else { unsigned ev=0,um=0,cm=0,inv=0; sscanf(t,"%x:%x:%x:%x",&ev,&um,&cm,&inv); a.type=PERF_TYPE_RAW; a.config=(uint64_t)(ev&0xff)|((uint64_t)(ev>>8)<<32)|((uint64_t)um<<8)|((uint64_t)cm<<24)|((uint64_t)inv<<23);} nm[ne]=t; fds[ne++]=(int)syscall(SYS_perf_event_open,&a,0,-1,-1,0);} }
static void ctl(int on){ for(int i=0;i<ne;i++) if(fds[i]>=0) ioctl(fds[i], on?PERF_EVENT_IOC_ENABLE:PERF_EVENT_IOC_DISABLE, 0);}
static void dump(void){ for(int i=0;i<ne;i++){ uint64_t v=0; if(fds[i]>=0&&read(fds[i],&v,8)==8) fprintf(stderr,"%s=%llu ",nm[i],(unsigned long long)v); else fprintf(stderr,"%s=NA ",nm[i]);} fprintf(stderr,"\n"); }
#else
static void openall(const char *spec){ (void)spec; }
static void ctl(int on){ (void)on; }
static void dump(void){}
#endif
static uint64_t rng = 88172645463325252ull;
static uint64_t xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
int main(int argc, char **argv) {
  size_t n = (size_t)1 << (argc > 3 ? atoi(argv[3]) : 27);
  long iters = 20000000;
  int dep = argc > 1 && !strcmp(argv[1], "dep");
  uint64_t *a = malloc(n * 8);
  if (dep) {
    uint32_t *perm = malloc(n * 4);
    for (size_t i = 0; i < n; i++) perm[i] = i;
    for (size_t i = n - 1; i > 0; i--) { size_t j = xr() % (i + 1); uint32_t t = perm[i]; perm[i] = perm[j]; perm[j] = t; }
    for (size_t i = 0; i < n; i++) a[perm[i]] = perm[(i + 1) % n];
    free(perm);
  } else {
    for (size_t i = 0; i < n; i++) a[i] = i;
  }
  uint32_t *idx = dep ? NULL : malloc(iters * 4);
  if (!dep) for (long i = 0; i < iters; i++) idx[i] = xr() % n;
  if (argc > 2) openall(argv[2]);
  struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0); ctl(1);
  uint64_t p = 0, s = 0;
  if (dep) for (long i = 0; i < iters; i++) p = a[p];
  else for (long i = 0; i < iters; i++) s += a[idx[i]];
  ctl(0); clock_gettime(CLOCK_MONOTONIC, &t1);
  double ns = ((t1.tv_sec - t0.tv_sec) * 1e9 + (t1.tv_nsec - t0.tv_nsec)) / iters;
  printf("%s ns_per_load=%.2f loads=%ld bytes=%zu sink=%llu\n", dep ? "dep" : "indep", ns, iters, n * 8, (unsigned long long)(p + s));
  dump();
  return 0;
}
