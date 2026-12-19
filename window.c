#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t rng = 88172645463325252ull;
static uint64_t xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

static uint32_t *chain(size_t n) {
  uint32_t *perm = malloc(n * 4), *a = malloc(n * 64);
  for (size_t i = 0; i < n; i++) perm[i] = i;
  for (size_t i = n - 1; i > 0; i--) { size_t j = xr() % (i + 1); uint32_t t = perm[i]; perm[i] = perm[j]; perm[j] = t; }
  for (size_t i = 0; i < n; i++) a[perm[i] * 16] = perm[(i + 1) % n] * 16;
  free(perm);
  return a;
}

static void perf_ctl(const char *cmd) {
  const char *ctl = getenv("LPB_PERF_CTL"), *ack = getenv("LPB_PERF_ACK");
  if (!ctl || !ack) return;
  FILE *c = fopen(ctl, "a");
  if (!c || fprintf(c, "%s\n", cmd) < 0 || fclose(c)) abort();
  char reply[8] = {0};
  FILE *a = fopen(ack, "r");
  if (!a || !fgets(reply, sizeof reply, a) || strncmp(reply, "ack", 3)) abort();
  fclose(a);
}

#if defined(__x86_64__)
#define SLED(gap)                                                       \
  __asm__ volatile("lea 1f(%%rip), %%rax\n\tsub %0, %%rax\n\tjmp *%%rax\n\t" \
                   ".rept 2048\n\tnop\n\t.endr\n1:" ::"r"(gap) : "rax")
#endif

int main(int argc, char **argv) {
#if defined(__x86_64__)
  uint64_t gap = argc > 1 ? strtoull(argv[1], NULL, 10) : 0;
  if (gap > 2048) return 2;
  size_t n = (size_t)1 << 20;
  long iters = 2000000;
  uint32_t *a = chain(n), *b = chain(n);
  uint64_t p = 0, q = 0;
  for (long i = 0; i < iters / 4; i++) { p = a[p]; SLED(gap); q = b[q]; SLED(gap); }
  struct timespec t0, t1;
  perf_ctl("enable");
  clock_gettime(CLOCK_MONOTONIC, &t0);
  for (long i = 0; i < iters; i++) { p = a[p]; SLED(gap); q = b[q]; SLED(gap); }
  clock_gettime(CLOCK_MONOTONIC, &t1);
  perf_ctl("disable");
  double ns = ((t1.tv_sec - t0.tv_sec) * 1e9 + (t1.tv_nsec - t0.tv_nsec)) / iters;
  printf("gap=%llu ns_per_iter=%.2f iters=%ld sink=%llu\n", (unsigned long long)gap, ns, iters, (unsigned long long)(p + q));
  return 0;
#else
  (void)argc;
  (void)argv;
  fputs("window: x86-64 only\n", stderr);
  return 2;
#endif
}
