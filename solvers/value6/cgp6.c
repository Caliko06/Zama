// cgp6 T K seconds seed -> prints "n op a b ..." pruned 6-input AND/OR/NOT circuit (0=and 1=or 2=not), exit 0; exit 1 timeout
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef uint64_t u64;
#define N 6
#define KM 24

static u64 rs;
static inline u64 rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static int K;
typedef struct { unsigned char op[KM], a[KM], b[KM]; } G;
static u64 IN[N];

static inline int pc(u64 x) { return __builtin_popcountll(x); }
static inline int fit(const G *g, u64 T, u64 *w) {
  for (int i = 0; i < K; i++) {
    u64 x = w[g->a[i]], y = w[g->b[i]];
    int o = g->op[i];
    w[N + i] = o == 0 ? (x & y) : o == 1 ? (x | y) : ~x;
  }
  return pc(w[N + K - 1] ^ T);
}
static void randgate(G *g, int i) {
  int W = N + i;
  g->op[i] = rnd() % 3;
  g->a[i] = rnd() % W;
  g->b[i] = rnd() % W;
}
static void mutate(G *g) {
  int m = 1 + rnd() % 3;
  for (int t = 0; t < m; t++) {
    int i = rnd() % K, r = rnd() % 3, W = N + i;
    if (r == 0) g->op[i] = (g->op[i] + 1 + rnd() % 2) % 3;
    else if (r == 1) g->a[i] = rnd() % W;
    else g->b[i] = rnd() % W;
  }
}

int main(int argc, char **argv) {
  if (argc < 5) return 2;
  u64 T = strtoull(argv[1], 0, 10);
  K = atoi(argv[2]);
  if (K <= 0 || K > KM) return 2;
  double lim = atof(argv[3]);
  rs = strtoull(argv[4], 0, 10) * 2654435761ULL + 88172645463325252ULL;
  for (int i = 0; i < 20; i++) rnd();
  for (int i = 0; i < N; i++) {
    u64 v = 0;
    for (int r = 0; r < 64; r++) if ((r >> i) & 1) v |= 1ULL << r;
    IN[i] = v;
  }
  u64 w[N + KM];
  memcpy(w, IN, sizeof IN);
  struct timespec t0, t1;
  clock_gettime(CLOCK_MONOTONIC, &t0);
  long it = 0;
  G best;
  int bf;
  while (1) {
    for (int i = 0; i < K; i++) randgate(&best, i);
    bf = fit(&best, T, w);
    long since = 0;
    while (bf > 0 && since < 2000000) {
      for (int l = 0; l < 4; l++) {
        G c = best;
        mutate(&c);
        int f = fit(&c, T, w);
        it++;
        if (f <= bf) {
          if (f < bf) since = 0;
          best = c;
          bf = f;
        }
      }
      since += 4;
      if ((it & 0xfffff) == 0) {
        clock_gettime(CLOCK_MONOTONIC, &t1);
        if ((t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9 > lim) return 1;
      }
    }
    if (bf == 0) break;
  }
  int used[N + KM];
  memset(used, 0, sizeof used);
  used[N + K - 1] = 1;
  for (int i = K - 1; i >= 0; i--) {
    if (used[N + i]) {
      used[best.a[i]] = 1;
      if (best.op[i] != 2) used[best.b[i]] = 1;
    }
  }
  int map[N + KM];
  for (int i = 0; i < N; i++) map[i] = i;
  int n = 0, ops[KM][3];
  for (int i = 0; i < K; i++) {
    if (used[N + i]) {
      map[N + i] = N + n;
      ops[n][0] = best.op[i];
      ops[n][1] = map[best.a[i]];
      ops[n][2] = best.op[i] == 2 ? -1 : map[best.b[i]];
      n++;
    }
  }
  printf("%d", n);
  for (int i = 0; i < n; i++) printf(" %d %d %d", ops[i][0], ops[i][1], ops[i][2]);
  printf("\n");
  return 0;
}
