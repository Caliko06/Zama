// cgp_one T K secs [seed]: (1+4)-ES CGP for the 5x5 one-active-row/column family: 10 input wires (r0..r4,c0..c4), 25 promised points,
// K AND/OR/NOT gates, output = last gate. Prints "k <K>" then "and|or|not a b" per gate (same format as ra/minc) or exits 1.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <chrono>
using namespace std; typedef uint32_t u32;
struct G { int op, a, b; };
static uint64_t s_; static inline uint64_t rnd() { s_ ^= s_ << 13; s_ ^= s_ >> 7; s_ ^= s_ << 17; return s_; }
int main(int argc, char** argv) {
    u32 T = strtoul(argv[1], 0, 10); int K = atoi(argv[2]); double secs = atof(argv[3]); s_ = argc > 4 ? atoll(argv[4]) * 2654435761u + 88172645463325252ull : 88172645463325252ull;
    const u32 M = (1u << 25) - 1; u32 in[10];
    for (int i = 0; i < 10; i++) { in[i] = 0; for (int p = 0; p < 25; p++) if (i < 5 ? p / 5 == i : p % 5 == i - 5) in[i] |= 1u << p; }
    auto eval = [&](const vector<G>& g) { u32 v[64]; for (int i = 0; i < 10; i++) v[i] = in[i];
        for (int i = 0; i < K; i++) { u32 a = v[g[i].a], b = v[g[i].b]; v[10 + i] = g[i].op == 0 ? (a & b) : g[i].op == 1 ? (a | b) : (~a & M); } return v[10 + K - 1]; };
    auto fit = [&](const vector<G>& g) { return __builtin_popcount((eval(g) ^ T) & M); };
    auto rg = [&](int i) { G x; x.op = rnd() % 3; x.a = rnd() % (10 + i); x.b = rnd() % (10 + i); return x; };
    auto t0 = chrono::steady_clock::now(); auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    vector<G> best(K); for (int i = 0; i < K; i++) best[i] = rg(i); int bf = fit(best);
    for (long it = 0; bf > 0; it++) {
        if ((it & 1023) == 0 && el() > secs) return 1;
        if ((it & 0xFFFFF) == 0xFFFFF) { for (int i = 0; i < K; i++) best[i] = rg(i); bf = fit(best); }   // restart
        vector<G> c = best; int nm = 1 + rnd() % 3; for (int m = 0; m < nm; m++) { int i = rnd() % K; G x = rg(i); int w = rnd() % 3; if (w == 0) c[i].op = x.op; else if (w == 1) c[i].a = x.a; else c[i].b = x.b; }
        int f = fit(c); if (f <= bf) { best = c; bf = f; }
    }
    printf("k %d\n", K); const char* nm[3] = {"and", "or", "not"};
    for (int i = 0; i < K; i++) printf("%s %d %d\n", nm[best[i].op], best[i].a, best[i].op == 2 ? -1 : best[i].b);
    return 0;
}
