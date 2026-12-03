/* Decisive-boundary SA for 6-input monotone circuits.
 * Projects the 64-row truth table onto its minterms + maxzeros (exact equivalence for monotone circuits),
 * avoids self-inputs, and accepts a seed argument for multi-core search.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <time.h>

typedef uint64_t u64;
static inline u64 rnd(u64 *s) { u64 x = *s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return *s = x; }

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: %s <hi> <lo> <S> <secs> [seed]\n", argv[0]); return 2; }
    u64 T = strtoull(argv[1], 0, 10) * 4294967296ULL + strtoull(argv[2], 0, 10);
    int S = atoi(argv[3]);
    double secs = atof(argv[4]);
    u64 extra_seed = (argc > 5) ? strtoull(argv[5], 0, 10) : 1ULL;

    int pts[64], val[64], np = 0;
    for (int x = 0; x < 64; x++) {
        int fx = (T >> x) & 1;
        if (fx) {
            int mn = 1;
            for (int i = 0; i < 6; i++) if ((x >> i & 1) && ((T >> (x & ~(1 << i))) & 1)) { mn = 0; break; }
            if (mn) { pts[np] = x; val[np] = 1; np++; }
        } else {
            int mx = 1;
            for (int i = 0; i < 6; i++) if (!(x >> i & 1) && !((T >> (x | (1 << i))) & 1)) { mx = 0; break; }
            if (mx) { pts[np] = x; val[np] = 0; np++; }
        }
    }
    if (np == 0 || np > 64) return 3;

    u64 w[64], full[64], Tmask = 0;
    u64 ALL = (np == 64) ? ~0ULL : ((1ULL << np) - 1);
    for (int i = 0; i < 6; i++) {
        w[i] = 0; full[i] = 0;
        for (int r = 0; r < 64; r++) if ((r >> i) & 1) full[i] |= (1ULL << r);
    }
    for (int k = 0; k < np; k++) {
        if (val[k]) Tmask |= (1ULL << k);
        for (int i = 0; i < 6; i++) if ((pts[k] >> i) & 1) w[i] |= (1ULL << k);
    }

    int ga[64], gb[64], gop[64];
    u64 seed = ((u64)time(0) * 0x9e3779b97f4a7c15ULL) ^ (extra_seed * 0xbf58476d1ce4e5b9ULL) ^ T ^ ((u64)S << 17);
    if (seed == 0) seed = 1;
    clock_t t0 = clock();
    int best = np;

    while ((double)(clock() - t0) / CLOCKS_PER_SEC < secs) {
        for (int i = 6; i < 6 + S; i++) {
            gop[i] = rnd(&seed) & 1;
            ga[i] = rnd(&seed) % i;
            do { gb[i] = rnd(&seed) % i; } while (gb[i] == ga[i]);
            w[i] = gop[i] ? (w[ga[i]] | w[gb[i]]) : (w[ga[i]] & w[gb[i]]);
        }
        int f = __builtin_popcountll((w[5 + S] ^ Tmask) & ALL);
        double temp = 1.6;
        for (int step = 0; step < 180000; step++) {
            if (f == 0) {
                for (int j = 6; j < 6 + S; j++)
                    full[j] = gop[j] ? (full[ga[j]] | full[gb[j]]) : (full[ga[j]] & full[gb[j]]);
                if (full[5 + S] == T) {
                    printf("FOUND S=%d:", S);
                    for (int j = 6; j < 6 + S; j++) printf(" %s(%d,%d)", gop[j] ? "or" : "and", ga[j], gb[j]);
                    printf("\n");
                    return 0;
                }
            }
            int i = 6 + (rnd(&seed) % S);
            int oa = ga[i], ob = gb[i], oo = gop[i];
            int mv = rnd(&seed) % 3;
            if (mv == 0) gop[i] ^= 1;
            else if (mv == 1) { int na = rnd(&seed) % i; if (na == gb[i]) na = (na + 1) % i; ga[i] = na; }
            else { int nb = rnd(&seed) % i; if (nb == ga[i]) nb = (nb + 1) % i; gb[i] = nb; }
            for (int j = i; j < 6 + S; j++) w[j] = gop[j] ? (w[ga[j]] | w[gb[j]]) : (w[ga[j]] & w[gb[j]]);
            int f2 = __builtin_popcountll((w[5 + S] ^ Tmask) & ALL);
            if (f2 <= f || ((double)(rnd(&seed) >> 11) * (1.0 / 9007199254740992.0) < exp((f - f2) / temp))) {
                f = f2;
                if (f < best) best = f;
            } else {
                ga[i] = oa; gb[i] = ob; gop[i] = oo;
                for (int j = i; j < 6 + S; j++) w[j] = gop[j] ? (w[ga[j]] | w[gb[j]]) : (w[ga[j]] & w[gb[j]]);
            }
            if ((step & 4095) == 0) { temp *= 0.94; if (temp < 0.08) temp = 0.08; }
        }
    }
    printf("best_err=%d/%d at S=%d\n", best, np, S);
    return 1;
}
