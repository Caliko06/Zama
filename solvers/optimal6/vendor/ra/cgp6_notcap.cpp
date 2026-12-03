// cgp6_fast.cpp: Multi-threaded CGP + 1-gate exact completion for 6-input AND/OR/NOT circuits.
// Usage: cgp6_notcap <T_u64> <K> <seconds> [threads=4] [seed=1] [max_not]
// Prints: "n op a b ..." (0=and, 1=or, 2=not, b=-1 for not) and exits 0; exit 1 on timeout.
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <thread>
#include <vector>

using u64 = uint64_t;
static constexpr int N = 6;
static constexpr int KM = 24;

static u64 IN[N];
static std::atomic<bool> g_found{false};
static std::mutex g_mtx;
static int g_out_n = 0;
static int g_out_ops[KM][3];

struct Rng {
    u64 s;
    explicit Rng(u64 seed) : s(seed * 2654435761ULL + 88172645463325252ULL) {
        for (int i = 0; i < 20; i++) next();
    }
    inline u64 next() {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        return s;
    }
};

struct Circ {
    uint8_t op[KM], a[KM], b[KM];
};

static int g_maxnot = 99;
static inline int cnt_not(const Circ &g, int K) { int c = 0; for (int i = 0; i < K; i++) c += g.op[i] == 2; return c; }
static inline int pc(u64 x) { return __builtin_popcountll(x); }

// 42% AND, 42% OR, 16% NOT
static inline uint8_t rand_op(Rng &r) {
    uint32_t x = (uint32_t)(r.next() & 31);
    if (x < 13) return 0;
    if (x < 26) return 1;
    return 2;
}

static inline void rand_gate(Circ &g, int i, Rng &r) {
    int W = N + i;
    uint8_t o = rand_op(r);
    uint8_t a = (uint8_t)(r.next() % W);
    uint8_t b = (uint8_t)(r.next() % W);
    if (o != 2 && a == b) b = (uint8_t)((b + 1) % W);
    g.op[i] = o;
    g.a[i] = a;
    g.b[i] = b;
}

static inline void mutate(Circ &g, int K, Rng &r) {
    int m = 1 + (int)(r.next() % 3);
    for (int t = 0; t < m; t++) {
        int i = (int)(r.next() % K);
        int W = N + i;
        int f = (int)(r.next() % 3);
        if (f == 0) {
            uint8_t o = rand_op(r);
            if (o == g.op[i]) o = (uint8_t)((o + 1 + (r.next() & 1)) % 3);
            g.op[i] = o;
            if (o != 2 && g.a[i] == g.b[i]) g.b[i] = (uint8_t)((g.b[i] + 1) % W);
        } else if (f == 1) {
            uint8_t na = (uint8_t)(r.next() % W);
            if (g.op[i] != 2 && na == g.b[i]) na = (uint8_t)((na + 1) % W);
            g.a[i] = na;
        } else {
            if (g.op[i] == 2) g.a[i] = (uint8_t)(r.next() % W);
            else {
                uint8_t nb = (uint8_t)(r.next() % W);
                if (nb == g.a[i]) nb = (uint8_t)((nb + 1) % W);
                g.b[i] = nb;
            }
        }
    }
}

static inline void mutate_cap(Circ &g, int K, Rng &r) {
    Circ o = g;
    for (int t = 0; t < 8; t++) { g = o; mutate(g, K, r); if (cnt_not(g, K) <= g_maxnot) return; }
    g = o;
}

static void record_solution(const Circ &g, int K, int out_w, int extra_op, int extra_a, int extra_b) {
    std::lock_guard<std::mutex> lk(g_mtx);
    if (g_found.load(std::memory_order_relaxed)) return;

    Circ c = g;
    int top_w = out_w;
    if (extra_op >= 0) {
        int idx = K - 1;
        c.op[idx] = (uint8_t)extra_op;
        c.a[idx] = (uint8_t)extra_a;
        c.b[idx] = (uint8_t)extra_b;
        top_w = N + idx;
    }

    int used[N + KM];
    memset(used, 0, sizeof(used));
    used[top_w] = 1;
    int top_gate = top_w - N;
    for (int i = top_gate; i >= 0; i--) {
        if (used[N + i]) {
            used[c.a[i]] = 1;
            if (c.op[i] != 2) used[c.b[i]] = 1;
        }
    }
    int mp[N + KM];
    for (int i = 0; i < N; i++) mp[i] = i;
    int n = 0;
    for (int i = 0; i <= top_gate; i++) {
        if (used[N + i]) {
            mp[N + i] = N + n;
            g_out_ops[n][0] = c.op[i];
            g_out_ops[n][1] = mp[c.a[i]];
            g_out_ops[n][2] = (c.op[i] == 2) ? -1 : mp[c.b[i]];
            n++;
        }
    }
    g_out_n = n;
    g_found.store(true, std::memory_order_release);
}

static inline int eval_and_check(const Circ &g, int K, u64 T, u64 *w,
                                 int &out_w, int &eop, int &ea, int &eb) {
    u64 nT = ~T;
    int best_d = 64;
    int best_w = N + K - 1;
    int sup[N + KM], nsup = 0;
    int sub[N + KM], nsub = 0;

    // Collect input wires that are supersets / subsets of T
    for (int i = 0; i < N; i++) {
        u64 v = w[i];
        if ((v & T) == T) sup[nsup++] = i;
        if ((v & nT) == 0) sub[nsub++] = i;
    }

    for (int i = 0; i < K; i++) {
        u64 x = w[g.a[i]];
        uint8_t o = g.op[i];
        u64 v = (o == 0) ? (x & w[g.b[i]]) : (o == 1 ? (x | w[g.b[i]]) : ~x);
        w[N + i] = v;
        if (v == T) {
            out_w = N + i; eop = -1;
            return 0;
        }
        if (i < K - 1) {
            if (v == nT && cnt_not(g, K) - (g.op[K-1] == 2) < g_maxnot) {
                out_w = N + K - 1; eop = 2; ea = N + i; eb = 0;
                return 0;
            }
            if ((v & T) == T) {
                for (int j = 0; j < nsup; j++) {
                    if ((v & w[sup[j]]) == T) {
                        out_w = N + K - 1; eop = 0; ea = sup[j]; eb = N + i;
                        return 0;
                    }
                }
                sup[nsup++] = N + i;
            }
            if ((v & nT) == 0) {
                for (int j = 0; j < nsub; j++) {
                    if ((v | w[sub[j]]) == T) {
                        out_w = N + K - 1; eop = 1; ea = sub[j]; eb = N + i;
                        return 0;
                    }
                }
                sub[nsub++] = N + i;
            }
        }
        int d = pc(v ^ T);
        if (d < best_d) { best_d = d; best_w = N + i; }
    }
    (void)best_w;
    // Fitness: primary = output wire distance, secondary = best wire distance (if better, reward!)
    int d_out = pc(w[N + K - 1] ^ T);
    return (d_out < best_d) ? d_out : best_d;
}

static void worker(u64 T, int K, double lim_sec, uint64_t seed, int tid) {
    Rng rng(seed + (uint64_t)tid * 1000003ULL);
    auto t0 = std::chrono::steady_clock::now();
    u64 w[N + KM];
    memcpy(w, IN, sizeof(IN));

    // Mix restart windows across threads: fast restarts + deep exploration
    const long max_stagn = (tid & 1) ? 400000 : 1200000;
    long it = 0;

    while (!g_found.load(std::memory_order_relaxed)) {
        Circ best;
        do { for (int i = 0; i < K; i++) rand_gate(best, i, rng); } while (cnt_not(best, K) > g_maxnot);
        int ow = 0, eop = -1, ea = 0, eb = 0;
        int bf = eval_and_check(best, K, T, w, ow, eop, ea, eb);
        if (bf == 0) { record_solution(best, K, ow, eop, ea, eb); return; }
        long since = 0;

        while (bf > 0 && since < max_stagn && !g_found.load(std::memory_order_relaxed)) {
            for (int l = 0; l < 4; l++) {
                Circ c = best;
                mutate_cap(c, K, rng);
                int f = eval_and_check(c, K, T, w, ow, eop, ea, eb);
                it++;
                if (f <= bf) {
                    if (f < bf) since = 0;
                    best = c;
                    bf = f;
                    if (bf == 0) { record_solution(best, K, ow, eop, ea, eb); return; }
                }
            }
            since += 4;
            if ((it & 0x7fff) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el > lim_sec) return;
            }
        }
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (el > lim_sec) return;
    }
}

int main(int argc, char **argv) {
    if (argc < 4) return 2;
    u64 T = strtoull(argv[1], nullptr, 10);
    int K = atoi(argv[2]);
    double lim = atof(argv[3]);
    int threads = (argc >= 5) ? atoi(argv[4]) : 4;
    uint64_t seed = (argc >= 6) ? strtoull(argv[5], nullptr, 10) : 1;
    if (argc >= 7) g_maxnot = atoi(argv[6]);
    if (K <= 0 || K > KM) return 2;
    if (threads < 1) threads = 1;
    if (threads > 16) threads = 16;

    for (int i = 0; i < N; i++) {
        u64 v = 0;
        for (int r = 0; r < 64; r++)
            if ((r >> i) & 1) v |= 1ULL << r;
        IN[i] = v;
    }

    for (int i = 0; i < N; i++) {
        if (T == ~IN[i] && K >= 1 && g_maxnot >= 1) {
            printf("1 2 %d -1\n", i);
            return 0;
        }
    }

    std::vector<std::thread> pool;
    pool.reserve(threads);
    for (int t = 0; t < threads; t++) pool.emplace_back(worker, T, K, lim, seed, t);
    for (auto &th : pool) th.join();

    if (!g_found.load()) return 1;
    printf("%d", g_out_n);
    for (int i = 0; i < g_out_n; i++)
        printf(" %d %d %d", g_out_ops[i][0], g_out_ops[i][1], g_out_ops[i][2]);
    printf("\n");
    return 0;
}
