// cgp6_mono.cpp: Multi-threaded 64-bit bit-parallel Monotone CGP + Row/Col factoring seed
// for 6x6 one-active-row/column (Monotone2 + ReadsBack 12).
// Usage: cgp6_mono <T_u64> <K> [secs=5.0] [threads=8]
// Prints: "<n> <op0> <a0> <b0> ..." (op: 0=and, 1=or) and exits 0 on hit, else 1.
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <thread>
#include <vector>
#include <algorithm>

struct Gate { int op, a, b; };

static constexpr uint64_t FULL = (1ULL << 36) - 1ULL;
static uint64_t INP[12];

static inline void init_inp() {
    for (int i = 0; i < 6; ++i) INP[i] = 0x3FULL << (6 * i);
    for (int j = 0; j < 6; ++j) INP[6 + j] = 0x41041041ULL << j;
}

struct XorShift64 {
    uint64_t s;
    explicit XorShift64(uint64_t seed) : s(seed ? seed : 0x9E3779B97F4A7C15ULL) {}
    inline uint64_t next() {
        uint64_t x = s;
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        return s = x;
    }
    inline int bound(int n) { return (int)(next() % (uint64_t)n); }
};

static inline int eval_best(const Gate* g, int K, uint64_t T, int& best_out) {
    uint64_t v[64];
    for (int i = 0; i < 12; ++i) v[i] = INP[i];
    int best_err = 37;
    best_out = 11 + K;
    for (int i = 0; i < K; ++i) {
        uint64_t x = (g[i].op == 0) ? (v[g[i].a] & v[g[i].b]) : (v[g[i].a] | v[g[i].b]);
        v[12 + i] = x;
        int err = __builtin_popcountll((x ^ T) & FULL);
        if (err < best_err) {
            best_err = err;
            best_out = 12 + i;
            if (err == 0) return 0;
        }
    }
    return best_err;
}

// Prune unused gates and topological compact
static std::vector<Gate> compact_ckt(const std::vector<Gate>& gs, int out_wire, int& new_out) {
    if (out_wire < 12) { new_out = out_wire; return {}; }
    int n = (int)gs.size();
    std::vector<int> need(12 + n, 0);
    need[out_wire] = 1;
    for (int w = out_wire; w >= 12; --w) {
        if (!need[w]) continue;
        const Gate& g = gs[w - 12];
        need[g.a] = 1;
        need[g.b] = 1;
    }
    std::vector<int> remap(12 + n, -1);
    for (int i = 0; i < 12; ++i) remap[i] = i;
    std::vector<Gate> out;
    for (int i = 0; i < n; ++i) {
        if (!need[12 + i]) continue;
        int nw = 12 + (int)out.size();
        remap[12 + i] = nw;
        out.push_back({gs[i].op, remap[gs[i].a], remap[gs[i].b]});
    }
    new_out = remap[out_wire];
    return out;
}

// Build a smart seed prefix merging identical rows or columns of T
static std::vector<Gate> make_seed_prefix(uint64_t T, XorShift64& rng) {
    std::vector<Gate> pref;
    if (rng.bound(2) == 0) {
        // Group identical nonzero rows
        int row_mask[6];
        for (int r = 0; r < 6; ++r) row_mask[r] = (int)((T >> (6 * r)) & 0x3F);
        bool used[6] = {};
        for (int r = 0; r < 6; ++r) {
            if (used[r] || row_mask[r] == 0) continue;
            int cur = r;
            used[r] = true;
            for (int r2 = r + 1; r2 < 6; ++r2) {
                if (row_mask[r2] == row_mask[r]) {
                    used[r2] = true;
                    int nw = 12 + (int)pref.size();
                    pref.push_back({1, cur, r2});
                    cur = nw;
                }
            }
        }
    } else {
        // Group identical nonzero cols
        int col_mask[6] = {};
        for (int c = 0; c < 6; ++c)
            for (int r = 0; r < 6; ++r)
                if ((T >> (6 * r + c)) & 1) col_mask[c] |= (1 << r);
        bool used[6] = {};
        for (int c = 0; c < 6; ++c) {
            if (used[c] || col_mask[c] == 0) continue;
            int cur = 6 + c;
            used[c] = true;
            for (int c2 = c + 1; c2 < 6; ++c2) {
                if (col_mask[c2] == col_mask[c]) {
                    used[c2] = true;
                    int nw = 12 + (int)pref.size();
                    pref.push_back({1, cur, 6 + c2});
                    cur = nw;
                }
            }
        }
    }
    return pref;
}

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    init_inp();
    uint64_t T = std::strtoull(argv[1], nullptr, 10) & FULL;
    int K = std::atoi(argv[2]);
    double secs = (argc >= 4) ? std::atof(argv[3]) : 5.0;
    int nthreads = (argc >= 5) ? std::max(1, std::atoi(argv[4])) : 8;

    if (T == 0 || K <= 0) return 1;
    for (int i = 0; i < 12; ++i) {
        if (INP[i] == T) {
            std::printf("1 0 %d %d\n", i, i);
            return 0;
        }
    }

    std::atomic<bool> found{false};
    std::mutex mu;
    std::vector<Gate> win_gates;
    int win_out = -1;
    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        XorShift64 rng(0xD1B54A32D192ED03ULL ^ ((uint64_t)(tid + 1) * 0x9E3779B97F4A7C15ULL) ^ T);
        std::vector<Gate> cur(K), cand(K);

        auto randomize = [&](bool seeded) {
            std::vector<Gate> pref;
            if (seeded && tid % 2 == 0) pref = make_seed_prefix(T, rng);
            int p = std::min((int)pref.size(), K / 2);
            for (int i = 0; i < p; ++i) cur[i] = pref[i];
            for (int i = p; i < K; ++i) {
                int w = 12 + i;
                int a = rng.bound(w);
                int b = rng.bound(w);
                if (a == b) b = (b + 1) % w;
                cur[i] = {rng.bound(2), a, b};
            }
        };

        randomize(true);
        int cur_out = 11 + K;
        int cur_err = eval_best(cur.data(), K, T, cur_out);
        if (cur_err == 0) {
            if (!found.exchange(true)) {
                std::lock_guard<std::mutex> lk(mu);
                win_gates = cur; win_out = cur_out;
            }
            return;
        }

        uint64_t stale = 0;
        const uint64_t restart_lim = 350000ULL + (uint64_t)(tid % 4) * 150000ULL;

        for (uint64_t it = 0; !found.load(std::memory_order_relaxed); ++it) {
            if ((it & 4095ULL) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= secs) break;
            }
            if (stale > restart_lim) {
                randomize(rng.bound(3) != 0);
                cur_err = eval_best(cur.data(), K, T, cur_out);
                stale = 0;
                if (cur_err == 0) {
                    if (!found.exchange(true)) {
                        std::lock_guard<std::mutex> lk(mu);
                        win_gates = cur; win_out = cur_out;
                    }
                    return;
                }
            }

            cand = cur;
            // Active-cone biased point mutation (1 to 3 mutations)
            int nmut = (cur_err <= 3) ? (1 + (rng.bound(4) == 0)) : (1 + rng.bound(2));
            for (int m = 0; m < nmut; ++m) {
                int gi = rng.bound(K);
                int w = 12 + gi;
                int which = rng.bound(3);
                if (which == 0) cand[gi].op ^= 1;
                else if (which == 1) {
                    cand[gi].a = rng.bound(w);
                    if (cand[gi].a == cand[gi].b) cand[gi].a = (cand[gi].a + 1) % w;
                } else {
                    cand[gi].b = rng.bound(w);
                    if (cand[gi].b == cand[gi].a) cand[gi].b = (cand[gi].b + 1) % w;
                }
            }

            int cand_out = 11 + K;
            int err = eval_best(cand.data(), K, T, cand_out);
            if (err <= cur_err) {
                if (err < cur_err) stale = 0;
                else ++stale;
                cur = cand;
                cur_err = err;
                cur_out = cand_out;
                if (err == 0) {
                    if (!found.exchange(true)) {
                        std::lock_guard<std::mutex> lk(mu);
                        win_gates = cur; win_out = cur_out;
                    }
                    return;
                }
            } else {
                ++stale;
            }
        }
    };

    std::vector<std::thread> ts;
    for (int t = 0; t < nthreads; ++t) ts.emplace_back(worker, t);
    for (auto& th : ts) th.join();

    if (!found.load()) return 1;
    int new_out = -1;
    auto clean = compact_ckt(win_gates, win_out, new_out);
    if (clean.empty() || new_out != 11 + (int)clean.size()) {
        // Ensure last gate IS the output wire for foud6ub norm_gates compatibility
        while (11 + (int)clean.size() < new_out) clean.push_back({0, 0, 0});
    }
    std::printf("%zu", clean.size());
    for (const auto& g : clean) std::printf(" %d %d %d", g.op, g.a, g.b);
    std::printf("\n");
    return 0;
}
