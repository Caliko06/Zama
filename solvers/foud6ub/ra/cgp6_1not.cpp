// cgp6_1not.cpp — Fast 36-bit CGP synthesizer for 6x6 one-active-row-and-column with <= 1 NOT gate.
// Usage: cgp6_1not <T_u64> [max_k=14] [time_sec=2.5]
// Prints:
//   OK k=<k> nots=<0|1>
//   <op> <a> <b>   (op in {and, or, not}; for not, b=0)
//   ...
//   OUT <out_wire>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>

using u64 = uint64_t;
static constexpr u64 M36 = (1ULL << 36) - 1ULL;
static u64 inp36[12];

struct Gate { int op, a, b; }; // 0=and, 1=or, 2=not
struct Circuit { std::vector<Gate> gates; int out = 0; };

static void init_inp36() {
    for (int i = 0; i < 12; ++i) inp36[i] = 0;
    for (int r = 0; r < 6; ++r) {
        for (int c = 0; c < 6; ++c) {
            int p = 6 * r + c;
            inp36[r] |= (1ULL << p);
            inp36[6 + c] |= (1ULL << p);
        }
    }
}

static u64 eval_ckt(const Circuit& C) {
    u64 v[64];
    for (int i = 0; i < 12; ++i) v[i] = inp36[i];
    for (size_t i = 0; i < C.gates.size(); ++i) {
        const auto& g = C.gates[i];
        if (g.op == 0) v[12 + i] = v[g.a] & v[g.b];
        else if (g.op == 1) v[12 + i] = v[g.a] | v[g.b];
        else v[12 + i] = (~v[g.a]) & M36;
    }
    return v[C.out];
}

static int count_nots(const Circuit& C) {
    int n = 0;
    for (const auto& g : C.gates) if (g.op == 2) ++n;
    return n;
}

static Circuit prune_ckt(const Circuit& C) {
    int n = (int)C.gates.size();
    std::vector<bool> used(12 + n, false);
    used[C.out] = true;
    for (int i = n - 1; i >= 0; --i) {
        if (!used[12 + i]) continue;
        used[C.gates[i].a] = true;
        if (C.gates[i].op != 2) used[C.gates[i].b] = true;
    }
    std::vector<int> remap(12 + n, -1);
    for (int i = 0; i < 12; ++i) remap[i] = i;
    Circuit res;
    for (int i = 0; i < n; ++i) {
        if (!used[12 + i]) continue;
        Gate g = C.gates[i];
        g.a = remap[g.a];
        if (g.op != 2) g.b = remap[g.b]; else g.b = 0;
        remap[12 + i] = 12 + (int)res.gates.size();
        res.gates.push_back(g);
    }
    res.out = remap[C.out];
    return res;
}

static bool synthesize(u64 T, int max_k, double tlim, Circuit& best_out) {
    auto t0 = std::chrono::steady_clock::now();
    std::mt19937_64 rng((u64)std::chrono::high_resolution_clock::now().time_since_epoch().count() ^ (T * 0x9e3779b97f4a7c15ULL));
    bool found = false;
    int best_sz = max_k + 1;

    auto elapsed = [&]() {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    };

    // Try with 0 NOTs and with 1 NOT at various positions
    for (int trial = 0; elapsed() < tlim; ++trial) {
        int cur_max = std::min(max_k, best_sz - 1);
        if (cur_max < 1) break;
        int L = cur_max + 8;
        bool allow_not = (trial % 3 != 0); // 2/3 with 1 NOT allowed, 1/3 monotone
        int not_pos = allow_not ? (int)(rng() % std::min(L, cur_max + 2)) : -1;

        std::vector<Gate> gs(L);
        auto rand_gate = [&](int i) {
            int lim = 12 + i;
            if (i == not_pos) {
                gs[i] = {2, (int)(rng() % lim), 0};
            } else {
                int a = (int)(rng() % lim);
                int b = (int)(rng() % lim);
                if (a == b) b = (a + 1) % lim;
                gs[i] = {(int)(rng() & 1), a, b};
            }
        };
        for (int i = 0; i < L; ++i) rand_gate(i);

        auto eval_best = [&](const std::vector<Gate>& g, int& best_node, bool& need_not) -> int {
            u64 v[64];
            for (int i = 0; i < 12; ++i) v[i] = inp36[i];
            int best_d = 37;
            best_node = 0;
            need_not = false;
            bool has_not = false;
            for (int i = 0; i < L; ++i) {
                u64 x;
                if (g[i].op == 0) x = v[g[i].a] & v[g[i].b];
                else if (g[i].op == 1) x = v[g[i].a] | v[g[i].b];
                else { x = (~v[g[i].a]) & M36; has_not = true; }
                v[12 + i] = x;
                int d = __builtin_popcountll(x ^ T);
                if (d < best_d) { best_d = d; best_node = 12 + i; need_not = false; }
                if (!has_not) {
                    int dn = 36 - d;
                    if (dn < best_d) { best_d = dn; best_node = 12 + i; need_not = true; }
                }
            }
            return best_d;
        };

        int bnode = 0;
        bool nnot = false;
        int bd = eval_best(gs, bnode, nnot);
        int stag = 0;
        const int max_stag = 12000;

        for (int step = 0; step < 120000 && stag < max_stag; ++step) {
            if ((step & 2047) == 0 && elapsed() >= tlim) break;
            if (bd == 0) {
                Circuit c;
                c.gates.assign(gs.begin(), gs.begin() + (bnode - 12 + 1));
                c.out = bnode;
                if (nnot) {
                    c.gates.push_back({2, bnode, 0});
                    c.out = 12 + (int)c.gates.size() - 1;
                }
                c = prune_ckt(c);
                if (eval_ckt(c) == T && count_nots(c) <= 1 && (int)c.gates.size() < best_sz) {
                    best_sz = (int)c.gates.size();
                    best_out = c;
                    found = true;
                }
                break;
            }
            int idx = (int)(rng() % L);
            Gate old = gs[idx];
            int lim = 12 + idx;
            if (idx == not_pos) {
                gs[idx].a = (int)(rng() % lim);
            } else {
                int r = (int)(rng() % 3);
                if (r == 0) gs[idx].op ^= 1;
                else if (r == 1) gs[idx].a = (int)(rng() % lim);
                else gs[idx].b = (int)(rng() % lim);
                if (gs[idx].a == gs[idx].b) gs[idx].b = (gs[idx].a + 1) % lim;
            }
            int nb = 0;
            bool nn = false;
            int nd = eval_best(gs, nb, nn);
            if (nd <= bd) {
                if (nd < bd) stag = 0; else ++stag;
                bd = nd; bnode = nb; nnot = nn;
            } else {
                gs[idx] = old;
                ++stag;
            }
        }
    }
    return found;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "usage: cgp6_1not <T> [max_k=14] [tlim=2.5]\n";
        return 1;
    }
    u64 T = std::stoull(argv[1]);
    int max_k = (argc >= 3) ? std::stoi(argv[2]) : 14;
    double tlim = (argc >= 4) ? std::stod(argv[3]) : 2.5;
    init_inp36();
    Circuit best;
    if (!synthesize(T, max_k, tlim, best)) {
        std::cerr << "FAIL no circuit <= " << max_k << "\n";
        return 2;
    }
    std::cout << "OK k=" << best.gates.size() << " nots=" << count_nots(best) << "\n";
    for (const auto& g : best.gates) {
        const char* op = (g.op == 0) ? "and" : (g.op == 1) ? "or" : "not";
        std::cout << op << " " << g.a << " " << g.b << "\n";
    }
    std::cout << "OUT " << best.out << "\n";
    return 0;
}
