// ge_nopt.cpp — 6x6 <=1 NOT circuit synthesizer + Bottom-Up Bellman (S,I) Gate-Elimination DP + exact P=100 nopt.
// Usage: ge_nopt <T_u64> [max_k=14] [cgp_sec=4.0]
// Prints OK k=<k> ... + witness + post-order tree nodes (CONTRA / NOPT / SPLIT) for six1not_ge.py.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>

using u64 = uint64_t;
static constexpr u64 M36 = (1ULL << 36) - 1ULL;
static constexpr u64 HI36_MASK = (1ULL << 36) - 1ULL;

struct B100 {
    u64 lo = 0, hi = 0;
    bool is_zero() const { return (lo | hi) == 0; }
    bool is_all() const { return lo == ~0ULL && hi == HI36_MASK; }
    bool operator==(const B100& o) const { return lo == o.lo && hi == o.hi; }
    bool operator!=(const B100& o) const { return !(*this == o); }
    B100 operator|(const B100& o) const { return {lo | o.lo, hi | o.hi}; }
    B100 operator&(const B100& o) const { return {lo & o.lo, hi & o.hi}; }
    B100 operator~() const { return {~lo, (~hi) & HI36_MASK}; }
    void set(int i) { if (i < 64) lo |= (1ULL << i); else hi |= (1ULL << (i - 64)); }
};

struct B200 {
    B100 a, b;
    bool is_zero() const { return a.is_zero() && b.is_zero(); }
    bool is_all() const { return a.is_all() && b.is_all(); }
    bool is_goal() const { return a.is_all() && b.is_zero(); }
    bool is_ngoal() const { return a.is_zero() && b.is_all(); }
    bool operator==(const B200& o) const { return a == o.a && b == o.b; }
    bool operator!=(const B200& o) const { return !(*this == o); }
    bool operator<(const B200& o) const {
        if (b.hi != o.b.hi) return b.hi < o.b.hi;
        if (b.lo != o.b.lo) return b.lo < o.b.lo;
        if (a.hi != o.a.hi) return a.hi < o.a.hi;
        return a.lo < o.a.lo;
    }
    B200 operator&(const B200& o) const { return {a & o.a, b & o.b}; }
    B200 operator|(const B200& o) const { return {a | o.a, b | o.b}; }
    B200 neg() const { return {~a, ~b}; }
    B100 sep0() const { return a & (~b); }
    B100 sepA() const { return (~a) & b; }
    B100 sep1() const { return {a.lo ^ b.lo, a.hi ^ b.hi}; }
    B100 sep(bool d) const { return d ? sep1() : sep0(); }
};

// --- Part 1: 36-bit CGP with <= 1 NOT ---
static u64 inp36[12];
struct Gate { int op, a, b; };
struct Circuit { std::vector<Gate> gates; int out = 0; };

static void init_inp36() {
    for (int i = 0; i < 12; ++i) inp36[i] = 0;
    for (int r = 0; r < 6; ++r)
        for (int c = 0; c < 6; ++c) {
            int p = 6 * r + c;
            inp36[r] |= (1ULL << p);
            inp36[6 + c] |= (1ULL << p);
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

static bool synthesize_cgp(u64 T, int max_k, double tlim, Circuit& best_out, int stop_at = 0) {
    auto t0 = std::chrono::steady_clock::now();
    std::mt19937_64 rng((u64)std::chrono::high_resolution_clock::now().time_since_epoch().count() ^ (T * 0x9e3779b97f4a7c15ULL));
    bool found = false;
    int best_sz = max_k + 1;
    auto elapsed = [&]() { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };

    for (int trial = 0; elapsed() < tlim; ++trial) {
        if (stop_at > 0 && best_sz <= stop_at) break;
        int cur_max = std::min(max_k, best_sz - 1);
        if (cur_max < 1) break;
        int L = cur_max + 10;
        bool allow_not = (trial % 4 != 0);
        int not_pos = allow_not ? (int)(rng() % std::min(L, cur_max + 2)) : -1;

        std::vector<Gate> gs(L);
        for (int i = 0; i < L; ++i) {
            int lim = 12 + i;
            if (i == not_pos) gs[i] = {2, (int)(rng() % lim), 0};
            else {
                int a = (int)(rng() % lim), b = (int)(rng() % lim);
                if (a == b) b = (a + 1) % lim;
                gs[i] = {(int)(rng() & 1), a, b};
            }
        }
        auto eval_best = [&](int& best_node, bool& need_not) -> int {
            u64 v[64];
            for (int i = 0; i < 12; ++i) v[i] = inp36[i];
            int best_d = 37; best_node = 0; need_not = false;
            bool has_not = false;
            for (int i = 0; i < L; ++i) {
                u64 x;
                if (gs[i].op == 0) x = v[gs[i].a] & v[gs[i].b];
                else if (gs[i].op == 1) x = v[gs[i].a] | v[gs[i].b];
                else { x = (~v[gs[i].a]) & M36; has_not = true; }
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
        int bnode = 0; bool nnot = false;
        int bd = eval_best(bnode, nnot);
        int stag = 0;
        for (int step = 0; step < 120000 && stag < 12000; ++step) {
            if ((step & 2047) == 0 && elapsed() >= tlim) break;
            if (bd == 0) {
                Circuit c;
                c.gates.assign(gs.begin(), gs.begin() + (bnode - 12 + 1));
                c.out = bnode;
                if (nnot) { c.gates.push_back({2, bnode, 0}); c.out = 12 + (int)c.gates.size() - 1; }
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
            if (idx == not_pos) gs[idx].a = (int)(rng() % lim);
            else {
                int r = (int)(rng() % 3);
                if (r == 0) gs[idx].op ^= 1;
                else if (r == 1) gs[idx].a = (int)(rng() % lim);
                else gs[idx].b = (int)(rng() % lim);
                if (gs[idx].a == gs[idx].b) gs[idx].b = (gs[idx].a + 1) % lim;
            }
            int nb = 0; bool nn = false;
            int nd = eval_best(nb, nn);
            if (nd <= bd) {
                if (nd < bd) stag = 0; else ++stag;
                bd = nd; bnode = nb; nnot = nn;
            } else { gs[idx] = old; ++stag; }
        }
    }
    return found;
}

// --- Part 2: Exact P=100 nopt ---
using WList = std::vector<B200>;

static B100 ncuts(bool d, const WList& ws) {
    B100 acc{};
    for (const auto& w : ws) acc = acc | w.sep(d);
    return acc;
}

static bool disjPairGo(const WList& ws, int idx, const std::vector<B100>& suf1, B100 r0, B100 sA) {
    if (idx == (int)ws.size()) return (r0 | sA).is_all();
    B100 w0 = ws[idx].sep0(), wA = ws[idx].sepA(), suf = suf1[idx + 1];
    B100 r1 = r0 | w0, s1 = sA | wA;
    bool chg_r = (r1 != r0), chg_s = (s1 != sA);
    if (!chg_r && !chg_s) return ((r0 | sA | suf).is_all()) && disjPairGo(ws, idx + 1, suf1, r0, sA);
    if (chg_r && !chg_s) return ((r1 | sA | suf).is_all()) && disjPairGo(ws, idx + 1, suf1, r1, sA);
    if (!chg_r && chg_s) return ((r0 | s1 | suf).is_all()) && disjPairGo(ws, idx + 1, suf1, r0, s1);
    if ((r1 | sA | suf).is_all() && disjPairGo(ws, idx + 1, suf1, r1, sA)) return true;
    if ((r0 | s1 | suf).is_all() && disjPairGo(ws, idx + 1, suf1, r0, s1)) return true;
    return false;
}

static bool disjPair(const WList& ws) {
    if (ncuts(false, ws).is_all()) return true;
    int n = (int)ws.size();
    std::vector<B100> suf1(n + 1);
    for (int i = n - 1; i >= 0; --i) suf1[i] = suf1[i + 1] | ws[i].sep1();
    return disjPairGo(ws, 0, suf1, {}, {});
}

static bool isFresh(const B200& w, const WList& ws) {
    if (w.is_zero() || w.is_all()) return false;
    for (const auto& x : ws) if (x == w) return false;
    return true;
}

static WList ins_sorted(const B200& w, const WList& ws) {
    WList r; r.reserve(ws.size() + 1);
    bool placed = false;
    for (const auto& x : ws) {
        if (!placed && w < x) { r.push_back(w); placed = true; }
        r.push_back(x);
    }
    if (!placed) r.push_back(w);
    return r;
}

static bool keepChk(bool chkT, bool chkS, const WList& c) {
    if (chkT) return ncuts(false, c).is_all();
    if (chkS) return disjPair(c);
    return true;
}

struct NoptCtx { int64_t calls = 0, budget = 80000; bool aborted = false; };

static bool nopt_rec(int k, const WList& ws, NoptCtx& ctx) {
    if (ctx.aborted) return true;
    if (++ctx.calls > ctx.budget) { ctx.aborted = true; return true; }
    if (k == 0) return ws.size() == 1 && ws[0].is_goal();
    if (k == 1) {
        if (ws.size() == 1) return ws[0].is_goal() || ws[0].is_ngoal();
        if (ws.size() == 2) return (ws[0] & ws[1]).is_goal() || (ws[0] | ws[1]).is_goal();
        return false;
    }
    int sz = (int)ws.size(), cap = k + 1, maxNext = k;
    bool d = (sz < cap);
    if (!d && !ncuts(false, ws).is_all()) return false;
    std::vector<B100> seps(sz);
    for (int i = 0; i < sz; ++i) seps[i] = ws[i].sep(d);
    for (int i = 0; i < sz; ++i) {
        for (int j = i + 1; j < sz; ++j) {
            B100 base{}; WList r; r.reserve(sz - 2);
            for (int t = 0; t < sz; ++t) { if (t == i || t == j) continue; base = base | seps[t]; r.push_back(ws[t]); }
            const B200 &a = ws[i], &b = ws[j];
            B100 sa = seps[i], sb = seps[j];
            B200 outs[2] = {a & b, a | b};
            for (int oi = 0; oi < 2; ++oi) {
                const B200& w = outs[oi];
                if (!isFresh(w, ws)) continue;
                B100 sw = w.sep(d);
                if (sz - 1 <= maxNext && (sw | base).is_all()) {
                    WList c = ins_sorted(w, r);
                    if (keepChk(false, d && (sz == maxNext), c))
                        if (nopt_rec(k - 1, c, ctx)) return true;
                }
                if (sz <= maxNext && (sw | sa | base).is_all()) {
                    WList c = ins_sorted(w, ins_sorted(a, r));
                    if (keepChk(d && (sz == maxNext), d && (sz + 1 == maxNext), c))
                        if (nopt_rec(k - 1, c, ctx)) return true;
                }
                if (sz <= maxNext && (sw | sb | base).is_all()) {
                    WList c = ins_sorted(w, ins_sorted(b, r));
                    if (keepChk(d && (sz == maxNext), d && (sz + 1 == maxNext), c))
                        if (nopt_rec(k - 1, c, ctx)) return true;
                }
                if (sz + 1 <= maxNext && (sw | sa | sb | base).is_all()) {
                    WList c = ins_sorted(w, ws);
                    if (keepChk(d && (sz + 1 == maxNext), d && (sz + 2 == maxNext), c))
                        if (nopt_rec(k - 1, c, ctx)) return true;
                }
            }
        }
    }
    if (d) {
        for (int i = 0; i < sz; ++i) {
            B200 w = ws[i].neg();
            if (!isFresh(w, ws)) continue;
            B100 base{}; WList r; r.reserve(sz - 1);
            for (int t = 0; t < sz; ++t) { if (t == i) continue; base = base | seps[t]; r.push_back(ws[t]); }
            B100 sw = w.sep(true);
            if (sz <= maxNext && (sw | base).is_all()) {
                WList c = ins_sorted(w, r);
                if (keepChk(sz == maxNext, sz + 1 == maxNext, c))
                    if (nopt_rec(k - 1, c, ctx)) return true;
            }
            if (sz + 1 <= maxNext) {
                WList c = ins_sorted(w, ws);
                if (keepChk(sz + 1 == maxNext, sz + 2 == maxNext, c))
                    if (nopt_rec(k - 1, c, ctx)) return true;
            }
        }
    }
    return false;
}

// --- Part 3: Bottom-Up Bellman (S, I) DP + Tree Reconstruction ---
struct Prob {
    int n;
    std::vector<uint32_t> x;
    std::vector<uint8_t> y;
};

static Prob make_prob(u64 T, uint16_t S, uint16_t I) {
    uint16_t dead = S | I;
    int var_map[12], n = 0;
    for (int v = 0; v < 12; ++v) var_map[v] = ((dead >> v) & 1) ? -1 : n++;
    Prob p{n, {}, {}};
    for (int c = 0; c < 6; ++c) {
        if ((S >> (6 + c)) & 1) continue;
        for (int r = 0; r < 6; ++r) {
            if ((S >> r) & 1) continue;
            uint32_t m = 0;
            if (var_map[r] >= 0) m |= (1u << var_map[r]);
            if (var_map[6 + c] >= 0) m |= (1u << var_map[6 + c]);
            uint8_t y = (uint8_t)((T >> (6 * r + c)) & 1ULL);
            bool dup = false;
            for (size_t k = 0; k < p.x.size(); ++k)
                if (p.x[k] == m && p.y[k] == y) { dup = true; break; }
            if (!dup) { p.x.push_back(m); p.y.push_back(y); }
        }
    }
    return p;
}

static bool find_contra(const Prob& p, int& a, int& b) {
    int m = (int)p.x.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if (p.x[i] == p.x[j] && p.y[i] != p.y[j]) { a = i; b = j; return true; }
    return false;
}

static bool is_nonconst(const Prob& p) {
    bool h0 = false, h1 = false;
    for (auto b : p.y) { if (b) h1 = true; else h0 = true; }
    return h0 && h1;
}

static bool test_nopt_leaf(const Prob& p, int s, std::vector<int>& out_rows2P, int& out_nroots, int64_t& out_calls, int64_t budget) {
    std::vector<int> on, off;
    for (int i = 0; i < (int)p.x.size(); ++i) {
        if (p.y[i]) on.push_back(i); else off.push_back(i);
    }
    if (on.empty() || off.empty()) return false;
    std::vector<std::pair<int, int>> pairs;
    pairs.reserve(100);
    int total = (int)on.size() * (int)off.size();
    if (total <= 100) {
        for (int o : on) for (int z : off) pairs.push_back({o, z});
        while ((int)pairs.size() < 100) pairs.push_back(pairs[0]);
    } else {
        for (int r = 0; r < 100; ++r) {
            int idx = (int)(((int64_t)r * total) / 100);
            pairs.push_back({on[idx / off.size()], off[idx % off.size()]});
        }
    }
    out_rows2P.resize(200);
    for (int r = 0; r < 100; ++r) {
        out_rows2P[r] = pairs[r].first;
        out_rows2P[100 + r] = pairs[r].second;
    }
    WList inp;
    for (int v = 0; v < p.n; ++v) {
        B200 vec{};
        for (int r = 0; r < 100; ++r) {
            if ((p.x[out_rows2P[r]] >> v) & 1u) vec.a.set(r);
            if ((p.x[out_rows2P[100 + r]] >> v) & 1u) vec.b.set(r);
        }
        if (vec.is_zero() || vec.is_all()) continue;
        bool dup = false;
        for (const auto& q : inp) if (q == vec) { dup = true; break; }
        if (!dup) inp.push_back(vec);
    }
    int ni = (int)inp.size();
    if (ni > 12) return false;
    NoptCtx ctx; ctx.budget = budget;
    int nroots = 0;
    for (int mask = 1; mask < (1 << ni); ++mask) {
        int len = __builtin_popcount(mask);
        if (len > s + 1) continue;
        WList l; l.reserve(len);
        for (int i = 0; i < ni; ++i) if ((mask >> i) & 1) l.push_back(inp[i]);
        bool d = (len != s + 1);
        if (!ncuts(d, l).is_all()) continue;
        if (len == s && !disjPair(l)) continue;
        ++nroots;
        if (nopt_rec(s, l, ctx)) return false;
    }
    out_nroots = nroots;
    out_calls = ctx.calls;
    return !ctx.aborted;
}

static uint32_t drop_bit(uint32_t x, int var) {
    uint32_t lo = x & ((1u << var) - 1u);
    uint32_t hi = x >> (var + 1);
    return lo | (hi << var);
}

struct EmitNode {
    std::string name;
    int kind; // 0=CONTRA, 1=NOPT, 2=SPLIT
    Prob prob;
    int s;
    int ca = 0, cb = 0;
    std::vector<int> rows2P;
    int n_roots = 0;
    int var_local = 0, nc_pos = 0, nc_neg = 0;
    std::vector<int> perm, ss, ii;
};

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "usage: ge_nopt <T> [max_k=14] [cgp_sec=4.0]\n";
        return 1;
    }
    u64 T = std::stoull(argv[1]);
    int max_k = (argc >= 3) ? std::stoi(argv[2]) : 14;
    double cgp_t = (argc >= 4) ? std::stod(argv[3]) : 4.0;
    init_inp36();

    // 1. Fast CGP first! Immediately reject tables with no <= max_k circuit in cgp_t seconds (no wasted DP).
    Circuit wit;
    if (!synthesize_cgp(T, max_k, cgp_t, wit)) {
        std::cerr << "FAIL_CGP max_k=" << max_k << "\n";
        return 2;
    }
    int k = (int)wit.gates.size();

    // 2. Bottom-Up Bellman DP to prove LB == k
    std::unordered_map<uint32_t, int> dp;
    std::unordered_map<uint32_t, int> best_var; // -1 = NOPT/CONTRA, 0..11 = global var to split
    auto key_of = [](uint16_t S, uint16_t I) -> uint32_t { return ((uint32_t)S << 12) | I; };

    std::vector<std::pair<uint16_t, uint16_t>> by_n[13];
    for (uint16_t S = 0; S < 4096; ++S) {
        int sr = __builtin_popcount(S & 0x3F), sc = __builtin_popcount(S >> 6);
        if (sr > 4 || sc > 4) continue;
        uint16_t rem = (~S) & 0xFFF;
        std::vector<uint16_t> irs = {0}, ics = {0};
        for (int r = 0; r < 6; ++r) if ((rem >> r) & 1) irs.push_back(1u << r);
        for (int c = 6; c < 12; ++c) if ((rem >> c) & 1) ics.push_back(1u << c);
        for (uint16_t ir : irs)
            for (uint16_t ic : ics) {
                uint16_t I = ir | ic;
                int n = 12 - __builtin_popcount(S | I);
                if (n >= 6 && n <= 12) by_n[n].push_back({S, I});
            }
    }

    for (int n = 6; n <= 12; ++n) {
        for (auto [S, I] : by_n[n]) {
            uint32_t kk = key_of(S, I);
            Prob p = make_prob(T, S, I);
            int ca, cb;
            if (find_contra(p, ca, cb)) { dp[kk] = 99; best_var[kk] = -1; continue; }

            int best = 0, bvar = -1;
            if (n > 6) {
                uint16_t dead = S | I;
                for (int v = 0; v < 12; ++v) {
                    if ((dead >> v) & 1) continue;
                    uint16_t S2 = S | (1u << v), I2 = I | (1u << v);
                    Prob ps = make_prob(T, S2, I);
                    if (!is_nonconst(ps)) continue;
                    int lb_s = dp.count(key_of(S2, I)) ? dp[key_of(S2, I)] : 0;
                    int lb_i = 0;
                    if (dp.count(key_of(S, I2))) lb_i = dp[key_of(S, I2)];
                    else {
                        Prob pi = make_prob(T, S, I2);
                        if (find_contra(pi, ca, cb)) lb_i = 99;
                    }
                    int val = std::min(lb_s + 1, lb_i);
                    if (val > best) { best = val; bvar = v; }
                }
            }
            if (n >= 6 && n <= 8 && __builtin_popcount(I) <= 2) {
                int s_lo = (n == 6) ? 6 : (n == 7 ? 6 : 7);
                int s_hi = (n == 6) ? 8 : (n == 7 ? 8 : 9);
                if (best < s_hi && (n > 6 || __builtin_popcount(I) == 2)) {
                    std::vector<int> r2p; int nr = 0; int64_t calls = 0;
                    for (int s = std::max(best + 1, s_lo); s <= s_hi; ++s) {
                        int64_t bud = (s <= 7) ? 12000 : (s == 8 ? 15000 : 18000);
                        if (test_nopt_leaf(p, s, r2p, nr, calls, bud)) { best = s; bvar = -1; }
                        else break;
                    }
                }
            }
            dp[kk] = best;
            best_var[kk] = bvar;
        }
    }

    int lb = dp[key_of(0, 0)] + 1;
    if (lb < k) {
        // Quick second CGP try to tighten witness to lb
        Circuit wit2;
        if (synthesize_cgp(T, lb, cgp_t, wit2, lb) && (int)wit2.gates.size() == lb) {
            wit = std::move(wit2);
            k = lb;
        }
    }
    if (k != lb) {
        std::cerr << "FAIL_MISMATCH k=" << k << " lb=" << lb << "\n";
        return 4;
    }

    // 3. Reconstruct exact post-order proof tree for (S=0, I=0, need_s=k-1)
    std::vector<EmitNode> out_nodes;
    auto build_tree = [&](auto&& self, uint16_t S, uint16_t I, int need_s, const std::string& name) -> bool {
        Prob p = make_prob(T, S, I);
        int ca = 0, cb = 0;
        if (find_contra(p, ca, cb)) {
            out_nodes.push_back({name, 0, p, need_s, ca, cb});
            return true;
        }
        uint32_t key = key_of(S, I);
        int bv = best_var.count(key) ? best_var[key] : -1;
        if (bv < 0) {
            std::vector<int> r2p; int nr = 0; int64_t calls = 0;
            int64_t bud = (need_s <= 7) ? 15000 : (need_s == 8 ? 18000 : 22000);
            if (!test_nopt_leaf(p, need_s, r2p, nr, calls, bud)) return false;
            EmitNode en{name, 1, p, need_s};
            en.rows2P = std::move(r2p); en.n_roots = nr;
            out_nodes.push_back(std::move(en));
            return true;
        }
        // Global var bv -> local var index
        uint16_t dead = S | I;
        int v_loc = 0;
        for (int v = 0; v < bv; ++v) if (!((dead >> v) & 1)) ++v_loc;

        if (!self(self, S | (1u << bv), I, need_s - 1, name + "S")) return false;
        if (!self(self, S, I | (1u << bv), need_s, name + "I")) return false;

        Prob ps = make_prob(T, S | (1u << bv), I);
        Prob pi = make_prob(T, S, I | (1u << bv));
        EmitNode en{name, 2, p, need_s};
        en.var_local = v_loc;
        en.perm.resize(p.n);
        for (int j = 0; j < p.n; ++j)
            en.perm[j] = (j == v_loc) ? (p.n - 1) : (j < v_loc ? j : j - 1);

        // Map each point in ps to its index in p (with bit v_loc == 0)
        en.ss.resize(ps.x.size());
        en.nc_pos = -1; en.nc_neg = -1;
        for (size_t i = 0; i < ps.x.size(); ++i) {
            if (ps.y[i] && en.nc_pos < 0) en.nc_pos = (int)i;
            if (!ps.y[i] && en.nc_neg < 0) en.nc_neg = (int)i;
            int found = -1;
            for (size_t j = 0; j < p.x.size(); ++j) {
                if (((p.x[j] >> v_loc) & 1u) == 0 && drop_bit(p.x[j], v_loc) == ps.x[i] && p.y[j] == ps.y[i]) {
                    found = (int)j; break;
                }
            }
            if (found < 0) return false;
            en.ss[i] = found;
        }
        // Map each point in pi to its index in p
        en.ii.resize(pi.x.size());
        for (size_t i = 0; i < pi.x.size(); ++i) {
            int found = -1;
            for (size_t j = 0; j < p.x.size(); ++j) {
                if (drop_bit(p.x[j], v_loc) == pi.x[i] && p.y[j] == pi.y[i]) {
                    found = (int)j; break;
                }
            }
            if (found < 0) return false;
            en.ii[i] = found;
        }
        out_nodes.push_back(std::move(en));
        return true;
    };

    if (!build_tree(build_tree, 0, 0, k - 1, "Root")) {
        std::cerr << "FAIL_RECONSTRUCT k=" << k << "\n";
        return 5;
    }

    int nopt_cnt = 0;
    for (const auto& nd : out_nodes) if (nd.kind == 1) ++nopt_cnt;
    std::cout << "OK k=" << k << " nots=" << count_nots(wit) << " nodes=" << out_nodes.size() << " nopt_leaves=" << nopt_cnt << "\n";
    for (const auto& g : wit.gates) {
        const char* op = (g.op == 0) ? "and" : (g.op == 1) ? "or" : "not";
        std::cout << "G " << op << " " << g.a << " " << g.b << "\n";
    }
    std::cout << "OUT " << wit.out << "\n";
    for (const auto& nd : out_nodes) {
        std::cout << "NODE " << nd.name << " " << nd.kind << " " << nd.prob.n << " " << nd.prob.x.size() << " " << nd.s << "\n";
        std::cout << "X"; for (uint32_t v : nd.prob.x) std::cout << " " << v; std::cout << "\n";
        std::cout << "Y"; for (uint8_t b : nd.prob.y) std::cout << " " << (int)b; std::cout << "\n";
        if (nd.kind == 0) {
            std::cout << "CONTRA " << nd.ca << " " << nd.cb << "\n";
        } else if (nd.kind == 1) {
            std::cout << "NOPT " << nd.n_roots; for (int r : nd.rows2P) std::cout << " " << r; std::cout << "\n";
        } else {
            std::cout << "SPLIT " << nd.var_local << " " << nd.nc_pos << " " << nd.nc_neg << "\n";
            std::cout << "PERM"; for (int v : nd.perm) std::cout << " " << v; std::cout << "\n";
            std::cout << "SS"; for (int v : nd.ss) std::cout << " " << v; std::cout << "\n";
            std::cout << "II"; for (int v : nd.ii) std::cout << " " << v; std::cout << "\n";
        }
    }
    return 0;
}
