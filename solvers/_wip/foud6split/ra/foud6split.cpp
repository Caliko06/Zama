// foud6split.cpp — rootFree_split cascade solver for 6x6 (foud6_anynot & foud6 1-NOT)
// Exact bit-for-bit mirror of foud6split_head.lean (noptF / prove_submatAS / prove_rootFreeS / rootFree_split).
// Usage: ./foud6split <T_u64> [k_ub_hint] [time_budget_sec] [max_not]
//   max_not: 0 or >=99 = unlimited NOTs (foud6_anynot); 1 = <=1 NOT witness (foud6).
// Key idea: instead of searching CELL_FULL (12 inputs), cascade rootFree_split dropping 1 wire w at a time
// whenever the 5x6/6x5 submatrix M_w omitting w has SubRefuteFrom M_w cur_am (K-1), closing Branch A in 0 nodes,
// until after 1-4 dropped wires some submatrix hits SubRefuteFrom M cur_am K (0 nodes for Branch B)!

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <random>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

using Clock = std::chrono::steady_clock;

static constexpr uint64_t CELL_FULL = (1ULL << 36) - 1;
static constexpr uint64_t INP_ALL[12] = {
    63ULL,          4032ULL,        258048ULL,      16515072ULL,
    1056964608ULL,  67645734912ULL, 1090785345ULL,  2181570690ULL,
    4363141380ULL,  8726282760ULL,  17452565520ULL, 34905131040ULL
};

struct B384 {
    uint64_t w[6] = {0, 0, 0, 0, 0, 0};
    inline void clear() { w[0]=w[1]=w[2]=w[3]=w[4]=w[5]=0; }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool operator==(const B384& o) const {
        return ((w[0]^o.w[0])|(w[1]^o.w[1])|(w[2]^o.w[2])|
                (w[3]^o.w[3])|(w[4]^o.w[4])|(w[5]^o.w[5])) == 0;
    }
    inline bool operator!=(const B384& o) const { return !(*this == o); }
    inline B384 operator|(const B384& o) const {
        return {{w[0]|o.w[0], w[1]|o.w[1], w[2]|o.w[2], w[3]|o.w[3], w[4]|o.w[4], w[5]|o.w[5]}};
    }
    inline B384 operator&(const B384& o) const {
        return {{w[0]&o.w[0], w[1]&o.w[1], w[2]&o.w[2], w[3]&o.w[3], w[4]&o.w[4], w[5]&o.w[5]}};
    }
    inline B384 operator^(const B384& o) const {
        return {{w[0]^o.w[0], w[1]^o.w[1], w[2]^o.w[2], w[3]^o.w[3], w[4]^o.w[4], w[5]^o.w[5]}};
    }
};

struct Lanes {
    uint64_t p[4] = {0, 0, 0, 0};
    inline void clear() { p[0]=p[1]=p[2]=p[3]=0; }
    inline void setLane(int l, uint64_t v) { p[l >> 3] |= (v << ((l & 7) * 6)); }
    inline Lanes operator|(const Lanes& o) const { return {{p[0]|o.p[0], p[1]|o.p[1], p[2]|o.p[2], p[3]|o.p[3]}}; }
    inline Lanes operator&(const Lanes& o) const { return {{p[0]&o.p[0], p[1]&o.p[1], p[2]&o.p[2], p[3]&o.p[3]}}; }
    inline Lanes operator+(const Lanes& o) const { return {{p[0]+o.p[0], p[1]+o.p[1], p[2]+o.p[2], p[3]+o.p[3]}}; }
    inline Lanes operator-(const Lanes& o) const { return {{p[0]-o.p[0], p[1]-o.p[1], p[2]-o.p[2], p[3]-o.p[3]}}; }
    inline bool hasGuard(const Lanes& g) const {
        return ((p[0]&g.p[0]) == g.p[0]) & ((p[1]&g.p[1]) == g.p[1]) &
               ((p[2]&g.p[2]) == g.p[2]) & ((p[3]&g.p[3]) == g.p[3]);
    }
};

struct W {
    uint64_t tt;
    B384 lo, hi, s0, s1;
    Lanes a, b, c;
};

struct Gate { int op, a, b; };
struct WitResult { int k = 99; std::vector<Gate> gates; int out_wire = 0; };

static uint64_t eval_ckt(const std::vector<Gate>& gs, int out_wire) {
    uint64_t v[128];
    for (int i = 0; i < 12; ++i) v[i] = INP_ALL[i];
    for (size_t i = 0; i < gs.size(); ++i) {
        if (gs[i].op == 0) v[12 + i] = v[gs[i].a] & v[gs[i].b];
        else if (gs[i].op == 1) v[12 + i] = v[gs[i].a] | v[gs[i].b];
        else v[12 + i] = CELL_FULL ^ v[gs[i].a];
    }
    return v[out_wire];
}

static int count_nots(const std::vector<Gate>& gs) {
    int c = 0;
    for (const auto& g : gs) if (g.op == 2) ++c;
    return c;
}

static WitResult prune_ckt(const std::vector<Gate>& gs, int out_wire) {
    int n = (int)gs.size();
    std::vector<uint8_t> used(12 + n, 0);
    if (out_wire >= 12) used[out_wire] = 1;
    for (int i = n - 1; i >= 0; --i) {
        if (!used[12 + i]) continue;
        used[gs[i].a] = 1;
        if (gs[i].op != 2) used[gs[i].b] = 1;
    }
    std::vector<int> remap(12 + n, -1);
    for (int i = 0; i < 12; ++i) remap[i] = i;
    WitResult res;
    for (int i = 0; i < n; ++i) {
        if (!used[12 + i]) continue;
        remap[12 + i] = 12 + (int)res.gates.size();
        Gate ng = gs[i];
        ng.a = remap[ng.a];
        if (ng.op != 2) ng.b = remap[ng.b];
        res.gates.push_back(ng);
    }
    res.out_wire = (out_wire < 12) ? out_wire : remap[out_wire];
    res.k = (int)res.gates.size();
    return res;
}

static WitResult find_witness_cgp_one(uint64_t T, int max_k, int stop_at, double tlim, int max_not,
                                      uint64_t salt, std::atomic<bool>& done_flag) {
    WitResult best;
    auto t0 = Clock::now();
    std::mt19937_64 rng((uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count() ^
                        (T * 0x9e3779b97f4a7c15ULL) ^ (salt * 0xbf58476d1ce4e5b9ULL));
    int best_sz = max_k + 1;
    auto elapsed = [&]() { return std::chrono::duration<double>(Clock::now() - t0).count(); };
    bool unlimited = (max_not >= 99);

    for (int trial = 0; !done_flag.load(std::memory_order_relaxed) && elapsed() < tlim; ++trial) {
        if (stop_at > 0 && best_sz <= stop_at) break;
        int cur_max = std::min(max_k, best_sz - 1);
        if (cur_max < 1) break;
        int L = cur_max + ((trial & 1) ? 10 : 6);
        bool free_ops = false;
        int trial_max_not = max_not;
        if (unlimited) {
            int mode = trial % 6;
            if (mode <= 2) trial_max_not = 1;
            else if (mode <= 4) trial_max_not = 2;
            else { free_ops = true; trial_max_not = 99; }
        }
        std::vector<Gate> gs(L);
        std::vector<uint8_t> is_not(L, 0);
        if (free_ops) {
            for (int i = 0; i < L; ++i) {
                int lim = 12 + i;
                int op_r = (int)(rng() % 6);
                if (op_r == 0) gs[i] = {2, (int)(rng() % lim), 0};
                else {
                    int a = (int)(rng() % lim), b = (int)(rng() % lim);
                    if (a == b) b = (a + 1) % lim;
                    gs[i] = {op_r & 1, a, b};
                }
            }
        } else {
            int n_nots = (trial_max_not == 1) ? ((trial % 5 != 0) ? 1 : 0) : ((trial % 4 == 0) ? 1 : trial_max_not);
            int span = std::min(L, cur_max + 3);
            if (n_nots > span) n_nots = span;
            for (int k = 0; k < n_nots; ++k) {
                int p = (int)(rng() % span);
                while (is_not[p]) p = (p + 1) % span;
                is_not[p] = 1;
            }
            for (int i = 0; i < L; ++i) {
                int lim = 12 + i;
                if (is_not[i]) gs[i] = {2, (int)(rng() % lim), 0};
                else {
                    int a = (int)(rng() % lim), b = (int)(rng() % lim);
                    if (a == b) b = (a + 1) % lim;
                    gs[i] = {(int)(rng() & 1), a, b};
                }
            }
        }
        auto eval_best = [&](int& best_node, bool& need_not) -> int {
            uint64_t v[128];
            for (int i = 0; i < 12; ++i) v[i] = INP_ALL[i];
            int best_d = 37; best_node = 0; need_not = false;
            int nots_seen = 0;
            for (int i = 0; i < L; ++i) {
                uint64_t x;
                if (gs[i].op == 0) x = v[gs[i].a] & v[gs[i].b];
                else if (gs[i].op == 1) x = v[gs[i].a] | v[gs[i].b];
                else { x = CELL_FULL ^ v[gs[i].a]; ++nots_seen; }
                v[12 + i] = x;
                int d = __builtin_popcountll(x ^ T);
                if (d < best_d) { best_d = d; best_node = 12 + i; need_not = false; }
                if (free_ops || nots_seen < trial_max_not) {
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
            if ((step & 2047) == 0 && (done_flag.load(std::memory_order_relaxed) || elapsed() >= tlim)) break;
            if (bd == 0) {
                std::vector<Gate> raw_g(gs.begin(), gs.begin() + (bnode - 12 + 1));
                int ow = bnode;
                if (nnot) { raw_g.push_back({2, bnode, 0}); ow = 12 + (int)raw_g.size() - 1; }
                WitResult c = prune_ckt(raw_g, ow);
                if (eval_ckt(c.gates, c.out_wire) == T && count_nots(c.gates) <= max_not && c.k < best_sz) {
                    best_sz = c.k; best = c;
                    if (stop_at > 0 && best_sz <= stop_at) done_flag.store(true, std::memory_order_relaxed);
                }
                break;
            }
            int idx = (int)(rng() % L);
            Gate old = gs[idx];
            int lim = 12 + idx;
            if (free_ops) {
                if (gs[idx].op == 2) {
                    if (rng() & 1) gs[idx].a = (int)(rng() % lim);
                    else { gs[idx].op = (int)(rng() & 1); gs[idx].b = (int)(rng() % lim); if (gs[idx].a == gs[idx].b) gs[idx].b = (gs[idx].a + 1) % lim; }
                } else {
                    int r = (int)(rng() % 10);
                    if (r == 0) { gs[idx].op = 2; gs[idx].b = 0; }
                    else if (r <= 3) gs[idx].op ^= 1;
                    else if (r <= 6) gs[idx].a = (int)(rng() % lim);
                    else gs[idx].b = (int)(rng() % lim);
                    if (gs[idx].op != 2 && gs[idx].a == gs[idx].b) gs[idx].b = (gs[idx].a + 1) % lim;
                }
            } else if (is_not[idx]) {
                gs[idx].a = (int)(rng() % lim);
            } else {
                int r = (int)(rng() % 3);
                if (r == 0) gs[idx].op ^= 1;
                else if (r == 1) gs[idx].a = (int)(rng() % lim);
                else gs[idx].b = (int)(rng() % lim);
                if (gs[idx].a == gs[idx].b) gs[idx].b = (gs[idx].a + 1) % lim;
            }
            int nb = 0; bool nn = false;
            int nd = eval_best(nb, nn);
            if (nd <= bd) { if (nd < bd) stag = 0; else ++stag; bd = nd; bnode = nb; nnot = nn; }
            else { gs[idx] = old; ++stag; }
        }
    }
    return best;
}

static WitResult find_witness_cgp(uint64_t T, int max_k, int stop_at, double tlim, int max_not) {
    int nthr = 4;
    std::atomic<bool> done_flag{false};
    std::vector<WitResult> res(nthr);
    std::vector<std::thread> ts;
    for (int t = 0; t < nthr; ++t) {
        ts.emplace_back([&, t]() {
            res[t] = find_witness_cgp_one(T, max_k, stop_at, tlim, max_not, (uint64_t)(t + 1), done_flag);
        });
    }
    for (auto& th : ts) th.join();
    WitResult best;
    for (auto& r : res) if (r.k < best.k) best = r;
    return best;
}

// ---------------- Exact noptF engine (bit-for-bit mirror of foud6split_head.lean) ----------------
struct NoptCtx {
    uint64_t cell, target, ngoal;
    B384 m60;
    Lanes guard;
    uint64_t nodes = 0;
    uint64_t max_nodes = 50000;
    bool aborted = false;
    bool record_wit = false;
    std::vector<std::array<uint64_t, 3>> wit_steps;

    static inline bool porOk(uint64_t ls, uint64_t a, uint64_t b, uint64_t s) { return ls == 0 || ls == a || ls == b || ls < s; }
    static inline bool porOk1(uint64_t ls, uint64_t a, uint64_t s) { return ls == 0 || ls == a || ls < s; }
    static inline const B384& wsep(bool d, const W& w) { return d ? w.s1 : w.s0; }
    static inline B384 ncuts(bool d, const W* ws, int n) {
        B384 r;
        for (int i = 0; i < n; ++i) r = r | (d ? ws[i].s1 : ws[i].s0);
        return r;
    }

    bool disjPairGo(const W* ws, int n, int idx, const B384& r0, const B384& sA) const {
        if (idx == n) return (r0 | sA) == m60;
        if ((r0 | sA) == m60) return true;
        const W& w = ws[idx];
        B384 wA = w.hi & w.s1;
        B384 suf = ncuts(true, ws + idx + 1, n - idx - 1);
        B384 r1 = r0 | w.s0;
        B384 s1 = sA | wA;
        bool r_same = (r1 == r0), s_same = (s1 == sA);
        if (!r_same && !s_same) {
            if (((r1 | sA) | suf) == m60 && disjPairGo(ws, n, idx + 1, r1, sA)) return true;
            if (((r0 | s1) | suf) == m60 && disjPairGo(ws, n, idx + 1, r0, s1)) return true;
            return false;
        } else if (s_same) {
            return (((r1 | sA) | suf) == m60) && disjPairGo(ws, n, idx + 1, r1, sA);
        } else {
            return (((r0 | s1) | suf) == m60) && disjPairGo(ws, n, idx + 1, r0, s1);
        }
    }

    inline bool disjPair(const W* ws, int n) const {
        if (ncuts(false, ws, n) == m60) return true;
        B384 z;
        return disjPairGo(ws, n, 0, z, z);
    }

    inline bool isFreshW(uint64_t z, const W* ws, int n) const {
        if (z == 0 || z == cell) return false;
        for (int i = 0; i < n; ++i) if (ws[i].tt == z) return false;
        return true;
    }

    inline bool isGoalW(const W* ws, int n) const {
        for (int i = 0; i < n; ++i) if (ws[i].tt == target) return true;
        return false;
    }

    inline bool reach1W(const W* ws, int n, int nots_left) {
        if (n == 1) {
            if (ws[0].tt == target) return true;
            if (nots_left > 0 && ws[0].tt == ngoal) { if (record_wit) wit_steps.push_back({2, ws[0].tt, 0}); return true; }
            return false;
        }
        if (n == 2) {
            if ((ws[0].tt & ws[1].tt) == target) { if (record_wit) wit_steps.push_back({0, ws[0].tt, ws[1].tt}); return true; }
            if ((ws[0].tt | ws[1].tt) == target) { if (record_wit) wit_steps.push_back({1, ws[0].tt, ws[1].tt}); return true; }
            return false;
        }
        return false;
    }

    inline bool reach2W(const W* ws, int n, int nots_left) {
        if (n == 1) return reach1W(ws, n, nots_left);
        if (n == 2) {
            uint64_t a = ws[0].tt, b = ws[1].tt, ab = a & b, aob = a | b;
            if (a == target || b == target) return true;
            if (ab == target) { if (record_wit) wit_steps.push_back({0, a, b}); return true; }
            if (aob == target) { if (record_wit) wit_steps.push_back({1, a, b}); return true; }
            if (nots_left > 0) {
                if (ab == ngoal) { if (record_wit) { wit_steps.push_back({2, ab, 0}); wit_steps.push_back({0, a, b}); } return true; }
                if (aob == ngoal) { if (record_wit) { wit_steps.push_back({2, aob, 0}); wit_steps.push_back({1, a, b}); } return true; }
                uint64_t na = cell ^ a, nb = cell ^ b;
                if ((na & b) == target) { if (record_wit) { wit_steps.push_back({0, na, b}); wit_steps.push_back({2, a, 0}); } return true; }
                if ((na | b) == target) { if (record_wit) { wit_steps.push_back({1, na, b}); wit_steps.push_back({2, a, 0}); } return true; }
                if ((a & nb) == target) { if (record_wit) { wit_steps.push_back({0, a, nb}); wit_steps.push_back({2, b, 0}); } return true; }
                if ((a | nb) == target) { if (record_wit) { wit_steps.push_back({1, a, nb}); wit_steps.push_back({2, b, 0}); } return true; }
            }
            return false;
        }
        if (n == 3) {
            uint64_t a = ws[0].tt, b = ws[1].tt, c = ws[2].tt, ab = a & b, aob = a | b;
            if (a == target || b == target || c == target) return true;
            if ((ab & c) == target) { if (record_wit) { wit_steps.push_back({0, ab, c}); wit_steps.push_back({0, a, b}); } return true; }
            if ((aob | c) == target) { if (record_wit) { wit_steps.push_back({1, aob, c}); wit_steps.push_back({1, a, b}); } return true; }
            if ((ab | c) == target) { if (record_wit) { wit_steps.push_back({1, ab, c}); wit_steps.push_back({0, a, b}); } return true; }
            if ((aob & c) == target) { if (record_wit) { wit_steps.push_back({0, aob, c}); wit_steps.push_back({1, a, b}); } return true; }
            uint64_t ac = a & c, aoc = a | c, bc = b & c, boc = b | c;
            if ((ac | b) == target) { if (record_wit) { wit_steps.push_back({1, ac, b}); wit_steps.push_back({0, a, c}); } return true; }
            if ((aoc & b) == target) { if (record_wit) { wit_steps.push_back({0, aoc, b}); wit_steps.push_back({1, a, c}); } return true; }
            if ((bc | a) == target) { if (record_wit) { wit_steps.push_back({1, bc, a}); wit_steps.push_back({0, b, c}); } return true; }
            if ((boc & a) == target) { if (record_wit) { wit_steps.push_back({0, boc, a}); wit_steps.push_back({1, b, c}); } return true; }
            return false;
        }
        return false;
    }

    inline bool callChk(bool chkT, bool chkS, int next_k, uint64_t ls, const Lanes& pz, const W* c, int cn, int nots_left) {
        if (chkT) { if (ncuts(false, c, cn) != m60) return false; return noptF(next_k, ls, pz, c, cn, nots_left); }
        if (chkS) { if (!disjPair(c, cn)) return false; return noptF(next_k, ls, pz, c, cn, nots_left); }
        return noptF(next_k, ls, pz, c, cn, nots_left);
    }

    bool noptF(int k, uint64_t ls, const Lanes& pz, const W* ws, int sz, int nots_left = 99) {
        if (aborted) return false;
        if (++nodes > max_nodes) { aborted = true; return false; }
        if (k == 0) return isGoalW(ws, sz);
        if (k == 1) return reach1W(ws, sz, nots_left);
        if (k == 2) return reach2W(ws, sz, nots_left);
        if (isGoalW(ws, sz)) return true;

        int nk = k - 1, maxNext = k;
        bool d = (sz != maxNext + 1);
        if (!d && ncuts(false, ws, sz) != m60) return false;

        B384 suf[20];
        suf[sz].clear();
        for (int i = sz - 1; i >= 0; --i) suf[i] = suf[i + 1] | wsep(d, ws[i]);

        W buf[24];
        B384 preCut;
        for (int i = 0; i < sz; ++i) {
            const W& a = ws[i];
            const B384& sa = wsep(d, a);
            B384 pmCut = preCut;
            for (int j = i + 1; j < sz; ++j) {
                const W& b = ws[j];
                const B384& sb = wsep(d, b);
                const B384& postCut = suf[j + 1];
                for (int isOr = 0; isOr < 2; ++isOr) {
                    uint64_t tt = isOr ? (a.tt | b.tt) : (a.tt & b.tt);
                    if (!porOk(ls, a.tt, b.tt, tt)) continue;
                    Lanes x = isOr ? (a.a & b.a) : (a.a | b.a);
                    Lanes y = isOr ? (a.b | b.b) : (a.b & b.b);
                    Lanes zc = x | y;
                    Lanes pz0 = (pz + (a.c & b.c)) - zc;
                    if (!pz0.hasGuard(guard)) continue;
                    if (!isFreshW(tt, ws, sz)) continue;

                    W nw;
                    nw.tt = tt;
                    nw.lo = isOr ? (a.lo | b.lo) : (a.lo & b.lo);
                    nw.hi = isOr ? (a.hi | b.hi) : (a.hi & b.hi);
                    nw.s1 = nw.lo ^ nw.hi;
                    nw.s0 = nw.lo & nw.s1;
                    nw.a = x; nw.b = y; nw.c = zc;
                    B384 baseZ = (pmCut | postCut) | (d ? nw.s1 : nw.s0);

                    int rlen = 0;
                    for (int t = 0; t < sz; ++t) if (t != i && t != j) buf[3 + rlen++] = ws[t];

                    auto hit = [&]() { if (record_wit) wit_steps.push_back({(uint64_t)(isOr ? 1 : 0), a.tt, b.tt}); return true; };
                    if (sz - 1 <= maxNext && baseZ == m60) {
                        buf[2] = nw;
                        if (callChk(false, d && (sz == maxNext), nk, tt, pz0, buf + 2, 1 + rlen, nots_left)) return hit();
                        if (aborted) return false;
                    }
                    if (sz <= maxNext) {
                        Lanes pza = pz0 - a.c;
                        if (pza.hasGuard(guard) && (baseZ | sa) == m60) {
                            buf[1] = nw; buf[2] = a;
                            if (callChk(d && (sz == maxNext), d && (sz + 1 == maxNext), nk, tt, pza, buf + 1, 2 + rlen, nots_left)) return hit();
                            if (aborted) return false;
                        }
                    }
                    if (sz <= maxNext) {
                        Lanes pzb = pz0 - b.c;
                        if (pzb.hasGuard(guard) && (baseZ | sb) == m60) {
                            buf[1] = nw; buf[2] = b;
                            if (callChk(d && (sz == maxNext), d && (sz + 1 == maxNext), nk, tt, pzb, buf + 1, 2 + rlen, nots_left)) return hit();
                            if (aborted) return false;
                        }
                    }
                    if (sz + 1 <= maxNext) {
                        Lanes pzab = (pz0 - a.c) - b.c;
                        if (pzab.hasGuard(guard)) {
                            buf[0] = nw; buf[1] = a; buf[2] = b;
                            if (callChk(d && (sz + 1 == maxNext), d && (sz + 2 == maxNext), nk, tt, pzab, buf, 3 + rlen, nots_left)) return hit();
                            if (aborted) return false;
                        }
                    }
                }
                pmCut = pmCut | sb;
            }
            preCut = preCut | sa;
        }
        if (d && nots_left > 0) {
            preCut.clear();
            for (int i = 0; i < sz; ++i) {
                const W& a = ws[i];
                const B384& postCut = suf[i + 1];
                uint64_t tt = cell ^ a.tt;
                if (porOk1(ls, a.tt, tt)) {
                    Lanes pz0 = pz - a.c;
                    if (pz0.hasGuard(guard) && isFreshW(tt, ws, sz)) {
                        W nw;
                        nw.tt = tt; nw.lo = m60 ^ a.lo; nw.hi = m60 ^ a.hi;
                        nw.s0 = a.hi & a.s1; nw.s1 = a.s1;
                        nw.a = a.b; nw.b = a.a; nw.c = a.c;
                        B384 baseZ = (preCut | postCut) | nw.s1;
                        int rlen = 0;
                        for (int t = 0; t < sz; ++t) if (t != i) buf[2 + rlen++] = ws[t];
                        auto hit = [&]() { if (record_wit) wit_steps.push_back({2, a.tt, 0}); return true; };
                        if (sz <= maxNext && baseZ == m60) {
                            buf[1] = nw;
                            if (callChk(sz == maxNext, sz + 1 == maxNext, nk, tt, pz0, buf + 1, 1 + rlen, nots_left - 1)) return hit();
                            if (aborted) return false;
                        }
                        if (sz + 1 <= maxNext) {
                            Lanes pza = pz0 - a.c;
                            if (pza.hasGuard(guard)) {
                                buf[0] = nw; buf[1] = a;
                                if (callChk(sz + 1 == maxNext, sz + 2 == maxNext, nk, tt, pza, buf, 2 + rlen, nots_left - 1)) return hit();
                                if (aborted) return false;
                            }
                        }
                    }
                }
                preCut = preCut | wsep(true, a);
            }
        }
        return false;
    }
};

struct SubNode {
    uint64_t M = 0;
    int am = 4095;
    int K = 0;
    bool is_split = false;
    int split_w = -1;
    int split_lane_id = -1;
    int split_drop_id = -1;
    std::vector<std::pair<int, int>> lanes;
    uint64_t nodes_used = 0;
};

struct SplitStep {
    int am = 4095;      // current input mask
    int w = -1;         // wire split on (-1 = final leaf!)
    std::vector<std::pair<int, int>> lanes; // (SubNode id, lb) list closing this branch
    uint64_t nodes_used = 0;
};

static uint64_t rect_mask(int rm, int cm) {
    uint64_t m = 0;
    for (int r = 0; r < 6; ++r) {
        if (!((rm >> r) & 1)) continue;
        for (int c = 0; c < 6; ++c) if ((cm >> c) & 1) m |= (1ULL << (6 * r + c));
    }
    return m;
}

static uint64_t mask_without_wire(int w) {
    int rm = 63, cm = 63;
    if (w < 6) rm ^= (1 << w);
    else cm ^= (1 << (w - 6));
    return rect_mask(rm, cm);
}

static int count_const_wires(uint64_t M, int am) {
    int c = 0;
    for (int i = 0; i < 12; ++i) {
        if (!((am >> i) & 1)) continue;
        uint64_t y = INP_ALL[i] & M;
        if (y == 0 || y == M) ++c;
    }
    return c;
}

static bool check_rootfree(uint64_t T, uint64_t M, int am, int req_w, int K,
                           const std::vector<std::pair<uint64_t, int>>& lane_specs,
                           uint64_t max_nodes, uint64_t& out_nodes, bool& out_aborted) {
    uint64_t target = T & M;
    if (target == 0 || target == M) return false;
    uint64_t ngoal = M ^ target;

    int pos[36], neg[36], np = 0, nn = 0;
    for (int b = 0; b < 36; ++b) {
        if (!((M >> b) & 1)) continue;
        if ((target >> b) & 1) pos[np++] = b; else neg[nn++] = b;
    }
    std::vector<std::pair<int, int>> pairs;
    pairs.reserve(np * nn);
    for (int i = 0; i < np; ++i)
        for (int j = 0; j < nn; ++j)
            pairs.push_back({pos[i], neg[j]});
    int npairs = (int)pairs.size();
    B384 m60;
    for (int i = 0; i < npairs; ++i) m60.set(i);

    int L = (int)lane_specs.size();
    Lanes guard, binit;
    for (int l = 0; l < L; ++l) {
        guard.setLane(l, 32);
        int v = 32 + K - lane_specs[l].second;
        if (v < 0) return false;
        binit.setLane(l, (uint64_t)v);
    }

    std::vector<uint64_t> raw;
    for (int i = 0; i < 12; ++i) {
        if (!((am >> i) & 1)) continue;
        uint64_t y = INP_ALL[i] & M;
        if (y == 0 || y == M) continue;
        if (std::find(raw.begin(), raw.end(), y) == raw.end()) raw.push_back(y);
    }
    int req_idx = -1;
    if (req_w >= 0) {
        uint64_t ry = INP_ALL[req_w] & M;
        if (ry == 0 || ry == M) { out_nodes = 0; out_aborted = false; return true; }
        for (int i = 0; i < (int)raw.size(); ++i) if (raw[i] == ry) { req_idx = i; break; }
        if (req_idx < 0) { out_nodes = 0; out_aborted = false; return true; }
    }

    int nw = (int)raw.size();
    std::vector<W> inpw(nw);
    for (int i = 0; i < nw; ++i) {
        W& w = inpw[i];
        w.tt = raw[i];
        for (int p = 0; p < npairs; ++p) {
            if ((w.tt >> pairs[p].first) & 1) w.lo.set(p);
            if ((w.tt >> pairs[p].second) & 1) w.hi.set(p);
        }
        w.s1 = w.lo ^ w.hi;
        w.s0 = w.lo & w.s1;
        for (int l = 0; l < L; ++l) {
            uint64_t lm = lane_specs[l].first;
            if ((w.tt & lm) == 0) w.a.setLane(l, 1);
            if ((w.tt & lm) == lm) w.b.setLane(l, 1);
        }
        w.c = w.a | w.b;
    }

    NoptCtx ctx;
    ctx.cell = M; ctx.target = target; ctx.ngoal = ngoal;
    ctx.m60 = m60; ctx.guard = guard; ctx.max_nodes = max_nodes;

    int total_masks = 1 << nw;
    W root_ws[16];
    for (int mask = 1; mask < total_masks; ++mask) {
        if (req_idx >= 0 && !((mask >> req_idx) & 1)) continue;
        int cnt = __builtin_popcount(mask);
        if (cnt > K + 1) continue;
        Lanes sumc;
        int idx = 0;
        for (int i = 0; i < nw; ++i) {
            if ((mask >> i) & 1) { root_ws[idx++] = inpw[i]; sumc = sumc + inpw[i].c; }
        }
        Lanes pz = binit - sumc;
        if (!pz.hasGuard(guard)) continue;
        bool d_root = (cnt != K + 1);
        if (ctx.ncuts(d_root, root_ws, cnt) != m60) continue;
        if (cnt == K && !ctx.disjPair(root_ws, cnt)) continue;

        if (ctx.noptF(K, 0, pz, root_ws, cnt)) {
            out_nodes = ctx.nodes; out_aborted = false; return false;
        }
        if (ctx.aborted) {
            out_nodes = ctx.nodes; out_aborted = true; return false;
        }
    }
    out_nodes = ctx.nodes; out_aborted = false; return true;
}

static bool check_subrefute(uint64_t T, uint64_t M, int am, int K,
                            const std::vector<std::pair<uint64_t, int>>& lane_specs,
                            uint64_t max_nodes, uint64_t& out_nodes, bool& out_aborted) {
    return check_rootfree(T, M, am, -1, K, lane_specs, max_nodes, out_nodes, out_aborted);
}

static bool extract_witness_nopt(uint64_t T, int k,
                                 const std::vector<std::pair<uint64_t, int>>& lane_specs,
                                 int max_not, double time_sec, WitResult& out_wit) {
    uint64_t M = CELL_FULL;
    uint64_t target = T & M;
    uint64_t ngoal = M ^ target;

    int pos[36], neg[36], np = 0, nn = 0;
    for (int b = 0; b < 36; ++b) {
        if ((target >> b) & 1) pos[np++] = b; else neg[nn++] = b;
    }
    std::vector<std::pair<int, int>> pairs;
    pairs.reserve(np * nn);
    for (int i = 0; i < np; ++i)
        for (int j = 0; j < nn; ++j)
            pairs.push_back({pos[i], neg[j]});
    int npairs = (int)pairs.size();
    B384 m60;
    for (int i = 0; i < npairs; ++i) m60.set(i);

    int L = (int)lane_specs.size();
    Lanes guard, binit;
    for (int l = 0; l < L; ++l) {
        guard.setLane(l, 32);
        int v = 32 + k - lane_specs[l].second;
        if (v < 0) return false;
        binit.setLane(l, (uint64_t)v);
    }

    W inpw[12];
    for (int i = 0; i < 12; ++i) {
        W& w = inpw[i];
        w.tt = INP_ALL[i];
        for (int p = 0; p < npairs; ++p) {
            if ((w.tt >> pairs[p].first) & 1) w.lo.set(p);
            if ((w.tt >> pairs[p].second) & 1) w.hi.set(p);
        }
        w.s1 = w.lo ^ w.hi;
        w.s0 = w.lo & w.s1;
        for (int l = 0; l < L; ++l) {
            uint64_t lm = lane_specs[l].first;
            if ((w.tt & lm) == 0) w.a.setLane(l, 1);
            if ((w.tt & lm) == lm) w.b.setLane(l, 1);
        }
        w.c = w.a | w.b;
    }

    NoptCtx ctx;
    ctx.cell = M; ctx.target = target; ctx.ngoal = ngoal;
    ctx.m60 = m60; ctx.guard = guard;
    ctx.record_wit = true;

    std::vector<int> masks;
    for (int mask = 1; mask < (1 << 12); ++mask) {
        if (__builtin_popcount(mask) <= k + 1) masks.push_back(mask);
    }
    std::sort(masks.begin(), masks.end(), [](int a, int b) {
        return __builtin_popcount(a) > __builtin_popcount(b);
    });

    auto t0 = Clock::now();
    W root_ws[16];
    for (int mask : masks) {
        if (std::chrono::duration<double>(Clock::now() - t0).count() > time_sec) break;
        int cnt = __builtin_popcount(mask);
        Lanes sumc;
        int idx = 0;
        for (int i = 0; i < 12; ++i) {
            if ((mask >> i) & 1) { root_ws[idx++] = inpw[i]; sumc = sumc + inpw[i].c; }
        }
        Lanes pz = binit - sumc;
        if (!pz.hasGuard(guard)) continue;
        bool d_root = (cnt != k + 1);
        if (ctx.ncuts(d_root, root_ws, cnt) != m60) continue;
        if (cnt == k && !ctx.disjPair(root_ws, cnt)) continue;

        ctx.nodes = 0;
        ctx.aborted = false;
        ctx.max_nodes = 250000;
        ctx.wit_steps.clear();
        if (ctx.noptF(k, 0, pz, root_ws, cnt, max_not)) {
            std::unordered_map<uint64_t, int> wire_of;
            for (int i = 0; i < 12; ++i) wire_of[INP_ALL[i]] = i;
            std::vector<Gate> gs;
            std::reverse(ctx.wit_steps.begin(), ctx.wit_steps.end());
            int ow = wire_of.count(target) ? wire_of[target] : -1;
            bool ok = true;
            for (auto& st : ctx.wit_steps) {
                int op = (int)st[0];
                uint64_t ta = st[1], tb = st[2];
                if (!wire_of.count(ta)) { ok = false; break; }
                int wa = wire_of[ta], wb = 0;
                uint64_t tv = 0;
                if (op == 2) tv = CELL_FULL ^ ta;
                else {
                    if (!wire_of.count(tb)) { ok = false; break; }
                    wb = wire_of[tb];
                    tv = (op == 0) ? (ta & tb) : (ta | tb);
                }
                int nw_idx = 12 + (int)gs.size();
                gs.push_back({op, wa, wb});
                wire_of[tv] = nw_idx;
                if (tv == target) ow = nw_idx;
            }
            if (ok && ow >= 0) {
                WitResult c = prune_ckt(gs, ow);
                if (eval_ckt(c.gates, c.out_wire) == target && count_nots(c.gates) <= max_not && c.k <= k) {
                    out_wit = c;
                    return true;
                }
            }
        }
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "Usage: %s <T_u64> [k_ub_hint] [time_budget_sec] [max_not]\n", argv[0]);
        return 2;
    }
    uint64_t T = std::strtoull(argv[1], nullptr, 10);
    int k_hint = (argc >= 3) ? std::atoi(argv[2]) : 16;
    double time_budget = (argc >= 4) ? std::atof(argv[3]) : 25.0;
    int raw_max_not = (argc >= 5) ? std::atoi(argv[4]) : 0;
    int max_not = (raw_max_not <= 0 || raw_max_not >= 99) ? 99 : raw_max_not;
    auto t_start = Clock::now();
    auto elapsed = [&]() { return std::chrono::duration<double>(Clock::now() - t_start).count(); };

    // checkNodeS in foud6split_head now supports K <= 30 (with lane lb <= 31 and <= 19 + K)
    int target_K = std::min(std::max(k_hint - 1, 12), 18);

    std::vector<uint64_t> masks_by_sz[13];
    for (int rm = 1; rm < 64; ++rm) {
        int r = __builtin_popcount(rm);
        if (r < 3) continue;
        for (int cm = 1; cm < 64; ++cm) {
            int c = __builtin_popcount(cm);
            if (c < 3) continue;
            uint64_t M = rect_mask(rm, cm);
            uint64_t tM = T & M;
            if (tM == 0 || tM == M) continue;
            masks_by_sz[r + c].push_back(M);
        }
    }

    std::vector<SubNode> nodes;
    std::unordered_map<uint64_t, int> best_node_for_am_M; // key = (M << 12) | am -> node id
    auto key_of = [](uint64_t M, int am) -> uint64_t { return (M << 12) | (uint64_t)am; };

    auto prove_am_bottom_up = [&](int am, int max_s, int goal_K, double deadline, uint64_t inside_M = CELL_FULL) {
        for (int s = 6; s <= max_s; ++s) {
            if (elapsed() > deadline) break;
            uint64_t base_budget = (s <= 6) ? 1500 : (s == 7) ? 2500 : (s == 8) ? 4500 :
                                   (s == 9) ? 8000 : (s == 10) ? 16000 : 25000;
            for (uint64_t M : masks_by_sz[s]) {
                if (elapsed() > deadline) break;
                if ((M & inside_M) != M) continue;
                // If am < 4095, skip submatrices unaffected by dropped wires
                if (am != 4095) {
                    bool affected = false;
                    for (int w = 0; w < 12; ++w) {
                        if (!((am >> w) & 1)) {
                            uint64_t wy = INP_ALL[w] & M;
                            if (wy != 0 && wy != M) { affected = true; break; }
                        }
                    }
                    if (!affected) continue;
                }
                // Find existing best K for this M under any superset am' of am
                int existing_K = 0;
                for (int id = 0; id < (int)nodes.size(); ++id) {
                    if (nodes[id].M == M && (am & nodes[id].am) == am && nodes[id].K > existing_K)
                        existing_K = nodes[id].K;
                }

                std::vector<int> cands;
                int max_child_lb = 0;
                for (int id = 0; id < (int)nodes.size(); ++id) {
                    if ((am & nodes[id].am) != am) continue;
                    if ((nodes[id].M & M) == nodes[id].M && nodes[id].M != M) {
                        cands.push_back(id);
                        int lb = nodes[id].K + 1;
                        if (lb > max_child_lb) max_child_lb = lb;
                    }
                }
                std::sort(cands.begin(), cands.end(), [&](int a, int b) {
                    int ea = (nodes[a].K + 1) + count_const_wires(nodes[a].M, am);
                    int eb = (nodes[b].K + 1) + count_const_wires(nodes[b].M, am);
                    if (ea != eb) return ea > eb;
                    if (nodes[a].K != nodes[b].K) return nodes[a].K > nodes[b].K;
                    return nodes[a].nodes_used < nodes[b].nodes_used;
                });

                int K_start = std::max(existing_K + 1, std::max(4, max_child_lb));
                if (K_start > goal_K) continue;

                int best_K = existing_K;
                std::vector<std::pair<int, int>> best_lanes;
                uint64_t best_nodes = 0;
                for (int K = K_start; K <= goal_K; ++K) {
                    bool proved = false;
                    uint64_t cur_best = UINT64_MAX;
                    std::vector<int> try_L = cands.empty() ? std::vector<int>{0} :
                        (s <= 7 ? std::vector<int>{1, 4} : std::vector<int>{1, 4, 8, 12});
                    for (int L : try_L) {
                        int lim = std::min((int)cands.size(), L);
                        std::vector<std::pair<uint64_t, int>> lspecs;
                        std::vector<std::pair<int, int>> lids;
                        for (int i = 0; i < lim; ++i) {
                            int cid = cands[i];
                            int lb = nodes[cid].K + 1;
                            if (lb > 13 + K) continue;
                            lspecs.push_back({nodes[cid].M, lb});
                            lids.push_back({cid, lb});
                        }
                        uint64_t used = 0; bool ab = false;
                        uint64_t cap = (L == try_L.back()) ? base_budget : (L <= 1 ? 150ULL : L <= 4 ? 600ULL : 2000ULL);
                        uint64_t nb = std::min(base_budget, cap);
                        if (proved && cur_best <= nb) nb = cur_best - 1;
                        if (nb == 0) break;
                        if (check_subrefute(T, M, am, K, lspecs, nb, used, ab)) {
                            if (!proved || used < cur_best) {
                                best_K = K; best_lanes = lids; best_nodes = used;
                                cur_best = used; proved = true;
                            }
                            if (cur_best <= 100) break;
                        }
                        if (!ab && !proved) break;
                    }
                    if (!proved) break;
                }
                if (best_K > existing_K && best_K >= 4) {
                    int nid = (int)nodes.size();
                    nodes.push_back({M, am, best_K, false, -1, -1, -1, best_lanes, best_nodes});
                    best_node_for_am_M[key_of(M, am)] = nid;
                }
            }
        }
    };

    // Helper: lift a 5x6/6x5 submatrix M from K-1 to K under am via 1-wire rootFree_split
    // (first running a fast sub-DAG bottom-up inside M with am2 = am ^ (1<<w)!)
    auto try_lift_s11 = [&](int am, int K_want, double deadline, int max_lifts) {
        int lifted = 0;
        for (uint64_t M : masks_by_sz[11]) {
            if (lifted >= max_lifts || elapsed() > deadline) break;
            // Check if M already has >= K_want under am
            bool already = false;
            for (int id = 0; id < (int)nodes.size(); ++id) {
                if (nodes[id].M == M && (am & nodes[id].am) == am && nodes[id].K >= K_want) { already = true; break; }
            }
            if (already) { ++lifted; continue; }

            // Try splitting M on an active wire w whose 5x5 complement M' ⊂ M has K >= K_want - 1
            for (int w = 0; w < 12 && elapsed() < deadline; ++w) {
                if (!((am >> w) & 1)) continue;
                uint64_t wy = INP_ALL[w] & M;
                if (wy == 0 || wy == M) continue;
                int lane_cid = -1;
                for (int id = 0; id < (int)nodes.size(); ++id) {
                    if ((am & nodes[id].am) != am) continue;
                    if ((nodes[id].M & M) != nodes[id].M || nodes[id].M == M) continue;
                    if (nodes[id].K < K_want - 1) continue;
                    uint64_t cwy = INP_ALL[w] & nodes[id].M;
                    if (cwy == 0 || cwy == nodes[id].M) {
                        if (lane_cid == -1 || nodes[id].nodes_used < nodes[lane_cid].nodes_used) lane_cid = id;
                    }
                }
                if (lane_cid == -1) continue;

                int am2 = am ^ (1 << w);
                prove_am_bottom_up(am2, 11, K_want, deadline, M);
                // Check if M now has >= K_want under am2
                int drop_id = -1;
                for (int id = 0; id < (int)nodes.size(); ++id) {
                    if (nodes[id].M == M && (am2 & nodes[id].am) == am2 && nodes[id].K >= K_want) {
                        if (drop_id == -1 || nodes[id].nodes_used < nodes[drop_id].nodes_used) drop_id = id;
                    }
                }
                if (drop_id != -1) {
                    int split_id = (int)nodes.size();
                    nodes.push_back({M, am, K_want, true, w, lane_cid, drop_id, {}, 0});
                    best_node_for_am_M[key_of(M, am)] = split_id;
                    ++lifted;
                    std::fprintf(stderr, "[foud6split] LIFTED s=11 M=%llu am=%d -> K=%d via w=%d (%.2fs)\n",
                                 (unsigned long long)M, am, K_want, w, elapsed());
                    break;
                }
            }
        }
        return lifted;
    };

    // 1. Bottom-up for am = 4095, s = 6..11 (takes ~1-3s!)
    prove_am_bottom_up(4095, 11, target_K, time_budget * 0.45);
    int max_s11_K = 0;
    for (const auto& nd : nodes) if (nd.K > max_s11_K) max_s11_K = nd.K;
    std::fprintf(stderr, "[foud6split] am=4095 s<=11 done: nodes=%zu max_K=%d (%.2fs)\n",
                 nodes.size(), max_s11_K, elapsed());

    // Lift up to 3 s=11 submatrices to target_K - 1 (e.g. K=12 for target_K=13)!
    if (max_s11_K < target_K - 1) {
        try_lift_s11(4095, max_s11_K + 1, time_budget * 0.60, 3);
    }

    // 2. Try rootFree_split cascade for K = max_s11_K + 1 down to 11 (or up to target_K)!
    // Specifically try K from max_s11_K + 1 (and if that works, try +2!)
    std::vector<SplitStep> best_cascade;
    int proved_K = 0;

    // Check if any s<=11 node ALREADY proves target_K directly
    for (int id = 0; id < (int)nodes.size(); ++id) {
        if (nodes[id].am == 4095 && nodes[id].K > proved_K) {
            proved_K = nodes[id].K;
            best_cascade = {{4095, -1, {{id, nodes[id].K + 1}}, 0}};
        }
    }

    auto build_am_lanes = [&](int cur_am, int K_lim, int max_L,
                              std::vector<std::pair<uint64_t, int>>& lspecs,
                              std::vector<std::pair<int, int>>& lids) {
        std::vector<int> cands;
        std::unordered_map<uint64_t, int> best_by_M;
        for (int id = 0; id < (int)nodes.size(); ++id) {
            if ((cur_am & nodes[id].am) != cur_am) continue;
            if (nodes[id].M == CELL_FULL) continue;
            auto it = best_by_M.find(nodes[id].M);
            if (it == best_by_M.end() || nodes[id].K > nodes[it->second].K ||
                (nodes[id].K == nodes[it->second].K && nodes[id].nodes_used < nodes[it->second].nodes_used)) {
                best_by_M[nodes[id].M] = id;
            }
        }
        for (auto& kv : best_by_M) cands.push_back(kv.second);
        std::sort(cands.begin(), cands.end(), [&](int a, int b) {
            int ea = (nodes[a].K + 1) + 2 * count_const_wires(nodes[a].M, cur_am);
            int eb = (nodes[b].K + 1) + 2 * count_const_wires(nodes[b].M, cur_am);
            if (ea != eb) return ea > eb;
            if (nodes[a].K != nodes[b].K) return nodes[a].K > nodes[b].K;
            return nodes[a].nodes_used < nodes[b].nodes_used;
        });
        lspecs.clear(); lids.clear();
        for (int cid : cands) {
            if ((int)lspecs.size() >= max_L) break;
            int lb = nodes[cid].K + 1;
            if (lb > 31 || lb > 19 + K_lim) continue;
            lspecs.push_back({nodes[cid].M, lb});
            lids.push_back({cid, lb});
        }
    };

    for (int try_K = proved_K + 1; try_K <= target_K && elapsed() < time_budget * 0.72; ++try_K) {
        std::vector<SplitStep> cascade;
        int cur_am = 4095;
        bool ok_cascade = false;
        for (int depth = 0; depth < 8 && elapsed() < time_budget * 0.72; ++depth) {
            // 1) 0-node leaf if ANY submatrix M under cur_am ALREADY has K >= try_K!
            int leaf_id = -1;
            for (int id = 0; id < (int)nodes.size(); ++id) {
                if ((cur_am & nodes[id].am) != cur_am) continue;
                if (nodes[id].K >= try_K) {
                    if (leaf_id == -1 || nodes[id].nodes_used < nodes[leaf_id].nodes_used) leaf_id = id;
                }
            }
            if (leaf_id != -1) {
                cascade.push_back({cur_am, -1, {{leaf_id, nodes[leaf_id].K + 1}}, 0});
                ok_cascade = true;
                break;
            }

            // 1b) Multi-lane bounded-search leaf on (CELL_FULL, cur_am) once wires are reduced!
            if (depth >= 1) {
                uint64_t leaf_cap = (depth == 1) ? 1500ULL : (depth == 2) ? 5000ULL : 14000ULL;
                for (int Ltry : {8, 16}) {
                    std::vector<std::pair<uint64_t, int>> lspecs;
                    std::vector<std::pair<int, int>> lids;
                    build_am_lanes(cur_am, try_K, Ltry, lspecs, lids);
                    if (lspecs.empty()) break;
                    uint64_t used = 0; bool ab = false;
                    if (check_rootfree(T, CELL_FULL, cur_am, -1, try_K, lspecs, leaf_cap, used, ab)) {
                        cascade.push_back({cur_am, -1, lids, used});
                        ok_cascade = true;
                        break;
                    }
                    if (!ab) break;
                }
                if (ok_cascade) break;
            }

            // 2) Try 0-node 1-lane wire split (submatrix where w is constant and K >= try_K - 1)
            int best_w = -1, best_lid = -1;
            uint64_t best_ln = UINT64_MAX;
            auto scan_zero_split = [&]() {
                for (int w = 0; w < 12; ++w) {
                    if (!((cur_am >> w) & 1)) continue;
                    for (int id = 0; id < (int)nodes.size(); ++id) {
                        if ((cur_am & nodes[id].am) != cur_am) continue;
                        if (nodes[id].K < try_K - 1) continue;
                        uint64_t wy = INP_ALL[w] & nodes[id].M;
                        if (wy == 0 || wy == nodes[id].M) {
                            if (nodes[id].nodes_used < best_ln) {
                                best_ln = nodes[id].nodes_used;
                                best_w = w;
                                best_lid = id;
                            }
                        }
                    }
                }
            };
            scan_zero_split();
            if (best_w == -1 && try_lift_s11(cur_am, try_K - 1, time_budget * 0.72, 2) > 0) {
                scan_zero_split();
            }
            if (best_w != -1) {
                cascade.push_back({cur_am, best_w, {{best_lid, nodes[best_lid].K + 1}}, 0});
                cur_am ^= (1 << best_w);
                prove_am_bottom_up(cur_am, 11, try_K, time_budget * 0.72);
                continue;
            }

            // 2b) Multi-lane bounded-search wire split pRF(CELL_FULL, cur_am, [INP_ALL[w]])!
            std::vector<std::pair<uint64_t, int>> lspecs;
            std::vector<std::pair<int, int>> lids;
            build_am_lanes(cur_am, try_K, 14, lspecs, lids);
            int mw = -1;
            uint64_t m_used = UINT64_MAX;
            uint64_t step_cap = 5000ULL;
            for (int w = 0; w < 12 && elapsed() < time_budget * 0.72; ++w) {
                if (!((cur_am >> w) & 1)) continue;
                uint64_t used = 0; bool ab = false;
                uint64_t cap = (mw == -1) ? step_cap : std::min(step_cap, m_used - 1);
                if (cap == 0) break;
                if (check_rootfree(T, CELL_FULL, cur_am, w, try_K, lspecs, cap, used, ab)) {
                    mw = w; m_used = used;
                    if (used <= 50) break;
                }
            }
            if (mw == -1) break;

            cascade.push_back({cur_am, mw, lids, m_used});
            cur_am ^= (1 << mw);
            prove_am_bottom_up(cur_am, 11, try_K, time_budget * 0.72);
        }

        if (ok_cascade) {
            std::fprintf(stderr, "[foud6split] CASCADE PROVED K=%d in %zu steps! (%.2fs)\n",
                         try_K, cascade.size(), elapsed());
            proved_K = try_K;
            best_cascade = std::move(cascade);
        } else {
            std::fprintf(stderr, "[foud6split] cascade K=%d stopped at depth=%zu (%.2fs)\n",
                         try_K, cascade.size(), elapsed());
            break;
        }
    }

    if (proved_K < 4 || best_cascade.empty()) {
        std::printf("{\"ok\":false,\"err\":\"no_cascade\",\"proved_K\":%d}\n", proved_K);
        return 1;
    }

    // 3. Find witness for want_k = proved_K + 1: exact noptF first (with top-32 am=4095 lanes), then 4-thread CGP!
    int want_k = proved_K + 1;
    WitResult wit;
    {
        std::vector<int> all_ids;
        for (int i = 0; i < (int)nodes.size(); ++i)
            if (nodes[i].am == 4095 && nodes[i].M != CELL_FULL) all_ids.push_back(i);
        std::sort(all_ids.begin(), all_ids.end(), [&](int a, int b) {
            if (nodes[a].K != nodes[b].K) return nodes[a].K > nodes[b].K;
            return __builtin_popcountll(nodes[a].M) > __builtin_popcountll(nodes[b].M);
        });
        std::vector<std::pair<uint64_t, int>> wlanes;
        for (int id : all_ids) {
            if ((int)wlanes.size() >= 32) break;
            wlanes.push_back({nodes[id].M, nodes[id].K + 1});
        }
        double nopt_t = std::min(6.0, std::max(2.0, (time_budget - elapsed()) * 0.45));
        std::fprintf(stderr, "[foud6split] exact witness k=%d (max_not=%d, %zu lanes, %.1fs)...\n",
                     want_k, max_not, wlanes.size(), nopt_t);
        if (extract_witness_nopt(T, want_k, wlanes, max_not, nopt_t, wit)) {
            std::fprintf(stderr, "[foud6split] EXACT witness k=%d (nots=%d)!\n", wit.k, count_nots(wit.gates));
        }
    }
    if (wit.k > want_k) {
        double rem = std::max(1.0, time_budget - elapsed());
        std::fprintf(stderr, "[foud6split] CGP witness k=%d (max_not=%d, rem=%.2fs)...\n", want_k, max_not, rem);
        wit = find_witness_cgp(T, want_k, want_k, std::min(rem, 12.0), max_not);
    }
    if (wit.k > want_k) {
        std::printf("{\"ok\":false,\"err\":\"no_wit\",\"wit_k\":%d,\"proved_K\":%d}\n", wit.k, proved_K);
        return 1;
    }

    // Collect minimal reachable DAG from best_cascade
    std::vector<int> used_flag(nodes.size(), 0);
    std::vector<int> topo;
    auto dfs = [&](auto&& self, int u) -> void {
        if (used_flag[u]) return;
        used_flag[u] = 1;
        if (nodes[u].is_split) {
            self(self, nodes[u].split_lane_id);
            self(self, nodes[u].split_drop_id);
        } else {
            for (auto& lp : nodes[u].lanes) self(self, lp.first);
        }
        topo.push_back(u);
    };
    for (const auto& st : best_cascade) {
        for (const auto& lp : st.lanes) dfs(dfs, lp.first);
    }

    std::vector<int> remap(nodes.size(), -1);
    for (int i = 0; i < (int)topo.size(); ++i) remap[topo[i]] = i;

    uint64_t total_nodes = 0;
    for (int u : topo) total_nodes += nodes[u].nodes_used;
    for (const auto& st : best_cascade) total_nodes += st.nodes_used;

    std::printf("{\"ok\":true,\"k\":%d,\"K\":%d,\"dag_len\":%zu,\"cascade_len\":%zu,\"search_nodes\":%llu,\"out_wire\":%d,\"gates\":[",
                wit.k, proved_K, topo.size(), best_cascade.size(), (unsigned long long)total_nodes, wit.out_wire);
    for (size_t i = 0; i < wit.gates.size(); ++i) {
        if (i) std::printf(",");
        std::printf("[%d,%d,%d]", wit.gates[i].op, wit.gates[i].a, wit.gates[i].b);
    }
    std::printf("],\"dag\":[");
    for (size_t i = 0; i < topo.size(); ++i) {
        if (i) std::printf(",");
        const auto& nd = nodes[topo[i]];
        if (nd.is_split) {
            std::printf("{\"M\":%llu,\"am\":%d,\"K\":%d,\"nodes\":0,\"is_split\":true,\"split_w\":%d,\"split_lane_id\":%d,\"split_drop_id\":%d,\"lanes\":[]}",
                        (unsigned long long)nd.M, nd.am, nd.K, nd.split_w, remap[nd.split_lane_id], remap[nd.split_drop_id]);
        } else {
            std::printf("{\"M\":%llu,\"am\":%d,\"K\":%d,\"nodes\":%llu,\"is_split\":false,\"lanes\":[",
                        (unsigned long long)nd.M, nd.am, nd.K, (unsigned long long)nd.nodes_used);
            for (size_t j = 0; j < nd.lanes.size(); ++j) {
                if (j) std::printf(",");
                std::printf("[%d,%d]", remap[nd.lanes[j].first], nd.lanes[j].second);
            }
            std::printf("]}");
        }
    }
    std::printf("],\"cascade\":[");
    for (size_t i = 0; i < best_cascade.size(); ++i) {
        if (i) std::printf(",");
        const auto& st = best_cascade[i];
        std::printf("{\"am\":%d,\"w\":%d,\"nodes\":%llu,\"lanes\":[",
                    st.am, st.w, (unsigned long long)st.nodes_used);
        for (size_t j = 0; j < st.lanes.size(); ++j) {
            if (j) std::printf(",");
            std::printf("[%d,%d]", remap[st.lanes[j].first], st.lanes[j].second);
        }
        std::printf("]}");
    }
    std::printf("]}\n");
    return 0;
}
