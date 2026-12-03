// foud6.cpp — Rectangular-submatrix bitLane DAG solver for 6x6 (<= max_not NOTs)
// Exact bit-for-bit mirror of foud6_head.lean (noptF / SubRefute / checkNode).
// Usage: ./foud6 <T_u64> [k_ub_hint] [time_budget_sec] [max_not]
//   max_not: max NOT gates in witness (default 1; 0 or >=99 = unlimited).
// Outputs JSON to stdout with witness + minimal ancestor DAG of submatrices.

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

using Clock = std::chrono::steady_clock;

static constexpr uint64_t CELL_FULL = (1ULL << 36) - 1;
static constexpr uint64_t INP_ALL[12] = {
    63ULL,          4032ULL,        258048ULL,      16515072ULL,
    1056964608ULL,  67645734912ULL, 1090785345ULL,  2181570690ULL,
    4363141380ULL,  8726282760ULL,  17452565520ULL, 34905131040ULL
};

// 384-bit bitset for pairs (up to 18*18 = 324 pairs in 6x6)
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

// Packed 6-bit lanes: up to 32 lanes (4 words x 8 lanes x 6 bits = 48 bits/word)
// No carries between words because each word uses only bits [0..47].
struct Lanes {
    uint64_t p[4] = {0, 0, 0, 0};
    inline void clear() { p[0]=p[1]=p[2]=p[3]=0; }
    inline void setLane(int l, uint64_t v) {
        p[l >> 3] |= (v << ((l & 7) * 6));
    }
    inline Lanes operator|(const Lanes& o) const {
        return {{p[0]|o.p[0], p[1]|o.p[1], p[2]|o.p[2], p[3]|o.p[3]}};
    }
    inline Lanes operator&(const Lanes& o) const {
        return {{p[0]&o.p[0], p[1]&o.p[1], p[2]&o.p[2], p[3]&o.p[3]}};
    }
    inline Lanes operator+(const Lanes& o) const {
        return {{p[0]+o.p[0], p[1]+o.p[1], p[2]+o.p[2], p[3]+o.p[3]}};
    }
    inline Lanes operator-(const Lanes& o) const {
        return {{p[0]-o.p[0], p[1]-o.p[1], p[2]-o.p[2], p[3]-o.p[3]}};
    }
    inline bool hasGuard(const Lanes& g) const {
        return ((p[0]&g.p[0]) == g.p[0]) &
               ((p[1]&g.p[1]) == g.p[1]) &
               ((p[2]&g.p[2]) == g.p[2]) &
               ((p[3]&g.p[3]) == g.p[3]);
    }
};

struct W {
    uint64_t tt;
    B384 lo, hi, s0, s1;
    Lanes a, b, c;
};

// ---------------- Fast CGP witness finder (<= 1 NOT, fan-in 2, 6x6) ----------------
struct Gate {
    int op; // 0=AND, 1=OR, 2=NOT
    int a, b;
};

struct WitResult {
    int k = 99;
    std::vector<Gate> gates;
    int out_wire = 0;
};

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

static WitResult find_witness_cgp(uint64_t T, int max_k, int stop_at, double tlim, int max_not = 1) {
    WitResult best;
    auto t0 = Clock::now();
    std::mt19937_64 rng((uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count() ^
                        (T * 0x9e3779b97f4a7c15ULL));
    int best_sz = max_k + 1;
    auto elapsed = [&]() { return std::chrono::duration<double>(Clock::now() - t0).count(); };
    bool unlimited = (max_not >= 99);

    for (int trial = 0; elapsed() < tlim; ++trial) {
        if (stop_at > 0 && best_sz <= stop_at) break;
        int cur_max = std::min(max_k, best_sz - 1);
        if (cur_max < 1) break;
        int L = cur_max + 10;

        // Cycle NOT budgets so 1-NOT/2-NOT solutions are found fast without losing unlimited coverage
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
                if (op_r == 0) {
                    gs[i] = {2, (int)(rng() % lim), 0};
                } else {
                    int a = (int)(rng() % lim), b = (int)(rng() % lim);
                    if (a == b) b = (a + 1) % lim;
                    gs[i] = {op_r & 1, a, b};
                }
            }
        } else {
            int n_nots = 0;
            if (trial_max_not == 1) {
                n_nots = (trial % 5 != 0) ? 1 : 0;
            } else {
                int r = trial % 6;
                n_nots = (r == 0) ? 0 : (r == 1) ? 1 : trial_max_not;
            }
            int span = std::min(L, cur_max + 3);
            if (n_nots > span) n_nots = span;
            for (int k = 0; k < n_nots; ++k) {
                int p = (int)(rng() % span);
                while (is_not[p]) p = (p + 1) % span;
                is_not[p] = 1;
            }
            for (int i = 0; i < L; ++i) {
                int lim = 12 + i;
                if (is_not[i]) {
                    gs[i] = {2, (int)(rng() % lim), 0};
                } else {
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
            if ((step & 2047) == 0 && elapsed() >= tlim) break;
            if (bd == 0) {
                std::vector<Gate> raw_g(gs.begin(), gs.begin() + (bnode - 12 + 1));
                int ow = bnode;
                if (nnot) { raw_g.push_back({2, bnode, 0}); ow = 12 + (int)raw_g.size() - 1; }
                WitResult c = prune_ckt(raw_g, ow);
                if (eval_ckt(c.gates, c.out_wire) == T && count_nots(c.gates) <= max_not && c.k < best_sz) {
                    best_sz = c.k;
                    best = c;
                }
                break;
            }
            int idx = (int)(rng() % L);
            Gate old = gs[idx];
            int idx2 = -1;
            Gate old2 = {0, 0, 0};
            int lim = 12 + idx;
            if (free_ops) {
                if (gs[idx].op == 2) {
                    if (rng() & 1) {
                        gs[idx].a = (int)(rng() % lim);
                    } else {
                        gs[idx].op = (int)(rng() & 1);
                        gs[idx].b = (int)(rng() % lim);
                        if (gs[idx].a == gs[idx].b) gs[idx].b = (gs[idx].a + 1) % lim;
                    }
                } else {
                    int r = (int)(rng() % 10);
                    if (r == 0) {
                        gs[idx].op = 2;
                        gs[idx].b = 0;
                    } else if (r <= 3) {
                        gs[idx].op ^= 1;
                    } else if (r <= 6) {
                        gs[idx].a = (int)(rng() % lim);
                    } else {
                        gs[idx].b = (int)(rng() % lim);
                    }
                    if (gs[idx].op != 2 && gs[idx].a == gs[idx].b) gs[idx].b = (gs[idx].a + 1) % lim;
                }
            } else if (is_not[idx]) {
                if (trial_max_not >= 2 && (rng() % 8 == 0)) {
                    int j = (int)(rng() % L);
                    if (!is_not[j]) {
                        idx2 = j;
                        old2 = gs[j];
                        is_not[idx] = 0;
                        is_not[j] = 1;
                        gs[idx].op = (int)(rng() & 1);
                        gs[idx].b = (int)(rng() % lim);
                        if (gs[idx].a == gs[idx].b) gs[idx].b = (gs[idx].a + 1) % lim;
                        gs[j] = {2, (int)(rng() % (12 + j)), 0};
                    } else {
                        gs[idx].a = (int)(rng() % lim);
                    }
                } else {
                    gs[idx].a = (int)(rng() % lim);
                }
            } else {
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
            } else {
                gs[idx] = old;
                if (idx2 >= 0) {
                    gs[idx2] = old2;
                    is_not[idx] = 1;
                    is_not[idx2] = 0;
                }
                ++stag;
            }
        }
    }
    return best;
}

// ---------------- Exact foudress noptF / okRoot engine ----------------
struct NoptCtx {
    uint64_t cell, target, ngoal;
    B384 m60;
    Lanes guard;
    uint64_t nodes = 0;
    uint64_t max_nodes = 50000;
    bool aborted = false;
    bool record_wit = false;
    std::vector<uint64_t>* kid_costs = nullptr;   // per-kid search cost of the top-level call (Lean kidsL order)
    int depth = 0;
    std::vector<std::array<uint64_t, 3>> wit_steps; // (op, tt_a, tt_b) in reverse order

    static inline bool porOk(uint64_t ls, uint64_t a, uint64_t b, uint64_t s) {
        return ls == 0 || ls == a || ls == b || ls < s;
    }
    static inline bool porOk1(uint64_t ls, uint64_t a, uint64_t s) {
        return ls == 0 || ls == a || ls < s;
    }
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
        bool r_same = (r1 == r0);
        bool s_same = (s1 == sA);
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
            if (nots_left > 0 && ws[0].tt == ngoal) {
                if (record_wit) wit_steps.push_back({2, ws[0].tt, 0});
                return true;
            }
            return false;
        }
        if (n == 2) {
            if ((ws[0].tt & ws[1].tt) == target) {
                if (record_wit) wit_steps.push_back({0, ws[0].tt, ws[1].tt});
                return true;
            }
            if ((ws[0].tt | ws[1].tt) == target) {
                if (record_wit) wit_steps.push_back({1, ws[0].tt, ws[1].tt});
                return true;
            }
            return false;
        }
        return false;
    }

    inline bool reach2W(const W* ws, int n, int nots_left) {
        if (n == 1) return reach1W(ws, n, nots_left);
        if (n == 2) {
            uint64_t a = ws[0].tt, b = ws[1].tt;
            uint64_t ab = a & b, aob = a | b;
            if (a == target || b == target) return true;
            if (ab == target) { if (record_wit) wit_steps.push_back({0, a, b}); return true; }
            if (aob == target) { if (record_wit) wit_steps.push_back({1, a, b}); return true; }
            if (nots_left > 0) {
                if (ab == ngoal) {
                    if (record_wit) { wit_steps.push_back({2, ab, 0}); wit_steps.push_back({0, a, b}); }
                    return true;
                }
                if (aob == ngoal) {
                    if (record_wit) { wit_steps.push_back({2, aob, 0}); wit_steps.push_back({1, a, b}); }
                    return true;
                }
                uint64_t na = cell ^ a, nb = cell ^ b;
                if ((na & b) == target) {
                    if (record_wit) { wit_steps.push_back({0, na, b}); wit_steps.push_back({2, a, 0}); }
                    return true;
                }
                if ((na | b) == target) {
                    if (record_wit) { wit_steps.push_back({1, na, b}); wit_steps.push_back({2, a, 0}); }
                    return true;
                }
                if ((a & nb) == target) {
                    if (record_wit) { wit_steps.push_back({0, a, nb}); wit_steps.push_back({2, b, 0}); }
                    return true;
                }
                if ((a | nb) == target) {
                    if (record_wit) { wit_steps.push_back({1, a, nb}); wit_steps.push_back({2, b, 0}); }
                    return true;
                }
            }
            return false;
        }
        if (n == 3) {
            uint64_t a = ws[0].tt, b = ws[1].tt, c = ws[2].tt;
            uint64_t ab = a & b, aob = a | b;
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

    inline bool callChk(bool chkT, bool chkS, int next_k, uint64_t ls, const Lanes& pz,
                        const W* c, int cn, int nots_left) {
        if (kid_costs && depth == 1) {
            std::vector<uint64_t>* kc = kid_costs; kid_costs = nullptr;
            if (chkT && ncuts(false, c, cn) != m60) { kid_costs = kc; return false; }
            if (!chkT && chkS && !disjPair(c, cn)) { kid_costs = kc; return false; }
            const uint64_t before = nodes;
            const bool r = noptF(next_k, ls, pz, c, cn, nots_left);
            kc->push_back(nodes - before); kid_costs = kc;
            return r;
        }
        if (chkT) {
            if (ncuts(false, c, cn) != m60) return false;
            return noptF(next_k, ls, pz, c, cn, nots_left);
        }
        if (chkS) {
            if (!disjPair(c, cn)) return false;
            return noptF(next_k, ls, pz, c, cn, nots_left);
        }
        return noptF(next_k, ls, pz, c, cn, nots_left);
    }

    bool noptF(int k, uint64_t ls, const Lanes& pz, const W* ws, int sz, int nots_left = 99) {
        struct Depth { int& d; explicit Depth(int& x) : d(x) { ++d; } ~Depth() { --d; } } depth_guard(depth);
        if (aborted) return false;
        if (++nodes > max_nodes) { aborted = true; return false; }
        if (k == 0) return isGoalW(ws, sz);
        if (k == 1) return reach1W(ws, sz, nots_left);
        if (k == 2) return reach2W(ws, sz, nots_left);

        // stepF with nk = k - 1, maxNext = k
        if (isGoalW(ws, sz)) return true;
        int nk = k - 1;
        int maxNext = k;
        bool d = (sz != maxNext + 1);
        if (!d) {
            if (ncuts(false, ws, sz) != m60) return false;
        }

        // Precompute suffix ncuts(d, ws[i..sz-1])
        B384 suf[20];
        suf[sz].clear();
        for (int i = sz - 1; i >= 0; --i) suf[i] = suf[i + 1] | wsep(d, ws[i]);

        W buf[20];
        // bOuter + bInner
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

                    auto hit = [&]() {
                        if (record_wit) wit_steps.push_back({(uint64_t)(isOr ? 1 : 0), a.tt, b.tt});
                        return true;
                    };

                    // 1) drop a, b -> nw :: r
                    if (sz - 1 <= maxNext && baseZ == m60) {
                        buf[2] = nw;
                        if (callChk(false, d && (sz == maxNext), nk, tt, pz0, buf + 2, 1 + rlen, nots_left)) return hit();
                        if (aborted) return false;
                    }
                    // 2) keep a -> nw :: a :: r
                    if (sz <= maxNext) {
                        Lanes pza = pz0 - a.c;
                        if (pza.hasGuard(guard) && (baseZ | sa) == m60) {
                            buf[1] = nw; buf[2] = a;
                            if (callChk(d && (sz == maxNext), d && (sz + 1 == maxNext), nk, tt, pza, buf + 1, 2 + rlen, nots_left)) return hit();
                            if (aborted) return false;
                        }
                    }
                    // 3) keep b -> nw :: b :: r
                    if (sz <= maxNext) {
                        Lanes pzb = pz0 - b.c;
                        if (pzb.hasGuard(guard) && (baseZ | sb) == m60) {
                            buf[1] = nw; buf[2] = b;
                            if (callChk(d && (sz == maxNext), d && (sz + 1 == maxNext), nk, tt, pzb, buf + 1, 2 + rlen, nots_left)) return hit();
                            if (aborted) return false;
                        }
                    }
                    // 4) keep a, b -> nw :: a :: b :: r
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

        // uAux (only when d == true and nots_left > 0)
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
                        nw.tt = tt;
                        nw.lo = m60 ^ a.lo;
                        nw.hi = m60 ^ a.hi;
                        nw.s0 = a.hi & a.s1;
                        nw.s1 = a.s1;
                        nw.a = a.b; nw.b = a.a; nw.c = a.c;
                        B384 baseZ = (preCut | postCut) | nw.s1; // d is true here

                        int rlen = 0;
                        for (int t = 0; t < sz; ++t) if (t != i) buf[2 + rlen++] = ws[t];

                        auto hit = [&]() {
                            if (record_wit) wit_steps.push_back({2, a.tt, 0});
                            return true;
                        };

                        // 1) drop a -> nw :: r
                        if (sz <= maxNext && baseZ == m60) {
                            buf[1] = nw;
                            if (callChk(sz == maxNext, sz + 1 == maxNext, nk, tt, pz0, buf + 1, 1 + rlen, nots_left - 1)) return hit();
                            if (aborted) return false;
                        }
                        // 2) keep a -> nw :: a :: r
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
    int K = 0; // proved SubRefute M K (so lb = K + 1)
    std::vector<std::pair<int, int>> lanes; // (child_node_idx, lb = child.K + 1)
    uint64_t nodes_used = 0;
};

static uint64_t rect_mask(int rm, int cm) {
    uint64_t m = 0;
    for (int r = 0; r < 6; ++r) {
        if (!((rm >> r) & 1)) continue;
        for (int c = 0; c < 6; ++c) {
            if ((cm >> c) & 1) m |= (1ULL << (6 * r + c));
        }
    }
    return m;
}

// Check if SubRefute M K holds with given lanes within max_nodes.
// Returns true if REFUTED (noptF == false on all okRoots), false if feasible or aborted.
static bool check_subrefute(uint64_t T, uint64_t M, int K,
                            const std::vector<std::pair<uint64_t, int>>& lane_specs,
                            uint64_t max_nodes, uint64_t& out_nodes, bool& out_aborted,
                            std::vector<uint64_t>* root_costs = nullptr,
                            int kids_root = -1, std::vector<uint64_t>* kid_costs = nullptr) {
    uint64_t target = T & M;
    if (target == 0 || target == M) return false;
    uint64_t ngoal = M ^ target;

    // Build pairs
    std::vector<std::pair<int, int>> pairs;
    int pos[36], neg[36], np = 0, nn = 0;
    for (int b = 0; b < 36; ++b) {
        if (!((M >> b) & 1)) continue;
        if ((target >> b) & 1) pos[np++] = b; else neg[nn++] = b;
    }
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
        if (v < 0) return false; // shouldn't happen if lb <= 20 + K
        binit.setLane(l, (uint64_t)v);
    }

    // Build deduped inpw
    std::vector<uint64_t> raw;
    for (int i = 0; i < 12; ++i) {
        uint64_t y = INP_ALL[i] & M;
        if (y == 0 || y == M) continue;
        if (std::find(raw.begin(), raw.end(), y) == raw.end()) raw.push_back(y);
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
    ctx.cell = M;
    ctx.target = target;
    ctx.ngoal = ngoal;
    ctx.m60 = m60;
    ctx.guard = guard;
    ctx.max_nodes = max_nodes;

    // Enumerate all non-empty sublists of inpw with size <= K+1
    int total_masks = 1 << nw;
    W root_ws[16];
    int root_idx = -1;
    for (int mask = 1; mask < total_masks; ++mask) {
        int cnt = __builtin_popcount(mask);
        if (cnt > K + 1) continue;
        Lanes sumc;
        int idx = 0;
        for (int i = 0; i < nw; ++i) {
            if ((mask >> i) & 1) {
                root_ws[idx++] = inpw[i];
                sumc = sumc + inpw[i].c;
            }
        }
        Lanes pz = binit - sumc;
        if (!pz.hasGuard(guard)) continue;
        bool d_root = (cnt != K + 1);
        if (ctx.ncuts(d_root, root_ws, cnt) != m60) continue;
        if (cnt == K && !ctx.disjPair(root_ws, cnt)) continue;

        const uint64_t before = ctx.nodes;
        ctx.kid_costs = (++root_idx == kids_root) ? kid_costs : nullptr;
        const bool feasible = ctx.noptF(K, 0, pz, root_ws, cnt);
        ctx.kid_costs = nullptr;
        if (root_costs) root_costs->push_back(ctx.nodes - before);   // per-root cost, Lean root order (sublists)
        if (feasible) {
            out_nodes = ctx.nodes;
            out_aborted = false;
            return false; // feasible!
        }
        if (ctx.aborted) {
            out_nodes = ctx.nodes;
            out_aborted = true;
            return false;
        }
    }
    out_nodes = ctx.nodes;
    out_aborted = false;
    return true;
}

// Exact <= max_not NOT witness extraction using noptF + proved submatrix lanes!
static bool extract_witness_nopt(uint64_t T, int k,
                                 const std::vector<std::pair<uint64_t, int>>& lane_specs,
                                 uint64_t max_nodes, int max_not, WitResult& out_wit) {
    uint64_t M = CELL_FULL;
    uint64_t target = T & M;
    if (target == 0 || target == M) return false;
    uint64_t ngoal = M ^ target;

    std::vector<std::pair<int, int>> pairs;
    int pos[36], neg[36], np = 0, nn = 0;
    for (int b = 0; b < 36; ++b) {
        if ((target >> b) & 1) pos[np++] = b; else neg[nn++] = b;
    }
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
    ctx.cell = M;
    ctx.target = target;
    ctx.ngoal = ngoal;
    ctx.m60 = m60;
    ctx.guard = guard;
    ctx.max_nodes = max_nodes;
    ctx.record_wit = true;

    // Order root masks by popcount descending (larger roots = fewer gates needed? or ascending!)
    std::vector<int> masks;
    masks.reserve(4096);
    for (int mask = 1; mask < (1 << 12); ++mask) {
        if (__builtin_popcount(mask) <= k + 1) masks.push_back(mask);
    }
    std::sort(masks.begin(), masks.end(), [](int a, int b) {
        return __builtin_popcount(a) > __builtin_popcount(b);
    });

    W root_ws[16];
    for (int mask : masks) {
        int cnt = __builtin_popcount(mask);
        Lanes sumc;
        int idx = 0;
        for (int i = 0; i < 12; ++i) {
            if ((mask >> i) & 1) {
                root_ws[idx++] = inpw[i];
                sumc = sumc + inpw[i].c;
            }
        }
        Lanes pz = binit - sumc;
        if (!pz.hasGuard(guard)) continue;
        bool d_root = (cnt != k + 1);
        if (ctx.ncuts(d_root, root_ws, cnt) != m60) continue;
        if (cnt == k && !ctx.disjPair(root_ws, cnt)) continue;

        ctx.wit_steps.clear();
        if (ctx.noptF(k, 0, pz, root_ws, cnt, max_not)) {
            // Reconstruct circuit from wit_steps (stored in reverse)
            std::unordered_map<uint64_t, int> wire_of;
            for (int i = 0; i < 12; ++i) wire_of[INP_ALL[i]] = i;
            std::vector<Gate> gs;
            std::reverse(ctx.wit_steps.begin(), ctx.wit_steps.end());
            int ow = -1;
            if (wire_of.count(target)) ow = wire_of[target];
            bool ok = true;
            for (auto& st : ctx.wit_steps) {
                int op = (int)st[0];
                uint64_t ta = st[1], tb = st[2];
                if (!wire_of.count(ta)) { ok = false; break; }
                int wa = wire_of[ta], wb = 0;
                uint64_t tv = 0;
                if (op == 2) {
                    tv = CELL_FULL ^ ta;
                } else {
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
        if (ctx.aborted) return false;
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
    int raw_max_not = (argc >= 5) ? std::atoi(argv[4]) : 1;
    int max_not = (raw_max_not <= 0 || raw_max_not >= 99) ? 99 : raw_max_not;
    auto t_start = Clock::now();

    // 1. Run bottom-up DAG FIRST (no wasted CGP before knowing exact lower bound!)
    WitResult wit;
    // FOUD6_LB=L: lower-bound-only mode (wave e20cca7e43, "L <= C.size"): prove size <= L-1 impossible, no witness.
    const char* lb_env = std::getenv("FOUD6_LB"); const int lb_only = lb_env ? std::atoi(lb_env) : 0;
    int target_K = lb_only > 0 ? lb_only - 1 : std::min(std::max(k_hint - 1, 12), 16);
    std::fprintf(stderr, "[foud6] starting DAG up to K=%d (budget=%.1fs)\n", target_K, time_budget);

    // 2. Enumerate rectangular submatrices grouped by s = |rm| + |cm| (6..12)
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

    // Store proved SubNodes
    std::vector<SubNode> nodes;
    std::unordered_map<uint64_t, int> mask_to_id;
    int win_id = -1;

    // Bottom-up DP: s = 6 (3x3) .. 12 (6x6)
    for (int s = 6; s <= 12 && win_id == -1; ++s) {
        double el = std::chrono::duration<double>(Clock::now() - t_start).count();
        if (el > time_budget) break;

        // Balanced per-node budget: fast in Lean while strong enough for K=12..13
        uint64_t base_budget = (s <= 6) ? 3000 : (s == 7) ? 4000 : (s == 8) ? 6000 :
                               (s == 9) ? 15000 : (s == 10) ? 40000 : (s == 11) ? 90000 : 400000;

        for (uint64_t M : masks_by_sz[s]) {
            if (std::chrono::duration<double>(Clock::now() - t_start).count() > time_budget) break;

            // Gather all proved proper submatrices M' ⊂ M
            std::vector<int> cands;
            int max_child_lb = 0;
            for (int id = 0; id < (int)nodes.size(); ++id) {
                if ((nodes[id].M & M) == nodes[id].M && nodes[id].M != M) {
                    cands.push_back(id);
                    int lb = nodes[id].K + 1;
                    if (lb > max_child_lb) max_child_lb = lb;
                }
            }
            // Sort candidates by lb descending, then fewer search nodes ascending
            std::sort(cands.begin(), cands.end(), [&](int a, int b) {
                if (nodes[a].K != nodes[b].K) return nodes[a].K > nodes[b].K;
                if (__builtin_popcountll(nodes[a].M) != __builtin_popcountll(nodes[b].M))
                    return __builtin_popcountll(nodes[a].M) > __builtin_popcountll(nodes[b].M);
                return nodes[a].nodes_used < nodes[b].nodes_used;
            });

            // Determine starting K to test
            int K_start = (s == 6) ? 4 : std::max(4, max_child_lb);
            if (K_start > target_K) K_start = target_K;

            int best_K = 0;
            std::vector<std::pair<int, int>> best_lanes;
            uint64_t best_nodes = 0;

            for (int K = K_start; K <= target_K; ++K) {
                // Match foudress lane caps: 0 for 3x3, <=4 for 3x4, <=16 for 4x4, <=32 for >=4x5
                std::vector<int> try_L;
                if (cands.empty()) {
                    try_L.push_back(0);
                } else {
                    try_L.push_back(1);
                    if ((int)cands.size() >= 2) try_L.push_back(std::min((int)cands.size(), 4));
                    if (s >= 8 && (int)cands.size() > 4) try_L.push_back(std::min((int)cands.size(), 16));
                    if (s >= 9 && (int)cands.size() > 16) try_L.push_back(std::min((int)cands.size(), 32));
                }

                bool proved = false;
                uint64_t cur_best_used = UINT64_MAX;
                for (int L : try_L) {
                    std::vector<std::pair<uint64_t, int>> lspecs;
                    std::vector<std::pair<int, int>> lids;
                    for (int i = 0; i < L; ++i) {
                        int cid = cands[i];
                        int lb = nodes[cid].K + 1;
                        if (lb > 20 + K) continue;
                        lspecs.push_back({nodes[cid].M, lb});
                        lids.push_back({cid, lb});
                    }
                    uint64_t used = 0;
                    bool ab = false;
                    uint64_t cap = (L == try_L.back()) ? base_budget :
                                   (L <= 1) ? 150ULL : (L <= 4) ? 450ULL : 1200ULL;
                    uint64_t nb = std::min<uint64_t>(base_budget, cap);
                    if (proved && cur_best_used <= nb) nb = cur_best_used - 1;
                    if (nb == 0) break;
                    if (check_subrefute(T, M, K, lspecs, nb, used, ab)) {
                        if (!proved || used < cur_best_used) {
                            best_K = K;
                            best_lanes = lids;
                            best_nodes = used;
                            cur_best_used = used;
                            proved = true;
                        }
                        if (cur_best_used <= 120) break;
                    }
                    if (M == CELL_FULL) {
                        std::fprintf(stderr, "[foud6] CELL_FULL K=%d L=%d ab=%d nodes=%llu\n",
                                     K, L, (int)ab, (unsigned long long)used);
                    }
                    if (!ab && !proved) {
                        break;
                    }
                }
                if (!proved) break;
                if (best_K >= target_K) break;
            }

            // Keep node if it improves over max_child_lb (or if s==6 and best_K>=4, or if M==CELL_FULL)
            if (best_K >= 4 && (best_K >= max_child_lb || M == CELL_FULL)) {
                int nid = (int)nodes.size();
                nodes.push_back({M, best_K, best_lanes, best_nodes});
                mask_to_id[M] = nid;
                if (best_K >= target_K) {
                    // Check if we already proved CELL_FULL, or wrap M into CELL_FULL with 1 lane!
                    if (M == CELL_FULL) {
                        win_id = nid;
                        break;
                    } else {
                        // Try proving CELL_FULL directly with 1 lane [(M, target_K + 1)]? Wait:
                        // SubRefute M target_K => lb = target_K + 1!
                        // With 1 lane (M, target_K + 1) and K = target_K:
                        // binit = 32 + target_K - (target_K + 1) = 31 -> (binit & 32) == 0 -> ZERO roots pass okRoot!!
                        // Instant 0-node proof of CELL_FULL!
                        std::vector<std::pair<uint64_t, int>> lspecs = {{M, best_K + 1}};
                        uint64_t used = 0; bool ab = false;
                        if (check_subrefute(T, CELL_FULL, target_K, lspecs, 1000, used, ab)) {
                            int fid = (int)nodes.size();
                            nodes.push_back({CELL_FULL, target_K, {{nid, best_K + 1}}, used});
                            win_id = fid;
                            break;
                        }
                    }
                }
            }
        }
        int best_so_far = 0;
        for (const auto& nd : nodes) if (nd.K > best_so_far) best_so_far = nd.K;
        std::fprintf(stderr, "[foud6] s=%d done: nodes=%zu max_K=%d (need %d) %.2fs\n",
                     s, nodes.size(), best_so_far, target_K,
                     std::chrono::duration<double>(Clock::now() - t_start).count());
    }

    if (lb_only > 0 && win_id != -1) { wit.k = target_K + 1; wit.gates.clear(); wit.out_wire = 0; }
    // 3. Extract exact <=1 NOT witness for k = best_K + 1 using noptF + proved lanes!
    if (lb_only <= 0 && !nodes.empty()) {
        int best_id = -1;
        for (int i = 0; i < (int)nodes.size(); ++i) {
            if (best_id == -1 || nodes[i].K > nodes[best_id].K ||
                (nodes[i].K == nodes[best_id].K && nodes[i].M == CELL_FULL)) {
                best_id = i;
            }
        }
        int best_K = nodes[best_id].K;
        int want_k = best_K + 1;

        // Build top-32 lanes from proved nodes for ultra-fast exact witness extraction
        std::vector<int> all_ids(nodes.size());
        for (size_t i = 0; i < nodes.size(); ++i) all_ids[i] = (int)i;
        std::sort(all_ids.begin(), all_ids.end(), [&](int a, int b) {
            if (nodes[a].K != nodes[b].K) return nodes[a].K > nodes[b].K;
            return __builtin_popcountll(nodes[a].M) > __builtin_popcountll(nodes[b].M);
        });
        std::vector<std::pair<uint64_t, int>> wlanes;
        for (int id : all_ids) {
            if ((int)wlanes.size() >= 32) break;
            if (nodes[id].M == CELL_FULL) continue;
            wlanes.push_back({nodes[id].M, nodes[id].K + 1});
        }

        double t_w0 = std::chrono::duration<double>(Clock::now() - t_start).count();
        std::fprintf(stderr, "[foud6] extracting exact <=%d-NOT witness for k=%d with %zu lanes...\n",
                     max_not, want_k, wlanes.size());
        bool got_wit = false;
        std::vector<int> not_passes;
        if (max_not <= 1) {
            not_passes = {max_not};
        } else if (max_not == 2) {
            not_passes = {1, 2};
        } else {
            not_passes = {1, 2, max_not};
        }
        for (size_t pi = 0; pi < not_passes.size(); ++pi) {
            if (std::chrono::duration<double>(Clock::now() - t_start).count() > time_budget - 1.0) break;
            uint64_t p_nodes = (pi == 0) ? 400000ULL : 250000ULL;
            if (extract_witness_nopt(T, want_k, wlanes, p_nodes, not_passes[pi], wit)) {
                got_wit = true;
                break;
            }
        }
        if (got_wit) {
            double t_w1 = std::chrono::duration<double>(Clock::now() - t_start).count();
            std::fprintf(stderr, "[foud6] EXACT witness k=%d (nots=%d) extracted in %.2fs!\n",
                         wit.k, count_nots(wit.gates), t_w1 - t_w0);
        } else {
            // Fallback to CGP if noptF extraction hit budget
            double rem = time_budget - std::chrono::duration<double>(Clock::now() - t_start).count();
            if (rem > 0.5) {
                std::fprintf(stderr, "[foud6] fallback CGP (max_not=%d) for k=%d (rem=%.2fs)\n", max_not, want_k, rem);
                wit = find_witness_cgp(T, want_k, want_k, std::min(rem, 12.0), max_not);
            }
        }

        if (wit.k <= want_k) {
            target_K = wit.k - 1;
            // Find a node with K == target_K (prefer CELL_FULL)
            int use_id = -1;
            for (int i = 0; i < (int)nodes.size(); ++i) {
                if (nodes[i].K >= target_K) {
                    if (use_id == -1 || nodes[i].M == CELL_FULL ||
                        (nodes[use_id].M != CELL_FULL && nodes[i].nodes_used < nodes[use_id].nodes_used)) {
                        use_id = i;
                    }
                }
            }
            if (use_id != -1) {
                if (nodes[use_id].M == CELL_FULL && nodes[use_id].K == target_K) {
                    win_id = use_id;
                } else {
                    std::vector<std::pair<uint64_t, int>> lspecs = {{nodes[use_id].M, nodes[use_id].K + 1}};
                    uint64_t used = 0; bool ab = false;
                    if (check_subrefute(T, CELL_FULL, target_K, lspecs, 2000, used, ab)) {
                        int fid = (int)nodes.size();
                        nodes.push_back({CELL_FULL, target_K, {{use_id, nodes[use_id].K + 1}}, used});
                        win_id = fid;
                    }
                }
            }
        }
    }

    if (win_id == -1 || wit.k == 99) {
        int best_K = 0;
        for (const auto& nd : nodes) if (nd.K > best_K) best_K = nd.K;
        std::printf("{\"ok\":false,\"err\":\"no_refute\",\"wit_k\":%d,\"best_K\":%d}\n", wit.k, best_K);
        return 1;
    }

    // Extract minimal reachable DAG from win_id in topological order
    std::vector<int> used_flag(nodes.size(), 0);
    std::vector<int> topo;
    auto dfs = [&](auto&& self, int u) -> void {
        if (used_flag[u]) return;
        used_flag[u] = 1;
        for (auto& lp : nodes[u].lanes) self(self, lp.first);
        topo.push_back(u);
    };
    dfs(dfs, win_id);

    std::vector<int> remap(nodes.size(), -1);
    for (int i = 0; i < (int)topo.size(); ++i) remap[topo[i]] = i;

    uint64_t total_lean_nodes = 0;
    for (int u : topo) total_lean_nodes += nodes[u].nodes_used;

    // Emit JSON
    std::printf("{\"ok\":true,\"k\":%d,\"K\":%d,\"dag_len\":%zu,\"search_nodes\":%llu,\"out_wire\":%d,\"gates\":[",
                wit.k, target_K, topo.size(), (unsigned long long)total_lean_nodes, wit.out_wire);
    for (size_t i = 0; i < wit.gates.size(); ++i) {
        if (i) std::printf(",");
        std::printf("[%d,%d,%d]", wit.gates[i].op, wit.gates[i].a, wit.gates[i].b);
    }
    std::printf("],\"dag\":[");
    for (size_t i = 0; i < topo.size(); ++i) {
        if (i) std::printf(",");
        const auto& nd = nodes[topo[i]];
        std::printf("{\"M\":%llu,\"K\":%d,\"nodes\":%llu,\"lanes\":[",
                    (unsigned long long)nd.M, nd.K, (unsigned long long)nd.nodes_used);
        for (size_t j = 0; j < nd.lanes.size(); ++j) {
            if (j) std::printf(",");
            std::printf("[%d,%d]", remap[nd.lanes[j].first], nd.lanes[j].second);
        }
        std::printf("]");
        if (lb_only > 0) {   // per-root search costs (lower-bound mode only): lets the emitter split heavy kernel checks
            std::vector<std::pair<uint64_t, int>> lspecs;
            for (auto& lp : nd.lanes) lspecs.push_back({nodes[lp.first].M, lp.second});
            std::vector<uint64_t> rc; uint64_t used = 0; bool ab = false;
            check_subrefute(T, nd.M, nd.K, lspecs, UINT64_MAX, used, ab, &rc);
            std::printf(",\"roots\":[");
            for (size_t j = 0; j < rc.size(); ++j) std::printf(j ? ",%llu" : "%llu", (unsigned long long)rc[j]);
            std::printf("],\"kids\":[");   // per-kid costs of roots costing > FOUD6_KIDS (default 1000) search nodes
            const char* ke = std::getenv("FOUD6_KIDS"); const uint64_t kmin = ke ? std::strtoull(ke, nullptr, 10) : 1000;
            bool first = true;
            for (size_t j = 0; j < rc.size(); ++j) {
                if (rc[j] <= kmin || nd.K < 3) continue;
                std::vector<uint64_t> kc; uint64_t u2 = 0; bool ab2 = false; std::vector<uint64_t> rc2;
                check_subrefute(T, nd.M, nd.K, lspecs, UINT64_MAX, u2, ab2, &rc2, (int)j, &kc);
                std::printf(first ? "[%zu,[" : ",[%zu,[", j); first = false;
                for (size_t q = 0; q < kc.size(); ++q) std::printf(q ? ",%llu" : "%llu", (unsigned long long)kc[q]);
                std::printf("]]");
            }
            std::printf("]");
        }
        std::printf("}");
    }
    std::printf("]}\n");
    return 0;
}
