// foud6nb.cpp — Exact <= 1 NOT (noptNB) rectangular-submatrix + root-splitting solver for 6x6
// Exact bit-for-bit mirror of foud6nb_head.lean (noptNB / stepNB1 / stepMono / uAux0 / prove_submatASNB / prove_rootFreeExactNB).
// Usage: ./foud6nb <T_u64> [k_ub_hint] [time_budget_sec]
// Outputs JSON to stdout with witness + DAG of SubRefuteFromNB nodes + optional root-split lemmas.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <mutex>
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

static WitResult find_witness_cgp1_single(uint64_t T, int max_k, int stop_at, double tlim,
                                          uint64_t seed_salt, std::atomic<bool>& done_flag) {
    WitResult best;
    auto t0 = Clock::now();
    std::mt19937_64 rng((uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count() ^
                        (T * 0x9e3779b97f4a7c15ULL) ^ (seed_salt * 0xbf58476d1ce4e5b9ULL));
    int best_sz = max_k + 1;
    auto elapsed = [&]() { return std::chrono::duration<double>(Clock::now() - t0).count(); };

    for (int trial = 0; !done_flag.load(std::memory_order_relaxed) && elapsed() < tlim; ++trial) {
        if (stop_at > 0 && best_sz <= stop_at) break;
        int cur_max = std::min(max_k, best_sz - 1);
        if (cur_max < 1) break;
        int L = cur_max + ((trial & 1) ? 10 : 5);
        std::vector<Gate> gs(L);
        std::vector<uint8_t> is_not(L, 0);
        int n_nots = (trial % 5 != 0) ? 1 : 0;
        int span = std::min(L, cur_max + 3);
        if (n_nots > 0) is_not[rng() % span] = 1;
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
                if (nots_seen == 0) {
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
                if (eval_ckt(c.gates, c.out_wire) == T && count_nots(c.gates) <= 1 && c.k < best_sz) {
                    best_sz = c.k;
                    best = c;
                    if (stop_at > 0 && best_sz <= stop_at) done_flag.store(true, std::memory_order_relaxed);
                }
                break;
            }
            int idx = (int)(rng() % L);
            Gate old = gs[idx];
            int lim = 12 + idx;
            if (is_not[idx]) {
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
            if (nd <= bd) {
                if (nd < bd) stag = 0; else ++stag;
                bd = nd; bnode = nb; nnot = nn;
            } else {
                gs[idx] = old;
                ++stag;
            }
        }
    }
    return best;
}

static WitResult find_witness_cgp1(uint64_t T, int max_k, int stop_at, double tlim) {
    int nthr = 4;
    std::atomic<bool> done_flag{false};
    std::vector<WitResult> res(nthr);
    std::vector<std::thread> ts;
    for (int t = 0; t < nthr; ++t) {
        ts.emplace_back([&, t]() {
            res[t] = find_witness_cgp1_single(T, max_k, stop_at, tlim, (uint64_t)(t + 1), done_flag);
        });
    }
    for (auto& th : ts) th.join();
    WitResult best;
    for (auto& r : res) if (r.k < best.k) best = r;
    return best;
}

// ---------------- Exact noptNB engine (bit-for-bit mirror of foud6nb_head.lean) ----------------
struct NoptNBCtx {
    uint64_t cell, target, ngoal;
    B384 m60;
    Lanes guard;
    uint64_t nodes = 0;
    uint64_t max_nodes = 50000;
    bool aborted = false;
    bool record_wit = false;
    std::vector<std::array<uint64_t, 3>> wit_steps;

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

    inline bool reach1W(bool nb, const W* ws, int n) {
        if (n == 1) {
            if (ws[0].tt == target) return true;
            if (nb && ws[0].tt == ngoal) {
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

    inline bool reach2W(bool nb, const W* ws, int n) {
        if (n == 1) return reach1W(nb, ws, n);
        if (n == 2) {
            uint64_t a = ws[0].tt, b = ws[1].tt;
            uint64_t ab = a & b, aob = a | b;
            if (a == target || b == target) return true;
            if (ab == target) { if (record_wit) wit_steps.push_back({0, a, b}); return true; }
            if (aob == target) { if (record_wit) wit_steps.push_back({1, a, b}); return true; }
            if (nb) {
                if (ab == ngoal) {
                    if (record_wit) { wit_steps.push_back({2, ab, 0}); wit_steps.push_back({0, a, b}); }
                    return true;
                }
                if (aob == ngoal) {
                    if (record_wit) { wit_steps.push_back({2, aob, 0}); wit_steps.push_back({1, a, b}); }
                    return true;
                }
                uint64_t na = cell ^ a, nbw = cell ^ b;
                if ((na & b) == target) {
                    if (record_wit) { wit_steps.push_back({0, na, b}); wit_steps.push_back({2, a, 0}); }
                    return true;
                }
                if ((na | b) == target) {
                    if (record_wit) { wit_steps.push_back({1, na, b}); wit_steps.push_back({2, a, 0}); }
                    return true;
                }
                if ((a & nbw) == target) {
                    if (record_wit) { wit_steps.push_back({0, a, nbw}); wit_steps.push_back({2, b, 0}); }
                    return true;
                }
                if ((a | nbw) == target) {
                    if (record_wit) { wit_steps.push_back({1, a, nbw}); wit_steps.push_back({2, b, 0}); }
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

    inline bool callChk(bool nb, bool chkT, bool chkS, int next_k, uint64_t ls, const Lanes& pz,
                        const W* c, int cn) {
        if (chkT) {
            if (ncuts(false, c, cn) != m60) return false;
            return noptNB(nb, next_k, ls, pz, c, cn);
        }
        if (chkS) {
            if (!disjPair(c, cn)) return false;
            return noptNB(nb, next_k, ls, pz, c, cn);
        }
        return noptNB(nb, next_k, ls, pz, c, cn);
    }

    bool noptNB(bool nb, int k, uint64_t ls, const Lanes& pz, const W* ws, int sz) {
        if (aborted) return false;
        if (++nodes > max_nodes) { aborted = true; return false; }
        if (k == 0) return isGoalW(ws, sz);
        if (k == 1) return reach1W(nb, ws, sz);
        if (k == 2) return reach2W(nb, ws, sz);

        if (isGoalW(ws, sz)) return true;
        int nk = k - 1;
        int maxNext = k;
        bool d = nb && (sz != maxNext + 1);
        if (nb && sz == maxNext + 1) {
            if (ncuts(false, ws, sz) != m60) return false;
        }

        // Precompute suffix cuts for bOuter (using d) and for uAux0 (using false = s0!)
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

                    auto hit = [&]() {
                        if (record_wit) wit_steps.push_back({(uint64_t)(isOr ? 1 : 0), a.tt, b.tt});
                        return true;
                    };

                    if (sz - 1 <= maxNext && baseZ == m60) {
                        buf[2] = nw;
                        if (callChk(nb, false, d && (sz == maxNext), nk, tt, pz0, buf + 2, 1 + rlen)) return hit();
                        if (aborted) return false;
                    }
                    if (sz <= maxNext) {
                        Lanes pza = pz0 - a.c;
                        if (pza.hasGuard(guard) && (baseZ | sa) == m60) {
                            buf[1] = nw; buf[2] = a;
                            if (callChk(nb, d && (sz == maxNext), d && (sz + 1 == maxNext), nk, tt, pza, buf + 1, 2 + rlen)) return hit();
                            if (aborted) return false;
                        }
                    }
                    if (sz <= maxNext) {
                        Lanes pzb = pz0 - b.c;
                        if (pzb.hasGuard(guard) && (baseZ | sb) == m60) {
                            buf[1] = nw; buf[2] = b;
                            if (callChk(nb, d && (sz == maxNext), d && (sz + 1 == maxNext), nk, tt, pzb, buf + 1, 2 + rlen)) return hit();
                            if (aborted) return false;
                        }
                    }
                    if (sz + 1 <= maxNext) {
                        Lanes pzab = (pz0 - a.c) - b.c;
                        if (pzab.hasGuard(guard)) {
                            buf[0] = nw; buf[1] = a; buf[2] = b;
                            if (callChk(nb, d && (sz + 1 == maxNext), d && (sz + 2 == maxNext), nk, tt, pzab, buf, 3 + rlen)) return hit();
                            if (aborted) return false;
                        }
                    }
                }
                pmCut = pmCut | sb;
            }
            preCut = preCut | sa;
        }

        // uAux0: ONLY when nb == true AND sz != maxNext + 1 (i.e. d == true)
        // Transitions to nb = false (monotone!), so uses s0 separation!
        if (d) {
            B384 suf0[20];
            suf0[sz].clear();
            for (int i = sz - 1; i >= 0; --i) suf0[i] = suf0[i + 1] | ws[i].s0;

            B384 preCut0;
            for (int i = 0; i < sz; ++i) {
                const W& a = ws[i];
                const B384& postCut0 = suf0[i + 1];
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
                        B384 baseZ0 = (preCut0 | postCut0) | nw.s0;

                        int rlen = 0;
                        for (int t = 0; t < sz; ++t) if (t != i) buf[2 + rlen++] = ws[t];

                        auto hit = [&]() {
                            if (record_wit) wit_steps.push_back({2, a.tt, 0});
                            return true;
                        };

                        if (sz <= maxNext && baseZ0 == m60) {
                            buf[1] = nw;
                            if (noptNB(false, nk, tt, pz0, buf + 1, 1 + rlen)) return hit();
                            if (aborted) return false;
                        }
                        if (sz + 1 <= maxNext) {
                            Lanes pza = pz0 - a.c;
                            if (pza.hasGuard(guard) && (baseZ0 | a.s0) == m60) {
                                buf[0] = nw; buf[1] = a;
                                if (noptNB(false, nk, tt, pza, buf, 2 + rlen)) return hit();
                                if (aborted) return false;
                            }
                        }
                    }
                }
                preCut0 = preCut0 | a.s0;
            }
        }
        return false;
    }
};

struct SubNode {
    uint64_t M = 0;
    int am = 4095; // 12-bit mask of INP_ALL (4095 = INP_ALL)
    int K = 0;     // proved SubRefuteFromNB M (inpA am) K
    std::vector<std::pair<int, int>> lanes; // (child_node_idx, lb = child.K + 1)
    uint64_t nodes_used = 0;
};

struct RootNode {
    int am = 0; // 12-bit root mask
    int K = 0;
    std::vector<std::pair<int, int>> lanes;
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

static void build_inpw(uint64_t T, uint64_t M, int am,
                       const std::vector<std::pair<uint64_t, int>>& lane_specs,
                       B384& m60, std::vector<W>& inpw) {
    uint64_t target = T & M;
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
    m60.clear();
    for (int i = 0; i < npairs; ++i) m60.set(i);

    std::vector<uint64_t> raw;
    for (int i = 0; i < 12; ++i) {
        if (!((am >> i) & 1)) continue;
        uint64_t y = INP_ALL[i] & M;
        if (y == 0 || y == M) continue;
        if (std::find(raw.begin(), raw.end(), y) == raw.end()) raw.push_back(y);
    }
    int L = (int)lane_specs.size();
    inpw.assign(raw.size(), W{});
    for (size_t i = 0; i < raw.size(); ++i) {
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
}

// Check SubRefuteFromNB M (inpA am) K
static bool check_subrefute_nb(uint64_t T, uint64_t M, int am, int K,
                               const std::vector<std::pair<uint64_t, int>>& lane_specs,
                               uint64_t max_nodes, uint64_t& out_nodes, bool& out_aborted) {
    uint64_t target = T & M;
    if (target == 0 || target == M) return false;
    uint64_t ngoal = M ^ target;

    int L = (int)lane_specs.size();
    Lanes guard, binit;
    for (int l = 0; l < L; ++l) {
        guard.setLane(l, 32);
        int v = 32 + K - lane_specs[l].second;
        if (v < 0) return false;
        binit.setLane(l, (uint64_t)v);
    }

    B384 m60;
    std::vector<W> inpw;
    build_inpw(T, M, am, lane_specs, m60, inpw);
    int nw = (int)inpw.size();

    NoptNBCtx ctx;
    ctx.cell = M;
    ctx.target = target;
    ctx.ngoal = ngoal;
    ctx.m60 = m60;
    ctx.guard = guard;
    ctx.max_nodes = max_nodes;

    int total_masks = 1 << nw;
    W root_ws[16];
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

        if (ctx.noptNB(true, K, 0, pz, root_ws, cnt)) {
            out_nodes = ctx.nodes;
            out_aborted = false;
            return false;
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

// Check single exact root: RootFreeNB CELL_FULL (inpA am) K (inpA am)
static bool check_exact_root_nb(uint64_t T, int am, int K,
                                const std::vector<std::pair<uint64_t, int>>& lane_specs,
                                uint64_t max_nodes, uint64_t& out_nodes, bool& out_aborted) {
    uint64_t M = CELL_FULL;
    uint64_t target = T & M;
    uint64_t ngoal = M ^ target;

    int L = (int)lane_specs.size();
    Lanes guard, binit;
    for (int l = 0; l < L; ++l) {
        guard.setLane(l, 32);
        int v = 32 + K - lane_specs[l].second;
        if (v < 0) return false;
        binit.setLane(l, (uint64_t)v);
    }

    B384 m60;
    std::vector<W> inpw;
    build_inpw(T, M, am, lane_specs, m60, inpw);
    int cnt = (int)inpw.size();

    NoptNBCtx ctx;
    ctx.cell = M;
    ctx.target = target;
    ctx.ngoal = ngoal;
    ctx.m60 = m60;
    ctx.guard = guard;
    ctx.max_nodes = max_nodes;

    if (cnt == 0 || cnt > K + 1) { out_nodes = 0; out_aborted = false; return true; }
    Lanes sumc;
    for (int i = 0; i < cnt; ++i) sumc = sumc + inpw[i].c;
    Lanes pz = binit - sumc;
    if (!pz.hasGuard(guard)) { out_nodes = 0; out_aborted = false; return true; }
    bool d_root = (cnt != K + 1);
    if (ctx.ncuts(d_root, inpw.data(), cnt) != m60) { out_nodes = 0; out_aborted = false; return true; }
    if (cnt == K && !ctx.disjPair(inpw.data(), cnt)) { out_nodes = 0; out_aborted = false; return true; }

    if (ctx.noptNB(true, K, 0, pz, inpw.data(), cnt)) {
        out_nodes = ctx.nodes;
        out_aborted = false;
        return false;
    }
    if (ctx.aborted) {
        out_nodes = ctx.nodes;
        out_aborted = true;
        return false;
    }
    out_nodes = ctx.nodes;
    out_aborted = false;
    return true;
}

static bool extract_witness_nb(uint64_t T, int k,
                               const std::vector<std::pair<uint64_t, int>>& lane_specs,
                               uint64_t max_nodes, WitResult& out_wit) {
    uint64_t M = CELL_FULL;
    uint64_t target = T & M;
    uint64_t ngoal = M ^ target;

    int L = (int)lane_specs.size();
    Lanes guard, binit;
    for (int l = 0; l < L; ++l) {
        guard.setLane(l, 32);
        int v = 32 + k - lane_specs[l].second;
        if (v < 0) return false;
        binit.setLane(l, (uint64_t)v);
    }

    B384 m60;
    std::vector<W> inpw;
    build_inpw(T, M, 4095, lane_specs, m60, inpw);

    NoptNBCtx ctx;
    ctx.cell = M;
    ctx.target = target;
    ctx.ngoal = ngoal;
    ctx.m60 = m60;
    ctx.guard = guard;
    ctx.max_nodes = max_nodes;
    ctx.record_wit = true;

    std::vector<int> masks;
    for (int mask = 1; mask < (1 << 12); ++mask) {
        if (__builtin_popcount(mask) <= k + 1) masks.push_back(mask);
    }
    std::sort(masks.begin(), masks.end(), [](int a, int b) {
        return __builtin_popcount(a) > __builtin_popcount(b);
    });

    W root_ws[16];
    auto tw0 = Clock::now();
    for (int mask : masks) {
        if (std::chrono::duration<double>(Clock::now() - tw0).count() > 3.5) break;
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

        ctx.nodes = 0;
        ctx.aborted = false;
        ctx.max_nodes = 120000;
        ctx.wit_steps.clear();
        if (ctx.noptNB(true, k, 0, pz, root_ws, cnt)) {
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
                if (eval_ckt(c.gates, c.out_wire) == target && count_nots(c.gates) <= 1 && c.k <= k) {
                    out_wit = c;
                    return true;
                }
            }
        }
    }
    return false;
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

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "Usage: %s <T_u64> [k_ub_hint] [time_budget_sec]\n", argv[0]);
        return 2;
    }
    uint64_t T = std::strtoull(argv[1], nullptr, 10);
    int k_hint = (argc >= 3) ? std::atoi(argv[2]) : 16;
    double time_budget = (argc >= 4) ? std::atof(argv[3]) : 30.0;
    auto t_start = Clock::now();
    auto elapsed = [&]() { return std::chrono::duration<double>(Clock::now() - t_start).count(); };

    // checkNodeS supports K <= 18 (so k <= 19)
    int target_K = std::min(std::max(k_hint - 1, 12), 18);
    std::fprintf(stderr, "[foud6nb] T=%llu target_K=%d (hint=%d budget=%.1fs)\n",
                 (unsigned long long)T, target_K, k_hint, time_budget);

    // 1. Enumerate rectangular submatrices s = 6..12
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
    std::unordered_map<uint64_t, int> best_k_full; // M -> best K for am=4095
    int win_id = -1;

    // 2. Bottom-up DP for am = 4095 (INP_ALL)
    for (int s = 6; s <= 12 && win_id == -1; ++s) {
        if (elapsed() > time_budget * 0.40) break;
        uint64_t base_budget = (s <= 6) ? 1200 : (s == 7) ? 1800 : (s == 8) ? 3000 :
                               (s == 9) ? 5000 : (s == 10) ? 9000 : (s == 11) ? 15000 : 20000;

        for (uint64_t M : masks_by_sz[s]) {
            if (elapsed() > time_budget * 0.40) break;

            std::vector<int> cands;
            int max_child_lb = 0;
            for (int id = 0; id < (int)nodes.size(); ++id) {
                if (nodes[id].am != 4095) continue;
                if ((nodes[id].M & M) == nodes[id].M && nodes[id].M != M) {
                    cands.push_back(id);
                    int lb = nodes[id].K + 1;
                    if (lb > max_child_lb) max_child_lb = lb;
                }
            }
            std::sort(cands.begin(), cands.end(), [&](int a, int b) {
                int ea = (nodes[a].K + 1) + count_const_wires(nodes[a].M, 4095);
                int eb = (nodes[b].K + 1) + count_const_wires(nodes[b].M, 4095);
                if (ea != eb) return ea > eb;
                if (nodes[a].K != nodes[b].K) return nodes[a].K > nodes[b].K;
                return nodes[a].nodes_used < nodes[b].nodes_used;
            });

            int K_start = (s == 6) ? 4 : std::max(4, max_child_lb);
            if (K_start > target_K) K_start = target_K;

            int best_K = 0;
            std::vector<std::pair<int, int>> best_lanes;
            uint64_t best_nodes = 0;

            for (int K = K_start; K <= target_K; ++K) {
                std::vector<int> try_L;
                if (cands.empty()) {
                    try_L.push_back(0);
                } else {
                    try_L.push_back(1);
                    if ((int)cands.size() >= 2) try_L.push_back(std::min((int)cands.size(), 2));
                    if ((int)cands.size() >= 4) try_L.push_back(std::min((int)cands.size(), 4));
                    if (s >= 8 && (int)cands.size() > 4) try_L.push_back(std::min((int)cands.size(), 8));
                    if (s == 12 && (int)cands.size() > 8) try_L.push_back(std::min((int)cands.size(), 24));
                }

                bool proved = false;
                uint64_t cur_best_used = UINT64_MAX;
                for (int L : try_L) {
                    std::vector<std::pair<uint64_t, int>> lspecs;
                    std::vector<std::pair<int, int>> lids;
                    for (int i = 0; i < L; ++i) {
                        int cid = cands[i];
                        int lb = nodes[cid].K + 1;
                        if (lb > 13 + K) continue;
                        lspecs.push_back({nodes[cid].M, lb});
                        lids.push_back({cid, lb});
                    }
                    uint64_t used = 0;
                    bool ab = false;
                    uint64_t cap = (L == try_L.back()) ? base_budget :
                                   (L <= 1) ? 150ULL : (L <= 4) ? 500ULL : 1500ULL;
                    uint64_t nb = std::min<uint64_t>(base_budget, cap);
                    if (proved && cur_best_used <= nb) nb = cur_best_used - 1;
                    if (nb == 0) break;
                    if (check_subrefute_nb(T, M, 4095, K, lspecs, nb, used, ab)) {
                        if (!proved || used < cur_best_used) {
                            best_K = K;
                            best_lanes = lids;
                            best_nodes = used;
                            cur_best_used = used;
                            proved = true;
                        }
                        if (cur_best_used <= 120) break;
                    }
                    if (!ab && !proved) break;
                }
                if (!proved) break;
                if (best_K >= target_K) break;
            }

            if (best_K >= 4 && (best_K >= max_child_lb || M == CELL_FULL)) {
                int nid = (int)nodes.size();
                nodes.push_back({M, 4095, best_K, best_lanes, best_nodes});
                best_k_full[M] = best_K;
                if (best_K >= target_K) {
                    if (M == CELL_FULL) {
                        win_id = nid;
                        break;
                    } else if (best_K + 1 <= 13 + target_K) {
                        std::vector<std::pair<uint64_t, int>> lspecs = {{M, best_K + 1}};
                        uint64_t used = 0; bool ab = false;
                        if (check_subrefute_nb(T, CELL_FULL, 4095, target_K, lspecs, 1000, used, ab)) {
                            int fid = (int)nodes.size();
                            nodes.push_back({CELL_FULL, 4095, target_K, {{nid, best_K + 1}}, used});
                            win_id = fid;
                            break;
                        }
                    }
                }
            }
        }
        int best_so_far = 0;
        for (const auto& nd : nodes) if (nd.K > best_so_far) best_so_far = nd.K;
        std::fprintf(stderr, "[foud6nb] s=%d done: nodes=%zu max_K=%d (need %d) %.2fs\n",
                     s, nodes.size(), best_so_far, target_K, elapsed());
    }

    // 3. If CELL_FULL didn't reach target_K directly, build 11-input subset lanes (am11) + Root-Splitting!
    int best_K_all = 0;
    for (const auto& nd : nodes) if (nd.K > best_K_all) best_K_all = nd.K;

    std::vector<RootNode> root_split_nodes;
    int split_K = 0;

    if (win_id == -1 && !nodes.empty()) {
        // Build 11-input subset lanes for each single dropped wire w=0..11 on s=7..10 submatrices containing w
        bool am11_built[12] = {false};
        auto ensure_am11 = [&](int w) {
            if (am11_built[w]) return;
            am11_built[w] = true;
            int am11 = 4095 ^ (1 << w);
            int added = 0;
            for (int s = 7; s <= 10; ++s) {
                if (elapsed() > time_budget * 0.65) break;
                // Only test submatrices M that contain wire w AND already had strong INP_ALL K
                int max_k_s = 0;
                for (uint64_t M : masks_by_sz[s]) {
                    auto it = best_k_full.find(M);
                    if (it != best_k_full.end() && it->second > max_k_s) max_k_s = it->second;
                }
                int min_k_filter = std::max(4, max_k_s - 2);
                uint64_t s_budget = (s <= 7) ? 1500 : (s == 8) ? 2500 : (s == 9) ? 5000 : 10000;

                for (uint64_t M : masks_by_sz[s]) {
                    if (elapsed() > time_budget * 0.65) break;
                    uint64_t wy = INP_ALL[w] & M;
                    if (wy == 0 || wy == M) continue; // wire w not active in M
                    int base_k = best_k_full.count(M) ? best_k_full[M] : 4;
                    if (base_k < min_k_filter) continue;

                    std::vector<int> cands;
                    for (int id = 0; id < (int)nodes.size(); ++id) {
                        if (nodes[id].am != 4095 && nodes[id].am != am11) continue;
                        if ((nodes[id].M & M) == nodes[id].M && nodes[id].M != M) cands.push_back(id);
                    }
                    std::sort(cands.begin(), cands.end(), [&](int a, int b) {
                        int ea = (nodes[a].K + 1) + count_const_wires(nodes[a].M, am11);
                        int eb = (nodes[b].K + 1) + count_const_wires(nodes[b].M, am11);
                        if (ea != eb) return ea > eb;
                        return nodes[a].K > nodes[b].K;
                    });

                    int best_K = base_k;
                    std::vector<std::pair<int, int>> best_lanes;
                    uint64_t best_nodes = 0;
                    for (int K = base_k + 1; K <= std::min(target_K, base_k + 3); ++K) {
                        bool ok_k = false;
                        for (int tryL : {1, 4, 8}) {
                            int L = std::min((int)cands.size(), tryL);
                            std::vector<std::pair<uint64_t, int>> lspecs;
                            std::vector<std::pair<int, int>> lids;
                            for (int i = 0; i < L; ++i) {
                                int cid = cands[i];
                                int lb = nodes[cid].K + 1;
                                if (lb > 13 + K) continue;
                                lspecs.push_back({nodes[cid].M, lb});
                                lids.push_back({cid, lb});
                            }
                            uint64_t used = 0; bool ab = false;
                            uint64_t lb_bud = (tryL == 1) ? 400ULL : (tryL == 4) ? 2000ULL : s_budget;
                            if (check_subrefute_nb(T, M, am11, K, lspecs, std::min(lb_bud, s_budget), used, ab)) {
                                best_K = K; best_lanes = lids; best_nodes = used;
                                ok_k = true;
                                break;
                            }
                            if (!ab) break;
                        }
                        if (!ok_k) break;
                    }
                    if (best_K > base_k) {
                        nodes.push_back({M, am11, best_K, best_lanes, best_nodes});
                        ++added;
                    }
                }
            }
            if (added > 0) {
                std::fprintf(stderr, "[foud6nb] am11(w=%d,am=%d): +%d stronger submatrices (%.2fs)\n",
                             w, am11, added, elapsed());
            }
        };

        for (int try_K = best_K_all + 1; try_K <= target_K && elapsed() < time_budget * 0.80; ++try_K) {
            B384 m60_full;
            std::vector<W> inpw_full;
            build_inpw(T, CELL_FULL, 4095, {}, m60_full, inpw_full);
            NoptNBCtx tmp; tmp.m60 = m60_full;

            std::vector<int> valid_ams;
            W rws[16];
            for (int am = 1; am < 4096; ++am) {
                int cnt = __builtin_popcount(am);
                if (cnt > try_K + 1) continue;
                int idx = 0;
                for (int i = 0; i < 12; ++i) if ((am >> i) & 1) rws[idx++] = inpw_full[i];
                bool d_root = (cnt != try_K + 1);
                if (tmp.ncuts(d_root, rws, cnt) != m60_full) continue;
                if (cnt == try_K && !tmp.disjPair(rws, cnt)) continue;
                valid_ams.push_back(am);
            }
            // Check hardest (am=4095) FIRST so we fail fast if try_K is actually feasible!
            std::reverse(valid_ams.begin(), valid_ams.end());
            std::fprintf(stderr, "[foud6nb] root-split try_K=%d: %zu valid roots\n", try_K, valid_ams.size());

            std::vector<RootNode> cur_roots;
            std::vector<uint8_t> picked_lane(nodes.size(), 0);
            bool all_ok = true;
            uint64_t sum_nodes = 0;
            for (int am : valid_ams) {
                if (elapsed() > time_budget * 0.80) { all_ok = false; break; }
                // Lazily build am11 lanes for dropped wires in am if needed
                auto try_root_with_avail = [&](uint64_t budget_nodes, RootNode& out_rn) -> int {
                    // returns 1=refuted, 0=feasible, -1=aborted
                    if (picked_lane.size() < nodes.size()) picked_lane.resize(nodes.size(), 0);
                    std::vector<int> cands;
                    for (int id = 0; id < (int)nodes.size(); ++id) {
                        if (nodes[id].M == CELL_FULL) continue;
                        if ((am & nodes[id].am) != am) continue; // inpA am must be subset of inpA nodes[id].am
                        cands.push_back(id);
                    }
                    std::sort(cands.begin(), cands.end(), [&](int a, int b) {
                        int ea = (nodes[a].K + 1) + count_const_wires(nodes[a].M, am);
                        int eb = (nodes[b].K + 1) + count_const_wires(nodes[b].M, am);
                        if (ea != eb) return ea > eb;
                        if (picked_lane[a] != picked_lane[b]) return picked_lane[a] > picked_lane[b];
                        if (nodes[a].K != nodes[b].K) return nodes[a].K > nodes[b].K;
                        return nodes[a].nodes_used < nodes[b].nodes_used;
                    });

                    // Instant 0-node killer lane check!
                    if (!cands.empty()) {
                        int cid0 = cands[0];
                        int lb0 = nodes[cid0].K + 1;
                        if (lb0 <= 13 + try_K && lb0 + count_const_wires(nodes[cid0].M, am) > try_K) {
                            uint64_t used = 0; bool ab = false;
                            if (check_exact_root_nb(T, am, try_K, {{nodes[cid0].M, lb0}}, 100, used, ab)) {
                                out_rn = {am, try_K, {{cid0, lb0}}, used};
                                return 1;
                            }
                        }
                    }

                    std::vector<int> try_L = {1, 4, 8, 16, 32};
                    for (int L : try_L) {
                        int lim = std::min((int)cands.size(), L);
                        if (lim == 0) continue;
                        std::vector<std::pair<uint64_t, int>> lspecs;
                        std::vector<std::pair<int, int>> lids;
                        for (int i = 0; i < lim; ++i) {
                            int cid = cands[i];
                            int lb = nodes[cid].K + 1;
                            if (lb > 13 + try_K) continue;
                            lspecs.push_back({nodes[cid].M, lb});
                            lids.push_back({cid, lb});
                        }
                        uint64_t used = 0; bool ab = false;
                        uint64_t nb = (L == 1) ? 200ULL : (L == 4) ? 1000ULL : (L == 8) ? 3000ULL : (L == 16) ? 12000ULL : budget_nodes;
                        if (check_exact_root_nb(T, am, try_K, lspecs, nb, used, ab)) {
                            out_rn = {am, try_K, lids, used};
                            return 1;
                        }
                        if (!ab) return 0; // actually feasible!
                    }
                    return -1; // aborted
                };

                RootNode rn;
                uint64_t root_cap = (am == 4095) ? 20000ULL : 12000ULL;
                int st = try_root_with_avail(root_cap, rn);
                if (st == -1 && am != 4095) {
                    // Build am11 lanes for every wire dropped in am, then retry!
                    for (int w = 0; w < 12; ++w) {
                        if (!((am >> w) & 1)) ensure_am11(w);
                    }
                    st = try_root_with_avail(15000ULL, rn);
                }
                if (st == 1) {
                    if (picked_lane.size() < nodes.size()) picked_lane.resize(nodes.size(), 0);
                    for (auto& lp : rn.lanes) picked_lane[lp.first] = 1;
                    cur_roots.push_back(std::move(rn));
                    sum_nodes += cur_roots.back().nodes_used;
                } else {
                    std::fprintf(stderr, "[foud6nb]   root am=%d FAILED (st=%d)\n", am, st);
                    all_ok = false;
                    break;
                }
            }
            if (all_ok) {
                std::sort(cur_roots.begin(), cur_roots.end(), [](const RootNode& a, const RootNode& b) {
                    return a.am < b.am;
                });
                std::fprintf(stderr, "[foud6nb] root-split K=%d PROVED! roots=%zu total_nodes=%llu (%.2fs)\n",
                             try_K, cur_roots.size(), (unsigned long long)sum_nodes, elapsed());
                root_split_nodes = std::move(cur_roots);
                split_K = try_K;
                best_K_all = try_K;
            } else {
                break;
            }
        }
    }

    // 4. Witness extraction for want_k = best_K_all + 1
    WitResult wit;
    if (best_K_all >= 4) {
        int want_k = best_K_all + 1;
        std::vector<int> all_ids;
        for (int i = 0; i < (int)nodes.size(); ++i)
            if (nodes[i].M != CELL_FULL && nodes[i].am == 4095) all_ids.push_back(i);
        std::sort(all_ids.begin(), all_ids.end(), [&](int a, int b) {
            if (nodes[a].K != nodes[b].K) return nodes[a].K > nodes[b].K;
            return __builtin_popcountll(nodes[a].M) > __builtin_popcountll(nodes[b].M);
        });
        std::vector<std::pair<uint64_t, int>> wlanes;
        for (int id : all_ids) {
            if ((int)wlanes.size() >= 32) break;
            wlanes.push_back({nodes[id].M, nodes[id].K + 1});
        }

        double t_w0 = elapsed();
        std::fprintf(stderr, "[foud6nb] extracting <=1-NOT witness for k=%d with %zu lanes...\n",
                     want_k, wlanes.size());
        bool got = extract_witness_nb(T, want_k, wlanes, 1500000, wit);
        if (got) {
            std::fprintf(stderr, "[foud6nb] EXACT witness k=%d (nots=%d) in %.2fs!\n",
                         wit.k, count_nots(wit.gates), elapsed() - t_w0);
        } else {
            double rem = time_budget - elapsed();
            if (rem > 0.5) {
                std::fprintf(stderr, "[foud6nb] fallback CGP for k=%d (rem=%.2fs)\n", want_k, rem);
                wit = find_witness_cgp1(T, want_k, want_k, std::min(rem, 15.0));
            }
        }
    }

    if (wit.k == 99 || wit.k > best_K_all + 1) {
        std::printf("{\"ok\":false,\"err\":\"no_match\",\"wit_k\":%d,\"best_K\":%d}\n", wit.k, best_K_all);
        return 1;
    }

    int final_K = wit.k - 1;
    bool use_split = false;
    if (win_id != -1 && nodes[win_id].K == final_K) {
        use_split = false;
    } else if (split_K == final_K && !root_split_nodes.empty()) {
        use_split = true;
    } else {
        // Find a SubNode with K >= final_K
        int use_id = -1;
        for (int i = 0; i < (int)nodes.size(); ++i) {
            if (nodes[i].am == 4095 && nodes[i].K >= final_K) {
                if (use_id == -1 || nodes[i].M == CELL_FULL ||
                    (nodes[use_id].M != CELL_FULL && nodes[i].nodes_used < nodes[use_id].nodes_used))
                    use_id = i;
            }
        }
        if (use_id != -1) {
            if (nodes[use_id].M == CELL_FULL && nodes[use_id].K == final_K) {
                win_id = use_id;
            } else {
                std::vector<std::pair<uint64_t, int>> lspecs = {{nodes[use_id].M, nodes[use_id].K + 1}};
                uint64_t used = 0; bool ab = false;
                if (check_subrefute_nb(T, CELL_FULL, 4095, final_K, lspecs, 2000, used, ab)) {
                    int fid = (int)nodes.size();
                    nodes.push_back({CELL_FULL, 4095, final_K, {{use_id, nodes[use_id].K + 1}}, used});
                    win_id = fid;
                }
            }
        }
    }

    if (!use_split && win_id == -1) {
        std::printf("{\"ok\":false,\"err\":\"no_win_id\",\"wit_k\":%d,\"best_K\":%d}\n", wit.k, best_K_all);
        return 1;
    }

    // Collect minimal reachable DAG
    std::vector<int> used_flag(nodes.size(), 0);
    std::vector<int> topo;
    auto dfs = [&](auto&& self, int u) -> void {
        if (used_flag[u]) return;
        used_flag[u] = 1;
        for (auto& lp : nodes[u].lanes) self(self, lp.first);
        topo.push_back(u);
    };
    if (use_split) {
        for (const auto& rn : root_split_nodes)
            for (auto& lp : rn.lanes) dfs(dfs, lp.first);
    } else {
        dfs(dfs, win_id);
    }

    std::vector<int> remap(nodes.size(), -1);
    for (int i = 0; i < (int)topo.size(); ++i) remap[topo[i]] = i;

    uint64_t total_nodes = 0;
    for (int u : topo) total_nodes += nodes[u].nodes_used;
    if (use_split) for (const auto& rn : root_split_nodes) total_nodes += rn.nodes_used;

    std::printf("{\"ok\":true,\"k\":%d,\"K\":%d,\"use_split\":%s,\"dag_len\":%zu,\"roots_len\":%llu,\"search_nodes\":%llu,\"out_wire\":%d,\"gates\":[",
                wit.k, final_K, use_split ? "true" : "false", topo.size(),
                use_split ? (unsigned long long)root_split_nodes.size() : 0ULL,
                (unsigned long long)total_nodes, wit.out_wire);
    for (size_t i = 0; i < wit.gates.size(); ++i) {
        if (i) std::printf(",");
        std::printf("[%d,%d,%d]", wit.gates[i].op, wit.gates[i].a, wit.gates[i].b);
    }
    std::printf("],\"dag\":[");
    for (size_t i = 0; i < topo.size(); ++i) {
        if (i) std::printf(",");
        const auto& nd = nodes[topo[i]];
        std::printf("{\"M\":%llu,\"am\":%d,\"K\":%d,\"nodes\":%llu,\"lanes\":[",
                    (unsigned long long)nd.M, nd.am, nd.K, (unsigned long long)nd.nodes_used);
        for (size_t j = 0; j < nd.lanes.size(); ++j) {
            if (j) std::printf(",");
            std::printf("[%d,%d]", remap[nd.lanes[j].first], nd.lanes[j].second);
        }
        std::printf("]}");
    }
    std::printf("],\"roots\":[");
    if (use_split) {
        for (size_t i = 0; i < root_split_nodes.size(); ++i) {
            if (i) std::printf(",");
            const auto& rn = root_split_nodes[i];
            std::printf("{\"am\":%d,\"K\":%d,\"nodes\":%llu,\"lanes\":[",
                        rn.am, rn.K, (unsigned long long)rn.nodes_used);
            for (size_t j = 0; j < rn.lanes.size(); ++j) {
                if (j) std::printf(",");
                std::printf("[%d,%d]", remap[rn.lanes[j].first], rn.lanes[j].second);
            }
            std::printf("]}");
        }
    }
    std::printf("]}\n");
    return 0;
}
