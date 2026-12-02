// one_livel.cpp — Fast 25-bit CGP + exact LiveL/gkey rect+grade certificate solver for 5x5 onerow
// Mirrors one_livel.lean kernel (chk / topC / look1 / look / imp_of / components) bit-for-bit.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

using u8 = uint8_t;
using u32 = uint32_t;
using u64 = uint64_t;
using u128 = unsigned __int128;

// 6-word (384-bit) for NN <= 338
struct BW {
    u64 w[6] = {0, 0, 0, 0, 0, 0};
    bool is_zero() const { return (w[0] | w[1] | w[2] | w[3] | w[4] | w[5]) == 0; }
    bool operator==(const BW& o) const { return std::memcmp(w, o.w, sizeof(w)) == 0; }
    bool operator!=(const BW& o) const { return !(*this == o); }
    BW operator&(const BW& o) const {
        BW r;
        for (int i = 0; i < 6; ++i) r.w[i] = w[i] & o.w[i];
        return r;
    }
    BW operator|(const BW& o) const {
        BW r;
        for (int i = 0; i < 6; ++i) r.w[i] = w[i] | o.w[i];
        return r;
    }
    BW operator^(const BW& o) const {
        BW r;
        for (int i = 0; i < 6; ++i) r.w[i] = w[i] ^ o.w[i];
        return r;
    }
    void set_bit(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    bool test_bit(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
    static BW add(const BW& a, const BW& b) {
        BW r;
        u64 carry = 0;
        for (int i = 0; i < 6; ++i) {
            u128 s = (u128)a.w[i] + b.w[i] + carry;
            r.w[i] = (u64)s;
            carry = (u64)(s >> 64);
        }
        return r;
    }
    bool and_nonzero(const BW& o) const {
        return ((w[0] & o.w[0]) | (w[1] & o.w[1]) | (w[2] & o.w[2]) |
                (w[3] & o.w[3]) | (w[4] & o.w[4]) | (w[5] & o.w[5])) != 0;
    }
};

// 11-word (704-bit) for 2*NN <= 676
struct DW {
    u64 w[11] = {0};
    bool is_zero() const {
        u64 x = 0;
        for (int i = 0; i < 11; ++i) x |= w[i];
        return x == 0;
    }
    bool operator==(const DW& o) const { return std::memcmp(w, o.w, sizeof(w)) == 0; }
    bool operator!=(const DW& o) const { return !(*this == o); }
    bool operator<(const DW& o) const {
        for (int i = 10; i >= 0; --i) {
            if (w[i] != o.w[i]) return w[i] < o.w[i];
        }
        return false;
    }
    bool operator>(const DW& o) const { return o < *this; }
    bool operator<=(const DW& o) const { return !(o < *this); }
    DW operator&(const DW& o) const {
        DW r;
        for (int i = 0; i < 11; ++i) r.w[i] = w[i] & o.w[i];
        return r;
    }
    DW operator|(const DW& o) const {
        DW r;
        for (int i = 0; i < 11; ++i) r.w[i] = w[i] | o.w[i];
        return r;
    }
    DW operator^(const DW& o) const {
        DW r;
        for (int i = 0; i < 11; ++i) r.w[i] = w[i] ^ o.w[i];
        return r;
    }
    void set_bit(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    BW low_nn(const BW& full_mask) const {
        BW r;
        for (int i = 0; i < 6; ++i) r.w[i] = w[i] & full_mask.w[i];
        return r;
    }
    BW shift_right_nn(int nn) const {
        BW r;
        int ws = nn >> 6;
        int bs = nn & 63;
        for (int i = 0; i < 6; ++i) {
            u64 lo = (i + ws < 11) ? (w[i + ws] >> bs) : 0;
            u64 hi = (bs != 0 && i + ws + 1 < 11) ? (w[i + ws + 1] << (64 - bs)) : 0;
            r.w[i] = lo | hi;
        }
        return r;
    }
    static DW from_bw(const BW& b) {
        DW r;
        for (int i = 0; i < 6; ++i) r.w[i] = b.w[i];
        return r;
    }
    static DW shift_left_nn(const BW& b, int nn) {
        DW r;
        int ws = nn >> 6;
        int bs = nn & 63;
        for (int i = 0; i < 6; ++i) {
            if (!b.w[i]) continue;
            if (i + ws < 11) r.w[i + ws] |= (b.w[i] << bs);
            if (bs != 0 && i + ws + 1 < 11) r.w[i + ws + 1] |= (b.w[i] >> (64 - bs));
        }
        return r;
    }
    u32 mod214() const {
        u64 r = 0;
        for (int i = 10; i >= 0; --i) {
            r = (u64)((((u128)r << 64) | w[i]) % 214ULL);
        }
        return (u32)r;
    }
};

// Format BW/DW as 0x... hex
static std::string to_hex_bw(const BW& b) {
    int hi = 5;
    while (hi > 0 && b.w[hi] == 0) --hi;
    char buf[200];
    int p = std::snprintf(buf, sizeof(buf), "0x%llx", (unsigned long long)b.w[hi]);
    for (int i = hi - 1; i >= 0; --i)
        p += std::snprintf(buf + p, sizeof(buf) - p, "%016llx", (unsigned long long)b.w[i]);
    return std::string(buf);
}
static std::string to_hex_dw(const DW& d) {
    int hi = 10;
    while (hi > 0 && d.w[hi] == 0) --hi;
    char buf[300];
    int p = std::snprintf(buf, sizeof(buf), "0x%llx", (unsigned long long)d.w[hi]);
    for (int i = hi - 1; i >= 0; --i)
        p += std::snprintf(buf + p, sizeof(buf) - p, "%016llx", (unsigned long long)d.w[i]);
    return std::string(buf);
}

// 214-bit mask H for pairsC / mFull
struct HMask {
    u64 w[4] = {0, 0, 0, 0};
    void set(int r) { w[r >> 6] |= (1ULL << (r & 63)); }
    bool test(int r) const { return (w[r >> 6] >> (r & 63)) & 1ULL; }
    static HMask full() {
        HMask h;
        h.w[0] = ~0ULL;
        h.w[1] = ~0ULL;
        h.w[2] = ~0ULL;
        h.w[3] = (1ULL << (214 - 192)) - 1ULL;
        return h;
    }
    std::string to_dec() const {
        // Convert 214-bit integer to decimal string
        u64 tmp[4] = {w[0], w[1], w[2], w[3]};
        std::string s;
        while (tmp[0] || tmp[1] || tmp[2] || tmp[3]) {
            u64 rem = 0;
            for (int i = 3; i >= 0; --i) {
                u128 cur = ((u128)rem << 64) | tmp[i];
                tmp[i] = (u64)(cur / 10);
                rem = (u64)(cur % 10);
            }
            s.push_back((char)('0' + rem));
        }
        if (s.empty()) return "0";
        std::reverse(s.begin(), s.end());
        return s;
    }
};

// ============================================================================
// Part A: Fast 25-bit CGP circuit synthesizer (AND / OR / NOT, fan-in <= 2)
// ============================================================================
struct Gate {
    int op; // 0=and, 1=or, 2=not
    int a, b;
};

struct Circuit {
    std::vector<Gate> gates;
    int out = 0;
};

static constexpr u32 M25 = (1u << 25) - 1u;

static u32 inp25[10];
static void init_inp25() {
    for (int i = 0; i < 10; ++i) inp25[i] = 0;
    for (int r = 0; r < 5; ++r) {
        for (int c = 0; c < 5; ++c) {
            int p = 5 * r + c;
            inp25[r] |= (1u << p);
            inp25[5 + c] |= (1u << p);
        }
    }
}

static bool verify_circuit(u32 T, const Circuit& C) {
    std::vector<u32> v(10 + C.gates.size());
    for (int i = 0; i < 10; ++i) v[i] = inp25[i];
    for (size_t i = 0; i < C.gates.size(); ++i) {
        const auto& g = C.gates[i];
        if (g.op == 0) v[10 + i] = v[g.a] & v[g.b];
        else if (g.op == 1) v[10 + i] = v[g.a] | v[g.b];
        else v[10 + i] = (~v[g.a]) & M25;
    }
    return C.out < (int)v.size() && v[C.out] == T;
}

static Circuit prune_circuit(const std::vector<Gate>& gs, int out) {
    int n = (int)gs.size();
    std::vector<bool> used(10 + n, false);
    used[out] = true;
    for (int i = n - 1; i >= 0; --i) {
        if (!used[10 + i]) continue;
        used[gs[i].a] = true;
        if (gs[i].op != 2) used[gs[i].b] = true;
    }
    std::vector<int> remap(10 + n, -1);
    for (int i = 0; i < 10; ++i) remap[i] = i;
    Circuit res;
    for (int i = 0; i < n; ++i) {
        if (!used[10 + i]) continue;
        Gate g = gs[i];
        g.a = remap[g.a];
        if (g.op != 2) g.b = remap[g.b];
        else g.b = 0;
        remap[10 + i] = 10 + (int)res.gates.size();
        res.gates.push_back(g);
    }
    res.out = remap[out];
    return res;
}

static bool synthesize_cgp(u32 T, int max_k, double time_limit_sec, Circuit& best_out) {
    auto t0 = std::chrono::steady_clock::now();
    std::mt19937_64 rng(0x9e3779b97f4a7c15ULL ^ (u64)T * 0xbf58476d1ce4e5b9ULL);
    bool found = false;
    int cur_k = max_k;

    auto eval_fit = [&](const std::vector<Gate>& gs, int& best_node, bool& need_not) -> int {
        u32 val[32];
        for (int i = 0; i < 10; ++i) val[i] = inp25[i];
        int n = (int)gs.size();
        int best_d = 26;
        best_node = 0;
        need_not = false;
        for (int i = 0; i < n; ++i) {
            u32 x;
            const auto& g = gs[i];
            if (g.op == 0) x = val[g.a] & val[g.b];
            else if (g.op == 1) x = val[g.a] | val[g.b];
            else x = (~val[g.a]) & M25;
            val[10 + i] = x;
            int d = __builtin_popcount(x ^ T);
            if (d < best_d) { best_d = d; best_node = 10 + i; need_not = false; }
            if (i < n - 1) {
                int dn = 25 - d;
                if (dn < best_d) { best_d = dn; best_node = 10 + i; need_not = true; }
            }
        }
        return best_d;
    };

    auto rand_gate = [&](int idx) -> Gate {
        int lim = 10 + idx;
        int op = (int)(rng() % 5);
        op = (op < 2) ? 0 : (op < 4 ? 1 : 2);
        int a = (int)(rng() % lim);
        int b = (op == 2) ? 0 : (int)(rng() % lim);
        if (op != 2 && a == b && lim > 1) b = (a + 1) % lim;
        return {op, a, b};
    };

    while (true) {
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (elapsed >= time_limit_sec) break;
        if (cur_k < 2) break;

        std::vector<Gate> parent(cur_k);
        for (int i = 0; i < cur_k; ++i) parent[i] = rand_gate(i);
        int pnode = 0; bool pnot = false;
        int pfit = eval_fit(parent, pnode, pnot);

        int stag = 0;
        int max_stag = (cur_k <= 11) ? 40000 : 15000;
        for (int step = 0; step < 250000 && stag < max_stag; ++step) {
            if ((step & 4095) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= time_limit_sec) break;
            }
            if (pfit == 0) {
                std::vector<Gate> tmp = parent;
                int out = pnode;
                if (pnot) {
                    tmp.push_back({2, pnode, 0});
                    out = 10 + (int)tmp.size() - 1;
                }
                Circuit c = prune_circuit(tmp, out);
                if (verify_circuit(T, c) && (!found || (int)c.gates.size() < (int)best_out.gates.size())) {
                    best_out = c;
                    found = true;
                    cur_k = (int)c.gates.size() - 1;
                }
                break;
            }
            // (1+4)-ES mutation
            int best_cf = pfit + 1;
            std::vector<Gate> best_c;
            int best_cn = 0; bool best_cnot = false;
            for (int lam = 0; lam < 4; ++lam) {
                auto child = parent;
                int nmut = 1 + (int)(rng() % 2);
                for (int m = 0; m < nmut; ++m) {
                    int idx = (int)(rng() % cur_k);
                    int lim = 10 + idx;
                    int kind = (int)(rng() % 3);
                    if (kind == 0) {
                        int op = (int)(rng() % 5);
                        child[idx].op = (op < 2) ? 0 : (op < 4 ? 1 : 2);
                    } else if (kind == 1) {
                        child[idx].a = (int)(rng() % lim);
                    } else {
                        child[idx].b = (int)(rng() % lim);
                    }
                }
                int cn = 0; bool cnot = false;
                int cf = eval_fit(child, cn, cnot);
                if (cf <= best_cf) {
                    best_cf = cf; best_c = std::move(child); best_cn = cn; best_cnot = cnot;
                }
            }
            if (best_cf <= pfit) {
                if (best_cf < pfit) stag = 0; else ++stag;
                pfit = best_cf; parent = std::move(best_c); pnode = best_cn; pnot = best_cnot;
            } else {
                ++stag;
            }
        }
    }
    return found;
}

// ============================================================================
// Part B: Exact LiveL / gkey / rect / grade kernel (100% mirror of one_livel.lean)
// ============================================================================
struct Instance {
    u32 T = 0;
    int P1 = 0, P0 = 0, base = 0, NN = 0;
    BW AA, HX, HY, FULL;
    std::vector<std::pair<int, int>> segsX, segsY;
    DW rawP[10];
    BW lz_arr[1024];
    DW mz_arr[1024];

    void init(u32 T_) {
        T = T_;
        std::vector<std::pair<int, int>> on, off;
        for (int a = 0; a < 5; ++a)
            for (int b = 0; b < 5; ++b)
                if ((T >> (5 * a + b)) & 1u) on.push_back({a, b});
                else off.push_back({a, b});
        P1 = (int)on.size();
        P0 = (int)off.size();
        base = P1 * (P0 + 1);
        NN = base + P0 * (P1 + 1) + 1;

        AA = BW{}; HX = BW{}; HY = BW{}; FULL = BW{};
        for (int b = 0; b < NN; ++b) FULL.set_bit(b);
        segsX.clear(); segsY.clear();
        for (int i = 0; i < P1; ++i) {
            int s1 = i * (P0 + 1), s2 = (i + 1) * (P0 + 1);
            segsX.push_back({s1, s2});
            HX.set_bit(s2);
            for (int b = s1 + 1; b < s2; ++b) AA.set_bit(b);
        }
        for (int j = 0; j < P0; ++j) {
            int s1 = base + j * (P1 + 1), s2 = base + (j + 1) * (P1 + 1);
            segsY.push_back({s1, s2});
            HY.set_bit(s2);
            for (int b = s1 + 1; b < s2; ++b) AA.set_bit(b);
        }

        auto val = [](int v, std::pair<int, int> p) -> bool {
            return (v < 5) ? (p.first == v) : (p.second == v - 5);
        };
        for (int v = 0; v < 10; ++v) rawP[v] = DW{};
        for (int i = 0; i < P1; ++i) {
            for (int j = 0; j < P0; ++j) {
                int b1 = i * (P0 + 1) + 1 + j;
                int b2 = base + j * (P1 + 1) + 1 + i;
                for (int v = 0; v < 10; ++v) {
                    if (val(v, on[i])) { rawP[v].set_bit(b1); rawP[v].set_bit(b2); }
                    if (val(v, off[j])) { rawP[v].set_bit(NN + b1); rawP[v].set_bit(NN + b2); }
                }
            }
        }
        // Precompute lz, mz for all 1024 restrictions
        BW ki[10];
        for (int i = 0; i < 10; ++i) {
            ki[i] = (rawP[i].low_nn(FULL) | rawP[i].shift_right_nn(NN)) & FULL;
        }
        for (int Z = 0; Z < 1024; ++Z) {
            BW kz{};
            for (int i = 0; i < 10; ++i)
                if ((Z >> i) & 1) kz = kz | ki[i];
            lz_arr[Z] = AA & (kz ^ FULL);
            mz_arr[Z] = DW::from_bw(lz_arr[Z]) | DW::shift_left_nn(lz_arr[Z], NN);
        }
    }
};

struct W {
    DW s;
    u128 a = 0, b = 0, c = 0;
    u8 r = 0;
};
using WVec = std::vector<W>;

struct X {
    W w;
    DW s;
    BW q;
    BW u;
};

struct Solver {
    const Instance& inst;
    // Current chk parameters
    BW l;
    DW m;
    u128 g = 0;
    u128 B = 0;
    int K_top = 0;
    HMask H;
    int ph = 1;
    u64 node_limit = 0;
    u64 nodes = 0;
    bool aborted = false;

    // Optional per-residue cost profiling for sharding
    bool profile_residues = false;
    u64 res_nodes[214] = {0};
    u64 ph1_nodes = 0;

    // Optional sector filtering (matches Lean `component`)
    int sec_n = 0;
    int sec_i = 0;

    explicit Solver(const Instance& in) : inst(in) {}

    inline BW sp(bool d, const DW& s) const {
        BW lo = s.low_nn(inst.FULL);
        BW hi = s.shift_right_nn(inst.NN);
        BW diff = lo ^ (hi & l);
        return d ? (diff & l) : (diff & lo & l);
    }

    inline BW cov(bool d, const WVec& v) const {
        BW r{};
        for (const auto& w : v) r = r | sp(d, w.s);
        return r;
    }

    inline BW wst(bool d, const WVec& v) const {
        BW seen{}, tw{};
        for (const auto& w : v) {
            BW p = sp(d, w.s);
            tw = tw | (seen & p);
            seen = seen | p;
        }
        return l ^ tw;
    }

    inline BW flag(bool d, const BW& o, const W& w) const {
        return BW::add(sp(d, w.s) & o, inst.AA);
    }

    inline bool hit(const BW& f, const BW& e) const {
        BW fe = f & e;
        return fe.and_nonzero(inst.HX) && fe.and_nonzero(inst.HY);
    }

    bool rect(bool d, const BW& o, const WVec& v) const {
        BW fl[16];
        int n = (int)v.size();
        for (int i = 0; i < n; ++i) {
            fl[i] = flag(d, o, v[i]);
            for (int j = 0; j < i; ++j)
                if (hit(fl[i], fl[j])) return true;
        }
        return false;
    }

    // Exact bipartite check on conflict graph of flag(false, o, v[i])
    bool bip(const BW& o, const WVec& v) const {
        int n = (int)v.size();
        BW fl[16];
        for (int i = 0; i < n; ++i) fl[i] = flag(false, o, v[i]);
        u32 adj[16] = {0};
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (hit(fl[i], fl[j])) { adj[i] |= (1u << j); adj[j] |= (1u << i); }
        int col[16];
        std::fill(col, col + n, -1);
        int q[16];
        for (int s = 0; s < n; ++s) {
            if (col[s] != -1) continue;
            col[s] = 0;
            int qh = 0, qt = 0;
            q[qt++] = s;
            while (qh < qt) {
                int u = q[qh++];
                u32 mask = adj[u];
                while (mask) {
                    int nb = __builtin_ctz(mask);
                    mask &= mask - 1;
                    if (col[nb] == -1) { col[nb] = col[u] ^ 1; q[qt++] = nb; }
                    else if (col[nb] == col[u]) return true; // not bipartite!
                }
            }
        }
        return false;
    }

    // Exact star check: conflict graph of flag(false, o, v[i]) has vertex cover <= 1
    bool star(const BW& o, const WVec& v) const {
        int n = (int)v.size();
        BW fl[16];
        for (int i = 0; i < n; ++i) fl[i] = flag(false, o, v[i]);
        int e_u = -1, e_v = -1;
        u32 adj[16] = {0};
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (hit(fl[i], fl[j])) {
                    adj[i] |= (1u << j);
                    adj[j] |= (1u << i);
                    if (e_u == -1) { e_u = i; e_v = j; }
                }
            }
        }
        if (e_u == -1) return true; // no edges
        // Check if all edges are incident to e_u OR all incident to e_v
        bool ok_u = true, ok_v = true;
        for (int i = 0; i < n; ++i) {
            if (i != e_u && (adj[i] & ~(1u << e_u))) ok_u = false;
            if (i != e_v && (adj[i] & ~(1u << e_v))) ok_v = false;
        }
        return ok_u || ok_v;
    }

    inline bool feasible(bool d, int e, const WVec& v) const {
        return (int)v.size() <= e && cov(d, v) == l;
    }

    template <typename F>
    bool tst(bool d, int e, const WVec& v, F&& cont) {
        if (!feasible(d, e, v)) return false;
        int n = (int)v.size();
        if (n == e) {
            BW o = wst(d, v);
            if (rect(d, o, v)) return false;
            return cont(0);
        } else if (n + 1 == e) {
            BW o = wst(d, v);
            if (bip(o, v)) return false;
            int y = star(o, v) ? 0 : 1;
            return cont(y);
        } else {
            return cont(0);
        }
    }

    static inline int gkey(int ra, int rb, bool d) {
        return (ra <= rb) ? (ra * 32 + rb * 2 + (d ? 1 : 0)) : (rb * 32 + ra * 2 + (d ? 1 : 0));
    }

    // Insert o into sorted-descending v; return false if duplicate s
    static bool ins_w(const W& o, const WVec& v, WVec& out) {
        out.clear();
        out.reserve(v.size() + 1);
        bool inserted = false;
        for (const auto& w : v) {
            if (!inserted && w.s <= o.s) {
                if (w.s == o.s) return false;
                out.push_back(o);
                inserted = true;
            }
            out.push_back(w);
        }
        if (!inserted) out.push_back(o);
        return true;
    }

    static void rm_w(const DW& x, const DW& y, const WVec& v, WVec& out) {
        out.clear();
        out.reserve(v.size());
        for (const auto& w : v) {
            if (w.s == x || w.s == y) continue;
            out.push_back(w);
        }
    }

    template <typename Cont>
    bool mid_call(int e, int n_pred, u128 z, const WVec& v, const W& a, const W& c,
                  const BW& da, const BW& dc, const DW& s_new, u128 x, u128 y, Cont&& cont) {
        u128 xy = x | y;
        u128 z_add = z + (a.c & c.c);
        if (z_add < xy) return false;
        u128 zm = z_add - xy;
        if ((zm & g) != g) return false;
        if (s_new.is_zero() || s_new == m) return false;

        W nw{s_new, x, y, xy, 0};
        WVec v_ins;
        if (!ins_w(nw, v, v_ins)) return false;

        bool oa = da.is_zero(), oc = dc.is_zero();
        WVec v_rm;
        if (oa && oc) {
            rm_w(a.s, c.s, v_ins, v_rm);
            if ((zm & g) == g && cont(zm, v_rm)) return true;
        }
        if (n_pred + 1 <= e) {
            if (oc && zm >= a.c) {
                u128 zc = zm - a.c;
                if ((zc & g) == g) {
                    rm_w(c.s, c.s, v_ins, v_rm);
                    if (cont(zc, v_rm)) return true;
                }
            }
            if (oa && zm >= c.c) {
                u128 za = zm - c.c;
                if ((za & g) == g) {
                    rm_w(a.s, a.s, v_ins, v_rm);
                    if (cont(za, v_rm)) return true;
                }
            }
        }
        if (n_pred + 2 <= e) {
            if (zm >= a.c + c.c) {
                u128 zb = zm - a.c - c.c;
                if ((zb & g) == g && cont(zb, v_ins)) return true;
            }
        }
        return false;
    }

    inline bool f_ok(int mode, const BW& da, const BW& dc) const {
        if (mode == 0) return da.is_zero() && dc.is_zero();
        if (mode == 1) return da.is_zero() || dc.is_zero();
        return true;
    }

    template <typename Cont>
    bool pair_call(int mode, int e, int n_pred, u128 z, const WVec& v, const X& a, const X& c, Cont&& cont) {
        // AND (d = false)
        {
            BW s2_lo = c.s.low_nn(inst.FULL);
            BW s1_lo = a.s.low_nn(inst.FULL);
            BW da = (a.u & s2_lo) ^ a.u;
            BW dc = (c.u & s1_lo) ^ c.u;
            if (f_ok(mode, da, dc)) {
                if (mid_call(e, n_pred, z, v, a.w, c.w, da, dc, a.s & c.s, a.w.a | c.w.a, a.w.b & c.w.b, cont))
                    return true;
            }
        }
        // OR (d = true)
        {
            BW da = a.u & c.q;
            BW dc = c.u & a.q;
            if (f_ok(mode, da, dc)) {
                if (mid_call(e, n_pred, z, v, a.w, c.w, da, dc, a.s | c.s, a.w.a & c.w.a, a.w.b | c.w.b, cont))
                    return true;
            }
        }
        return false;
    }

    template <typename Cont>
    bool pairO_call(int lb, int mode, int e, int n_pred, u128 z, const WVec& v, const X& a, const X& c, Cont&& cont) {
        // AND (d = false)
        int gk0 = gkey(a.w.r, c.w.r, false);
        if (lb <= gk0) {
            BW s2_lo = c.s.low_nn(inst.FULL);
            BW s1_lo = a.s.low_nn(inst.FULL);
            BW da = (a.u & s2_lo) ^ a.u;
            BW dc = (c.u & s1_lo) ^ c.u;
            if (f_ok(mode, da, dc)) {
                if (mid_call(e, n_pred, z, v, a.w, c.w, da, dc, a.s & c.s, a.w.a | c.w.a, a.w.b & c.w.b,
                             [&](u128 nz, const WVec& nv) { return cont(gk0 + 1, nz, nv); }))
                    return true;
            }
        }
        // OR (d = true)
        int gk1 = gkey(a.w.r, c.w.r, true);
        if (lb <= gk1) {
            BW da = a.u & c.q;
            BW dc = c.u & a.q;
            if (f_ok(mode, da, dc)) {
                if (mid_call(e, n_pred, z, v, a.w, c.w, da, dc, a.s | c.s, a.w.a & c.w.a, a.w.b | c.w.b,
                             [&](u128 nz, const WVec& nv) { return cont(gk1 + 1, nz, nv); }))
                    return true;
            }
        }
        return false;
    }

    void build_xs(bool d, const WVec& v, std::vector<X>& xs) const {
        BW o = wst(d, v);
        xs.clear();
        xs.reserve(v.size());
        for (const auto& w : v) {
            xs.push_back({w, w.s, w.s.shift_right_nn(inst.NN), sp(d, w.s) & o});
        }
    }

    template <typename Cont>
    bool node_pairsN(bool d, int e, u128 z, const WVec& v, Cont&& cont) {
        int n = (int)v.size();
        int mode = (n <= e) ? ((n + 1 <= e) ? 2 : 1) : 0;
        std::vector<X> xs;
        build_xs(d, v, xs);
        std::vector<int> fr, fs;
        for (int i = 0; i < (int)xs.size(); ++i) {
            if (xs[i].w.r == 0) fr.push_back(i); else fs.push_back(i);
        }
        for (int i = 0; i < (int)fr.size(); ++i)
            for (int j = i + 1; j < (int)fr.size(); ++j)
                if (pair_call(mode, e, n - 1, z, v, xs[fr[i]], xs[fr[j]], cont)) return true;
        for (int i : fr)
            for (int j : fs)
                if (pair_call(mode, e, n - 1, z, v, xs[i], xs[j], cont)) return true;
        return false;
    }

    template <typename Cont>
    bool node_pairsP(const DW& q, bool d, int e, u128 z, const WVec& v, Cont&& cont) {
        int n = (int)v.size();
        int mode = (n <= e) ? ((n + 1 <= e) ? 2 : 1) : 0;
        std::vector<X> xs;
        build_xs(d, v, xs);
        for (int i = 0; i < (int)xs.size(); ++i) {
            if (xs[i].s != q) continue;
            for (int j = 0; j < (int)xs.size(); ++j) {
                if (xs[j].s == q) continue;
                if (pair_call(mode, e, n - 1, z, v, xs[i], xs[j], cont)) return true;
            }
        }
        return false;
    }

    template <typename Cont>
    bool node_pairsQ(const DW& q, const DW& q2, bool d, int e, u128 z, const WVec& v, Cont&& cont) {
        int n = (int)v.size();
        int mode = (n <= e) ? ((n + 1 <= e) ? 2 : 1) : 0;
        std::vector<X> xs;
        build_xs(d, v, xs);
        for (int i = 0; i < (int)xs.size(); ++i) {
            if (xs[i].s != q) continue;
            for (int j = 0; j < (int)xs.size(); ++j) {
                if (xs[j].s != q2) continue;
                if (pair_call(mode, e, n - 1, z, v, xs[i], xs[j], cont)) return true;
            }
        }
        return false;
    }

    template <typename Cont>
    bool nots_call(int e, int n, u128 z, bool has_skip, const DW& skip_s, const WVec& v, Cont&& cont) {
        for (const auto& a : v) {
            if (has_skip && a.s == skip_s) continue;
            DW sn = a.s ^ m;
            if (z < a.c) continue;
            u128 z1 = z - a.c;
            W nw{sn, a.b, a.a, a.c, 0};
            WVec vi;
            if (!ins_w(nw, v, vi)) continue;
            if (n <= e && (z1 & g) == g) {
                WVec vr;
                rm_w(a.s, a.s, vi, vr);
                if (cont(sn, z1, vr)) return true;
            }
            if (n + 1 <= e && z1 >= a.c) {
                u128 z2 = z1 - a.c;
                if ((z2 & g) == g && cont(sn, z2, vi)) return true;
            }
        }
        return false;
    }

    bool mv(int fuel, int k, int t, u128 z, const WVec& v, int y) {
        int n = (int)v.size();
        bool pt = (t > 0);
        int e0 = std::max(0, k - t - y);
        if (node_pairsN(pt, e0, z, v, [&](u128 nz, const WVec& nv) {
                return look(fuel, std::max(0, k - 1), t, nz, nv);
            }))
            return true;
        if (t > 0) {
            int s = t - 1;
            bool ps = (s > 0);
            int en = std::max(0, k - s - y);
            if (nots_call(en, n, z, false, DW{}, v, [&](const DW& q, u128 z1, const WVec& v1) {
                    if (!ps && cov(false, v1) != l) return false;
                    return tst(ps, std::max(0, k - s), v1, [&](int y1) {
                        int ep = std::max(0, std::max(0, k - 1) - s - y1);
                        if (node_pairsP(q, ps, ep, z1, v1, [&](u128 nz, const WVec& nv) {
                                return look(fuel, std::max(0, k - 2), s, nz, nv);
                            }))
                            return true;
                        if (s > 0) {
                            int s2 = s - 1;
                            bool ps2 = (s2 > 0);
                            int en2 = std::max(0, std::max(0, k - 1) - s2 - y1);
                            return nots_call(en2, (int)v1.size(), z1, true, q, v1,
                                             [&](const DW& q2, u128 z2, const WVec& v2) {
                                                 if (!ps2 && cov(false, v2) != l) return false;
                                                 return tst(ps2, std::max(0, std::max(0, k - 1) - s2), v2, [&](int y2) {
                                                     int eq = std::max(0, std::max(0, k - 2) - s2 - y2);
                                                     return node_pairsQ(q, q2, ps2, eq, z2, v2,
                                                                        [&](u128 nz, const WVec& nv) {
                                                                            return look(fuel, std::max(0, k - 3), s2, nz, nv);
                                                                        });
                                                 });
                                             });
                        }
                        return false;
                    });
                }))
                return true;
        }
        return false;
    }

    bool look(int fuel, int k, int t, u128 z, const WVec& v) {
        ++nodes;
        if (node_limit && nodes > node_limit) { aborted = true; return true; }
        bool pt = (t > 0);
        int e = std::max(0, k + 1 - t);
        if (fuel == 0 || (int)v.size() <= 1) return feasible(pt, e, v);
        return tst(pt, e, v, [&](int y) { return mv(fuel - 1, k, t, z, v, y); });
    }

    bool look1(int fuel, int k, int t, int lb, u128 z, const WVec& v) {
        ++nodes;
        if (node_limit && nodes > node_limit) { aborted = true; return true; }
        bool pt = (t > 0);
        int e = std::max(0, k + 1 - t);
        if (fuel == 0 || (int)v.size() <= 1) return feasible(pt, e, v);
        return tst(pt, e, v, [&](int y) {
            int n = (int)v.size();
            int e_node = std::max(0, k - t - y);
            int mode = (n <= e_node) ? ((n + 1 <= e_node) ? 2 : 1) : 0;
            std::vector<X> xs;
            build_xs(pt, v, xs);
            std::vector<int> fs;
            for (int i = 0; i < (int)xs.size(); ++i)
                if (xs[i].w.r != 0) fs.push_back(i);
            for (int i = 0; i < (int)fs.size(); ++i) {
                for (int j = i + 1; j < (int)fs.size(); ++j) {
                    if (pairO_call(lb, mode, e_node, n - 1, z, v, xs[fs[i]], xs[fs[j]],
                                   [&](int nlb, u128 nz, const WVec& nv) {
                                       return look1(fuel - 1, std::max(0, k - 1), t, nlb, nz, nv);
                                   }))
                        return true;
                }
            }
            return mv(K_top, k, t, z, v, y);
        });
    }

    bool topC(int k, int t, u128 z, const WVec& v) {
        ++nodes;
        if (node_limit && nodes > node_limit) { aborted = true; return true; }
        bool pt = (t > 0);
        int e = std::max(0, k + 1 - t);
        if ((int)v.size() <= 1) return feasible(pt, e, v);
        return tst(pt, e, v, [&](int y) {
            int n = (int)v.size();
            int e_node = std::max(0, k - t - y);
            int mode = (n <= e_node) ? ((n + 1 <= e_node) ? 2 : 1) : 0;
            std::vector<X> xs;
            build_xs(pt, v, xs);
            std::vector<int> fs;
            for (int i = 0; i < (int)xs.size(); ++i)
                if (xs[i].w.r != 0) fs.push_back(i);
            for (int i = 0; i < (int)fs.size(); ++i) {
                for (int j = i + 1; j < (int)fs.size(); ++j) {
                    u32 r = (xs[fs[i]].s.mod214() + xs[fs[j]].s.mod214()) % 214u;
                    if (!H.test((int)r)) continue;
                    u64 before = nodes;
                    bool hit_sol = pairO_call(0, mode, e_node, n - 1, z, v, xs[fs[i]], xs[fs[j]],
                                              [&](int nlb, u128 nz, const WVec& nv) {
                                                  return look1(K_top, std::max(0, k - 1), t, nlb, nz, nv);
                                              });
                    if (profile_residues) res_nodes[r] += (nodes - before);
                    if (hit_sol) return true;
                }
            }
            if (ph == 1) {
                u64 before = nodes;
                bool hit_sol = mv(K_top, k, t, z, v, y);
                if (profile_residues) ph1_nodes += (nodes - before);
                return hit_sol;
            }
            return false;
        });
    }

    // Build avl(PZ Q, mz Z, rawP) in exact descending order of w.s
    WVec build_avl(int Z, const std::vector<std::pair<int, int>>& Q) const {
        const DW& mz = inst.mz_arr[Z];
        WVec res;
        for (int i = 0; i < 10; ++i) {
            DW s = inst.rawP[i] & mz;
            if (s.is_zero() || s == mz) continue;
            // rIdx: first index 1..10 with (rawP[idx-1] & mz) == s
            u8 r = 0;
            for (int j = 0; j < 10; ++j) {
                if ((inst.rawP[j] & mz) == s) { r = (u8)(j + 1); break; }
            }
            u128 a = 0, b = 0;
            for (int j = 0; j < (int)Q.size(); ++j) {
                const DW& mzj = inst.mz_arr[Q[j].first];
                DW sm = s & mzj;
                if (sm.is_zero()) a |= ((u128)1 << (5 * j));
                if (sm == mzj) b |= ((u128)1 << (5 * j));
            }
            W w{s, a, b, a | b, r};
            // addS: descending by s, dedup
            bool dup = false;
            size_t pos = res.size();
            for (size_t k = 0; k < res.size(); ++k) {
                if (res[k].s == s) { dup = true; break; }
                if (res[k].s < s) { pos = k; break; }
            }
            if (!dup) res.insert(res.begin() + pos, w);
        }
        return res;
    }

    bool any_sub_dfs(bool d, const WVec& avl_v, const std::vector<BW>& suf_cov,
                     int idx, const BW& cur_cov, WVec& chosen, u128 cur_sumc, int K, int t) {
        if (idx == (int)avl_v.size()) {
            if (cur_cov != l) return false;
            if (sec_n > 0) {
                u64 h = 0;
                for (const auto& w : chosen) h = h * 97ULL + (u64)w.r;
                if ((int)(h % (u64)sec_n) != sec_i) return false;
            }
            if ((int)chosen.size() > K + 1 - t) return false;
            if (B < cur_sumc) return false;
            u128 z0 = B - cur_sumc;
            if ((z0 & g) != g) return false;
            return topC(K, t, z0, chosen);
        }
        // Include avl_v[idx]
        if ((int)chosen.size() + 1 <= K + 1 - t) {
            BW nc = cur_cov | sp(d, avl_v[idx].s);
            chosen.push_back(avl_v[idx]);
            if (any_sub_dfs(d, avl_v, suf_cov, idx + 1, nc, chosen, cur_sumc + avl_v[idx].c, K, t))
                return true;
            chosen.pop_back();
        }
        // Exclude avl_v[idx] if remaining can still cover l
        if ((cur_cov | suf_cov[idx + 1]) == l) {
            if (any_sub_dfs(d, avl_v, suf_cov, idx + 1, cur_cov, chosen, cur_sumc, K, t))
                return true;
        }
        return false;
    }

    // Run chk [] Q Z K t H_ ph_; returns true if circuit MIGHT exist (or aborted), false if REFUTED!
    bool run_chk(const std::vector<std::pair<int, int>>& Q, int Z, int K, int t,
                 const HMask& H_, int ph_, u64 limit = 0, int sn = 0, int si = 0) {
        l = inst.lz_arr[Z];
        m = inst.mz_arr[Z];
        g = 0; B = 0;
        for (int j = 0; j < (int)Q.size(); ++j) {
            g |= ((u128)16 << (5 * j));
            int diff = std::max(0, K - Q[j].second);
            B |= ((u128)(16 + diff) << (5 * j));
        }
        K_top = K;
        H = H_;
        ph = ph_;
        node_limit = limit;
        nodes = 0;
        aborted = false;
        sec_n = sn;
        sec_i = si;

        WVec avl_v = build_avl(Z, Q);
        bool d = (t > 0);
        int nv = (int)avl_v.size();
        std::vector<BW> suf(nv + 1);
        for (int i = nv - 1; i >= 0; --i) suf[i] = suf[i + 1] | sp(d, avl_v[i].s);

        WVec chosen;
        chosen.reserve(nv);
        return any_sub_dfs(d, avl_v, suf, 0, BW{}, chosen, 0, K, t);
    }
};

// ============================================================================
// Part C: Bottom-up restriction DAG discovery + Lean certificate emission
// ============================================================================
struct RectProof {
    int Z = 0;
    int L = 0;
    std::vector<std::pair<int, int>> Q;
    bool trivial_by_Q = false;
    u64 total_nodes = 0;
    std::vector<u64> t_nodes;
};

static std::vector<std::pair<int, int>> select_Q(int Z, const int lb[1024], int max_q = 22) {
    // Collect all Z' with (Z' & Z) == Z, Z' != Z, lb[Z'] >= 4
    // Prune dominated entries: if Z1 ⊂ Z2 and lb[Z2] >= lb[Z1], Z2 is strictly stronger (smaller mz -> more constants -> tighter)!
    // Wait: actually if Z1 ⊂ Z2, mz(Z2) ⊆ mz(Z1), so MORE wires are constant on Z2 than on Z1.
    // If lb[Z2] >= lb[Z1], then on Z2 both count_const is >= AND L is >=, so Z2 strictly dominates Z1!
    std::vector<std::pair<int, int>> cands;
    for (int Zp = 0; Zp < 1024; ++Zp) {
        if (Zp == Z || (Zp & Z) != Z) continue;
        if (lb[Zp] < 4) continue;
        cands.push_back({Zp, lb[Zp]});
    }
    // Filter strictly dominated
    std::vector<std::pair<int, int>> nd;
    for (auto [z1, l1] : cands) {
        bool dom = false;
        for (auto [z2, l2] : cands) {
            if (z2 != z1 && (z2 & z1) == z1 && l2 >= l1) { dom = true; break; }
        }
        if (!dom) nd.push_back({z1, l1});
    }
    // Sort by L desc, then pop(Z') asc (larger sub-problem at same L is usually closer)
    std::sort(nd.begin(), nd.end(), [](const auto& a, const auto& b) {
        if (a.second != b.second) return a.second > b.second;
        int pa = __builtin_popcount(a.first), pb = __builtin_popcount(b.first);
        if (pa != pb) return pa < pb;
        return a.first < b.first;
    });
    if ((int)nd.size() > max_q) nd.resize(max_q);
    return nd;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "usage: one_livel <T> [cgp_sec=1.5] [lb_sec=20.0] [cert_out.lean_frag]\n";
        return 1;
    }
    u32 T = (u32)std::stoul(argv[1]);
    double cgp_sec = (argc >= 3) ? std::stod(argv[2]) : 1.5;
    double lb_sec = (argc >= 4) ? std::stod(argv[3]) : 20.0;
    std::string cert_path = (argc >= 5) ? argv[4] : "";

    auto t_start = std::chrono::steady_clock::now();
    init_inp25();

    // 1. Upper bound via CGP
    Circuit best_c;
    if (!synthesize_cgp(T, 14, cgp_sec, best_c)) {
        std::cout << "FAIL_UB\n";
        return 2;
    }
    int K_ub = (int)best_c.gates.size();
    double t_ub = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cerr << "[UB] T=" << T << " k=" << K_ub << " (" << t_ub << "s)\n";

    if (K_ub < 2 || K_ub > 14) {
        std::cout << "SKIP k=" << K_ub << "\n";
        return 0;
    }

    // 2. Build Instance
    Instance inst;
    inst.init(T);

    // 3. Bottom-up restriction DAG from pop=5 down to pop=0
    int lb[1024] = {0};
    RectProof proofs[1024];
    Solver sol(inst);
    HMask FF = HMask::full();

    auto t_lb0 = std::chrono::steady_clock::now();
    bool timed_out = false;

    for (int pop = 5; pop >= 0 && !timed_out; --pop) {
        // Skip pop where minimum useful L > K_ub
        std::vector<int> zs;
        for (int Z = 0; Z < 1024; ++Z)
            if (__builtin_popcount(Z) == pop && !inst.lz_arr[Z].is_zero())
                zs.push_back(Z);

        // Node budget per chk call depends on pop
        u64 per_chk_lim = (pop >= 5) ? 1500 :
                          (pop == 4) ? 4000 :
                          (pop == 3) ? 12000 :
                          (pop == 2) ? 40000 :
                          (pop == 1) ? 250000 : 10000000ULL;
        int max_q = (pop <= 1) ? 24 : 16;

        for (int Z : zs) {
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_lb0).count();
            if (el > lb_sec) { timed_out = true; break; }

            auto Q = select_Q(Z, lb, max_q);
            int cur_L = 0;
            int max_qL = 0;
            for (auto [zp, lp] : Q) max_qL = std::max(max_qL, lp);

            // Minimum L worth proving at this pop level
            int start_L = std::max(4, max_qL + 1);
            if (max_qL >= 4) {
                // Already get lb >= max_qL trivially from Q!
                cur_L = max_qL;
                proofs[Z] = {Z, cur_L, Q, true, 0, {}};
            }
            // For pop==0 we only need L == K_ub
            int target_max_L = (pop == 0) ? K_ub : std::min(K_ub, K_ub - pop + 2);
            // If pop==0 and max_qL < K_ub, jump straight to testing L = K_ub!
            if (pop == 0 && cur_L < K_ub) start_L = K_ub;

            for (int L = start_L; L <= target_max_L; ++L) {
                int K = L - 1;
                bool refuted_all = true;
                u64 tot_n = 0;
                std::vector<u64> tn(L, 0);
                // Check hardest t first (t=1, t=0, t=2, ...) to fail fast!
                std::vector<int> t_order;
                if (L > 1) t_order.push_back(1);
                t_order.push_back(0);
                for (int t = 2; t < L; ++t) t_order.push_back(t);

                for (int t : t_order) {
                    double el2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_lb0).count();
                    if (el2 > lb_sec) { timed_out = true; refuted_all = false; break; }
                    bool res = sol.run_chk(Q, Z, K, t, FF, 1, per_chk_lim);
                    tn[t] = sol.nodes;
                    tot_n += sol.nodes;
                    if (res) { refuted_all = false; break; }
                }
                if (refuted_all) {
                    cur_L = L;
                    proofs[Z] = {Z, cur_L, Q, false, tot_n, tn};
                } else {
                    break;
                }
            }
            lb[Z] = cur_L;
        }
        int cnt_proved = 0, max_l = 0;
        for (int Z : zs) if (lb[Z] > 0) { ++cnt_proved; max_l = std::max(max_l, lb[Z]); }
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_lb0).count();
        std::cerr << "[pop=" << pop << "] proved=" << cnt_proved << "/" << zs.size()
                  << " maxL=" << max_l << " (" << el << "s)\n";
    }

    double t_tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    if (lb[0] < K_ub) {
        std::cout << "FAIL_LB k_ub=" << K_ub << " lb0=" << lb[0] << " t=" << t_tot << "\n";
        return 3;
    }

    // 4. Collect transitive closure of rects needed by Z=0
    std::set<int> needed;
    std::vector<int> stack = {0};
    needed.insert(0);
    while (!stack.empty()) {
        int Z = stack.back(); stack.pop_back();
        for (auto [zp, lp] : proofs[Z].Q) {
            if (!needed.count(zp)) { needed.insert(zp); stack.push_back(zp); }
        }
    }
    // Emit in topological order: pop descending, then Z ascending
    std::vector<int> order(needed.begin(), needed.end());
    std::sort(order.begin(), order.end(), [](int a, int b) {
        int pa = __builtin_popcount(a), pb = __builtin_popcount(b);
        if (pa != pb) return pa > pb;
        return a < b;
    });

    // Optional: emit Lean certificate fragment
    if (!cert_path.empty()) {
        std::ofstream out(cert_path);
        const u64 OKE_THRESH = 6000;      // if total nodes <= 6000, single imp_okE!
        const u64 SHARD_TARGET = 3500;    // target nodes per (H, ph) shard
        const u64 COMP_THRESH = 5000;     // if a single shard > 5000 nodes, split into components

        int n_okE = 0, n_impOf = 0, n_chks = 0, n_comps = 0;

        for (int Z : order) {
            const auto& pr = proofs[Z];
            // def q_Z
            out << "def q_" << Z << " : List (ℕ × ℕ) := [";
            for (size_t i = 0; i < pr.Q.size(); ++i) {
                if (i) out << ", ";
                out << "(" << pr.Q[i].first << ", " << pr.Q[i].second << ")";
            }
            out << "]\n";

            if (pr.trivial_by_Q || pr.total_nodes <= OKE_THRESH) {
                ++n_okE;
                out << "set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n";
                out << "lemma rect_" << Z << " : Imp [] " << Z << " " << pr.L << " :=\n";
                out << "  imp_okE (e := (" << Z << "," << pr.L << ")) (E := []) (Q := q_" << Z
                    << ") (Or.inl rfl) (by decide +kernel) ";
                if (pr.Q.empty()) {
                    out << "(by simp [q_" << Z << "])\n";
                } else {
                    out << "(by\n    intro e he\n    simp only [q_" << Z
                        << ", List.mem_cons, List.not_mem_nil, or_false] at he\n    rcases he with ";
                    for (size_t i = 0; i < pr.Q.size(); ++i) {
                        if (i) out << " | ";
                        out << "rfl";
                    }
                    out << "\n";
                    for (auto [zp, lp] : pr.Q) out << "    · exact rect_" << zp << "\n";
                    out << "  )\n";
                }
            } else {
                ++n_impOf;
                int K = pr.L - 1;
                for (int t = 0; t < pr.L; ++t) {
                    // Decide sharding for (Z, K, t)
                    std::vector<std::pair<HMask, int>> shards;
                    std::vector<u64> shard_nodes;
                    if (pr.t_nodes[t] <= SHARD_TARGET) {
                        shards.push_back({FF, 1});
                        shard_nodes.push_back(pr.t_nodes[t]);
                    } else {
                        // Profile residues for this (Z, K, t)
                        std::memset(sol.res_nodes, 0, sizeof(sol.res_nodes));
                        sol.ph1_nodes = 0;
                        sol.profile_residues = true;
                        sol.run_chk(pr.Q, Z, K, t, FF, 1, 0);
                        sol.profile_residues = false;

                        HMask cur_h{};
                        u64 cur_n = 0;
                        for (int r = 0; r < 214; ++r) {
                            u64 rn = sol.res_nodes[r];
                            if (cur_n > 0 && cur_n + rn > SHARD_TARGET) {
                                shards.push_back({cur_h, 0});
                                shard_nodes.push_back(cur_n);
                                cur_h = HMask{};
                                cur_n = 0;
                            }
                            cur_h.set(r);
                            cur_n += rn;
                        }
                        if (sol.ph1_nodes > SHARD_TARGET && cur_n > 0) {
                            shards.push_back({cur_h, 0});
                            shard_nodes.push_back(cur_n);
                            shards.push_back({HMask{}, 1});
                            shard_nodes.push_back(sol.ph1_nodes);
                        } else {
                            shards.push_back({cur_h, 1});
                            shard_nodes.push_back(cur_n + sol.ph1_nodes);
                        }
                    }

                    for (size_t si = 0; si < shards.size(); ++si) {
                        ++n_chks;
                        std::string hdec = shards[si].first.to_dec();
                        int sph = shards[si].second;
                        if (shard_nodes[si] > COMP_THRESH) {
                            int nsec = (int)std::min<u64>(16, std::max<u64>(4, shard_nodes[si] / SHARD_TARGET + 1));
                            n_comps += nsec;
                            for (int ci = 0; ci < nsec; ++ci) {
                                out << "set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n";
                                out << "lemma chk_" << Z << "_" << t << "_" << si << "_" << ci
                                    << " : component q_" << Z << " " << Z << " " << K << " " << t
                                    << " " << hdec << " " << sph << " " << nsec << " " << ci
                                    << " = false := by decide +kernel\n";
                            }
                            out << "set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n";
                            out << "lemma chk_" << Z << "_" << t << "_" << si
                                << " : chk [] q_" << Z << " " << Z << " " << K << " " << t
                                << " " << hdec << " " << sph << " = false := by\n";
                            out << "  apply components (n := " << nsec << ") (by decide)\n";
                            out << "  intro i hi\n  interval_cases i\n";
                            for (int ci = 0; ci < nsec; ++ci)
                                out << "  · exact chk_" << Z << "_" << t << "_" << si << "_" << ci << "\n";
                        } else {
                            out << "set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n";
                            out << "lemma chk_" << Z << "_" << t << "_" << si
                                << " : chk [] q_" << Z << " " << Z << " " << K << " " << t
                                << " " << hdec << " " << sph << " = false := by decide +kernel\n";
                        }
                    }

                    out << "def m_" << Z << "_" << t << " : List (ℕ × ℕ) := [";
                    for (size_t si = 0; si < shards.size(); ++si) {
                        if (si) out << ", ";
                        out << "(" << shards[si].first.to_dec() << ", " << shards[si].second << ")";
                    }
                    out << "]\n";
                    out << "set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n";
                    out << "lemma grade_" << Z << "_" << t
                        << " : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] q_" << Z
                        << " " << Z << " " << K << " " << t << " p.1 p.2 = false := by\n";
                    out << "  refine ⟨m_" << Z << "_" << t << ", by decide +kernel, ?_⟩\n";
                    out << "  intro p h\n  simp only [m_" << Z << "_" << t
                        << ", List.mem_cons, List.not_mem_nil, or_false] at h\n  rcases h with ";
                    for (size_t si = 0; si < shards.size(); ++si) {
                        if (si) out << " | ";
                        out << "rfl";
                    }
                    out << "\n";
                    for (size_t si = 0; si < shards.size(); ++si)
                        out << "  · exact chk_" << Z << "_" << t << "_" << si << "\n";
                }

                out << "set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n";
                out << "lemma rect_" << Z << " : Imp [] " << Z << " " << pr.L << " := by\n";
                out << "  apply imp_of (Q := q_" << Z << ") (Or.inl rfl) (by decide +kernel) (by decide) ";
                if (pr.Q.empty()) {
                    out << "(by simp [q_" << Z << "])\n";
                } else {
                    out << "(by\n    intro e he\n    simp only [q_" << Z
                        << ", List.mem_cons, List.not_mem_nil, or_false] at he\n    rcases he with ";
                    for (size_t i = 0; i < pr.Q.size(); ++i) {
                        if (i) out << " | ";
                        out << "rfl";
                    }
                    out << "\n";
                    for (auto [zp, lp] : pr.Q) out << "    · exact rect_" << zp << "\n";
                    out << "  )\n";
                }
                out << "  right\n  intro t ht\n  interval_cases t\n";
                for (int t = 0; t < pr.L; ++t) out << "  · exact grade_" << Z << "_" << t << "\n";
            }
        }
        std::cerr << "[CERT] rects=" << order.size() << " (okE=" << n_okE << ", impOf=" << n_impOf
                  << ") chks=" << n_chks << " comps=" << n_comps << "\n";
    }

    // Print machine-readable result to stdout
    std::cout << "OK k=" << K_ub << " rects=" << order.size() << " nodes0=" << proofs[0].total_nodes
              << " t=" << t_tot << "\n";
    std::cout << "NN " << inst.NN << "\n";
    std::cout << "AA " << to_hex_bw(inst.AA) << "\n";
    std::cout << "HX " << to_hex_bw(inst.HX) << "\n";
    std::cout << "HY " << to_hex_bw(inst.HY) << "\n";
    std::cout << "SEGSX [";
    for (size_t i = 0; i < inst.segsX.size(); ++i) {
        if (i) std::cout << ", ";
        std::cout << "(" << inst.segsX[i].first << ", " << inst.segsX[i].second << ")";
    }
    std::cout << "]\n";
    std::cout << "SEGSY [";
    for (size_t i = 0; i < inst.segsY.size(); ++i) {
        if (i) std::cout << ", ";
        std::cout << "(" << inst.segsY[i].first << ", " << inst.segsY[i].second << ")";
    }
    std::cout << "]\n";
    std::cout << "RAWP [";
    for (int i = 0; i < 10; ++i) {
        if (i) std::cout << ", ";
        std::cout << to_hex_dw(inst.rawP[i]);
    }
    std::cout << "]\n";
    std::cout << "WIT ⟨[";
    for (size_t i = 0; i < best_c.gates.size(); ++i) {
        if (i) std::cout << ", ";
        const auto& g = best_c.gates[i];
        const char* op = (g.op == 0) ? ".and" : (g.op == 1 ? ".or" : ".not");
        if (g.op == 2) std::cout << "⟨" << op << ", [" << g.a << "]⟩";
        else std::cout << "⟨" << op << ", [" << g.a << ", " << g.b << "]⟩";
    }
    std::cout << "], " << best_c.out << "⟩\n";
    return 0;
}
