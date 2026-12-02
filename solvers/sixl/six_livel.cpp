// six_livel <T> <vmax> [seconds]
// Exact 6x6 monotone circuit solver using DNF+CGP upper bound and LiveL + gkey + chk lower bound DAG.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <chrono>
#include <string>

using u64 = uint64_t;
using std::vector;

static constexpr u64 ALL36 = (1ULL << 36) - 1;
static u64 IN36[12];
static auto T_START = std::chrono::steady_clock::now();
static double TOTAL_LIM = 30.0;

static double elapsed() {
  return std::chrono::duration<double>(std::chrono::steady_clock::now() - T_START).count();
}

static u64 rng_s = 88172645463325252ULL;
static inline u64 rnd() {
  rng_s ^= rng_s << 13;
  rng_s ^= rng_s >> 7;
  rng_s ^= rng_s << 17;
  return rng_s;
}

// --- Phase 1: DNF + Lexicographic CGP Upper Bound (from minc6p2.cpp) ---
struct Gate { int op, a, b; };
struct CGP { int K; unsigned char op[36], a[36], b[36]; };

static inline int active_count(const CGP& g, int out_i) {
  u64 used = 1ULL << (12 + out_i);
  int cnt = 0;
  for (int i = out_i; i >= 0; i--) {
    if ((used >> (12 + i)) & 1ULL) {
      cnt++;
      used |= (1ULL << g.a[i]) | (1ULL << g.b[i]);
    }
  }
  return cnt;
}

static vector<Gate> extract_gates(const CGP& g, int out_i) {
  u64 used = 1ULL << (12 + out_i);
  for (int i = out_i; i >= 0; i--) {
    if ((used >> (12 + i)) & 1ULL) used |= (1ULL << g.a[i]) | (1ULL << g.b[i]);
  }
  int mp[50];
  for (int i = 0; i < 12; i++) mp[i] = i;
  vector<Gate> res;
  for (int i = 0; i <= out_i; i++) if ((used >> (12 + i)) & 1ULL) {
    mp[12 + i] = 12 + (int)res.size();
    res.push_back({g.op[i], mp[g.a[i]], mp[g.b[i]]});
  }
  return res;
}

static inline int eval_lex(const CGP& g, u64 T, u64* w, int& bidx) {
  int bf = 37;
  bidx = g.K - 1;
  for (int i = 0; i < g.K; i++) {
    u64 x = w[g.a[i]], y = w[g.b[i]];
    u64 v = g.op[i] ? (x | y) : (x & y);
    w[12 + i] = v;
    int f = __builtin_popcountll((v ^ T) & ALL36);
    if (f < bf) {
      bf = f;
      bidx = i;
    } else if (f == 0 && bf == 0) {
      if (active_count(g, i) < active_count(g, bidx)) bidx = i;
    }
  }
  if (bf == 0) return active_count(g, bidx);
  return 64 * bf + 36;
}

static vector<Gate> build_dnf(u64 T) {
  auto make_one = [&](bool by_col) {
    vector<Gate> g;
    vector<int> terms;
    u64 pat[6] = {0};
    for (int i = 0; i < 6; i++)
      for (int j = 0; j < 6; j++) {
        int bit = by_col ? ((T >> (6*j + i)) & 1ULL) : ((T >> (6*i + j)) & 1ULL);
        if (bit) pat[i] |= 1ULL << j;
      }
    bool done[6] = {false};
    for (int i = 0; i < 6; i++) {
      if (done[i] || pat[i] == 0) continue;
      vector<int> same;
      for (int i2 = i; i2 < 6; i2++) if (pat[i2] == pat[i]) { same.push_back(i2); done[i2] = true; }
      int rwire = (by_col ? 6 : 0) + same[0];
      for (size_t k = 1; k < same.size(); k++) {
        g.push_back({1, rwire, (by_col ? 6 : 0) + same[k]});
        rwire = 12 + (int)g.size() - 1;
      }
      if (pat[i] == 63) {
        terms.push_back(rwire);
      } else {
        int cwire = -1;
        for (int j = 0; j < 6; j++) if ((pat[i] >> j) & 1) {
          int wj = (by_col ? 0 : 6) + j;
          if (cwire < 0) cwire = wj;
          else { g.push_back({1, cwire, wj}); cwire = 12 + (int)g.size() - 1; }
        }
        g.push_back({0, rwire, cwire});
        terms.push_back(12 + (int)g.size() - 1);
      }
    }
    if (terms.empty()) return g;
    int acc = terms[0];
    for (size_t k = 1; k < terms.size(); k++) {
      g.push_back({1, acc, terms[k]});
      acc = 12 + (int)g.size() - 1;
    }
    return g;
  };
  auto r = make_one(false), c = make_one(true);
  return (r.size() <= c.size()) ? r : c;
}

static void lex_cgp_search(u64 T, double lim_s, vector<Gate>& best_gates, int& ub) {
  u64 w[50];
  memcpy(w, IN36, sizeof(IN36));
  auto t0 = std::chrono::steady_clock::now();
  const int K = 28;
  long it = 0;
  int chain = 0;
  while (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() < lim_s) {
    CGP cur; cur.K = K;
    if ((chain % 3 == 0) && !best_gates.empty() && (int)best_gates.size() <= K) {
      int n = (int)best_gates.size();
      for (int i = 0; i < n; i++) {
        cur.op[i] = best_gates[i].op;
        cur.a[i] = best_gates[i].a;
        cur.b[i] = best_gates[i].b;
      }
      for (int i = n; i < K; i++) {
        int W = 12 + i;
        cur.op[i] = rnd() & 1; cur.a[i] = rnd() % W; cur.b[i] = rnd() % W;
      }
    } else {
      for (int i = 0; i < K; i++) {
        int W = 12 + i;
        cur.op[i] = rnd() & 1; cur.a[i] = rnd() % W; cur.b[i] = rnd() % W;
      }
    }
    chain++;
    int bidx;
    int bf = eval_lex(cur, T, w, bidx);
    if (bf < 64 && bf < ub) { ub = bf; best_gates = extract_gates(cur, bidx); }
    long since = 0;
    while (since < 180000) {
      for (int l = 0; l < 4; l++) {
        CGP c = cur;
        int m = 1 + (rnd() % 3);
        for (int t = 0; t < m; t++) {
          int i = rnd() % K; int r = rnd() % 3; int W = 12 + i;
          if (r == 0) c.op[i] ^= 1;
          else if (r == 1) c.a[i] = rnd() % W;
          else c.b[i] = rnd() % W;
        }
        int cidx;
        int f = eval_lex(c, T, w, cidx);
        it++;
        if (f <= bf) {
          if (f < bf) {
            since = 0;
            if (f < 64 && f < ub) { ub = f; best_gates = extract_gates(c, cidx); }
          }
          cur = c; bf = f; bidx = cidx;
        }
      }
      since += 4;
      if ((it & 0x3ffff) == 0) {
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= lim_s) return;
      }
    }
  }
}

// --- Phase 2: Exact mirror of Lean's `chk` (LiveL + gkey + packed Q budgets) ---
static constexpr int MAX_WORDS = 6; // up to 60 elements in Q (10 x 6-bit lanes per u64)
static constexpr int MAX_Q = MAX_WORDS * 10;

struct PVec {
  u64 w[MAX_WORDS];
};

static int NWORDS = 0;
static PVec G_GUARD;

static inline bool pvec_ok(const PVec& z) {
  for (int i = 0; i < NWORDS; i++) if ((z.w[i] & G_GUARD.w[i]) != G_GUARD.w[i]) return false;
  return true;
}
static inline PVec pvec_sub(const PVec& a, const PVec& b) {
  PVec r;
  for (int i = 0; i < NWORDS; i++) r.w[i] = a.w[i] - b.w[i];
  return r;
}
static inline PVec pvec_and(const PVec& a, const PVec& b) {
  PVec r;
  for (int i = 0; i < NWORDS; i++) r.w[i] = a.w[i] & b.w[i];
  return r;
}
static inline PVec pvec_or(const PVec& a, const PVec& b) {
  PVec r;
  for (int i = 0; i < NWORDS; i++) r.w[i] = a.w[i] | b.w[i];
  return r;
}
static inline PVec pvec_mid_z(const PVec& z, const PVec& ac, const PVec& cc, const PVec& xy) {
  PVec r;
  for (int i = 0; i < NWORDS; i++) r.w[i] = (z.w[i] + (ac.w[i] & cc.w[i])) - xy.w[i];
  return r;
}

struct Wire {
  u64 tt, aux;
  PVec a, b, c;
  uint8_t r;
};

struct XWire {
  int idx; // index into v
  u64 x, y;
};

struct HMask {
  u64 w[6]; // 384 bits (max gkey = 377)
  bool test(int k) const { return (w[k >> 6] >> (k & 63)) & 1ULL; }
  void set(int k) { w[k >> 6] |= 1ULL << (k & 63); }
  void clear() { memset(w, 0, sizeof(w)); }
  void set_all_ff() {
    for (int i = 0; i < 5; i++) w[i] = ~0ULL;
    w[5] = (1ULL << 60) - 1; // 380 bits = 95 hex 'f's (FF in six14.lean)
  }
  bool is_ff() const {
    for (int i = 0; i < 5; i++) if (w[i] != ~0ULL) return false;
    return w[5] == ((1ULL << 60) - 1);
  }
  std::string to_hex() const {
    int top = 5;
    while (top > 0 && w[top] == 0) top--;
    char buf[128];
    int pos = snprintf(buf, sizeof(buf), "0x%llx", (unsigned long long)w[top]);
    for (int i = top - 1; i >= 0; i--) {
      pos += snprintf(buf + pos, sizeof(buf) - pos, "%016llx", (unsigned long long)w[i]);
    }
    return std::string(buf);
  }
};

static inline int gkey(int ra, int rb, bool d) {
  int lo = ra <= rb ? ra : rb;
  int hi = ra <= rb ? rb : ra;
  return lo * 32 + hi * 2 + (d ? 1 : 0);
}

static inline u64 auxOf(bool mode, u64 dom, u64 tt) {
  return mode ? (tt & dom) : (dom ^ (tt & dom));
}

struct ChkCtx {
  u64 T, mz, tm, fm, dom;
  bool mode;
  u64 bits[36];
  int nbits;
  int K;
  HMask H1, H2;
  int ph2;
  long nodes;
  long node_lim;
  bool aborted;

  // Compute xs (exact mirror of withXs). Returns false if not separable.
  bool build_xs(const Wire* v, int n, XWire* xs) {
    u64 uf_tb[36], uf_m[36];
    int nuf = 0;
    if (!mode) {
      for (int bi = 0; bi < nbits; bi++) {
        u64 tb = bits[bi], z1 = 0, z2 = 0;
        for (int i = 0; i < n; i++) {
          if (v[i].tt & tb) {
            z2 |= (z1 & v[i].aux);
            z1 |= v[i].aux;
          }
        }
        if (z1 != dom) return false;
        u64 uf = dom ^ z2;
        if (uf) { uf_tb[nuf] = tb; uf_m[nuf] = uf; nuf++; }
      }
      for (int i = 0; i < n; i++) {
        u64 x = 0, y = 0, tt = v[i].tt, aux = v[i].aux;
        for (int j = 0; j < nuf; j++) {
          if (tt & uf_tb[j]) {
            u64 u = uf_m[j] & aux;
            if (u) { x |= uf_tb[j]; y |= u; }
          }
        }
        xs[i] = {i, x, y};
      }
    } else {
      for (int bi = 0; bi < nbits; bi++) {
        u64 fb = bits[bi], o1 = 0, o2 = 0;
        for (int i = 0; i < n; i++) {
          if ((v[i].tt & fb) == 0) {
            o2 |= (o1 & v[i].aux);
            o1 |= v[i].aux;
          }
        }
        if (o1 != dom) return false;
        u64 ut = dom ^ o2;
        if (ut) { uf_tb[nuf] = fb; uf_m[nuf] = ut; nuf++; }
      }
      for (int i = 0; i < n; i++) {
        u64 x = 0, y = 0, tt = v[i].tt, aux = v[i].aux;
        for (int j = 0; j < nuf; j++) {
          if ((tt & uf_tb[j]) == 0) {
            u64 u = uf_m[j] & aux;
            if (u) { x |= u; y |= uf_tb[j]; }
          }
        }
        xs[i] = {i, x, y};
      }
    }
    return true;
  }

  static inline bool hit(const XWire& a, const XWire& b) {
    return (a.x & b.x) != 0 && (a.y & b.y) != 0;
  }

  // Exact mirror of tst(e, n, xs): returns -1 if pruned (false), else y in {0, 1}
  int run_tst(int e, int n, const XWire* xs) {
    // Collect active wires (x != 0)
    int act[32], na = 0;
    for (int i = 0; i < n; i++) if (xs[i].x != 0) act[na++] = i;
    if (n == e) {
      for (int i = 0; i < na; i++)
        for (int j = i + 1; j < na; j++)
          if (hit(xs[act[i]], xs[act[j]])) return -1;
      return 0;
    }
    if (n + 1 == e) {
      // bipStar: build adjacency, check bipartite and starCm
      uint32_t adj[32] = {0};
      for (int i = 0; i < na; i++)
        for (int j = i + 1; j < na; j++)
          if (hit(xs[act[i]], xs[act[j]])) {
            adj[i] |= 1u << j;
            adj[j] |= 1u << i;
          }
      int col[32];
      for (int i = 0; i < na; i++) col[i] = -1;
      int non_triv_comps = 0;
      bool is_star = true;
      int q[32];
      for (int i = 0; i < na; i++) {
        if (col[i] != -1) continue;
        col[i] = 0;
        int qh = 0, qt = 0;
        q[qt++] = i;
        int c0 = 0, c1 = 0;
        while (qh < qt) {
          int u = q[qh++];
          if (col[u] == 0) c0++; else c1++;
          uint32_t m = adj[u];
          while (m) {
            int w = __builtin_ctz(m);
            m &= m - 1;
            if (col[w] == -1) { col[w] = col[u] ^ 1; q[qt++] = w; }
            else if (col[w] == col[u]) return -1; // odd cycle!
          }
        }
        if (c1 > 0) {
          non_triv_comps++;
          if (non_triv_comps > 1 || (c0 > 1 && c1 > 1)) is_star = false;
        }
      }
      return is_star ? 0 : 1;
    }
    if (n + 2 == e) {
      // hasK4Inc
      uint32_t adj[32] = {0};
      for (int i = 0; i < na; i++)
        for (int j = i + 1; j < na; j++)
          if (hit(xs[act[i]], xs[act[j]])) {
            adj[i] |= 1u << j;
            adj[j] |= 1u << i;
          }
      for (int i = 0; i < na; i++) {
        uint32_t m1 = adj[i] & ~((1u << (i + 1)) - 1);
        while (m1) {
          int j = __builtin_ctz(m1); m1 &= m1 - 1;
          uint32_t m2 = m1 & adj[j];
          while (m2) {
            int k = __builtin_ctz(m2); m2 &= m2 - 1;
            if (m2 & adj[k]) return -1;
          }
        }
      }
      return 0;
    }
    return 0;
  }

  // Insert o into sorted v[0..n-1], returning false if duplicate tt
  static inline bool ins_wire(const Wire* v, int n, const Wire& o, Wire* out) {
    int pos = 0;
    while (pos < n && v[pos].tt < o.tt) { out[pos] = v[pos]; pos++; }
    if (pos < n && v[pos].tt == o.tt) return false;
    out[pos] = o;
    for (int i = pos; i < n; i++) out[i + 1] = v[i];
    return true;
  }

  static inline int rm_wires(const Wire* v, int n, u64 x, u64 y, Wire* out) {
    int m = 0;
    for (int i = 0; i < n; i++) {
      if (v[i].tt != x && v[i].tt != y) out[m++] = v[i];
    }
    return m;
  }

  // Helper to run kids and invoke continuation
  template<typename F>
  bool do_mid(const Wire* v, int n, int e, const PVec& z, const Wire& a, const Wire& c,
              bool oa, bool oc, u64 tt, const PVec& x, const PVec& y, F&& cont) {
    if (tt == 0 || tt == mz) return false;
    PVec xy = pvec_or(x, y);
    PVec z1 = pvec_mid_z(z, a.c, c.c, xy);
    if (!pvec_ok(z1)) return false;

    Wire o;
    o.tt = tt;
    o.aux = auxOf(mode, dom, tt);
    o.a = x; o.b = y; o.c = xy; o.r = 0;

    Wire v_ins[36];
    if (!ins_wire(v, n, o, v_ins)) return false;
    int ni = n + 1;
    Wire v_ch[36];

    // 1. drop both (oa && oc)
    if (oa && oc) {
      int m = rm_wires(v_ins, ni, a.tt, c.tt, v_ch);
      if (cont(z1, v_ch, m)) return true;
      if (aborted) return false;
    }
    if (n <= e) {
      // 2. drop c (keep a): z1 - a.c
      if (oc) {
        PVec za = pvec_sub(z1, a.c);
        if (pvec_ok(za)) {
          int m = rm_wires(v_ins, ni, c.tt, c.tt, v_ch);
          if (cont(za, v_ch, m)) return true;
          if (aborted) return false;
        }
      }
      // 3. drop a (keep c): z1 - c.c
      if (oa) {
        PVec zc = pvec_sub(z1, c.c);
        if (pvec_ok(zc)) {
          int m = rm_wires(v_ins, ni, a.tt, a.tt, v_ch);
          if (cont(zc, v_ch, m)) return true;
          if (aborted) return false;
        }
      }
    }
    if (n + 1 <= e) {
      // 4. keep both: z1 - a.c - c.c
      PVec zb = pvec_sub(pvec_sub(z1, a.c), c.c);
      if (pvec_ok(zb)) {
        if (cont(zb, v_ins, ni)) return true;
        if (aborted) return false;
      }
    }
    return false;
  }

  template<typename F>
  bool try_pair_P(const Wire* v, int n, int e, const PVec& z, const XWire& ax, const XWire& cx, u64 ls0, F&& cont) {
    const Wire& a = v[ax.idx];
    const Wire& c = v[cx.idx];
    // AND
    {
      bool oa = (ax.x & c.tt) == ax.x;
      bool oc = (cx.x & a.tt) == cx.x;
      bool allow = (n > e) ? (oa && oc) : (n == e ? (oa || oc) : true);
      if (allow) {
        u64 tt = a.tt & c.tt;
        if (ls0 == 0 || a.tt == ls0 || c.tt == ls0 || tt > ls0) {
          PVec x = pvec_or(a.a, c.a), y = pvec_and(a.b, c.b);
          if (do_mid(v, n, e, z, a, c, oa, oc, tt, x, y, [&](const PVec& nz, const Wire* nv, int nn) {
            return cont(tt, nz, nv, nn);
          })) return true;
          if (aborted) return false;
        }
      }
    }
    // OR
    {
      bool oa = (ax.y & c.tt) == 0;
      bool oc = (cx.y & a.tt) == 0;
      bool allow = (n > e) ? (oa && oc) : (n == e ? (oa || oc) : true);
      if (allow) {
        u64 tt = a.tt | c.tt;
        if (ls0 == 0 || a.tt == ls0 || c.tt == ls0 || tt > ls0) {
          PVec x = pvec_and(a.a, c.a), y = pvec_or(a.b, c.b);
          if (do_mid(v, n, e, z, a, c, oa, oc, tt, x, y, [&](const PVec& nz, const Wire* nv, int nn) {
            return cont(tt, nz, nv, nn);
          })) return true;
          if (aborted) return false;
        }
      }
    }
    return false;
  }

  template<typename F>
  bool try_pair_O(const Wire* v, int n, int e, const PVec& z, const XWire& ax, const XWire& cx,
                  int lb, const HMask* H, F&& cont) {
    const Wire& a = v[ax.idx];
    const Wire& c = v[cx.idx];
    // AND
    {
      int gk = gkey(a.r, c.r, false);
      if (gk >= lb && (!H || H->test(gk))) {
        bool oa = (ax.x & c.tt) == ax.x;
        bool oc = (cx.x & a.tt) == cx.x;
        bool allow = (n > e) ? (oa && oc) : (n == e ? (oa || oc) : true);
        if (allow) {
          u64 tt = a.tt & c.tt;
          PVec x = pvec_or(a.a, c.a), y = pvec_and(a.b, c.b);
          if (do_mid(v, n, e, z, a, c, oa, oc, tt, x, y, [&](const PVec& nz, const Wire* nv, int nn) {
            return cont(gk + 1, nz, nv, nn);
          })) return true;
          if (aborted) return false;
        }
      }
    }
    // OR
    {
      int gk = gkey(a.r, c.r, true);
      if (gk >= lb && (!H || H->test(gk))) {
        bool oa = (ax.y & c.tt) == 0;
        bool oc = (cx.y & a.tt) == 0;
        bool allow = (n > e) ? (oa && oc) : (n == e ? (oa || oc) : true);
        if (allow) {
          u64 tt = a.tt | c.tt;
          PVec x = pvec_and(a.a, c.a), y = pvec_or(a.b, c.b);
          if (do_mid(v, n, e, z, a, c, oa, oc, tt, x, y, [&](const PVec& nz, const Wire* nv, int nn) {
            return cont(gk + 1, nz, nv, nn);
          })) return true;
          if (aborted) return false;
        }
      }
    }
    return false;
  }

  bool nodeP(int k1, int e, int n, u64 ls0, const PVec& z, const Wire* v, const XWire* xs) {
    int fr[36], nfr = 0, fs[36], nfs = 0;
    for (int i = 0; i < n; i++) {
      if (v[i].r == 0) fr[nfr++] = i; else fs[nfs++] = i;
    }
    auto cont = [&](u64 tt, const PVec& nz, const Wire* nv, int nn) {
      return look(k1, tt, nz, nv, nn);
    };
    for (int i = 0; i < nfr; i++)
      for (int j = i + 1; j < nfr; j++) {
        if (try_pair_P(v, n, e, z, xs[fr[i]], xs[fr[j]], ls0, cont)) return true;
        if (aborted) return false;
      }
    for (int i = 0; i < nfr; i++)
      for (int j = 0; j < nfs; j++) {
        if (try_pair_P(v, n, e, z, xs[fr[i]], xs[fs[j]], ls0, cont)) return true;
        if (aborted) return false;
      }
    return false;
  }

  template<typename F>
  bool nodeO_gen(int e, int n, int lb, const HMask* H, const PVec& z, const Wire* v, const XWire* xs, F&& cont) {
    int fs[36], nfs = 0;
    for (int i = 0; i < n; i++) if (v[i].r != 0) fs[nfs++] = i;
    for (int i = 0; i < nfs; i++)
      for (int j = i + 1; j < nfs; j++) {
        if (try_pair_O(v, n, e, z, xs[fs[i]], xs[fs[j]], lb, H, cont)) return true;
        if (aborted) return false;
      }
    return false;
  }

  bool look(int k, u64 ls0, const PVec& z, const Wire* v, int n) {
    if (++nodes > node_lim) { aborted = true; return false; }
    if (n <= 1) return true;
    XWire xs[36];
    if (!build_xs(v, n, xs)) return false;
    int y = run_tst(k + 1, n, xs);
    if (y < 0) return false;
    int k1 = k - 1;
    int e = k - y;
    return nodeP(k1, e, n, ls0, z, v, xs);
  }

  bool look1(int k, int lb, const PVec& z, const Wire* v, int n) {
    if (++nodes > node_lim) { aborted = true; return false; }
    if (n <= 1) return true;
    XWire xs[36];
    if (!build_xs(v, n, xs)) return false;
    int y = run_tst(k + 1, n, xs);
    if (y < 0) return false;
    int k1 = k - 1;
    int e = k - y;
    if (nodeO_gen(e, n, lb, nullptr, z, v, xs, [&](int nl, const PVec& nz, const Wire* nv, int nn) {
      return look1(k1, nl, nz, nv, nn);
    })) return true;
    if (aborted) return false;
    return nodeP(k1, e, n, 0, z, v, xs);
  }

  bool topC2(int k, int lb, const PVec& z, const Wire* v, int n) {
    if (++nodes > node_lim) { aborted = true; return false; }
    if (n <= 1) return true;
    XWire xs[36];
    if (!build_xs(v, n, xs)) return false;
    int y = run_tst(k + 1, n, xs);
    if (y < 0) return false;
    int k1 = k - 1;
    int e = k - y;
    if (nodeO_gen(e, n, lb, &H2, z, v, xs, [&](int nl, const PVec& nz, const Wire* nv, int nn) {
      return look1(k1, nl, nz, nv, nn);
    })) return true;
    if (aborted) return false;
    if (ph2 == 1) return nodeP(k1, e, n, 0, z, v, xs);
    return false;
  }

  bool topC(const PVec& z, const Wire* v, int n) {
    if (++nodes > node_lim) { aborted = true; return false; }
    if (n <= 1) return true;
    XWire xs[36];
    if (!build_xs(v, n, xs)) return false;
    int y = run_tst(K + 1, n, xs);
    if (y < 0) return false;
    int k1 = K - 1;
    int e = K - y;
    return nodeO_gen(e, n, 0, &H1, z, v, xs, [&](int nl, const PVec& nz, const Wire* nv, int nn) {
      return topC2(k1, nl, nz, nv, nn);
    });
  }

  bool anySub(const Wire* avl, int navl, int idx, int n, const PVec& z, Wire* acc) {
    if (aborted) return false;
    if (idx == navl) {
      if (n >= 2) return topC(z, acc, n);
      return false;
    }
    if (n + 1 <= K + 1) {
      PVec z1 = pvec_sub(z, avl[idx].c);
      if (pvec_ok(z1)) {
        acc[n] = avl[idx];
        if (anySub(avl, navl, idx + 1, n + 1, z1, acc)) return true;
        if (aborted) return false;
      }
    }
    return anySub(avl, navl, idx + 1, n, z, acc);
  }
};

struct QEntry {
  u64 mz;
  int L;
  int node_id;
};

// Returns: 0 = proved false (Imp mz (K+1) holds!), 1 = returned true (not proved), -1 = aborted (node_lim)
static int run_chk(u64 T, const vector<QEntry>& Q, u64 mz, int K,
                   const HMask& H1, const HMask& H2, int ph2,
                   long node_lim, long& out_nodes) {
  out_nodes = 0;
  u64 tm = T & mz;
  u64 fm = mz ^ tm;
  if (tm == 0 || tm == mz) return 1;
  for (int i = 0; i < 12; i++) if ((IN36[i] & mz) == tm) return 1;

  int nq = (int)Q.size();
  NWORDS = (nq + 9) / 10;
  if (NWORDS > MAX_WORDS) return -1;
  memset(&G_GUARD, 0, sizeof(G_GUARD));
  PVec B;
  memset(&B, 0, sizeof(B));
  for (int i = 0; i < nq; i++) {
    int wi = i / 10, sh = (i % 10) * 6;
    G_GUARD.w[wi] |= (32ULL << sh);
    int sl = (K >= Q[i].L) ? (K - Q[i].L) : 0;
    B.w[wi] |= ((u64)(32 + sl) << sh);
  }

  ChkCtx ctx;
  ctx.T = T; ctx.mz = mz; ctx.tm = tm; ctx.fm = fm;
  int nt = __builtin_popcountll(tm), nf = __builtin_popcountll(fm);
  ctx.mode = (nf < nt);
  ctx.dom = ctx.mode ? tm : fm;
  u64 bm = ctx.mode ? fm : tm;
  ctx.nbits = 0;
  for (int i = 0; i < 36; i++) if ((bm >> i) & 1ULL) ctx.bits[ctx.nbits++] = 1ULL << i;
  ctx.K = K; ctx.H1 = H1; ctx.H2 = H2; ctx.ph2 = ph2;
  ctx.nodes = 0; ctx.node_lim = node_lim; ctx.aborted = false;

  // Build avl (sorted by tt ascending, deduplicated, r = 1-based first index in IN36)
  Wire avl[12];
  int navl = 0;
  for (int i = 0; i < 12; i++) {
    u64 tt = IN36[i] & mz;
    if (tt == 0 || tt == mz) continue;
    bool dup = false;
    for (int j = 0; j < navl; j++) if (avl[j].tt == tt) { dup = true; break; }
    if (dup) continue;
    Wire w;
    w.tt = tt;
    w.aux = auxOf(ctx.mode, ctx.dom, tt);
    memset(&w.a, 0, sizeof(w.a));
    memset(&w.b, 0, sizeof(w.b));
    memset(&w.c, 0, sizeof(w.c));
    for (int qi = 0; qi < nq; qi++) {
      int wi = qi / 10, sh = (qi % 10) * 6;
      u64 m = Q[qi].mz;
      if ((tt & m) == 0) w.a.w[wi] |= (1ULL << sh);
      if ((tt & m) == m) w.b.w[wi] |= (1ULL << sh);
    }
    w.c = pvec_or(w.a, w.b);
    w.r = (uint8_t)(i + 1); // first occurrence in IN36!
    avl[navl++] = w;
  }
  std::sort(avl, avl + navl, [](const Wire& a, const Wire& b) { return a.tt < b.tt; });

  Wire acc[36];
  bool res = ctx.anySub(avl, navl, 0, 0, B, acc);
  out_nodes = ctx.nodes;
  if (ctx.aborted) return -1;
  return res ? 1 : 0;
}

// --- Phase 3: Bottom-Up Rectangular Submatrix DP ---
struct ProofNode {
  u64 mz;
  int L;
  vector<int> q_ids; // indices into proof_nodes
  vector<std::tuple<HMask, HMask, int>> chunks;
  long nodes;
};

static inline u64 rect_mask(int rm, int cm) {
  u64 m = 0;
  for (int r = 0; r < 6; r++) if ((rm >> r) & 1)
    for (int c = 0; c < 6; c++) if ((cm >> c) & 1)
      m |= 1ULL << (6 * r + c);
  return m;
}

// Check if row r or col c is forced in rectangular submatrix (rm, cm)
static bool is_row_forced(u64 T, int rm, int cm, int r) {
  for (int c = 0; c < 6; c++) if ((cm >> c) & 1) {
    if ((T >> (6 * r + c)) & 1ULL) {
      for (int r2 = 0; r2 < 6; r2++) if (((rm >> r2) & 1) && r2 != r) {
        if (((T >> (6 * r2 + c)) & 1ULL) == 0) return true;
      }
    }
  }
  return false;
}
static bool is_col_forced(u64 T, int rm, int cm, int c) {
  for (int r = 0; r < 6; r++) if ((rm >> r) & 1) {
    if ((T >> (6 * r + c)) & 1ULL) {
      for (int c2 = 0; c2 < 6; c2++) if (((cm >> c2) & 1) && c2 != c) {
        if (((T >> (6 * r + c2)) & 1ULL) == 0) return true;
      }
    }
  }
  return false;
}

// Split H1 into chunks so each chunk has <= chunk_node_lim nodes (for Lean kernel comfort)
static vector<std::tuple<HMask, HMask, int>> build_chunks(
    u64 T, const vector<QEntry>& Q, u64 mz, int K, long total_nodes, long chunk_lim) {
  HMask FF; FF.set_all_ff();
  if (total_nodes <= chunk_lim) {
    return {{FF, FF, 1}};
  }
  // Collect all 132 keys in allKeys
  vector<int> keys;
  for (int i = 0; i < 12; i++)
    for (int j = i + 1; j < 12; j++) {
      keys.push_back(gkey(i + 1, j + 1, false));
      keys.push_back(gkey(i + 1, j + 1, true));
    }
  // Measure per-key nodes and greedily pack into chunks
  vector<std::tuple<HMask, HMask, int>> res;
  HMask cur; cur.clear();
  long cur_n = 0;
  for (int k : keys) {
    HMask single; single.clear(); single.set(k);
    long kn = 0;
    run_chk(T, Q, mz, K, single, FF, 1, chunk_lim * 20, kn);
    if (cur_n > 0 && cur_n + kn > chunk_lim) {
      res.push_back({cur, FF, 1});
      cur.clear(); cur_n = 0;
    }
    cur.set(k);
    cur_n += kn;
  }
  if (cur_n > 0) res.push_back({cur, FF, 1});
  if (res.empty()) res.push_back({FF, FF, 1});
  return res;
}

int main(int argc, char** argv) {
  if (argc < 3) {
    fprintf(stderr, "usage: six_livel <T> <vmax> [seconds]\n");
    return 1;
  }
  u64 T = std::strtoull(argv[1], nullptr, 10);
  int vmax = std::atoi(argv[2]);
  if (argc >= 4) TOTAL_LIM = std::atof(argv[3]);

  for (int i = 0; i < 6; i++) {
    IN36[i] = 0x3fULL << (6 * i);
    IN36[6 + i] = 0x41041041ULL << i;
  }

  // Phase 1: Upper bound
  vector<Gate> best_gates = build_dnf(T);
  int ub = (int)best_gates.size();
  double cgp_lim = std::min(1.5, TOTAL_LIM * 0.15);
  lex_cgp_search(T, cgp_lim, best_gates, ub);
  if (ub > vmax && elapsed() < TOTAL_LIM * 0.35) {
    lex_cgp_search(T, std::min(2.5, TOTAL_LIM * 0.2), best_gates, ub);
  }
  if (ub > vmax) {
    fprintf(stderr, "NO_UB ub=%d > vmax=%d\n", ub, vmax);
    return 2;
  }

  // Verify witness
  {
    u64 w[64];
    memcpy(w, IN36, sizeof(IN36));
    for (int i = 0; i < ub; i++) {
      w[12 + i] = best_gates[i].op ? (w[best_gates[i].a] | w[best_gates[i].b])
                                   : (w[best_gates[i].a] & w[best_gates[i].b]);
    }
    if (w[12 + ub - 1] != T) {
      fprintf(stderr, "WITNESS_MISMATCH\n");
      return 3;
    }
  }

  // Phase 2: Bottom-up DP over rectangular submatrices (rm, cm) in 1..63 x 1..63
  // lb[rm][cm] = best proved Imp (rect_mask(rm, cm)) L
  // pid[rm][cm] = index in proof_nodes (-1 if none)
  // is_direct[rm][cm] = true if pid was proved directly for (rm,cm) (not inherited)
  static int lb[64][64];
  static int pid[64][64];
  memset(lb, 0, sizeof(lb));
  for (int r = 0; r < 64; r++) for (int c = 0; c < 64; c++) pid[r][c] = -1;

  vector<ProofNode> pnodes;
  HMask FF; FF.set_all_ff();

  // Group (rm, cm) by popcount(rm) + popcount(cm)
  vector<std::pair<int, int>> by_sz[13];
  for (int rm = 1; rm < 64; rm++) {
    int nr = __builtin_popcount(rm);
    if (nr < 2) continue;
    for (int cm = 1; cm < 64; cm++) {
      int nc = __builtin_popcount(cm);
      if (nc < 2) continue;
      by_sz[nr + nc].push_back({rm, cm});
    }
  }

  int win_pid = -1;

  auto try_prove = [&](int rm, int cm, int K, long node_lim, bool allow_big_q) -> int {
    u64 mz = rect_mask(rm, cm);
    int nr = __builtin_popcount(rm), nc = __builtin_popcount(cm);
    // 1. Check single forced-row / forced-col peel first (0-node instant win!)
    for (int r = 0; r < 6; r++) if ((rm >> r) & 1) {
      int rm2 = rm ^ (1 << r);
      if (lb[rm2][cm] == K && pid[rm2][cm] >= 0 && is_row_forced(T, rm, cm, r)) {
        vector<QEntry> Q = {{pnodes[pid[rm2][cm]].mz, lb[rm2][cm], pid[rm2][cm]}};
        long nd = 0;
        if (run_chk(T, Q, mz, K, FF, FF, 1, 5000, nd) == 0) {
          int id = (int)pnodes.size();
          pnodes.push_back({mz, K + 1, {pid[rm2][cm]}, {{FF, FF, 1}}, nd});
          return id;
        }
      }
    }
    for (int c = 0; c < 6; c++) if ((cm >> c) & 1) {
      int cm2 = cm ^ (1 << c);
      if (lb[rm][cm2] == K && pid[rm][cm2] >= 0 && is_col_forced(T, rm, cm, c)) {
        vector<QEntry> Q = {{pnodes[pid[rm][cm2]].mz, lb[rm][cm2], pid[rm][cm2]}};
        long nd = 0;
        if (run_chk(T, Q, mz, K, FF, FF, 1, 5000, nd) == 0) {
          int id = (int)pnodes.size();
          pnodes.push_back({mz, K + 1, {pid[rm][cm2]}, {{FF, FF, 1}}, nd});
          return id;
        }
      }
    }

    // 1.5. For small matrices (sz <= 7), try Q = [] first to keep DAG compact (like six14.lean)!
    if (nr + nc <= 7) {
      vector<QEntry> emptyQ;
      long nd = 0;
      if (run_chk(T, emptyQ, mz, K, FF, FF, 1, std::min(node_lim, 25000L), nd) == 0) {
        int id = (int)pnodes.size();
        pnodes.push_back({mz, K + 1, {}, {{FF, FF, 1}}, nd});
        return id;
      }
    }

    // 1.75. Try ONLY immediate 1-dropped submatrices (at most nr+nc <= 10) first to keep DAG tiny!
    if (allow_big_q && nr + nc >= 7) {
      vector<QEntry> Q1;
      for (int r = 0; r < 6; r++) if ((rm >> r) & 1) {
        int rm2 = rm ^ (1 << r);
        int L2 = lb[rm2][cm], id2 = pid[rm2][cm];
        if (L2 > 0 && id2 >= 0 && L2 <= K && pnodes[id2].mz == rect_mask(rm2, cm))
          Q1.push_back({pnodes[id2].mz, L2, id2});
      }
      for (int c = 0; c < 6; c++) if ((cm >> c) & 1) {
        int cm2 = cm ^ (1 << c);
        int L2 = lb[rm][cm2], id2 = pid[rm][cm2];
        if (L2 > 0 && id2 >= 0 && L2 <= K && pnodes[id2].mz == rect_mask(rm, cm2))
          Q1.push_back({pnodes[id2].mz, L2, id2});
      }
      if (!Q1.empty()) {
        long nd = 0;
        if (run_chk(T, Q1, mz, K, FF, FF, 1, std::min(node_lim, 30000L), nd) == 0) {
          int id = (int)pnodes.size();
          vector<int> qids;
          for (const auto& q : Q1) qids.push_back(q.node_id);
          auto chunks = build_chunks(T, Q1, mz, K, nd, 60000);
          pnodes.push_back({mz, K + 1, std::move(qids), std::move(chunks), nd});
          return id;
        }
      }
    }

    // 2. Build Q from proper rectangular submatrices
    vector<QEntry> Q;
    if (allow_big_q) {
      struct Cand { u64 m; int L; int id; int score; int drop; };
      vector<Cand> cands;
      // Iterate over proper submasks of rm and cm
      for (int rm2 = rm; rm2 > 0; rm2 = (rm2 - 1) & rm) {
        if (__builtin_popcount(rm2) < 2) continue;
        for (int cm2 = cm; cm2 > 0; cm2 = (cm2 - 1) & cm) {
          if (__builtin_popcount(cm2) < 2) continue;
          if (rm2 == rm && cm2 == cm) continue;
          int L2 = lb[rm2][cm2];
          int id2 = pid[rm2][cm2];
          if (L2 <= 0 || id2 < 0 || L2 > K) continue;
          // Only include direct proof nodes (avoid duplicates from inheritance)
          if (pnodes[id2].mz != rect_mask(rm2, cm2)) continue;
          int drop = (nr - __builtin_popcount(rm2)) + (nc - __builtin_popcount(cm2));
          int slack = K - L2;
          if (slack > drop + 3) continue;
          cands.push_back({pnodes[id2].mz, L2, id2, slack - drop, drop});
        }
      }
      // Sort by tightest (slack - drop) ascending, then drop ascending, then L descending
      std::sort(cands.begin(), cands.end(), [](const Cand& a, const Cand& b) {
        if (a.score != b.score) return a.score < b.score;
        if (a.drop != b.drop) return a.drop < b.drop;
        return a.L > b.L;
      });
      // Deduplicate and take up to 50
      for (const auto& cd : cands) {
        if ((int)Q.size() >= 50) break;
        // Skip if dominated by an already-selected submask (n1 ⊂ n2 and L1 >= L2)
        bool dom = false;
        for (const auto& q : Q) {
          if ((q.mz & cd.m) == q.mz && q.L >= cd.L) { dom = true; break; }
        }
        if (dom) continue;
        Q.push_back({cd.m, cd.L, cd.id});
      }
    }

    long nd = 0;
    int r = run_chk(T, Q, mz, K, FF, FF, 1, node_lim, nd);
    if (r == 0) {
      // Optional quick Q-pruning if |Q| > 1 and nd is small: keep as is for speed
      int id = (int)pnodes.size();
      vector<int> qids;
      for (const auto& q : Q) qids.push_back(q.node_id);
      auto chunks = build_chunks(T, Q, mz, K, nd, 60000);
      pnodes.push_back({mz, K + 1, std::move(qids), std::move(chunks), nd});
      return id;
    }
    return -1;
  };

  // Run bottom-up DP by sz = nr + nc = 4..12
  // Node limits per level: fast for small matrices, generous for larger ones
  const long lim_by_sz[13] = {
    0, 0, 0, 0,
    2000,   // sz=4 (2x2)
    4000,   // sz=5 (2x3, 3x2)
    8000,   // sz=6 (3x3, 2x4, 4x2)
    20000,  // sz=7 (3x4, 4x3, 2x5, 5x2)
    60000,  // sz=8 (4x4, 3x5, 5x3, 2x6, 6x2)
    200000, // sz=9 (4x5, 5x4, 3x6, 6x3)
    300000, // sz=10 (5x5, 4x6, 6x4)
    300000, // sz=11 (5x6, 6x5)
    300000  // sz=12 (6x6)
  };

  // Pass 1: fast bottom-up sweep; if not enough, Pass 2 with higher limits on top levels
  for (int pass = 0; pass < 2 && win_pid < 0; pass++) {
    long mult = (pass == 0) ? 1 : 6;
    for (int sz = 4; sz <= 12 && win_pid < 0; sz++) {
      if (elapsed() > TOTAL_LIM) break;
      // Order matrices at this sz by highest inherited lb descending so we hit ub ASAP!
      vector<std::tuple<int, int, int>> order;
      order.reserve(by_sz[sz].size());
      for (auto [rm, cm] : by_sz[sz]) {
        // Inherit max lb from immediate 1-dropped submatrices
        int best_l = lb[rm][cm];
        int best_p = pid[rm][cm];
        for (int r = 0; r < 6; r++) if ((rm >> r) & 1) {
          int rm2 = rm ^ (1 << r);
          if (lb[rm2][cm] > best_l) { best_l = lb[rm2][cm]; best_p = pid[rm2][cm]; }
        }
        for (int c = 0; c < 6; c++) if ((cm >> c) & 1) {
          int cm2 = cm ^ (1 << c);
          if (lb[rm][cm2] > best_l) { best_l = lb[rm][cm2]; best_p = pid[rm][cm2]; }
        }
        lb[rm][cm] = best_l;
        pid[rm][cm] = best_p;
        if (best_l >= ub) { win_pid = best_p; break; }
        order.push_back({-best_l, rm, cm});
      }
      if (win_pid >= 0) break;
      std::sort(order.begin(), order.end());

      for (auto [neg_l, rm, cm] : order) {
        if (elapsed() > TOTAL_LIM) break;
        // Allow up to +2 per remaining sz step (a 4x5/5x4/5x5 can jump by +2!)
        if (sz >= 9 && lb[rm][cm] + 2 * (12 - sz) + 2 < ub) continue;

        int cur_l = lb[rm][cm];
        u64 mz = rect_mask(rm, cm);
        u64 tm = T & mz;
        if (tm == 0 || tm == mz) continue;
        bool is_in = false;
        for (int i = 0; i < 12; i++) if ((IN36[i] & mz) == tm) { is_in = true; break; }
        if (is_in) continue;

        int start_k = std::max(cur_l, 1);
        for (int K = start_k; K < ub; K++) {
          if (elapsed() > TOTAL_LIM) break;
          bool allow_q = (sz >= 6);
          long nlim = lim_by_sz[sz] * mult;
          int new_id = try_prove(rm, cm, K, nlim, allow_q);
          if (new_id >= 0) {
            lb[rm][cm] = K + 1;
            pid[rm][cm] = new_id;
            if (K + 1 >= ub) { win_pid = new_id; break; }
          } else {
            break;
          }
        }
        if (win_pid >= 0) break;
      }
    }
  }

  if (win_pid < 0 && lb[63][63] > 0 && lb[63][63] == ub - 1 && elapsed() + 2.5 < TOTAL_LIM) {
    // Re-run CGP briefly: often ub is 1 above true optimal when best_lb == ub - 1!
    int old_ub = ub;
    lex_cgp_search(T, std::min(3.0, TOTAL_LIM - elapsed()), best_gates, ub);
    if (ub <= lb[63][63] && pid[63][63] >= 0) {
      // Find any node with L >= ub (or exact pid[63][63] if L == ub)
      win_pid = pid[63][63];
      // Verify witness again
      u64 w[64];
      memcpy(w, IN36, sizeof(IN36));
      for (int i = 0; i < ub; i++) {
        w[12 + i] = best_gates[i].op ? (w[best_gates[i].a] | w[best_gates[i].b])
                                     : (w[best_gates[i].a] & w[best_gates[i].b]);
      }
      if (w[12 + ub - 1] != T || pnodes[win_pid].L != ub) {
        win_pid = -1;
        ub = old_ub;
      }
    }
  }

  if (win_pid < 0) {
    fprintf(stderr, "NO_LB ub=%d best_lb=%d elapsed=%.2fs\n", ub, lb[63][63], elapsed());
    return 4;
  }

  // Extract reachable DAG from win_pid, then prune redundant Q entries top-down
  // to drastically shrink DAG size (fewer decide+kernel lemmas = much lower Lean RAM).
  {
    vector<int> vis0(pnodes.size(), 0);
    vector<int> topo0;
    auto dfs0 = [&](auto& self, int u) -> void {
      if (vis0[u]) return;
      vis0[u] = 1;
      for (int v : pnodes[u].q_ids) self(self, v);
      topo0.push_back(u);
    };
    dfs0(dfs0, win_pid);
    // Prune Q on reachable nodes (top-down from win_pid; stop if total pruning exceeds 4s)
    double prune_t0 = elapsed();
    for (int idx = (int)topo0.size() - 1; idx >= 0; idx--) {
      if (elapsed() - prune_t0 > 4.0) break;
      int u = topo0[idx];
      auto& pn = pnodes[u];
      if (pn.q_ids.size() <= 1) continue;
      // Only prune nodes whose Q is large or non-trivial
      vector<int> cur = pn.q_ids;
      long cur_nd = pn.nodes;
      long lim = std::max(cur_nd * 2 + 2000, 12000L);
      // Try dropping from back (loosest slack first)
      for (int j = (int)cur.size() - 1; j >= 0; j--) {
        if (elapsed() - prune_t0 > 4.0) break;
        if (cur.size() <= 1) break;
        vector<QEntry> Qtest;
        Qtest.reserve(cur.size() - 1);
        for (int k = 0; k < (int)cur.size(); k++) {
          if (k == j) continue;
          int qid = cur[k];
          Qtest.push_back({pnodes[qid].mz, pnodes[qid].L, qid});
        }
        long nd = 0;
        if (run_chk(T, Qtest, pn.mz, pn.L - 1, FF, FF, 1, lim, nd) == 0) {
          cur.erase(cur.begin() + j);
          cur_nd = nd;
        }
      }
      if (cur.size() < pn.q_ids.size()) {
        pn.q_ids = std::move(cur);
        pn.nodes = cur_nd;
        vector<QEntry> Qfin;
        for (int qid : pn.q_ids) Qfin.push_back({pnodes[qid].mz, pnodes[qid].L, qid});
        pn.chunks = build_chunks(T, Qfin, pn.mz, pn.L - 1, cur_nd, 60000);
      }
    }
  }

  // Extract reachable DAG from win_pid in topological order
  vector<int> vis(pnodes.size(), 0);
  vector<int> topo;
  auto dfs = [&](auto& self, int u) -> void {
    if (vis[u]) return;
    vis[u] = 1;
    for (int v : pnodes[u].q_ids) self(self, v);
    topo.push_back(u);
  };
  dfs(dfs, win_pid);

  vector<int> remap(pnodes.size(), -1);
  for (int i = 0; i < (int)topo.size(); i++) remap[topo[i]] = i;

  long total_dag_nodes = 0;
  for (int u : topo) total_dag_nodes += pnodes[u].nodes;

  // Output result
  printf("k %d\n", ub);
  for (const auto& g : best_gates) {
    printf("%s %d %d\n", g.op ? "or" : "and", g.a, g.b);
  }
  printf("dag %d %ld\n", (int)topo.size(), total_dag_nodes);
  for (int i = 0; i < (int)topo.size(); i++) {
    const auto& pn = pnodes[topo[i]];
    printf("node %d 0x%llx %d %d", i, (unsigned long long)pn.mz, pn.L, (int)pn.q_ids.size());
    for (int v : pn.q_ids) printf(" %d", remap[v]);
    printf(" %ld\n", pn.nodes);
    printf("chunks %d\n", (int)pn.chunks.size());
    for (const auto& ch : pn.chunks) {
      printf("%s %s %d\n", std::get<0>(ch).to_hex().c_str(), std::get<1>(ch).to_hex().c_str(), std::get<2>(ch));
    }
  }
  fprintf(stderr, "SOLVED k=%d dag=%d nodes=%ld elapsed=%.2fs\n", ub, (int)topo.size(), total_dag_nodes, elapsed());
  return 0;
}
