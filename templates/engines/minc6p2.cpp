// minc6p2 <table> <vmax> [seconds] [--cert] [--maxdead=N]
// Upgraded 6x6 monotone circuit solver with generalized homomorphic projection (6x6 -> RxC, d forced inputs dropped).
// Improvements over minc6p:
// 1. Phase 1 UB: deterministic grouped DNF upper bound + lexicographic scratchpad CGP (K=28, multi-output check,
//    alternating best-seeded and random-restart chains). Eliminates NO_UB failures.
// 2. Phase 2 Projection: prunes hopeless small (R,C) submatrices where max_k(R,C) <= r_max, orders by
//    r_max ASC (smallest cert first) and submatrix hardness (forced inputs + distinct rows/cols + area) DESC.
// 3. Phase 3 Cert: filters trivial 0/allOnes wires (matching goodOps in valuegen_sixp2.py) and picks the
//    smallest dead-state certificate among top winning projections.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <unordered_set>
#include <unordered_map>
#include <chrono>

using u64 = uint64_t;
using std::vector;

static constexpr u64 ALL36 = (1ULL << 36) - 1;
static u64 IN36[12];
static auto T_START = std::chrono::steady_clock::now();
static double TOTAL_LIM = 20.0;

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

// Deterministic grouped row/col DNF upper bound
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

// --- Exact monotone solver on projected RxC submatrix ---
static u64 S_GOAL, S_OFF, S_ALL;
static std::unordered_set<u64> dead1;
static long nodes1;
static auto T_SUB = std::chrono::steady_clock::now();
static double SUB_LIM;
static bool SUB_TIMED_OUT;

static inline bool sep_sub(const vector<u64>& s) {
  for (u64 m = S_GOAL; m; m &= m - 1) {
    int p = __builtin_ctzll(m);
    u64 c = 0;
    for (u64 w : s) if ((w >> p) & 1ULL) c |= (~w & S_ALL);
    if ((c & S_OFF) != S_OFF) return false;
  }
  return true;
}

static inline u64 hst(const vector<u64>& s, int r) {
  u64 h = 1469598103934665603ULL ^ (u64)r;
  for (u64 w : s) { h ^= w; h *= 1099511628211ULL; h ^= h >> 29; }
  return h;
}

static bool go_sub(const vector<u64>& s, int r) {
  int n = (int)s.size();
  if (n == 1 && s[0] == S_GOAL) return true;
  if (r == 0) return false;
  if (r == 1) {
    if (n == 2) return ((s[0] & s[1]) == S_GOAL) || ((s[0] | s[1]) == S_GOAL);
    return false;
  }
  if ((++nodes1 & 4095) == 0) {
    if (std::chrono::duration<double>(std::chrono::steady_clock::now() - T_SUB).count() > SUB_LIM) {
      SUB_TIMED_OUT = true;
      return false;
    }
  }
  u64 h = hst(s, r);
  if (dead1.count(h)) return false;
  bool tight = (n == r + 1);
  vector<u64> c; c.reserve(n + 1);
  auto tryset = [&](int i, int j, u64 z, bool ka, bool kb) -> bool {
    c.clear();
    for (int t = 0; t < n; t++) { if ((t == i && !ka) || (t == j && !kb)) continue; c.push_back(s[t]); }
    if ((int)c.size() >= r) return false;
    c.push_back(z); std::sort(c.begin(), c.end());
    if (!sep_sub(c)) return false;
    return go_sub(c, r - 1);
  };
  auto fresh = [&](u64 z) { return z != 0 && z != S_ALL && !std::binary_search(s.begin(), s.end(), z); };
  for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) for (int op = 0; op < 2; op++) {
    u64 z = op ? (s[i] | s[j]) : (s[i] & s[j]);
    if (!fresh(z)) continue;
    if (tryset(i, j, z, false, false)) return true;
    if (SUB_TIMED_OUT) return false;
    if (!tight) {
      if (tryset(i, j, z, true, false) || tryset(i, j, z, false, true) || tryset(i, j, z, true, true)) return true;
      if (SUB_TIMED_OUT) return false;
    }
  }
  dead1.insert(h);
  return false;
}

static int prove_no_circuit(u64 T, int rmask, int cmask, int r_max, double lim,
                            vector<u64>& sub_in, u64& sub_goal) {
  vector<int> rs, cs;
  for (int i = 0; i < 6; i++) if (rmask >> i & 1) rs.push_back(i);
  for (int j = 0; j < 6; j++) if (cmask >> j & 1) cs.push_back(j);
  int R = rs.size(), C = cs.size(), B = R * C;
  S_ALL = (1ULL << B) - 1;
  S_GOAL = 0;
  for (int ri = 0; ri < R; ri++) for (int ci = 0; ci < C; ci++)
    if ((T >> (6 * rs[ri] + cs[ci])) & 1ULL) S_GOAL |= 1ULL << (ri * C + ci);
  sub_goal = S_GOAL;
  if (S_GOAL == 0 || S_GOAL == S_ALL) return 1;
  S_OFF = S_ALL & ~S_GOAL;
  sub_in.assign(R + C, 0);
  for (int ri = 0; ri < R; ri++) for (int ci = 0; ci < C; ci++) {
    int p = ri * C + ci;
    sub_in[ri] |= 1ULL << p;
    sub_in[R + ci] |= 1ULL << p;
  }
  int N_IN = R + C;
  T_SUB = std::chrono::steady_clock::now();
  SUB_LIM = lim;
  SUB_TIMED_OUT = false;
  nodes1 = 0;
  dead1.clear();
  for (int m = 1; m < (1 << N_IN); m++) {
    if (__builtin_popcount(m) > r_max + 1) continue;
    vector<u64> s;
    for (int i = 0; i < N_IN; i++) if (m >> i & 1) s.push_back(sub_in[i]);
    std::sort(s.begin(), s.end());
    if (!sep_sub(s)) continue;
    if (go_sub(s, r_max)) return 1;
    if (SUB_TIMED_OUT) return -1;
  }
  return 0;
}

struct VecHash {
  size_t operator()(const vector<u64>& v) const {
    u64 h = 1469598103934665603ULL ^ v.size();
    for (u64 x : v) { h ^= x; h *= 1099511628211ULL; h ^= h >> 29; }
    return (size_t)h;
  }
};

static long build_cert(int r_max, const vector<u64>& sub_in, int max_dead,
                       vector<u64>& wires, vector<vector<vector<int>>>& dead_ids) {
  int L = r_max + 1;
  vector<std::unordered_set<vector<u64>, VecHash>> dead_lvl(L);
  int N_IN = (int)sub_in.size();
  for (int m = 1; m < (1 << N_IN); m++) {
    if (__builtin_popcount(m) > r_max + 1) continue;
    vector<u64> s;
    for (int i = 0; i < N_IN; i++) if (m >> i & 1) s.push_back(sub_in[i]);
    std::sort(s.begin(), s.end());
    if (sep_sub(s)) dead_lvl[r_max].insert(std::move(s));
  }
  size_t total = dead_lvl[r_max].size();
  for (int r = r_max; r >= 1; r--) {
    auto& cur = dead_lvl[r];
    auto& nxt = dead_lvl[r - 1];
    for (const auto& s : cur) {
      int n = (int)s.size();
      for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
          u64 a = s[i], b = s[j];
          u64 outs[2] = { a & b, a | b };
          for (int op = 0; op < 2; op++) {
            u64 w = outs[op];
            if (w == 0 || w == S_ALL || std::binary_search(s.begin(), s.end(), w)) continue;
            for (int mask = 0; mask < 4; mask++) {
              bool ka = (mask & 1) != 0, kb = (mask & 2) != 0;
              int kept_len = n - 2 + (ka ? 1 : 0) + (kb ? 1 : 0);
              if (kept_len > r - 1) continue;
              vector<u64> ns; ns.reserve(kept_len + 1);
              for (int t = 0; t < n; t++) {
                if ((t == i && !ka) || (t == j && !kb)) continue;
                ns.push_back(s[t]);
              }
              ns.push_back(w);
              std::sort(ns.begin(), ns.end());
              if (sep_sub(ns)) nxt.insert(std::move(ns));
            }
          }
        }
      }
      if (total + nxt.size() > (size_t)max_dead) return -1;
    }
    total += nxt.size();
  }
  if (!dead_lvl[0].empty()) return -1;

  std::unordered_map<u64, int> wid;
  wires.clear();
  auto get_w = [&](u64 w) -> int {
    auto it = wid.find(w);
    if (it != wid.end()) return it->second;
    int id = (int)wires.size();
    wid[w] = id;
    wires.push_back(w);
    return id;
  };
  for (u64 w : sub_in) get_w(w);
  for (int r = 0; r < L; r++)
    for (const auto& s : dead_lvl[r])
      for (u64 w : s) get_w(w);

  dead_ids.assign(L, {});
  for (int r = 0; r < L; r++) {
    dead_ids[r].reserve(dead_lvl[r].size());
    for (const auto& s : dead_lvl[r]) {
      vector<int> row; row.reserve(s.size());
      for (u64 w : s) row.push_back(wid[w]);
      dead_ids[r].push_back(std::move(row));
    }
  }
  return (long)total;
}

static int max_k_rc(int R, int C) {
  int a = std::min(R, C), b = std::max(R, C);
  if (a == 2) return b + 2; // 2x2:4, 2x3:5, 2x4:6, 2x5:7, 2x6:8
  if (a == 3 && b == 3) return 7;
  if (a == 3 && b == 4) return 9;
  if (a == 3 && b == 5) return 11;
  if (a == 3 && b == 6) return 12;
  if (a == 4 && b == 4) return 12;
  return 16;
}

static int sub_score(u64 T, int rm, int cm) {
  vector<int> rs, cs;
  for (int i = 0; i < 6; i++) if (rm >> i & 1) rs.push_back(i);
  for (int j = 0; j < 6; j++) if (cm >> j & 1) cs.push_back(j);
  int R = rs.size(), C = cs.size();
  int fr = 0, fc = 0;
  for (int ri = 0; ri < R; ri++) {
    bool ok = false;
    for (int ci = 0; ci < C && !ok; ci++) if ((T >> (6*rs[ri]+cs[ci])) & 1)
      for (int r2 = 0; r2 < R && !ok; r2++) if (!((T >> (6*rs[r2]+cs[ci])) & 1)) ok = true;
    if (ok) fr++;
  }
  for (int ci = 0; ci < C; ci++) {
    bool ok = false;
    for (int ri = 0; ri < R && !ok; ri++) if ((T >> (6*rs[ri]+cs[ci])) & 1)
      for (int c2 = 0; c2 < C && !ok; c2++) if (!((T >> (6*rs[ri]+cs[c2])) & 1)) ok = true;
    if (ok) fc++;
  }
  vector<int> rp, cp;
  for (int ri = 0; ri < R; ri++) {
    int p = 0; for (int ci = 0; ci < C; ci++) if ((T >> (6*rs[ri]+cs[ci])) & 1) p |= 1 << ci;
    if (p != 0 && p != (1<<C)-1) rp.push_back(p);
  }
  for (int ci = 0; ci < C; ci++) {
    int p = 0; for (int ri = 0; ri < R; ri++) if ((T >> (6*rs[ri]+cs[ci])) & 1) p |= 1 << ri;
    if (p != 0 && p != (1<<R)-1) cp.push_back(p);
  }
  std::sort(rp.begin(), rp.end()); rp.erase(std::unique(rp.begin(), rp.end()), rp.end());
  std::sort(cp.begin(), cp.end()); cp.erase(std::unique(cp.begin(), cp.end()), cp.end());
  return (fr + fc) * 100 + (int)(rp.size() + cp.size()) * 15 + R * C * 5;
}

int main(int argc, char** argv) {
  if (argc < 3) return 1;
  u64 T = strtoull(argv[1], 0, 10) & ALL36;
  int vmax = atoi(argv[2]);
  bool want_cert = false;
  int max_dead = 60000;
  for (int i = 3; i < argc; i++) {
    if (strcmp(argv[i], "--cert") == 0) want_cert = true;
    else if (strncmp(argv[i], "--maxdead=", 10) == 0) max_dead = atoi(argv[i] + 10);
    else TOTAL_LIM = atof(argv[i]);
  }
  rng_s = T * 2654435761ULL + 88172645463325252ULL;
  for (int i = 0; i < 20; i++) rnd();

  for (int r = 0; r < 6; r++) for (int c = 0; c < 6; c++) {
    int p = 6 * r + c;
    IN36[r] |= 1ULL << p;
    IN36[6 + c] |= 1ULL << p;
  }

  struct Forced { int in_idx, p, q; };
  vector<Forced> forced_r(6, {-1, -1, -1}), forced_c(6, {-1, -1, -1});
  int fr_mask = 0, fc_mask = 0, nz_r_mask = 0, nz_c_mask = 0;
  for (int r = 0; r < 6; r++) {
    if (T & IN36[r]) nz_r_mask |= 1 << r;
    bool ok = false;
    for (int c = 0; c < 6 && !ok; c++) if ((T >> (6*r + c)) & 1ULL) {
      for (int r2 = 0; r2 < 6 && !ok; r2++) if (!((T >> (6*r2 + c)) & 1ULL)) {
        forced_r[r] = {r, 6*r + c, 6*r2 + c}; fr_mask |= 1 << r; ok = true;
      }
    }
  }
  for (int c = 0; c < 6; c++) {
    if (T & IN36[6 + c]) nz_c_mask |= 1 << c;
    bool ok = false;
    for (int r = 0; r < 6 && !ok; r++) if ((T >> (6*r + c)) & 1ULL) {
      for (int c2 = 0; c2 < 6 && !ok; c2++) if (!((T >> (6*r + c2)) & 1ULL)) {
        forced_c[c] = {6 + c, 6*r + c, 6*r + c2}; fc_mask |= 1 << c; ok = true;
      }
    }
  }

  // Phase 1: DNF seed + lexicographic scratchpad CGP
  vector<Gate> best_gates = build_dnf(T);
  int ub = (int)best_gates.size();
  double cgp_lim = std::min(3.0, TOTAL_LIM * 0.25);
  lex_cgp_search(T, cgp_lim, best_gates, ub);
  if (ub > vmax && elapsed() < TOTAL_LIM * 0.5) {
    lex_cgp_search(T, std::min(3.5, TOTAL_LIM * 0.5 - elapsed()), best_gates, ub);
  }
  if (ub > vmax) {
    fprintf(stderr, "NO_UB vmax=%d best=%d\n", vmax, ub);
    return 2;
  }

  struct Proj { int rm, cm, d, R, C, sc; };
  auto build_projs = [&](int cur_ub, int r_lo, int r_hi) {
    vector<Proj> ps;
    for (int rm = 1; rm < 64; rm++) {
      if ((rm & ~nz_r_mask) != 0) continue; // always drop all-zero rows for free
      int drop_r = nz_r_mask ^ rm;
      if ((drop_r & fr_mask) != drop_r) continue;
      int dr = __builtin_popcount(drop_r);
      int R = __builtin_popcount(rm);
      if (R < 2) continue;
      for (int cm = 1; cm < 64; cm++) {
        if ((cm & ~nz_c_mask) != 0) continue; // always drop all-zero cols for free
        int drop_c = nz_c_mask ^ cm;
        if ((drop_c & fc_mask) != drop_c) continue;
        int dc = __builtin_popcount(drop_c);
        int C = __builtin_popcount(cm);
        if (C < 2) continue;
        int d = dr + dc;
        if (d < 1) continue;
        int r_max = cur_ub - 1 - d;
        if (r_max < r_lo || r_max > r_hi) continue;
        if (max_k_rc(R, C) <= r_max) continue;
        ps.push_back({rm, cm, d, R, C, sub_score(T, rm, cm)});
      }
    }
    std::sort(ps.begin(), ps.end(), [](const Proj& a, const Proj& b) {
      if (a.d != b.d) return a.d > b.d; // smallest r_max first
      return a.sc > b.sc;               // hardest submatrix first
    });
    return ps;
  };

  // Multi-pass search:
  // Pass 0: r_max <= 9 (tiny certs, fast 0.08s/proj)
  // Pass 1: r_max == 10 (medium certs, 0.15s/proj)
  // Between Pass 1 and 2: try 1.5s extra lex_cgp in case ub can drop by 1
  // Pass 2: r_max <= 11 (deeper 0.35s/proj)
  struct Pass { int r_lo, r_hi; double lim; };
  Pass passes[3] = { {1, 9, 0.08}, {10, 10, 0.15}, {1, 11, 0.35} };

  for (int p = 0; p < 3; p++) {
    if (p == 2 && elapsed() < TOTAL_LIM * 0.65) {
      int old_ub = ub;
      lex_cgp_search(T, std::min(1.5, TOTAL_LIM * 0.65 - elapsed()), best_gates, ub);
      if (ub < old_ub) {
        // Re-try fast pass with lower ub!
        p = 0;
      }
    }
    auto projs = build_projs(ub, passes[p].r_lo, passes[p].r_hi);
    long best_dead = 1e9;
    Proj best_pr = {0, 0, 0, 0, 0, 0};
    vector<u64> best_wires;
    vector<vector<vector<int>>> best_dead_ids;
    int wins = 0;

    for (const auto& pr : projs) {
      if (elapsed() > TOTAL_LIM) break;
      int r_max = ub - 1 - pr.d;
      vector<u64> sub_in; u64 sub_goal = 0;
      int res = prove_no_circuit(T, pr.rm, pr.cm, r_max, passes[p].lim, sub_in, sub_goal);
      if (res == 0) {
        if (!want_cert) {
          best_pr = pr; best_dead = 0; wins = 1; break;
        }
        vector<u64> wires; vector<vector<vector<int>>> dead_ids;
        long dead = build_cert(r_max, sub_in, std::min(max_dead, (int)best_dead - 1), wires, dead_ids);
        if (dead >= 0) {
          best_dead = dead;
          best_pr = pr;
          best_wires = std::move(wires);
          best_dead_ids = std::move(dead_ids);
          wins++;
          if (best_dead <= 18000 || wins >= 4) break;
        }
      }
    }
    if (wins > 0) {
      int r_max = ub - 1 - best_pr.d;
      printf("k %d\n", ub);
      for (const auto& g : best_gates) printf("%s %d %d\n", g.op == 0 ? "and" : "or", g.a, g.b);
      printf("proj %d %d %d\n", best_pr.rm, best_pr.cm, best_pr.d);
      for (int r = 0; r < 6; r++) if (!(best_pr.rm >> r & 1) && (fr_mask >> r & 1))
        printf("drop %d %d %d\n", forced_r[r].in_idx, forced_r[r].p, forced_r[r].q);
      for (int c = 0; c < 6; c++) if (!(best_pr.cm >> c & 1) && (fc_mask >> c & 1))
        printf("drop %d %d %d\n", forced_c[c].in_idx, forced_c[c].p, forced_c[c].q);
      if (want_cert) {
        printf("wires %zu\n", best_wires.size());
        for (u64 w : best_wires) printf("%llu\n", (unsigned long long)w);
        for (int r = 0; r <= r_max; r++) {
          printf("dead %d %zu\n", r, best_dead_ids[r].size());
          for (const auto& st : best_dead_ids[r]) {
            for (size_t i = 0; i < st.size(); i++)
              printf("%d%c", st[i], i + 1 == st.size() ? '\n' : ' ');
          }
        }
      }
      return 0;
    }
  }
  fprintf(stderr, "NO_PROJ ub=%d t=%.2fs\n", ub, elapsed());
  return 3;
}
