// minc6p <table> <vmax> [seconds] [--cert]
// 6x6 monotone circuit solver with generalized homomorphic projection (6x6 -> RxC, d forced inputs dropped).
// Phase 1: Fast CGP monotone search on uint64_t (36 bits) to find tight upper bound k <= vmax.
// Phase 2: Enumerate forced-input projections (rmask, cmask) ordered by smallest subk = k - d,
//          prove no circuit of size <= subk - 1 exists on RxC, and emit exact DAG certificate on RxC.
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
static double TOTAL_LIM = 15.0;

static double elapsed() {
  return std::chrono::duration<double>(std::chrono::steady_clock::now() - T_START).count();
}

// --- Fast monotone CGP for 6x6 (36-bit uint64_t) ---
static u64 rng_s = 88172645463325252ULL;
static inline u64 rnd() { rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17; return rng_s; }

struct CGP {
  int K;
  unsigned char op[28], a[28], b[28];
};

static inline int cgp_fit(const CGP& g, u64 T, u64* w) {
  for (int i = 0; i < g.K; i++) {
    u64 x = w[g.a[i]], y = w[g.b[i]];
    w[12 + i] = g.op[i] ? (x | y) : (x & y);
  }
  return __builtin_popcountll((w[12 + g.K - 1] ^ T) & ALL36);
}

struct Gate { int op, a, b; };

static bool cgp_find(u64 T, int K, double lim_s, vector<Gate>& out_gates) {
  u64 w[40];
  memcpy(w, IN36, sizeof(IN36));
  auto t0 = std::chrono::steady_clock::now();
  long it = 0;
  CGP best; best.K = K;
  while (true) {
    for (int i = 0; i < K; i++) {
      int W = 12 + i;
      best.op[i] = rnd() & 1;
      best.a[i] = rnd() % W;
      best.b[i] = rnd() % W;
    }
    int bf = cgp_fit(best, T, w);
    long since = 0;
    while (bf > 0 && since < 600000) {
      for (int l = 0; l < 4; l++) {
        CGP c = best;
        int m = 1 + (rnd() % 3);
        for (int t = 0; t < m; t++) {
          int i = rnd() % K;
          int r = rnd() % 3;
          int W = 12 + i;
          if (r == 0) c.op[i] ^= 1;
          else if (r == 1) c.a[i] = rnd() % W;
          else c.b[i] = rnd() % W;
        }
        int f = cgp_fit(c, T, w);
        it++;
        if (f <= bf) {
          if (f < bf) since = 0;
          best = c; bf = f;
        }
      }
      since += 4;
      if ((it & 0x3ffff) == 0) {
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (dt > lim_s) return false;
      }
    }
    if (bf == 0) {
      // Prune unused gates
      int used[40] = {0};
      used[12 + K - 1] = 1;
      for (int i = K - 1; i >= 0; i--) if (used[12 + i]) {
        used[best.a[i]] = 1; used[best.b[i]] = 1;
      }
      int mp[40]; for (int i = 0; i < 12; i++) mp[i] = i;
      out_gates.clear();
      for (int i = 0; i < K; i++) if (used[12 + i]) {
        mp[12 + i] = 12 + (int)out_gates.size();
        out_gates.push_back({best.op[i], mp[best.a[i]], mp[best.b[i]]});
      }
      return true;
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

// Returns: 0 = PROVEN NO CIRCUIT of size <= r_max, 1 = FOUND circuit of size <= r_max, -1 = TIMEOUT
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
  if (S_GOAL == 0 || S_GOAL == S_ALL) return 1; // trivial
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

static bool build_cert(int r_max, const vector<u64>& sub_in, int max_dead,
                       vector<u64>& wires, vector<vector<vector<int>>>& dead_ids) {
  // r_max = k - 1 - d; we build dead_0 .. dead_{r_max}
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
            if (std::binary_search(s.begin(), s.end(), w)) continue;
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
      if (total + nxt.size() > (size_t)max_dead) return false;
    }
    total += nxt.size();
  }
  if (!dead_lvl[0].empty()) return false;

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
  return true;
}

int main(int argc, char** argv) {
  if (argc < 3) return 1;
  u64 T = strtoull(argv[1], 0, 10) & ALL36;
  int vmax = atoi(argv[2]);
  bool want_cert = false;
  int max_dead = 25000;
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

  // Find forced inputs and their witness pairs (p, q)
  struct Forced { int in_idx, p, q; };
  vector<Forced> forced_r(6, {-1, -1, -1}), forced_c(6, {-1, -1, -1});
  int fr_mask = 0, fc_mask = 0;
  for (int r = 0; r < 6; r++) {
    bool ok = false;
    for (int c = 0; c < 6 && !ok; c++) if ((T >> (6*r + c)) & 1ULL) {
      for (int r2 = 0; r2 < 6 && !ok; r2++) if (!((T >> (6*r2 + c)) & 1ULL)) {
        forced_r[r] = {r, 6*r + c, 6*r2 + c}; fr_mask |= 1 << r; ok = true;
      }
    }
  }
  for (int c = 0; c < 6; c++) {
    bool ok = false;
    for (int r = 0; r < 6 && !ok; r++) if ((T >> (6*r + c)) & 1ULL) {
      for (int c2 = 0; c2 < 6 && !ok; c2++) if (!((T >> (6*r + c2)) & 1ULL)) {
        forced_c[c] = {6 + c, 6*r + c, 6*r + c2}; fc_mask |= 1 << c; ok = true;
      }
    }
  }

  // Phase 1: CGP to find tight upper bound k <= vmax (start with headroom so CGP never gets stuck)
  vector<Gate> best_gates;
  int ub = vmax + 5;
  int start_k = std::min(26, vmax + 4);
  for (int try_k = start_k; try_k >= 2; try_k--) {
    vector<Gate> g;
    double budget = (ub > vmax) ? 1.2 : 0.75;
    if (elapsed() + budget > TOTAL_LIM * 0.5) break;
    if (cgp_find(T, try_k, budget, g)) {
      if ((int)g.size() < ub) {
        ub = (int)g.size();
        best_gates = g;
      }
      try_k = ub; // next iter tries ub - 1
    } else if (ub <= vmax) {
      break;
    }
  }
  if (ub > vmax) {
    fprintf(stderr, "NO_UB vmax=%d best=%d\n", vmax, ub);
    return 2;
  }

  // Build candidate projections (rmask, cmask, d), ordered by smallest r_max = ub - 1 - d
  struct Proj { int rm, cm, d, area; };
  vector<Proj> projs;
  for (int rm = 1; rm < 64; rm++) {
    int dr = 6 - __builtin_popcount(rm);
    if (((63 ^ rm) & fr_mask) != (63 ^ rm)) continue;
    for (int cm = 1; cm < 64; cm++) {
      int dc = 6 - __builtin_popcount(cm);
      if (((63 ^ cm) & fc_mask) != (63 ^ cm)) continue;
      int d = dr + dc;
      if (d > ub - 2) continue;
      int R = 6 - dr, C = 6 - dc;
      if (R < 2 || C < 2) continue;
      projs.push_back({rm, cm, d, R * C});
    }
  }
  // Prefer highest d (smallest subk = ub - d) and smallest area
  std::sort(projs.begin(), projs.end(), [](const Proj& a, const Proj& b) {
    if (a.d != b.d) return a.d > b.d;
    return a.area < b.area;
  });

  // Try to certify LB = ub; if no projection certifies ub, try tighter CGP for ub - 1 once
  for (int round = 0; round < 2; round++) {
    double per_proj_lim = (round == 0) ? 0.06 : 0.35;
    for (const auto& pr : projs) {
      if (elapsed() > TOTAL_LIM) { puts("TIMEOUT"); return 2; }
      int r_max = ub - 1 - pr.d;
      if (r_max < 1) continue;
      // Skip hopeless huge subk on fast pass
      if (round == 0 && r_max > 10) continue;
      if (round == 1 && r_max > 11) continue;
      vector<u64> sub_in; u64 sub_goal = 0;
      int res = prove_no_circuit(T, pr.rm, pr.cm, r_max, per_proj_lim, sub_in, sub_goal);
      if (res == 0) {
        // PROVEN! Now build cert if requested
        vector<u64> wires; vector<vector<vector<int>>> dead_ids;
        if (want_cert && !build_cert(r_max, sub_in, max_dead, wires, dead_ids)) {
          continue; // DAG too large, try another projection
        }
        printf("k %d\n", ub);
        for (const auto& g : best_gates) printf("%s %d %d\n", g.op == 0 ? "and" : "or", g.a, g.b);
        printf("proj %d %d %d\n", pr.rm, pr.cm, pr.d);
        for (int r = 0; r < 6; r++) if (!(pr.rm >> r & 1))
          printf("drop %d %d %d\n", forced_r[r].in_idx, forced_r[r].p, forced_r[r].q);
        for (int c = 0; c < 6; c++) if (!(pr.cm >> c & 1))
          printf("drop %d %d %d\n", forced_c[c].in_idx, forced_c[c].p, forced_c[c].q);
        if (want_cert) {
          printf("wires %zu\n", wires.size());
          for (u64 w : wires) printf("%llu\n", (unsigned long long)w);
          for (int r = 0; r <= r_max; r++) {
            printf("dead %d %zu\n", r, dead_ids[r].size());
            for (const auto& st : dead_ids[r]) {
              for (size_t i = 0; i < st.size(); i++)
                printf("%d%c", st[i], i + 1 == st.size() ? '\n' : ' ');
            }
          }
        }
        return 0;
      }
    }
    // Before round 1, spend 0.8s trying to lower ub by 1 in case ub wasn't optimal
    if (round == 0 && elapsed() < TOTAL_LIM * 0.6) {
      vector<Gate> g;
      if (cgp_find(T, ub - 1, 0.8, g)) {
        ub = (int)g.size();
        best_gates = g;
      }
    }
  }
  fprintf(stderr, "NO_PROJ ub=%d t=%.2fs\n", ub, elapsed());
  return 3;
}
