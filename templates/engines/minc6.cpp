// minc6 <table> [seconds] [--cert]: smallest monotone AND/OR circuit (fan-in 2, no NOT)
// for a 6x6 table on the 36 one-row one-column inputs (12 wires: 6 rows + 6 cols).
// Phase 1: iterative deepening + dead-state memoization to find exact min k and witness circuit.
// Phase 2 (--cert): exact forward reachability from all valid input subsets at r = k - 1 down to 0,
// matching Lean's checkPair/checkState rules 1-for-1, outputting wires and dead_0..dead_{k-1}.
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

static u64 GOAL, OFF;
static constexpr u64 ALL = (1ULL << 36) - 1;
static double LIMIT = 20.0;
static long nodes = 0;
static auto T0 = std::chrono::steady_clock::now();

static inline bool sep(const vector<u64>& s) {
  for (u64 m = GOAL; m; m &= m - 1) {
    int p = __builtin_ctzll(m);
    u64 c = 0;
    for (u64 w : s) if ((w >> p) & 1ULL) c |= (~w & ALL);
    if ((c & OFF) != OFF) return false;
  }
  return true;
}

static inline u64 hash_state(const vector<u64>& s, int r) {
  u64 h = 1469598103934665603ULL ^ (u64)r;
  for (u64 w : s) {
    h ^= w;
    h *= 1099511628211ULL;
    h ^= h >> 29;
  }
  return h;
}

// Phase 1: find exact min k and witness
struct G { int op; u64 a, b, z; };
static vector<G> path;
static std::unordered_set<u64> dead1;

static bool go(const vector<u64>& s, int r) {
  int n = (int)s.size();
  if (n == 1 && s[0] == GOAL) return true;
  if (r == 0) return false;
  if (r == 1) {
    if (n == 2) {
      if ((s[0] & s[1]) == GOAL) { path.push_back({0, s[0], s[1], GOAL}); return true; }
      if ((s[0] | s[1]) == GOAL) { path.push_back({1, s[0], s[1], GOAL}); return true; }
    }
    return false;
  }
  if ((++nodes & 4095) == 0) {
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count();
    if (dt > LIMIT) { puts("TIMEOUT"); exit(2); }
  }
  u64 h = hash_state(s, r);
  if (dead1.count(h)) return false;

  bool tight = (n == r + 1);
  vector<u64> c;
  c.reserve(n + 1);
  auto tryset = [&](int op, int i, int j, u64 z, bool ka, bool kb) -> bool {
    c.clear();
    for (int t = 0; t < n; t++) {
      if (t == i && !ka) continue;
      if (t == j && !kb) continue;
      c.push_back(s[t]);
    }
    if ((int)c.size() >= r) return false; // +1 for z must be <= r
    c.push_back(z);
    std::sort(c.begin(), c.end());
    if (!sep(c)) return false;
    vector<u64> d = c;
    path.push_back({op, s[i], s[j], z});
    if (go(d, r - 1)) return true;
    path.pop_back();
    return false;
  };

  auto fresh = [&](u64 z) {
    return z != 0 && z != ALL && !std::binary_search(s.begin(), s.end(), z);
  };

  for (int i = 0; i < n; i++) {
    for (int j = i + 1; j < n; j++) {
      for (int op = 0; op < 2; op++) {
        u64 z = op ? (s[i] | s[j]) : (s[i] & s[j]);
        if (!fresh(z)) continue;
        if (tryset(op, i, j, z, false, false)) return true;
        if (!tight) {
          if (tryset(op, i, j, z, true, false) ||
              tryset(op, i, j, z, false, true) ||
              tryset(op, i, j, z, true, true)) return true;
        }
      }
    }
  }
  dead1.insert(h);
  return false;
}

// Phase 2: collect exact reachable dead states for Lean BST certificate
struct VecHash {
  size_t operator()(const vector<u64>& v) const {
    u64 h = 1469598103934665603ULL ^ v.size();
    for (u64 x : v) { h ^= x; h *= 1099511628211ULL; h ^= h >> 29; }
    return (size_t)h;
  }
};

static void emit_cert(int k, const vector<u64>& in) {
  // dead_lvl[r] = reachable dead states with r gates left (0 <= r <= k-1)
  vector<std::unordered_set<vector<u64>, VecHash>> dead_lvl(k);
  // Seed dead_lvl[k-1] with all subsets of `in` of size <= k that satisfy sep(s)
  for (int m = 1; m < (1 << 12); m++) {
    if (__builtin_popcount(m) > k) continue;
    vector<u64> s;
    for (int i = 0; i < 12; i++) if ((m >> i) & 1) s.push_back(in[i]);
    std::sort(s.begin(), s.end());
    if (sep(s)) dead_lvl[k - 1].insert(std::move(s));
  }
  // Propagate top-down from r = k-1 down to 1, matching Lean's checkPair exactly
  for (int r = k - 1; r >= 1; r--) {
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
            // 4 keepChoices: rest, a::rest, b::rest, a::b::rest
            for (int mask = 0; mask < 4; mask++) {
              bool ka = (mask & 1) != 0;
              bool kb = (mask & 2) != 0;
              int kept_len = n - 2 + (ka ? 1 : 0) + (kb ? 1 : 0);
              if (kept_len > r - 1) continue; // Lean: decide (lenR + .. <= rem), rem = r - 1
              vector<u64> ns;
              ns.reserve(kept_len + 1);
              for (int t = 0; t < n; t++) {
                if (t == i && !ka) continue;
                if (t == j && !kb) continue;
                ns.push_back(s[t]);
              }
              ns.push_back(w);
              std::sort(ns.begin(), ns.end());
              if (sep(ns)) nxt.insert(std::move(ns));
            }
          }
        }
      }
    }
    if ((int)nxt.size() > 250000) {
      fprintf(stderr, "CERT_TOO_BIG r=%d sz=%zu\n", r - 1, nxt.size());
      exit(4);
    }
  }
  if (!dead_lvl[0].empty()) {
    fprintf(stderr, "BUG dead_0 non-empty (%zu)\n", dead_lvl[0].size());
    exit(5);
  }
  // Collect all distinct wires used across rawInputs and dead_lvl
  std::unordered_map<u64, int> wid;
  vector<u64> wires;
  auto get_w = [&](u64 w) -> int {
    auto it = wid.find(w);
    if (it != wid.end()) return it->second;
    int id = (int)wires.size();
    wid[w] = id;
    wires.push_back(w);
    return id;
  };
  for (u64 w : in) get_w(w);
  for (int r = 0; r < k; r++) {
    for (const auto& s : dead_lvl[r]) {
      for (u64 w : s) get_w(w);
    }
  }
  printf("wires %zu\n", wires.size());
  for (u64 w : wires) printf("%llu\n", (unsigned long long)w);
  for (int r = 0; r < k; r++) {
    printf("dead %d %zu\n", r, dead_lvl[r].size());
    for (const auto& s : dead_lvl[r]) {
      for (size_t i = 0; i < s.size(); i++) {
        printf("%d%c", wid[s[i]], i + 1 == s.size() ? '\n' : ' ');
      }
    }
  }
}

int main(int argc, char** argv) {
  if (argc < 2) return 1;
  u64 table = strtoull(argv[1], 0, 10);
  bool want_cert = false;
  for (int i = 2; i < argc; i++) {
    if (strcmp(argv[i], "--cert") == 0) want_cert = true;
    else LIMIT = atof(argv[i]);
  }
  GOAL = table & ALL;
  OFF = ALL & ~GOAL;
  if (GOAL == 0 || GOAL == ALL) { puts("TRIVIAL"); return 1; }

  vector<u64> in(12, 0);
  for (int r = 0; r < 6; r++) {
    for (int c = 0; c < 6; c++) {
      int p = 6 * r + c;
      in[r] |= 1ULL << p;
      in[6 + c] |= 1ULL << p;
    }
  }

  for (int k = 1; k <= 22; k++) {
    dead1.clear();
    for (int m = 1; m < (1 << 12); m++) {
      if (__builtin_popcount(m) > k + 1) continue;
      vector<u64> s;
      for (int i = 0; i < 12; i++) if ((m >> i) & 1) s.push_back(in[i]);
      std::sort(s.begin(), s.end());
      if (!sep(s)) continue;
      path.clear();
      if (go(s, k)) {
        printf("k %d\n", (int)path.size());
        vector<std::pair<u64, int>> id;
        for (int i = 0; i < 12; i++) id.push_back({in[i], i});
        auto find = [&](u64 v) {
          for (int t = (int)id.size() - 1; t >= 0; t--) if (id[t].first == v) return id[t].second;
          exit(3);
        };
        for (size_t t = 0; t < path.size(); t++) {
          G g = path[t];
          int a = find(g.a), b = find(g.b);
          printf("%s %d %d\n", g.op == 0 ? "and" : "or", a, b);
          id.push_back({g.z, 12 + (int)t});
        }
        if (want_cert) emit_cert(k, in);
        return 0;
      }
    }
    fprintf(stderr, "no circuit with %d gates (%.2fs)\n", k,
            std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count());
  }
  puts("NONE");
  return 1;
}
