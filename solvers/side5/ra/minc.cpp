// minc <table> [seconds]: smallest AND/OR/NOT circuit (fan-in two, NOT counts) for a 5x5 table on the 25 one-row one-column
// inputs. Iterative deepening over live wire sets, the same moves the Lean certificate enumerates. Prints
// "k N" then one gate per line "and|or|not a b" with wire ids (0..9 inputs, 10.. gates); the last gate is the output.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <unordered_set>
#include <chrono>
using u32 = uint32_t; using std::vector;
static u32 GOAL; const u32 ALL = (1u << 25) - 1;
static std::unordered_set<uint64_t> dead; static double LIMIT; static long nodes = 0;
static auto T0 = std::chrono::steady_clock::now();
struct G { int op; u32 a, b, z; }; static vector<G> path;
static bool sep(const vector<u32>& s, bool both) {   // every (on, off) pair told apart by some wire
  u32 on = GOAL, off = ALL & ~GOAL;
  for (u32 m = on; m; m &= m - 1) { int p = __builtin_ctz(m); u32 c = 0; for (u32 w : s) c |= (w >> p & 1) ? (~w & ALL) : (both ? w : 0); if ((c & off) != off) return false; }
  return true;
}
static uint64_t H(const vector<u32>& s, int r) { uint64_t h = 1469598103934665603ULL ^ r; for (u32 w : s) { h ^= w; h *= 1099511628211ULL; h ^= h >> 29; } return h; }
static bool go(const vector<u32>& s, int r) {   // r gates left; s sorted, distinct, size <= r + 1
  int n = s.size();
  if (n == 1 && s[0] == GOAL) return true;
  if (r == 0) return false;
  if (r == 1) {
    if (n == 1) { if ((~s[0] & ALL) == GOAL) { path.push_back({2, s[0], 0, GOAL}); return true; } return false; }
    if (n == 2) { if ((s[0] & s[1]) == GOAL) { path.push_back({0, s[0], s[1], GOAL}); return true; } if ((s[0] | s[1]) == GOAL) { path.push_back({1, s[0], s[1], GOAL}); return true; } }
    return false;
  }
  if ((++nodes & 4095) == 0 && std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count() > LIMIT) { puts("TIMEOUT"); exit(2); }
  uint64_t h = H(s, r); if (dead.count(h)) return false;
  bool tight = n == r + 1;
  if (tight && !sep(s, false)) { dead.insert(h); return false; }
  vector<u32> c;
  auto tryset = [&](int op, int i, int j, u32 z, bool ka, bool kb) {
    c.clear(); for (int t = 0; t < n; t++) { if (t == i && !ka) continue; if (t == j && !kb) continue; c.push_back(s[t]); }
    c.push_back(z); std::sort(c.begin(), c.end());
    if ((int)c.size() > r) return false;
    if (!sep(c, (int)c.size() < r)) return false;
    vector<u32> d = c; path.push_back({op, s[i], j >= 0 ? s[j] : 0, z});
    if (go(d, r - 1)) return true; path.pop_back(); return false;
  };
  auto fresh = [&](u32 z) { return z != 0 && z != ALL && !std::binary_search(s.begin(), s.end(), z); };
  for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) for (int op = 0; op < 2; op++) {
    u32 z = op ? (s[i] | s[j]) : (s[i] & s[j]); if (!fresh(z)) continue;
    if (tryset(op, i, j, z, false, false)) return true;
    if (!tight) { if (tryset(op, i, j, z, true, false) || tryset(op, i, j, z, false, true) || tryset(op, i, j, z, true, true)) return true; }
  }
  if (!tight) for (int i = 0; i < n; i++) { u32 z = ~s[i] & ALL; if (!fresh(z)) continue; if (tryset(2, i, -1, z, false, true) || tryset(2, i, -1, z, true, true)) return true; }
  dead.insert(h); return false;
}
int main(int argc, char** argv) {
  u32 table = strtoul(argv[1], 0, 10); LIMIT = argc > 2 ? atof(argv[2]) : 60; GOAL = table & ALL;
  vector<u32> in(10);
  for (int p = 0; p < 25; p++) { in[p / 5] |= 1u << p; in[5 + p % 5] |= 1u << p; }
  for (int k = 1; k <= 12; k++) {
    for (int m = 1; m < 1024; m++) {
      vector<u32> s; for (int i = 0; i < 10; i++) if (m >> i & 1) s.push_back(in[i]);
      std::sort(s.begin(), s.end());
      if ((int)s.size() > k + 1 || !sep(s, (int)s.size() < k + 1)) continue;
      path.clear();
      if (go(s, k)) {
        printf("k %d\n", (int)path.size());
        vector<std::pair<u32, int>> id; for (int i = 0; i < 10; i++) id.push_back({in[i], i});
        auto find = [&](u32 v) { for (int t = id.size() - 1; t >= 0; t--) if (id[t].first == v) return id[t].second; exit(3); };
        for (size_t t = 0; t < path.size(); t++) { G g = path[t]; int a = find(g.a); int b = g.op < 2 ? find(g.b) : -1; printf("%s %d %d\n", g.op == 0 ? "and" : g.op == 1 ? "or" : "not", a, b); id.push_back({g.z, 10 + (int)t}); }
        return 0;
      }
    }
    fprintf(stderr, "no circuit with %d gates (%.1fs)\n", k, std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count());
  }
  puts("NONE"); return 1;
}
