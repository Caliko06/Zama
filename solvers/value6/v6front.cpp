// ExactFront chunked-BFS lower-bound certifier for 6-input circuits (value6 k=13..14).
// Implements the exact Petersen1887 binate/matrix clique + Markov chain + Fused.children
// proof kernel (Apache-2.0, adapted from open-goat/pequalnp-proofs PR #145728).
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

using u64 = uint64_t;
using u32 = uint32_t;

static constexpr u64 ROOTS[6] = {
    0xaaaaaaaaaaaaaaaaULL, // x0
    0xccccccccccccccccULL, // x1
    0xf0f0f0f0f0f0f0f0ULL, // x2
    0xff00ff00ff00ff00ULL, // x3
    0xffff0000ffff0000ULL, // x4
    0xffffffff00000000ULL  // x5
};

static inline int root_index(u64 w) {
    for (int i = 0; i < 6; ++i) if (ROOTS[i] == w) return i;
    return -1;
}

// 64x64 bit matrix stored as 64 rows of u64: row q has bits for p in 0..63.
// In Lean: rows w has bit (128*q+p) = w[p]; cols w has bit (128*q+p) = w[q].
// So row q of (rows w & ~cols w) is (w[q] ? 0 : w).
// Row q of (rows w ^ cols w) is (w[q] ? ~w : w).
struct Mat64 {
    u64 r[64];
};

static inline bool cuts_check(const std::vector<u64>& ws, bool mono, u64 target) {
    // sparseTarget row q: if target[q]==0 then target else 0.
    // We check if there exists (p, q) with target[p]=1, target[q]=0 such that
    // for all w in ws, failureMask(mono, w[p], w[q]) == 0.
    // mono=true: failureMask = w[p] & !w[q]. Bad row q for w = (w[q] ? 0 : w).
    // mono=false: failureMask = w[p] ^ w[q]. Bad row q for w = (w[q] ? ~w : w).
    u64 neg_t = ~target;
    for (u64 m = neg_t; m; m &= m - 1) {
        int q = __builtin_ctzll(m);
        u64 covered = 0;
        if (mono) {
            for (u64 w : ws) {
                if (!((w >> q) & 1ULL)) covered |= w;
            }
        } else {
            for (u64 w : ws) {
                covered |= ((w >> q) & 1ULL) ? ~w : w;
            }
        }
        if ((target & ~covered) != 0) return true;
    }
    return false;
}

static inline bool varies(u64 scope, u64 w) {
    u64 yes = scope & w;
    return yes != 0 && yes != scope;
}

// Compute sensitive mask for each word in ws.
// Bit r is 1 iff exists q with target[r]!=target[q] and for all v!=w in ws, v[r]==v[q].
static void compute_sensors(const std::vector<u64>& ws, u64 target, std::vector<u64>& sens) {
    int n = (int)ws.size();
    sens.assign(n, 0ULL);
    // Group rows by their signature across all words in ws, OR directly:
    // For each q in 0..63:
    //   diff_i(q) = ((ws[i]>>q)&1) ? ~ws[i] : ws[i]  (bits r where ws[i][r] != ws[i][q])
    //   pair_t(q) = ((target>>q)&1) ? ~target : target
    //   A bit r is sensitive for i via q iff pair_t(q)[r]=1 and for all j!=i, diff_j(q)[r]=0.
    //   Track prefix/suffix OR of diff_j(q) — O(n) per q!
    u64 pref[20], suff[20], diff[20];
    for (int q = 0; q < 64; ++q) {
        u64 pt = ((target >> q) & 1ULL) ? ~target : target;
        for (int i = 0; i < n; ++i) {
            diff[i] = ((ws[i] >> q) & 1ULL) ? ~ws[i] : ws[i];
        }
        pref[0] = 0;
        for (int i = 0; i < n; ++i) pref[i + 1] = pref[i] | diff[i];
        suff[n] = 0;
        for (int i = n - 1; i >= 0; --i) suff[i] = suff[i + 1] | diff[i];
        for (int i = 0; i < n; ++i) {
            u64 exc = pref[i] | suff[i + 1];
            sens[i] |= (pt & ~exc);
        }
    }
}

static inline bool sensor_edge(u64 wi, u64 si, u64 wj, u64 sj) {
    u64 shared = si & sj;
    return varies(shared, wi) || varies(shared, wj);
}

static inline bool both_signs(u64 w, u64 s, u64 target) {
    return varies(s & target, w) || varies(s & ~target, w);
}

// Find max clique in small graph (n <= 16) using bitmask branch-and-bound.
static u32 find_max_clique(int n, const u32 adj[16], u32 cand_mask) {
    u32 best = 0;
    int best_sz = 0;
    auto dfs = [&](auto& self, u32 cur, int cur_sz, u32 cand) -> void {
        if (cur_sz + __builtin_popcount(cand) <= best_sz) return;
        if (cand == 0) {
            if (cur_sz > best_sz) {
                best_sz = cur_sz;
                best = cur;
            }
            return;
        }
        while (cand) {
            if (cur_sz + __builtin_popcount(cand) <= best_sz) return;
            int v = __builtin_ctz(cand);
            cand &= cand - 1;
            self(self, cur | (1u << v), cur_sz + 1, cand & adj[v]);
        }
    };
    dfs(dfs, 0, 0, cand_mask);
    return best;
}

// Find a clique (binate or matrix) that prunes (ws, bin), returning packedHint code or 0.
// Also returns max_bin_lb if out_lb != nullptr (minimum b required).
static u64 find_clique_hint(const std::vector<u64>& ws, int bin, u64 target, int* out_lb = nullptr, u32* out_mask = nullptr, bool* out_binate = nullptr) {
    int n = (int)ws.size();
    if (n > 16) return 0;
    std::vector<u64> sens;
    compute_sensors(ws, target, sens);

    u32 adj[16] = {};
    u32 binate_mask = 0;
    for (int i = 0; i < n; ++i) {
        if (both_signs(ws[i], sens[i], target)) binate_mask |= (1u << i);
        for (int j = i + 1; j < n; ++j) {
            if (sensor_edge(ws[i], sens[i], ws[j], sens[j])) {
                adj[i] |= (1u << j);
                adj[j] |= (1u << i);
            }
        }
    }

    // Check binateClique first: needs bin + 1 < n + |vs|  =>  b >= n + |vs| - 1
    u32 bcl = find_max_clique(n, adj, binate_mask);
    int bsz = __builtin_popcount(bcl);
    int bin_lb = (bsz > 0) ? (n + bsz - 1) : 0;

    // Check matrixClique: needs bin + 2 < n + |vs|  =>  b >= n + |vs| - 2
    u32 all_mask = (1u << n) - 1u;
    u32 mcl = find_max_clique(n, adj, all_mask);
    int msz = __builtin_popcount(mcl);
    int mat_lb = (msz > 0) ? (n + msz - 2) : 0;

    if (out_lb) *out_lb = std::max(bin_lb, mat_lb);

    if (bsz > 0 && bin + 1 < n + bsz) {
        if (out_mask) *out_mask = bcl;
        if (out_binate) *out_binate = true;
        return ((u64)bcl << 2) | 3ULL;
    }
    if (msz > 0 && bin + 2 < n + msz) {
        if (out_mask) *out_mask = mcl;
        if (out_binate) *out_binate = false;
        return ((u64)mcl << 2) | 1ULL;
    }
    return 0;
}

// Find longest alternating drop chain under RowLe(ws):
// r0 <= r1 <= ... <= r_{L-1} maximizing successiveDrops(target, rs).
// Returns (max_drops, chain_rows) where chain_rows has length 2*drops (alternating 1,0,1,0...).
static std::pair<int, std::vector<int>> find_markov_chain(const std::vector<u64>& ws, u64 target) {
    // RowLe(ws, r, q) iff for all w in ws, w[r]=1 -> w[q]=1.
    // Precompute le[r] = bitmask of q such that RowLe(ws, r, q) and q != r.
    u64 le[64];
    for (int r = 0; r < 64; ++r) {
        u64 m = ~0ULL;
        for (u64 w : ws) {
            if ((w >> r) & 1ULL) m &= w;
        }
        // Only strict progress or any valid DAG? Note RowLe can have equivalence classes (r<=q and q<=r).
        // For alternating target[r]=1 -> target[q]=0 -> target[r2]=1, we only ever need transitions
        // between opposite target bits! Even if r and q are equivalent in ws, target[r]!=target[q]
        // means we can bounce infinitely if equivalence class has both 0 and 1!
        // Wait: if equivalence class has both 1 and 0, then cuts(mono=false) already pruned it if u>0,
        // and cuts(mono=true) pruned it if u==0! Still, avoid cycles in DP by bounding length to 16.
        le[r] = m;
    }
    // DP by step k = 0..16:
    // Reachable rows at step k with alternating parity:
    // step 0: target=1; step 1: target=0 (1 drop); step 2: target=1; step 3: target=0 (2 drops); ...
    // Up to 16 steps (8 drops, for inv=3).
    u64 reach[17];
    int parent[17][64];
    std::memset(parent, -1, sizeof(parent));
    reach[0] = target;
    int best_step = 0;
    for (int k = 1; k <= 16; ++k) {
        u64 want = (k % 2 == 1) ? ~target : target;
        u64 nxt = 0;
        for (u64 m = reach[k - 1]; m; m &= m - 1) {
            int r = __builtin_ctzll(m);
            u64 cand = le[r] & want & ~nxt;
            for (u64 c = cand; c; c &= c - 1) {
                int q = __builtin_ctzll(c);
                parent[k][q] = r;
                nxt |= (1ULL << q);
            }
        }
        reach[k] = nxt;
        if (nxt) best_step = k;
        else break;
    }
    // Number of drops at odd step (2*d - 1) is d.
    int max_drops = (best_step + 1) / 2;
    if (best_step % 2 == 0 && best_step > 0) max_drops = best_step / 2;
    int end_step = 2 * max_drops - 1;
    std::vector<int> chain;
    if (max_drops > 0) {
        int cur = __builtin_ctzll(reach[end_step]);
        chain.resize(end_step + 1);
        for (int k = end_step; k >= 0; --k) {
            chain[k] = cur;
            cur = parent[k][cur];
        }
    }
    return {max_drops, chain};
}

// Encode chain of length 2*(2^inv) into packedHint code (div 4, base 64).
// Note: for inv=3, 2*8=16 rows * 6 bits = 96 bits -> needs big int (string hex)!
// For inv<=2, 2*4=8 rows * 6 bits = 48 bits + 2 bits = 50 bits -> fits in u64!
struct BigHex {
    // Store as vector of u64 limbs (little-endian) or simple decimal/hex string.
    std::vector<u64> limbs;
    BigHex() {}
    BigHex(u64 v) { if (v) limbs.push_back(v); }
    bool operator==(const BigHex& o) const { return limbs == o.limbs; }
    bool operator<(const BigHex& o) const {
        if (limbs.size() != o.limbs.size()) return limbs.size() < o.limbs.size();
        for (int i = (int)limbs.size() - 1; i >= 0; --i)
            if (limbs[i] != o.limbs[i]) return limbs[i] < o.limbs[i];
        return false;
    }
    void set_bits(int bit_pos, u64 val, int width) {
        for (int b = 0; b < width; ++b) {
            if ((val >> b) & 1ULL) {
                int pos = bit_pos + b;
                int li = pos / 64, bi = pos % 64;
                if ((int)limbs.size() <= li) limbs.resize(li + 1, 0);
                limbs[li] |= (1ULL << bi);
            }
        }
    }
    std::string to_hex() const {
        if (limbs.empty()) return "0x0";
        std::ostringstream oss;
        oss << "0x" << std::hex << limbs.back();
        for (int i = (int)limbs.size() - 2; i >= 0; --i) {
            oss << std::setw(16) << std::setfill('0') << limbs[i];
        }
        return oss.str();
    }
};

static BigHex encode_markov_hint(const std::vector<int>& chain, int inv) {
    int need_rows = 2 * (1 << inv);
    // chain has at least need_rows elements (alternating 1,0,1,0...).
    BigHex h;
    // code % 4 == 0, code / 4 encodes rows in base 64 (6 bits each, starting at bit 2).
    for (int i = 0; i < need_rows; ++i) {
        int r = (i < (int)chain.size()) ? chain[i] : chain.back();
        h.set_bits(2 + 6 * i, (u64)r, 6);
    }
    return h;
}

struct State {
    std::vector<u64> words;
    int bin;
    int inv;
    bool operator==(const State& o) const {
        return bin == o.bin && inv == o.inv && words == o.words;
    }
    bool operator<(const State& o) const {
        if (bin != o.bin) return bin < o.bin;
        if (inv != o.inv) return inv < o.inv;
        return words < o.words;
    }
};

struct StateHash {
    size_t operator()(const State& s) const {
        u64 h = ((u64)s.bin << 8) ^ (u64)s.inv ^ (s.words.size() * 0x9e3779b97f4a7c15ULL);
        for (u64 w : s.words) {
            h ^= w + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return (size_t)h;
    }
};

static std::vector<u64> make_child_words(const std::vector<u64>& l, u64 w, u64 a, u64 b, bool ka, bool kb) {
    std::vector<u64> out;
    out.reserve(l.size() + 1);
    bool inserted = false;
    for (u64 v : l) {
        if (((v != a) || ka) && ((v != b) || kb)) {
            if (!inserted && w <= v) {
                out.push_back(w);
                inserted = true;
            }
            out.push_back(v);
        }
    }
    if (!inserted) out.push_back(w);
    return out;
}

static inline bool allowed_word(const std::vector<u64>& l, u64 z) {
    if (z == 0 || z == ~0ULL) return false;
    for (u64 v : l) if (v == z) return false;
    return true;
}

static inline bool done_at(const State& s, u64 target) {
    return s.words.size() == 1 && s.words[0] == target;
}

// Exact bit-for-bit mirror of MorningSuffix.Fused.children
static void fused_children(const State& s, u64 target, std::vector<State>& out) {
    out.clear();
    if (s.inv > 0) {
        int u = s.inv - 1;
        bool mode = (u == 0);
        for (u64 a : s.words) {
            u64 z = ~a;
            if (allowed_word(s.words, z)) {
                for (int ki = 0; ki < 2; ++ki) {
                    bool k = (ki == 1);
                    auto cw = make_child_words(s.words, z, a, a, k, k);
                    if ((int)cw.size() > s.bin + 1) continue;
                    if (cuts_check(cw, mode, target)) continue;
                    out.push_back({std::move(cw), s.bin, u});
                }
            }
        }
    }
    if (s.bin > 0) {
        bool mode = (s.inv == 0);
        for (u64 a : s.words) {
            for (u64 b : s.words) {
                if (b < a) {
                    for (int opi = 0; opi < 2; ++opi) {
                        bool op = (opi == 1);
                        u64 z = op ? (a & b) : (a | b);
                        if (allowed_word(s.words, z)) {
                            for (int kai = 0; kai < 2; ++kai) {
                                for (int kbi = 0; kbi < 2; ++kbi) {
                                    bool ka = (kai == 1), kb = (kbi == 1);
                                    auto cw = make_child_words(s.words, z, a, b, ka, kb);
                                    if ((int)cw.size() > s.bin) continue; // (s.bin - 1) + 1
                                    if (cuts_check(cw, mode, target)) continue;
                                    out.push_back({std::move(cw), s.bin - 1, s.inv});
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

struct BranchResult {
    bool ok = false;
    bool hit_done = false;
    int b0 = 0, u0 = 0;
    int total_states = 0;
    int max_layer = 0;
    std::vector<std::vector<State>> layers;
    // For each layer d, for each state i, list of child codes:
    // >= 0: index in layers[d+1]
    // < 0: -(sym_idx + 1) where sym_idx indexes into local_syms
    std::vector<std::vector<std::vector<int>>> child_refs;
    std::vector<BigHex> local_syms;
};

static BranchResult run_bfs_branch(u64 target, int b0, int u0, int max_layer_cap, int max_total_cap) {
    BranchResult res;
    res.b0 = b0;
    res.u0 = u0;

    std::map<BigHex, int> sym_map;
    auto intern_sym = [&](const BigHex& h) -> int {
        auto it = sym_map.find(h);
        if (it != sym_map.end()) return it->second;
        int id = (int)res.local_syms.size();
        sym_map[h] = id;
        res.local_syms.push_back(h);
        return id;
    };

    State root;
    root.words.assign(ROOTS, ROOTS + 6);
    root.bin = b0;
    root.inv = u0;

    res.layers.push_back({root});
    res.total_states = 1;
    res.max_layer = 1;

    std::vector<State> kids;
    for (int d = 0; d < (int)res.layers.size(); ++d) {
        const auto& cur = res.layers[d];
        std::vector<State> nxt;
        std::unordered_map<State, int, StateHash> nxt_idx;
        std::vector<std::vector<int>> refs(cur.size());

        for (size_t i = 0; i < cur.size(); ++i) {
            const State& s = cur[i];
            if (done_at(s, target)) {
                res.hit_done = true;
                return res;
            }
            fused_children(s, target, kids);
            refs[i].reserve(kids.size());
            for (const State& t : kids) {
                if (done_at(t, target)) {
                    res.hit_done = true;
                    return res;
                }
                // Try clique hint first (fastest and strongest)
                u64 ch = find_clique_hint(t.words, t.bin, target);
                if (ch != 0) {
                    int sid = intern_sym(BigHex(ch));
                    refs[i].push_back(-(sid + 1));
                    continue;
                }
                // Try Markov chain hint if t.inv <= 3
                if (t.inv <= 3) {
                    auto [drops, chain] = find_markov_chain(t.words, target);
                    if (drops >= (1 << t.inv)) {
                        int sid = intern_sym(encode_markov_hint(chain, t.inv));
                        refs[i].push_back(-(sid + 1));
                        continue;
                    }
                }
                // Otherwise add to next layer
                auto it = nxt_idx.find(t);
                int idx;
                if (it == nxt_idx.end()) {
                    idx = (int)nxt.size();
                    nxt_idx[t] = idx;
                    nxt.push_back(t);
                    if ((int)nxt.size() > max_layer_cap || res.total_states + (int)nxt.size() > max_total_cap) {
                        return res;
                    }
                } else {
                    idx = it->second;
                }
                refs[i].push_back(idx);
            }
        }
        res.child_refs.push_back(std::move(refs));
        if (!nxt.empty()) {
            res.total_states += (int)nxt.size();
            if ((int)nxt.size() > res.max_layer) res.max_layer = (int)nxt.size();
            res.layers.push_back(std::move(nxt));
        }
    }
    res.ok = true;
    return res;
}

static void root_bounds(u64 target, int& bin_min, u32& clique_mask, bool& clique_binate, int& not_min, std::vector<int>& root_chain) {
    std::vector<u64> rvec(ROOTS, ROOTS + 6);
    bin_min = 0;
    clique_mask = 0;
    clique_binate = true;
    find_clique_hint(rvec, 0, target, &bin_min, &clique_mask, &clique_binate);
    // Re-extract exact mask for budget = bin_min - 1
    if (bin_min > 0) {
        find_clique_hint(rvec, bin_min - 1, target, nullptr, &clique_mask, &clique_binate);
    }
    auto [drops, chain] = find_markov_chain(rvec, target);
    not_min = 0;
    while ((1 << not_min) <= drops) not_min++;
    root_chain = std::move(chain);
}

static std::string build_append_tree(int count, int chunk_sz) {
    std::vector<std::string> items;
    for (int i = 0; i < count; i += chunk_sz) {
        items.push_back("(cs c" + std::to_string(i) + ")");
    }
    auto rec = [&](auto& self, int l, int r) -> std::string {
        if (l + 1 == r) return items[l];
        int m = (l + r) / 2;
        return "(appendSafe " + self(self, l, m) + " " + self(self, m, r) + ")";
    };
    return rec(rec, 0, (int)items.size());
}

// Emit the full Lean proof using template header (lines 1..2238 of hostie_127383.lean parameterized)
static bool emit_lean(
    u64 target, int k_target,
    const std::string& ns, const std::string& thm_name,
    const std::string& witness_lean,
    const std::string& template_path,
    const std::string& out_path,
    int max_layer_cap, int max_total_cap,
    int& out_total_states)
{
    int bin_min = 0, not_min = 0;
    u32 clique_mask = 0;
    bool clique_binate = true;
    std::vector<int> root_chain;
    root_bounds(target, bin_min, clique_mask, clique_binate, not_min, root_chain);

    // Need to prove s >= k_target, i.e., refute b + u <= k_target - 1
    // with b >= bin_min and u >= not_min.
    // Partition (b, u) with b >= bin_min, u >= not_min, b + u <= k_target - 1
    // by u = not_min, not_min + 1, ..., (k_target - 1 - bin_min).
    // For each u_val, b_cap = k_target - 1 - u_val.
    // Wait: TwoRun with b <= b_cap and u <= u_val is covered by rootState(b_cap, u_val)!
    // Specifically:
    //   if b <= b_min: b <= b_min, u <= k_target - 1 - b_min
    //   else if b <= b_min + 1: b <= b_min + 1, u <= k_target - 2 - b_min
    //   ...
    //   until b <= k_target - 1 - not_min, u <= not_min.
    std::vector<std::pair<int, int>> cases;
    if (bin_min + not_min < k_target) {
        int max_b = k_target - 1 - not_min;
        for (int b_cap = bin_min; b_cap <= max_b; ++b_cap) {
            int u_cap = k_target - 1 - b_cap;
            if (u_cap > 3) return false; // decodeState uses u % 4
            cases.push_back({b_cap, u_cap});
        }
    }

    std::vector<BranchResult> branches;
    out_total_states = 0;
    for (auto [bc, uc] : cases) {
        auto br = run_bfs_branch(target, bc, uc, max_layer_cap, max_total_cap - out_total_states);
        if (!br.ok) return false;
        out_total_states += br.total_states;
        branches.push_back(std::move(br));
    }

    // Merge global codebook and extraWords
    std::map<BigHex, int> global_sym_map;
    std::vector<BigHex> global_syms;
    auto intern_global_sym = [&](const BigHex& h) -> int {
        auto it = global_sym_map.find(h);
        if (it != global_sym_map.end()) return it->second;
        int id = (int)global_syms.size();
        global_sym_map[h] = id;
        global_syms.push_back(h);
        return id;
    };

    std::unordered_map<u64, int> extra_map;
    std::vector<u64> extra_words;
    auto intern_extra = [&](u64 w) -> int {
        auto it = extra_map.find(w);
        if (it != extra_map.end()) return it->second;
        int id = (int)extra_words.size();
        extra_map[w] = id;
        extra_words.push_back(w);
        return id;
    };

    for (const auto& br : branches) {
        for (const auto& sym : br.local_syms) intern_global_sym(sym);
        for (const auto& layer : br.layers) {
            for (const auto& s : layer) {
                int ext_cnt = 0;
                for (u64 w : s.words) {
                    if (root_index(w) < 0) {
                        intern_extra(w);
                        ext_cnt++;
                    }
                }
                if (ext_cnt > 6) return false; // extras dict 6
            }
        }
    }

    if (global_syms.size() > 512) return false; // code in 512..1023
    if (extra_words.size() > 511) return false; // 9-bit 1-based index

    // Read template
    std::ifstream tf(template_path);
    if (!tf) {
        std::cerr << "Cannot open template: " << template_path << "\n";
        return false;
    }
    std::stringstream tbuf;
    tbuf << tf.rdbuf();
    std::string head = tbuf.str();

    // Build rootClique list string
    std::ostringstream rc_oss;
    rc_oss << "[";
    bool first = true;
    for (int i = 0; i < 6; ++i) {
        if ((clique_mask >> i) & 1u) {
            if (!first) rc_oss << ",";
            rc_oss << ROOTS[i];
            first = false;
        }
    }
    rc_oss << "]";

    // Build rootLimits proof
    std::ostringstream rl_oss;
    rl_oss << "def rootClique : List Nat := " << rc_oss.str() << "\n";
    rl_oss << "theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : "
           << bin_min << " ≤ b ∧ " << not_min << " ≤ u := by\n";
    rl_oss << "  constructor\n";
    if (bin_min == 0) {
        rl_oss << "  · omega\n";
    } else {
        std::string fn = clique_binate ? "Matrix.binateClique" : "Matrix.matrixClique";
        std::string snd = clique_binate ? "Matrix.binateClique_sound" : "Matrix.matrixClique_sound";
        rl_oss << "  · by_contra! small\n";
        rl_oss << "    have cert : " << fn << " (rootState " << (bin_min - 1) << " u).words rootClique (rootState " << (bin_min - 1) << " u).bin = true := by\n";
        rl_oss << "      change " << fn << " roots rootClique " << (bin_min - 1) << " = true\n";
        rl_oss << "      decide +kernel\n";
        rl_oss << "    exact " << snd << " cert ⟨b,u,by change b ≤ " << (bin_min - 1) << "; omega,by rfl,run⟩\n";
    }
    if (not_min == 0) {
        rl_oss << "  · omega\n";
    } else {
        int drops_val = (int)root_chain.size() / 2;
        std::ostringstream xs_oss;
        xs_oss << "[";
        for (size_t i = 1; i < root_chain.size(); ++i) {
            if (i > 1) xs_oss << ", ";
            xs_oss << root_chain[i];
        }
        xs_oss << "]";
        rl_oss << "  · have bound := checked_chain_bound (r := " << root_chain[0] << ") (xs := " << xs_oss.str() << ") run (by decide +kernel)\n";
        rl_oss << "    have two : successiveDrops target " << root_chain[0] << " " << xs_oss.str() << " = " << drops_val << " := by decide +kernel\n";
        rl_oss << "    rw [two] at bound\n";
        rl_oss << "    by_contra! small\n";
        if (not_min == 1) {
            rl_oss << "    have hz : u = 0 := by omega\n    subst hz; simp_all\n";
        } else if (not_min == 2) {
            rl_oss << "    have cases : u = 0 ∨ u = 1 := by omega\n    rcases cases with zero|one <;> simp_all\n";
        } else if (not_min == 3) {
            rl_oss << "    have cases : u = 0 ∨ u = 1 ∨ u = 2 := by omega\n    rcases cases with c0|c1|c2 <;> simp_all\n";
        } else {
            rl_oss << "    have cases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega\n    rcases cases with c0|c1|c2|c3 <;> simp_all\n";
        }
    }

    auto replace_all = [](std::string& s, const std::string& from, const std::string& to) {
        size_t pos = 0;
        while ((pos = s.find(from, pos)) != std::string::npos) {
            s.replace(pos, from.size(), to);
            pos += to.size();
        }
    };
    replace_all(head, "__NS__", ns);
    replace_all(head, "__TARGET__", std::to_string(target));
    replace_all(head, "__BIN_MIN__", std::to_string(bin_min));
    replace_all(head, "__NOT_MIN__", std::to_string(not_min));
    replace_all(head, "__ROOT_LIMITS__", rl_oss.str());

    std::ofstream out(out_path);
    if (!out) return false;
    out << head << "\n";

    // Emit ExactFront if needed
    if (!branches.empty()) {
        out << "open Core Core.SixInputPrefix Core.SixInputCompact\n";
        out << "namespace ExactFront\n";
        out << "def book : Codebook := ⟨[], #[";
        for (size_t i = 0; i < global_syms.size(); ++i) {
            if (i) out << ",";
            out << global_syms[i].to_hex();
        }
        out << "]⟩\n";
        out << "def extraWords : Array Nat := #[";
        for (size_t i = 0; i < extra_words.size(); ++i) {
            if (i) out << ",";
            out << "0x" << std::hex << extra_words[i] << std::dec;
        }
        out << "]\n";

        // Emit pageBanks
        for (const auto& br : branches) {
            int total0 = br.b0 + br.u0;
            for (size_t d = 0; d < br.layers.size(); ++d) {
                const auto& lay = br.layers[d];
                int n = (int)lay.size();
                // Encode each state
                std::vector<u64> codes(n);
                u64 max_code = 0;
                for (int i = 0; i < n; ++i) {
                    const State& s = lay[i];
                    u64 rmask = 0;
                    std::vector<u64> exts;
                    for (u64 w : s.words) {
                        int ri = root_index(w);
                        if (ri >= 0) rmask |= (1ULL << ri);
                        else exts.push_back((u64)(extra_map[w] + 1));
                    }
                    u64 code = (u64)s.inv + 4ULL * rmask;
                    u64 mul = 256ULL;
                    for (u64 e : exts) {
                        code += e * mul;
                        mul *= 512ULL;
                    }
                    codes[i] = code;
                    if (code > max_code) max_code = code;
                }
                int width = 1;
                while (width < 64 && (1ULL << width) <= max_code) width++;
                if (width < 8) width = 8;

                // Pack 16 states per page
                int num_pages = (n + 15) / 16;
                out << "def p" << br.b0 << "u" << br.u0 << "d" << d
                    << " := pageBank extraWords " << (total0 - (int)d) << " " << n << " " << width << " #[";
                for (int p = 0; p < num_pages; ++p) {
                    if (p) out << ",";
                    BigHex page;
                    for (int k = 0; k < 16 && p * 16 + k < n; ++k) {
                        page.set_bits(width * k, codes[p * 16 + k], width);
                    }
                    out << page.to_hex();
                }
                out << "]\n";
            }
        }

        // Emit Cp{b}u{u}d{d} chunks bottom-up
        const int CHUNK_SZ = 4;
        for (const auto& br : branches) {
            std::string btag = std::to_string(br.b0) + "u" + std::to_string(br.u0);
            for (int d = (int)br.layers.size() - 1; d >= 0; --d) {
                std::string cur_p = "p" + btag + "d" + std::to_string(d);
                std::string nxt_p = (d + 1 < (int)br.layers.size())
                    ? ("p" + btag + "d" + std::to_string(d + 1))
                    : "(fun _ => none)";
                std::string nxt_safe = (d + 1 < (int)br.layers.size())
                    ? ("Cp" + btag + "d" + std::to_string(d + 1) + ".safe")
                    : "noNext";

                out << "namespace Cp" << btag << "d" << d << "\n";
                out << "def R := chunk book " << cur_p << " " << nxt_p << " 0\n";
                out << "theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN " << cur_p << " i n := chunkSafe " << nxt_safe << " ok\n";

                int n = (int)br.layers[d].size();
                for (int start = 0; start < n; start += CHUNK_SZ) {
                    int len = std::min(CHUNK_SZ, n - start);
                    // Pack len rows into BigHex:
                    // chunk reads n = code % 2048 (11 bits), bits = code / 2048,
                    // row data = bits % 2^n, next = bits >>> n.
                    BigHex code;
                    int bit_pos = 0;
                    for (int k = 0; k < len; ++k) {
                        const auto& refs = br.child_refs[d][start + k];
                        int rbits = 10 * (int)refs.size();
                        if (rbits >= 2048) return false; // 11-bit length field
                        code.set_bits(bit_pos, (u64)rbits, 11);
                        bit_pos += 11;
                        for (int r : refs) {
                            u64 edge_code;
                            if (r >= 0) {
                                edge_code = (u64)r;
                            } else {
                                int local_sid = -r - 1;
                                int gsid = global_sym_map[br.local_syms[local_sid]];
                                edge_code = 512ULL + (u64)gsid;
                            }
                            code.set_bits(bit_pos, edge_code, 10);
                            bit_pos += 10;
                        }
                    }
                    out << "theorem c" << start << " : R " << start << " " << len << " " << code.to_hex() << " = true := by decide +kernel\n";
                }
                out << "set_option maxRecDepth 100000 in\n";
                out << "set_option maxHeartbeats 0 in\n";
                out << "theorem safe : ∀ i t, " << cur_p << " i = some t → ¬Possible full target t := by\n";
                out << "  apply pageAfter\n";
                out << "  exact " << build_append_tree(n, CHUNK_SZ) << "\n";
                out << "end Cp" << btag << "d" << d << "\n";
            }
            out << "theorem close" << btag << " : ¬Possible full target (MorningSuffix.rootState " << br.b0 << " " << br.u0
                << ") := Cp" << btag << "d0.safe 0 _ (by decide +kernel)\n";
        }
        out << "end ExactFront\n\n";
    }

    // Upper bound witness + final theorem
    out << "open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity\n";
    out << "def witness" << k_target << " : Circuit := " << witness_lean << "\n";
    out << "theorem upper" << k_target << " : HasCircuitSize 6 (fun x : Fin 6 → Bool => (" << target << " : ℕ).testBit (tableIndex x)) " << k_target << " :=\n";
    out << "  ⟨witness" << k_target << ", by simp [witness" << k_target << ", FanInTwo], by decide, by decide +kernel⟩\n\n";
    out << "end " << ns << "\n\n";
    out << "open " << ns << " in\n";
    out << "theorem " << thm_name << " : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (" << target << " : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) " << k_target << " ∧\n";
    out << "  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (" << target << " : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → " << k_target << " ≤ t) := by\n";
    out << "  refine ⟨upper" << k_target << ", ?_⟩\n";
    out << "  intro s ok\n";
    out << "  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok\n";
    if (branches.empty()) {
        out << "  omega\n";
    } else {
        out << "  by_contra! short\n";
        for (size_t i = 0; i < branches.size(); ++i) {
            int bc = branches[i].b0, uc = branches[i].u0;
            std::string btag = std::to_string(bc) + "u" + std::to_string(uc);
            if (i + 1 < branches.size()) {
                out << "  by_cases h" << i << " : b ≤ " << bc << "\n";
                out << "  · apply ExactFront.close" << btag << "\n";
                out << "    exact ⟨b,u,h" << i << ",by change u ≤ " << uc << "; omega,run⟩\n";
            } else {
                out << "  apply ExactFront.close" << btag << "\n";
                out << "  exact ⟨b,u,by change b ≤ " << bc << "; omega,by change u ≤ " << uc << "; omega,run⟩\n";
            }
        }
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage:\n"
                  << "  v6front --probe <tt_u64> <k_target> [max_layer=512] [max_total=1500]\n"
                  << "  v6front --census <file_with_id_vmax_tt>\n"
                  << "  v6front --emit <tt_u64> <k_target> <ns> <thm> <witness_lean> <template_path> <out_path> [max_layer=512] [max_total=1500]\n";
        return 1;
    }
    std::string mode = argv[1];
    if (mode == "--probe") {
        u64 tt = std::stoull(argv[2]);
        int kt = std::stoi(argv[3]);
        int max_lay = (argc > 4) ? std::stoi(argv[4]) : 512;
        int max_tot = (argc > 5) ? std::stoi(argv[5]) : 1500;
        int bin_min = 0, not_min = 0;
        u32 cmask = 0; bool cbin = true; std::vector<int> rch;
        root_bounds(tt, bin_min, cmask, cbin, not_min, rch);
        std::cout << "root binMin=" << bin_min << " notMin=" << not_min << " free_lb=" << (bin_min + not_min) << "\n";
        if (bin_min + not_min >= kt) {
            std::cout << "OK states=0 (FREE_AT_ROOT)\n";
            return 0;
        }
        int max_b = kt - 1 - not_min;
        int tot = 0;
        for (int bc = bin_min; bc <= max_b; ++bc) {
            int uc = kt - 1 - bc;
            auto br = run_bfs_branch(tt, bc, uc, max_lay, max_tot - tot);
            std::cout << "  branch(" << bc << "," << uc << "): ok=" << br.ok
                      << " done=" << br.hit_done << " states=" << br.total_states
                      << " max_layer=" << br.max_layer << " depth=" << br.layers.size() << "\n";
            if (!br.ok) return 2;
            tot += br.total_states;
        }
        std::cout << "OK states=" << tot << "\n";
        return 0;
    } else if (mode == "--census") {
        std::ifstream f(argv[2]);
        std::string id; int vmax; u64 tt;
        int n_free13 = 0, n_ok13 = 0, n_free14 = 0, n_ok14 = 0, n_tot = 0;
        while (f >> id >> vmax >> tt) {
            n_tot++;
            int bin_min = 0, not_min = 0;
            u32 cmask = 0; bool cbin = true; std::vector<int> rch;
            root_bounds(tt, bin_min, cmask, cbin, not_min, rch);
            int lb = bin_min + not_min;
            int st = -1;
            if (lb >= vmax) {
                st = 0;
                if (vmax == 13) n_free13++;
                if (vmax == 14) n_free14++;
            } else if (vmax <= 14) {
                int max_b = vmax - 1 - not_min;
                int tot = 0;
                bool ok = true;
                for (int bc = bin_min; bc <= max_b; ++bc) {
                    int uc = vmax - 1 - bc;
                    if (uc > 3) { ok = false; break; }
                    auto br = run_bfs_branch(tt, bc, uc, 512, 1600 - tot);
                    if (!br.ok) { ok = false; break; }
                    tot += br.total_states;
                }
                if (ok) {
                    st = tot;
                    if (vmax == 13) n_ok13++;
                    if (vmax == 14) n_ok14++;
                }
            }
            if (st >= 0) {
                std::cout << "HIT " << id << " vmax=" << vmax << " binMin=" << bin_min
                          << " notMin=" << not_min << " states=" << st << "\n";
            }
        }
        std::cout << "SUMMARY total=" << n_tot
                  << " free13=" << n_free13 << " bfs13=" << n_ok13
                  << " free14=" << n_free14 << " bfs14=" << n_ok14 << "\n";
        return 0;
    } else if (mode == "--emit") {
        u64 tt = std::stoull(argv[2]);
        int kt = std::stoi(argv[3]);
        std::string ns = argv[4];
        std::string thm = argv[5];
        std::string wit = argv[6];
        std::string tmpl = argv[7];
        std::string outp = argv[8];
        int max_lay = (argc > 9) ? std::stoi(argv[9]) : 512;
        int max_tot = (argc > 10) ? std::stoi(argv[10]) : 1600;
        int tot_st = 0;
        if (!emit_lean(tt, kt, ns, thm, wit, tmpl, outp, max_lay, max_tot, tot_st)) {
            std::cerr << "FAIL\n";
            return 2;
        }
        std::cout << "EMIT_OK states=" << tot_st << "\n";
        return 0;
    }
    return 1;
}
