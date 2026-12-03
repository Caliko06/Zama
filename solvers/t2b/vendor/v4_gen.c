/* V4 LowerBin certificate generator for pequalnp-auto (6-input monotone lower bounds). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef uint64_t u64;

static const u64 ROOT_STOCK[6] = {
    0x5555555555555555ULL,
    0x3333333333333333ULL,
    0x0f0f0f0f0f0f0f0fULL,
    0x00ff00ff00ff00ffULL,
    0x0000ffff0000ffffULL,
    0x00000000ffffffffULL
};

static inline u64 canon(u64 mask, u64 w) {
    u64 v = w & mask;
    if (v == 0 || v == mask) return 0;
    u64 iv = mask ^ v;
    return (v < iv) ? v : iv;
}

static inline u64 bin_op(u64 mask, int op, u64 a, u64 b) {
    u64 r = 0;
    if (op == 0) r = a & b;
    else if (op == 1) r = a | b;
    else if (op == 2) r = a & (mask ^ b);
    else r = (mask ^ a) & b;
    return canon(mask, r);
}

typedef struct { u64 w[6]; } sep_t;

static inline sep_t sep_pack(u64 w) {
    sep_t r;
    r.w[0] = ((w >> 1) ^ w) & 0x5555555555555555ULL;
    r.w[1] = ((w >> 2) ^ w) & 0x3333333333333333ULL;
    r.w[2] = ((w >> 4) ^ w) & 0x0f0f0f0f0f0f0f0fULL;
    r.w[3] = ((w >> 8) ^ w) & 0x00ff00ff00ff00ffULL;
    r.w[4] = ((w >> 16) ^ w) & 0x0000ffff0000ffffULL;
    r.w[5] = ((w >> 32) ^ w) & 0x00000000ffffffffULL;
    return r;
}

static inline sep_t edge_pack(u64 mask, u64 goal) {
    u64 neg = mask ^ goal;
    sep_t r;
    r.w[0] = (((goal >> 1) & neg) | (goal & (neg >> 1))) & 0x5555555555555555ULL;
    r.w[1] = (((goal >> 2) & neg) | (goal & (neg >> 2))) & 0x3333333333333333ULL;
    r.w[2] = (((goal >> 4) & neg) | (goal & (neg >> 4))) & 0x0f0f0f0f0f0f0f0fULL;
    r.w[3] = (((goal >> 8) & neg) | (goal & (neg >> 8))) & 0x00ff00ff00ff00ffULL;
    r.w[4] = (((goal >> 16) & neg) | (goal & (neg >> 16))) & 0x0000ffff0000ffffULL;
    r.w[5] = (((goal >> 32) & neg) | (goal & (neg >> 32))) & 0x00000000ffffffffULL;
    return r;
}

static inline int sep_covers(sep_t ep, sep_t sp) {
    for (int i = 0; i < 6; i++) if ((ep.w[i] & sp.w[i]) != ep.w[i]) return 0;
    return 1;
}

static int dag_part_rec(const u64 *ws, int idx, int n, u64 p, u64 ng) {
    if (p == 0 || ng == 0) return 1;
    if (idx == n) return 0;
    u64 w = ws[idx];
    return dag_part_rec(ws, idx + 1, n, p & w, ng & w) &&
           dag_part_rec(ws, idx + 1, n, p & ~w, ng & ~w);
}

typedef struct { int tok; int code; } cur_entry_t;

#define MAX_BDS 256
#define MAX_SUBS 512

typedef struct {
    u64 mask;
    u64 stock[6];
    int sn;
    int lower;
    u64 goal;
    int id;
    int dim;
    int bds_ids[MAX_BDS];
    int nbds;
    int ncnt;
    int *f_parent;
    int *f_tok;
    int *par_off;
    int *par_len;
    cur_entry_t *all_curs;
    int total_curs;
} sub_t;

typedef struct { u64 w, a, b; } hist_t;

static inline int avail(const u64 *bank, int bn, u64 w) {
    if (w == 0) return 1;
    for (int i = 0; i < bn; i++) if (bank[i] == w) return 1;
    return 0;
}

static inline int add_uniq(u64 w, u64 *l, int *ln) {
    for (int i = 0; i < *ln; i++) if (l[i] == w) return 0;
    if (*ln >= 64) return 0;
    l[(*ln)++] = w;
    return 1;
}

static int bound_closes(const sub_t *b, int fuel, const u64 *ws, int wn, const hist_t *hist, int hn) {
    int fc = 0;
    for (int i = 0; i < wn; i++) if (canon(b->mask, ws[i]) == 0) fc++;
    int rem = (fuel >= fc) ? (fuel - fc) : 0;
    if (rem >= b->lower) return 0;

    u64 needed[64]; int nn = 0;
    for (int i = wn - 1; i >= 0; i--) {
        u64 v = canon(b->mask, ws[i]);
        if (!avail(b->stock, b->sn, v)) add_uniq(v, needed, &nn);
    }
    if (nn + rem >= b->lower) return 0;

    for (int i = 0; i < hn; i++) {
        u64 v = canon(b->mask, hist[i].w);
        if (avail(needed, nn, v) && v != 0) {
            u64 va = canon(b->mask, hist[i].a);
            u64 vb = canon(b->mask, hist[i].b);
            if (!avail(b->stock, b->sn, va)) { add_uniq(va, needed, &nn); if (nn + rem >= b->lower) return 0; }
            if (!avail(b->stock, b->sn, vb)) { add_uniq(vb, needed, &nn); if (nn + rem >= b->lower) return 0; }
        }
    }

    u64 bank[64]; int bn = b->sn;
    memcpy(bank, b->stock, bn * sizeof(u64));
    int rlen = 0;
    for (int i = hn - 1; i >= 0; i--) {
        u64 v = canon(b->mask, hist[i].w);
        if (v != 0 && avail(needed, nn, v) && !avail(bank, bn, v)) {
            u64 ac = canon(b->mask, hist[i].a);
            u64 bc = canon(b->mask, hist[i].b);
            if (avail(bank, bn, ac) && avail(bank, bn, bc)) {
                int ok = 0;
                for (int op = 0; op < 4; op++) if (bin_op(b->mask, op, ac, bc) == v) { ok = 1; break; }
                if (ok && bn < 64) {
                    bank[bn++] = v;
                    rlen++;
                    if (rlen + rem >= b->lower) return 0;
                }
            }
        }
    }
    for (int i = 0; i < wn; i++) if (!avail(bank, bn, canon(b->mask, ws[i]))) return 0;
    return 1;
}

#define MAX_NODES 32768
#define MAX_CURS  (1 << 20)
#define LOCAL_CUR_CAP 4096
#define HT_SIZE   (1 << 18)

typedef struct {
    int fuel;
    int wn;
    u64 ws[16];
    int parent;
    int tok;
    int cur_off;
    int cur_len;
} node_t;

static node_t g_nodes[MAX_NODES];
static int g_ncnt = 0;
static cur_entry_t g_root_cur[64];
static int g_root_clen = 0;
static cur_entry_t g_node_curs[MAX_CURS];
static int g_node_ccnt = 0;
static int g_node_limit = MAX_NODES;
static double g_deadline = 0.0;

typedef struct {
    int used;
    int fuel;
    int wn;
    u64 ws[16];
    int status;
} ht_entry_t;

static ht_entry_t g_ht[HT_SIZE];
static int g_ht_log[HT_SIZE];
static int g_ht_logn = 0;

static inline u64 hash_state(int fuel, const u64 *ws, int wn) {
    u64 h = (u64)fuel * 0x9e3779b97f4a7c15ULL ^ (u64)wn * 0xbf58476d1ce4e5b9ULL;
    for (int i = 0; i < wn; i++) h ^= ws[i] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    return h;
}

static int ht_lookup(int fuel, const u64 *ws, int wn) {
    u64 idx = hash_state(fuel, ws, wn) & (HT_SIZE - 1);
    while (g_ht[idx].used) {
        if (g_ht[idx].status != -99 && g_ht[idx].fuel == fuel && g_ht[idx].wn == wn &&
            memcmp(g_ht[idx].ws, ws, wn * sizeof(u64)) == 0)
            return g_ht[idx].status;
        idx = (idx + 1) & (HT_SIZE - 1);
    }
    return -99;
}

static void ht_insert(int fuel, const u64 *ws, int wn, int status) {
    u64 idx = hash_state(fuel, ws, wn) & (HT_SIZE - 1);
    int probes = 0;
    while (g_ht[idx].used) {
        if (g_ht[idx].status != -99 && g_ht[idx].fuel == fuel && g_ht[idx].wn == wn &&
            memcmp(g_ht[idx].ws, ws, wn * sizeof(u64)) == 0) {
            g_ht[idx].status = status;
            return;
        }
        idx = (idx + 1) & (HT_SIZE - 1);
        if (++probes >= HT_SIZE) return;
    }
    g_ht[idx].used = 1; g_ht[idx].fuel = fuel; g_ht[idx].wn = wn;
    memcpy(g_ht[idx].ws, ws, wn * sizeof(u64));
    g_ht[idx].status = status;
    if (status >= 0 && g_ht_logn < HT_SIZE) g_ht_log[g_ht_logn++] = (int)idx;
}

static u64 g_mask, g_goal;
static sep_t g_ep;
static const sub_t *g_bds[MAX_BDS];
static int g_nbds = 0;
static int g_top_n = 3;
static int g_bd_hits[MAX_BDS];
static long long g_calls = 0;

static void make_child(const u64 *ws, int wn, u64 z, u64 x, u64 y, int keepA, int keepB, u64 *out, int *outn) {
    int n = 0, inserted = 0;
    for (int i = 0; i < wn; i++) {
        u64 w = ws[i];
        if ((!keepA && w == x) || (!keepB && w == y)) continue;
        if (!inserted && z <= w) { out[n++] = z; inserted = 1; }
        out[n++] = w;
    }
    if (!inserted) out[n++] = z;
    *outn = n;
}

static int try_close(int fuel, const u64 *ws, int wn, const hist_t *hist, int hn, int parent_id, int tok_in, int *out_code) {
    if ((++g_calls & 4095) == 0 && g_deadline > 0.0 && ((double)clock() / CLOCKS_PER_SEC) > g_deadline) return 0;
    for (int i = 0; i < wn; i++) if (ws[i] == g_goal) return 0;

    sep_t sp = {0};
    for (int i = 0; i < wn; i++) {
        sep_t s = sep_pack(ws[i]);
        for (int k = 0; k < 6; k++) sp.w[k] |= s.w[k];
    }
    if (!sep_covers(g_ep, sp)) { *out_code = -1; return 1; }

    int top_n = g_nbds < g_top_n ? g_nbds : g_top_n;
    for (int i = 0; i < top_n; i++) {
        if (bound_closes(g_bds[i], fuel, ws, wn, hist, hn)) { *out_code = -1; return 1; }
    }
    if (!dag_part_rec(ws, 0, wn, g_goal, g_mask ^ g_goal)) { *out_code = -1; return 1; }

    for (int i = top_n; i < g_nbds; i++) {
        if (bound_closes(g_bds[i], fuel, ws, wn, hist, hn)) {
            g_bd_hits[i]++;
            *out_code = (i << 1) | 1;
            return 1;
        }
    }

    int memo = ht_lookup(fuel, ws, wn);
    if (memo == -1) return 0;
    if (memo >= 0) { *out_code = (memo << 1) | 0; return 1; }

    if (fuel == 0) {
        if (g_ncnt >= g_node_limit) return 0;
        int id = g_ncnt++;
        g_nodes[id].fuel = 0; g_nodes[id].wn = wn;
        memcpy(g_nodes[id].ws, ws, wn * sizeof(u64));
        g_nodes[id].parent = parent_id; g_nodes[id].tok = tok_in;
        g_nodes[id].cur_off = g_node_ccnt; g_nodes[id].cur_len = 0;
        ht_insert(fuel, ws, wn, id);
        *out_code = (id << 1) | 0;
        return 1;
    }

    if (wn >= 17 || hn >= 31) return 0;
    if (g_ncnt >= g_node_limit) return 0;
    int saved_ncnt = g_ncnt, saved_ccnt = g_node_ccnt, saved_logn = g_ht_logn;
    int my_id = g_ncnt++;
    g_nodes[my_id].fuel = fuel; g_nodes[my_id].wn = wn;
    memcpy(g_nodes[my_id].ws, ws, wn * sizeof(u64));
    g_nodes[my_id].parent = parent_id; g_nodes[my_id].tok = tok_in;

    cur_entry_t local_cur[LOCAL_CUR_CAP];
    int lcn = 0;
    hist_t hist_new[32];
    if (hn > 0) memcpy(hist_new + 1, hist, hn * sizeof(hist_t));

    int ok = 1;
    for (int a = 0; a < wn && ok; a++) {
        u64 x = ws[a];
        for (int b = a + 1; b < wn && ok; b++) {
            u64 y = ws[b];
            for (int op = 0; op < 4 && ok; op++) {
                u64 z = bin_op(g_mask, op, x, y);
                if (z == 0 || avail(ws, wn, z)) continue;
                hist_new[0].w = z; hist_new[0].a = x; hist_new[0].b = y;
                int tokBase = (((a << 4) + b) << 2 | op) << 2;
                const int ka[4] = {0, 1, 0, 1}, kb[4] = {0, 0, 1, 1}, min_f[4] = {wn - 1, wn, wn, wn + 1};
                for (int ki = 0; ki < 4; ki++) {
                    if (fuel < min_f[ki]) continue;
                    u64 cws[18]; int cwn = 0;
                    make_child(ws, wn, z, x, y, ka[ki], kb[ki], cws, &cwn);
                    int ccode = -1;
                    if (!try_close(fuel - 1, cws, cwn, hist_new, hn + 1, my_id + 1, tokBase + ki, &ccode)) {
                        ok = 0; break;
                    }
                    if (ccode >= 0) {
                        if (lcn >= LOCAL_CUR_CAP) { ok = 0; break; }
                        local_cur[lcn].tok = tokBase + ki;
                        local_cur[lcn].code = ccode;
                        lcn++;
                    }
                }
            }
        }
    }

    if (!ok || g_node_ccnt + lcn > MAX_CURS) {
        g_ncnt = saved_ncnt; g_node_ccnt = saved_ccnt;
        while (g_ht_logn > saved_logn) g_ht[g_ht_log[--g_ht_logn]].status = -99;
        ht_insert(fuel, ws, wn, -1);
        return 0;
    }

    g_nodes[my_id].cur_off = g_node_ccnt; g_nodes[my_id].cur_len = lcn;
    if (lcn > 0) memcpy(g_node_curs + g_node_ccnt, local_cur, lcn * sizeof(cur_entry_t));
    g_node_ccnt += lcn;
    ht_insert(fuel, ws, wn, my_id);
    *out_code = (my_id << 1) | 0;
    return 1;
}

static void save_cert(sub_t *s) {
    s->nbds = g_nbds;
    for (int i = 0; i < g_nbds; i++) s->bds_ids[i] = g_bds[i]->id;
    s->ncnt = g_ncnt;
    if (g_ncnt > 0) {
        s->f_parent = malloc(g_ncnt * sizeof(int));
        s->f_tok = malloc(g_ncnt * sizeof(int));
        for (int i = 0; i < g_ncnt; i++) {
            s->f_parent[i] = g_nodes[i].parent;
            s->f_tok[i] = g_nodes[i].tok;
        }
    } else { s->f_parent = NULL; s->f_tok = NULL; }
    s->par_off = malloc((g_ncnt + 1) * sizeof(int));
    s->par_len = malloc((g_ncnt + 1) * sizeof(int));
    int tot = g_root_clen;
    for (int i = 0; i < g_ncnt; i++) tot += g_nodes[i].cur_len;
    s->total_curs = tot;
    s->all_curs = tot ? malloc(tot * sizeof(cur_entry_t)) : NULL;
    int off = 0;
    s->par_off[0] = off; s->par_len[0] = g_root_clen;
    if (g_root_clen > 0) memcpy(s->all_curs + off, g_root_cur, g_root_clen * sizeof(cur_entry_t));
    off += g_root_clen;
    for (int i = 0; i < g_ncnt; i++) {
        s->par_off[i + 1] = off; s->par_len[i + 1] = g_nodes[i].cur_len;
        if (g_nodes[i].cur_len > 0) memcpy(s->all_curs + off, g_node_curs + g_nodes[i].cur_off, g_nodes[i].cur_len * sizeof(cur_entry_t));
        off += g_nodes[i].cur_len;
    }
}

static int run_one_fuel(const sub_t *s, int fuel) {
    g_ncnt = 0; g_root_clen = 0; g_node_ccnt = 0; g_ht_logn = 0;
    memset(g_ht, 0, sizeof(g_ht));
    int ntoks = 1 << s->sn;
    for (int tok = 0; tok < ntoks; tok++) {
        u64 ws[8]; int wn = 0;
        for (int b = 0; b < s->sn; b++) {
            if ((tok >> b) & 1) {
                u64 w = s->stock[b];
                int pos = wn;
                while (pos > 0 && ws[pos - 1] > w) { ws[pos] = ws[pos - 1]; pos--; }
                ws[pos] = w; wn++;
            }
        }
        if (fuel + 1 < wn) continue;
        int ccode = -1;
        if (!try_close(fuel, ws, wn, NULL, 0, 0, tok, &ccode)) return 0;
        if (ccode >= 0) { g_root_cur[g_root_clen].tok = tok; g_root_cur[g_root_clen].code = ccode; g_root_clen++; }
    }
    return 1;
}

static int solve_sub(sub_t *s, const sub_t *all_subs, int n_subs, int max_fuel, int need_cert, int node_cap, double sec_cap) {
    g_mask = s->mask; g_goal = s->goal;
    g_ep = edge_pack(g_mask, g_goal);
    g_nbds = 0;
    for (int i = 0; i < n_subs; i++) {
        if ((g_mask & all_subs[i].mask) == all_subs[i].mask && all_subs[i].mask != g_mask) {
            u64 cg = canon(all_subs[i].mask, g_goal);
            if (cg == all_subs[i].goal && cg != 0 && g_nbds < MAX_BDS) g_bds[g_nbds++] = &all_subs[i];
        }
    }
    for (int i = 0; i < g_nbds; i++) {
        for (int j = i + 1; j < g_nbds; j++) {
            if (g_bds[j]->lower > g_bds[i]->lower ||
                (g_bds[j]->lower == g_bds[i]->lower && g_bds[j]->dim > g_bds[i]->dim)) {
                const sub_t *t = g_bds[i]; g_bds[i] = g_bds[j]; g_bds[j] = t;
            }
        }
    }

    g_node_limit = node_cap;
    g_top_n = 3;
    int best_k = 0;
    for (int k = 1; k <= max_fuel + 1; k++) {
        g_deadline = (sec_cap > 0.0) ? (((double)clock() / CLOCKS_PER_SEC) + sec_cap) : 0.0;
        if (run_one_fuel(s, k - 1)) best_k = k;
        else break;
    }
    g_deadline = 0.0;
    if (best_k >= s->dim + 1 || s->dim == 6) {
        s->lower = best_k;
        if (need_cert && best_k > 0) {
            if (g_nbds > 3) {
                memset(g_bd_hits, 0, sizeof(g_bd_hits));
                g_top_n = 0;
                run_one_fuel(s, best_k - 1);
                const sub_t *nb[MAX_BDS]; int nh[MAX_BDS];
                for (int i = 0; i < g_nbds; i++) { nb[i] = g_bds[i]; nh[i] = g_bd_hits[i]; }
                for (int i = 0; i < g_nbds; i++) {
                    for (int j = i + 1; j < g_nbds; j++) {
                        if (nh[j] > nh[i]) {
                            int th = nh[i]; nh[i] = nh[j]; nh[j] = th;
                            const sub_t *ts = nb[i]; nb[i] = nb[j]; nb[j] = ts;
                        }
                    }
                }
                int keep = 0;
                for (int i = 0; i < g_nbds; i++) if (nh[i] > 0 || i < 3) g_bds[keep++] = nb[i];
                g_nbds = keep;
                g_top_n = g_nbds < 3 ? g_nbds : 3;
            } else {
                g_top_n = g_nbds;
            }
            run_one_fuel(s, best_k - 1);
            save_cert(s);
        }
    }
    return best_k;
}

static void mark_used(int id, const sub_t *subs, int *used) {
    if (used[id]) return;
    used[id] = 1;
    for (int i = 0; i < subs[id].nbds; i++) mark_used(subs[id].bds_ids[i], subs, used);
}

static void free_subs(sub_t *subs, int count) {
    for (int i = 0; i <= count; i++) {
        free(subs[i].f_parent); subs[i].f_parent = NULL;
        free(subs[i].f_tok); subs[i].f_tok = NULL;
        free(subs[i].par_off); subs[i].par_off = NULL;
        free(subs[i].par_len); subs[i].par_len = NULL;
        free(subs[i].all_curs); subs[i].all_curs = NULL;
    }
}

static int run_pipeline(u64 T, u64 g, int target_lower, int max_f4, int max_f5, int sub_nodes, double sub_sec, const char *json_out) {
    static sub_t subs[MAX_SUBS];
    memset(subs, 0, sizeof(subs));
    int n_subs = 0;

    for (int dim = 3; dim <= 5; dim++) {
        int nfixed = 6 - dim;
        for (int vmask = 0; vmask < 64; vmask++) {
            if (__builtin_popcount(vmask) != nfixed) continue;
            for (int fval = 0; fval < 64; fval++) {
                if ((fval & vmask) != fval) continue;
                u64 m = 0;
                for (int r = 0; r < 64; r++) if ((r & vmask) == fval) m |= (1ULL << r);
                u64 cg = canon(m, g);
                if (cg == 0) continue;
                if (n_subs >= MAX_SUBS - 2) continue;
                sub_t *s = &subs[n_subs];
                memset(s, 0, sizeof(*s));
                s->mask = m; s->goal = cg; s->dim = dim; s->id = n_subs; s->sn = 0;
                int in_stock = 0;
                for (int i = 0; i < 6; i++) {
                    u64 w = canon(m, ROOT_STOCK[i]);
                    if (w == 0) continue;
                    int dup = 0;
                    for (int j = 0; j < s->sn; j++) if (s->stock[j] == w) { dup = 1; break; }
                    if (!dup) { s->stock[s->sn++] = w; if (w == cg) in_stock = 1; }
                }
                if (in_stock) continue;
                int max_f = (dim == 3) ? 4 : (dim == 4 ? max_f4 : max_f5);
                int lb = solve_sub(s, subs, n_subs, max_f, 1, sub_nodes, sub_sec);
                if (lb >= dim + 1) n_subs++;
            }
        }
    }

    sub_t *root = &subs[n_subs];
    memset(root, 0, sizeof(*root));
    root->mask = ~0ULL; root->goal = g; root->dim = 6; root->sn = 6; root->id = n_subs;
    memcpy(root->stock, ROOT_STOCK, 6 * sizeof(u64));
    clock_t t0 = clock();
    int probe_max = (target_lower > 0) ? (target_lower - 1) : 16;
    double root_cap = (target_lower > 0) ? 4.0 : 1.5;
    int rlb = solve_sub(root, subs, n_subs, probe_max, json_out != NULL, MAX_NODES, root_cap);
    double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("Target 0x%016llx -> canon 0x%016llx | max_f5=%d ROOT LowerBin = %d (nodes=%d, curs=%d) in %.3fs\n",
           (unsigned long long)T, (unsigned long long)g, max_f5, rlb, root->ncnt, root->total_curs, dt);

    if (json_out && rlb >= target_lower) {
        int used[MAX_SUBS] = {0};
        mark_used(root->id, subs, used);
        int remap[MAX_SUBS]; int ucnt = 0;
        for (int i = 0; i <= n_subs; i++) if (used[i]) remap[i] = ucnt++;

        FILE *f = fopen(json_out, "w");
        if (!f) { free_subs(subs, n_subs); return -1; }
        fprintf(f, "{\"target_hi\": %llu, \"target_lo\": %llu, \"canon_goal\": \"0x%llx\", \"subs\": [\n",
                (unsigned long long)(T >> 32), (unsigned long long)(T & 0xffffffffULL), (unsigned long long)g);
        int first = 1;
        for (int i = 0; i <= n_subs; i++) {
            if (!used[i]) continue;
            sub_t *s = &subs[i];
            sep_t ep = edge_pack(s->mask, s->goal);
            if (!first) fprintf(f, ",\n");
            first = 0;
            fprintf(f, "  {\"idx\": %d, \"dim\": %d, \"mask\": \"0x%llx\", \"goal\": \"0x%llx\", \"lower\": %d, \"stock\": [",
                    remap[i], s->dim, (unsigned long long)s->mask, (unsigned long long)s->goal, s->lower);
            for (int j = 0; j < s->sn; j++) fprintf(f, "%s\"0x%llx\"", j?", ":"", (unsigned long long)s->stock[j]);
            fprintf(f, "], \"ep\": \"0x%016llx%016llx%016llx%016llx%016llx%016llx\", \"bds\": [",
                    (unsigned long long)ep.w[5], (unsigned long long)ep.w[4], (unsigned long long)ep.w[3],
                    (unsigned long long)ep.w[2], (unsigned long long)ep.w[1], (unsigned long long)ep.w[0]);
            for (int j = 0; j < s->nbds; j++) fprintf(f, "%s%d", j?", ":"", remap[s->bds_ids[j]]);
            fprintf(f, "], \"ncnt\": %d, \"forest\": [", s->ncnt);
            for (int j = 0; j < s->ncnt; j++) fprintf(f, "%s[%d,%d]", j?", ":"", s->f_parent[j], s->f_tok[j]);
            fprintf(f, "], \"curs\": [");
            for (int p = 0; p <= s->ncnt; p++) {
                fprintf(f, "%s[", p?", ":"");
                for (int q = 0; q < s->par_len[p]; q++) {
                    cur_entry_t e = s->all_curs[s->par_off[p] + q];
                    fprintf(f, "%s[%d,%d]", q?", ":"", e.tok, e.code);
                }
                fprintf(f, "]");
            }
            fprintf(f, "]}");
        }
        fprintf(f, "\n]}\n");
        fclose(f);
        printf("Wrote JSON cert (%d used subs) to %s\n", ucnt, json_out);
    }
    free_subs(subs, n_subs);
    return rlb;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: %s <hi> <lo> <target_lower> [--json <out>]\n", argv[0]); return 1; }
    u64 T = strtoull(argv[1], 0, 10) * 4294967296ULL + strtoull(argv[2], 0, 10);
    int target_lower = atoi(argv[3]);
    const char *json_out = (argc >= 6 && strcmp(argv[4], "--json") == 0) ? argv[5] : NULL;
    u64 g = canon(~0ULL, T);

    // Tier 1: fast conventional subcube caps (max_f5=10).
    int rlb = run_pipeline(T, g, target_lower, 7, 10, 8192, 0.25, json_out);
    if (rlb < target_lower || target_lower == 0) {
        // Tier 2: push dim=4..5 subcubes to max_f5=11 with bounded subcube budget.
        int rlb2 = run_pipeline(T, g, target_lower, 8, 11, 8192, 0.25, json_out);
        if (rlb2 > rlb) rlb = rlb2;
    }
    return (target_lower > 0 && rlb < target_lower) ? 2 : 0;
}
