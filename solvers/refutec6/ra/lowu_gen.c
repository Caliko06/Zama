/* lowu_gen.c — Fast native u64 LowU(u=true) certificate & unp10 trace generator.
 * Exact bit-for-bit mirror of lowu_engine.lean (prove_lowU & prove_lowU_T).
 *
 * Usage: lowu_gen <T_u64> <target_L> [time_limit_ms]
 * Prints JSON to stdout:
 *   {"ok":true,"L":<L>,"nodes":[...],"root":{...}}
 * where each node / root has:
 *   {"Z":u64,"L":int,"k":int,"flip":bool,"mask":u64,"pts":[...],"rf_idx":[...],"tr":[...]}
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static const uint64_t FULL64 = ~0ULL;
static const uint64_t VARTABS[6] = {
    12297829382473034410ULL,
    14757395258967641292ULL,
    17361641481138401520ULL,
    18374966859414961920ULL,
    18446462603027742720ULL,
    18446744069414584320ULL
};

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1000.0 + ts.tv_nsec * 1e-6;
}

static inline uint64_t minComp(uint64_t m, uint64_t x) {
    uint64_t nx = x ^ m;
    return x < nx ? x : nx;
}

static inline uint64_t normZ(uint64_t Z, uint64_t w) {
    return minComp(Z, w & Z);
}

static inline int trivW(uint64_t Z, uint64_t w) {
    uint64_t wz = w & Z;
    return (wz == 0 || wz == Z);
}

static inline uint64_t opU(int d, uint64_t a, uint64_t b) {
    if (d == 0) return a & b;
    if (d == 1) return a | b;
    if (d == 2) return a & (~b);
    return (~a) & b;
}

static inline uint64_t stepVal(uint64_t Z, int d, uint64_t a, uint64_t b) {
    return normZ(Z, opU(d, a, b));
}

static int varsSorted(uint64_t Z, uint64_t out[6]) {
    int n = 0;
    for (int i = 0; i < 6; i++) {
        if (trivW(Z, VARTABS[i])) continue;
        uint64_t v = normZ(Z, VARTABS[i]);
        int dup = 0;
        for (int j = 0; j < n; j++) if (out[j] == v) { dup = 1; break; }
        if (!dup) out[n++] = v;
    }
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (out[j] < out[i]) { uint64_t t = out[i]; out[i] = out[j]; out[j] = t; }
    return n;
}

static inline int sepPairOKM(uint64_t Z, uint64_t mp, uint64_t acc, const uint64_t *S, int m) {
    for (int i = 0; i < m; i++) {
        uint64_t w = S[i];
        acc &= ((w & mp) == 0) ? (w ^ Z) : w;
        if (acc == 0) return 1;
    }
    return acc == 0;
}

static inline int sepOK(uint64_t Z, uint64_t mask, const uint64_t *S, int m, const uint64_t *mpts, int npts) {
    for (int i = 0; i < npts; i++)
        if (!sepPairOKM(Z, mpts[i], mask, S, m)) return 0;
    return 1;
}

static inline int firstValidFail(uint64_t Z, uint64_t mask, const uint64_t *S, int m, const uint64_t *mpts, int npts) {
    for (int i = 0; i < npts; i++)
        if (!sepPairOKM(Z, mpts[i], mask, S, m)) return i;
    return -1;
}

static inline int applyStep(const uint64_t *S, int m, uint64_t a, uint64_t b, uint64_t c, int ka, int kb, uint64_t *out) {
    int n = 0;
    int inserted = 0;
    for (int i = 0; i < m; i++) {
        uint64_t w = S[i];
        if ((w == a && !ka) || (w == b && !kb)) continue;
        if (!inserted && c < w) { out[n++] = c; inserted = 1; }
        out[n++] = w;
    }
    if (!inserted) out[n++] = c;
    return n;
}

static inline int chk2Base(uint64_t Z, uint64_t target, uint64_t a, uint64_t b) {
    for (int d = 0; d < 4; d++)
        if (stepVal(Z, d, a, b) == target) return 0;
    return 1;
}

static inline int chk3Pair(uint64_t Z, uint64_t target, uint64_t a, uint64_t b, uint64_t w) {
    for (int d = 0; d < 4; d++) {
        uint64_t c = stepVal(Z, d, a, b);
        if (c == target || !chk2Base(Z, target, c, w)) return 0;
    }
    return 1;
}

static inline int chk3Base(uint64_t Z, uint64_t target, uint64_t x, uint64_t y, uint64_t z) {
    return chk3Pair(Z, target, x, y, z) && chk3Pair(Z, target, x, z, y) && chk3Pair(Z, target, y, z, x);
}

static inline int isTrivFast(uint64_t Zr, const uint64_t *S, int m, uint64_t a, uint64_t b, uint64_t c) {
    uint64_t az = a & Zr;
    if (az == 0 || az == Zr) return 1;
    uint64_t bz = b & Zr;
    if (bz == 0 || bz == Zr) return 1;
    uint64_t cz = c & Zr;
    if (cz == 0 || cz == Zr) return 1;
    uint64_t czc = cz ^ Zr;
    for (int i = 0; i < m; i++) {
        uint64_t wz = S[i] & Zr;
        if (wz == cz || wz == czc) return 1;
    }
    return 0;
}

typedef struct {
    uint8_t *data;
    size_t len;
    size_t cap;
} Trace;

static void tr_init(Trace *t) { t->data = NULL; t->len = 0; t->cap = 0; }
static void tr_free(Trace *t) { free(t->data); t->data = NULL; t->len = t->cap = 0; }
static inline int tr_push(Trace *t, uint8_t tag, size_t max_tags) {
    if (t->len >= max_tags) return 0;
    if (t->len == t->cap) {
        size_t nc = t->cap ? t->cap * 2 : 4096;
        uint8_t *nd = (uint8_t *)realloc(t->data, nc);
        if (!nd) return 0;
        t->data = nd; t->cap = nc;
    }
    t->data[t->len++] = tag;
    return 1;
}

typedef struct {
    uint64_t Z;
    uint64_t target;
    uint64_t mask;
    int npts;
    int pts[32];
    uint64_t mpts[32];
    int nrf;
    uint64_t rfZ[31];
    int rfL[31];
    int emit_trace;
    Trace tr;
    size_t max_tags;
    double deadline_ms;
    int aborted;
    uint64_t nodes_visited;
} Ctx;

static int chk1R_ctx(const Ctx *ctx, int rk, uint64_t a, uint64_t b, uint64_t c, int ka, int kb,
                     const uint64_t *S, int m, const int *nz, const int *zc, int r) {
    uint64_t Zr = ctx->rfZ[r];
    int Lr = ctx->rfL[r];
    int n0 = nz[r], z0 = zc[r];
    int ta = trivW(Zr, a), tb = trivW(Zr, b), tc = trivW(Zr, c);
    int zcn = z0 - ((!ka && ta) ? 1 : 0) - ((!kb && tb) ? 1 : 0) + (tc ? 1 : 0);
    if (zcn < 0) zcn = 0;
    int rem1 = (Lr > n0 + 1) ? (Lr - (n0 + 1)) : 0;
    if (rk < rem1 + zcn) return 1;
    int rem0 = (Lr > n0) ? (Lr - n0) : 0;
    if (rk < rem0 + zcn) return isTrivFast(Zr, S, m, a, b, c);
    return 0;
}

static int find_rf_prune(const Ctx *ctx, int rk, uint64_t a, uint64_t b, uint64_t c, int ka, int kb,
                         const uint64_t *S, int m, const int *nz, const int *zc) {
    for (int r = 0; r < ctx->nrf; r++) {
        if (chk1R_ctx(ctx, rk, a, b, c, ka, kb, S, m, nz, zc, r)) return r;
    }
    return -1;
}

static int chkTree(Ctx *ctx, int rem_k, const uint64_t *S, int m, const int *nz, const int *zc,
                   uint64_t lkOut, uint64_t lkA, uint64_t lkB, int lkOp) {
    if ((++ctx->nodes_visited & 4095) == 0 && now_ms() > ctx->deadline_ms) {
        ctx->aborted = 1;
        return 0;
    }
    if (m == 0) return 1;
    if (m == 1) return S[0] != ctx->target;
    if (rem_k == 0) return 1;
    int rk = rem_k - 1;
    if (rk + 1 < m - 1) return 1;
    if (rk == 0 && m == 2) return chk2Base(ctx->Z, ctx->target, S[0], S[1]);
    if (rk == 1 && m == 3) return chk3Base(ctx->Z, ctx->target, S[0], S[1], S[2]);

    int slack = (rk + 1) - (m - 1);
    for (int ia = 0; ia < m; ia++) {
        uint64_t a = S[ia];
        for (int ib = ia + 1; ib < m; ib++) {
            uint64_t b = S[ib];
            for (int op = 0; op < 4; op++) {
                int disj = (lkOut != 0 && a != lkOut && b != lkOut);
                int okPor = (!disj) || (lkA < a) || (lkA == a && (lkB < b || (lkB == b && lkOp < op)));
                if (!okPor) continue;

                uint64_t c = stepVal(ctx->Z, op, a, b);
                if (c == ctx->target) return 0;
                if (trivW(ctx->Z, c)) continue;
                int dup = 0;
                for (int q = 0; q < m; q++) if (S[q] == c) { dup = 1; break; }
                if (dup) continue;

                /* Step-level RF prune (same as chkOpsT: chk1R with ka=false, kb=false) */
                int r_all = find_rf_prune(ctx, rk, a, b, c, 0, 0, S, m, nz, zc);
                if (r_all >= 0) {
                    if (ctx->emit_trace && !tr_push(&ctx->tr, (uint8_t)(r_all + 1), ctx->max_tags)) {
                        ctx->aborted = 1; return 0;
                    }
                    continue;
                }
                if (ctx->emit_trace && !tr_push(&ctx->tr, 0, ctx->max_tags)) {
                    ctx->aborted = 1; return 0;
                }

                static const int KA[4] = {0, 1, 0, 1};
                static const int KB[4] = {0, 0, 1, 1};
                static const int COST[4] = {0, 1, 1, 2};
                int nzN[31];
                int nz_ready = 0;

                for (int br = 0; br < 4; br++) {
                    if (slack < COST[br]) continue;
                    int ka = KA[br], kb = KB[br];
                    /* Try RF prune first */
                    int r_br = find_rf_prune(ctx, rk, a, b, c, ka, kb, S, m, nz, zc);
                    if (r_br >= 0) {
                        if (ctx->emit_trace && !tr_push(&ctx->tr, (uint8_t)(r_br + 1), ctx->max_tags)) {
                            ctx->aborted = 1; return 0;
                        }
                        continue;
                    }
                    uint64_t nxt[16];
                    int mn = applyStep(S, m, a, b, c, ka, kb, nxt);
                    /* Try validFailAt prune if !(ka && kb) */
                    if (!(ka && kb)) {
                        int fail_idx = firstValidFail(ctx->Z, ctx->mask, nxt, mn, ctx->mpts, ctx->npts);
                        if (fail_idx >= 0) {
                            if (ctx->emit_trace && !tr_push(&ctx->tr, (uint8_t)(32 + fail_idx), ctx->max_tags)) {
                                ctx->aborted = 1; return 0;
                            }
                            continue;
                        }
                    }
                    /* Recurse */
                    if (ctx->emit_trace && !tr_push(&ctx->tr, 0, ctx->max_tags)) {
                        ctx->aborted = 1; return 0;
                    }
                    if (!nz_ready) {
                        for (int r = 0; r < ctx->nrf; r++)
                            nzN[r] = nz[r] + (isTrivFast(ctx->rfZ[r], S, m, a, b, c) ? 0 : 1);
                        nz_ready = 1;
                    }
                    int zcN[31];
                    for (int r = 0; r < ctx->nrf; r++) {
                        uint64_t Zr = ctx->rfZ[r];
                        int v = zc[r] - ((!ka && trivW(Zr, a)) ? 1 : 0) - ((!kb && trivW(Zr, b)) ? 1 : 0) + (trivW(Zr, c) ? 1 : 0);
                        zcN[r] = v < 0 ? 0 : v;
                    }
                    if (!chkTree(ctx, rk, nxt, mn, nzN, zcN, c, a, b, op)) return 0;
                }
            }
        }
    }
    return 1;
}

static int rootFail_ctx(const Ctx *ctx, const uint64_t *cur, int ncur, int k) {
    for (int r = 0; r < ctx->nrf; r++) {
        int zc = 0;
        for (int i = 0; i < ncur; i++) if (trivW(ctx->rfZ[r], cur[i])) zc++;
        if (k < ctx->rfL[r] + zc) return 1;
    }
    return 0;
}

static int chkSubs(Ctx *ctx, int k, const uint64_t *rem, int nrem, uint64_t *cur, int ncur) {
    uint64_t all[6];
    for (int i = 0; i < ncur; i++) all[i] = cur[i];
    for (int i = 0; i < nrem; i++) all[ncur + i] = rem[i];
    if (!sepOK(ctx->Z, ctx->mask, all, ncur + nrem, ctx->mpts, ctx->npts)) return 1;
    if (nrem == 0) {
        if (ncur == 0 || k < ncur - 1 || rootFail_ctx(ctx, cur, ncur, k)) return 1;
        int nz[31], zc[31];
        for (int r = 0; r < ctx->nrf; r++) {
            nz[r] = 0;
            int z = 0;
            for (int i = 0; i < ncur; i++) if (trivW(ctx->rfZ[r], cur[i])) z++;
            zc[r] = z;
        }
        return chkTree(ctx, k, cur, ncur, nz, zc, 0, 0, 0, 0);
    }
    if (!chkSubs(ctx, k, rem + 1, nrem - 1, cur, ncur)) return 0;
    cur[ncur] = rem[0];
    return chkSubs(ctx, k, rem + 1, nrem - 1, cur, ncur + 1);
}

static void pick_pts(uint64_t Z, uint64_t T, int *flip_out, uint64_t *mask_out, int pts[32], uint64_t mpts[32], int *npts_out) {
    uint64_t ones = T & Z, zeros = (~T) & Z;
    int c1 = __builtin_popcountll(ones), c0 = __builtin_popcountll(zeros);
    int flip = (c0 < c1) ? 1 : 0;
    uint64_t src = flip ? zeros : ones;
    uint64_t mask = flip ? ones : zeros;
    int n = 0;
    for (int p = 0; p < 64 && n < 32; p++) {
        if ((src >> p) & 1ULL) {
            pts[n] = p;
            mpts[n] = 1ULL << p;
            n++;
        }
    }
    *flip_out = flip;
    *mask_out = mask;
    *npts_out = n;
}

static int prove_Z(uint64_t Z, uint64_t T, int k,
                   const uint64_t *rfZ, const int *rfL, int nrf,
                   int emit_trace, size_t max_tags, double budget_ms,
                   int *flip_out, uint64_t *mask_out, int pts[32], int *npts_out, Trace *tr_out) {
    if (trivW(Z, T)) return 0;
    uint64_t vs[6];
    int nv = varsSorted(Z, vs);
    uint64_t tgt = normZ(Z, T);
    for (int i = 0; i < nv; i++) if (vs[i] == tgt) return 0;

    Ctx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.Z = Z;
    ctx.target = tgt;
    pick_pts(Z, T, flip_out, mask_out, ctx.pts, ctx.mpts, &ctx.npts);
    ctx.mask = *mask_out;
    memcpy(pts, ctx.pts, sizeof(int) * ctx.npts);
    *npts_out = ctx.npts;
    ctx.nrf = nrf > 31 ? 31 : nrf;
    for (int r = 0; r < ctx.nrf; r++) { ctx.rfZ[r] = rfZ[r]; ctx.rfL[r] = rfL[r]; }
    ctx.emit_trace = emit_trace;
    ctx.max_tags = max_tags;
    ctx.deadline_ms = now_ms() + budget_ms;
    tr_init(&ctx.tr);

    uint64_t cur[6];
    int ok = chkSubs(&ctx, k, vs, nv, cur, 0);
    if (ok && !ctx.aborted) {
        if (emit_trace && tr_out) *tr_out = ctx.tr;
        else tr_free(&ctx.tr);
        return 1;
    }
    tr_free(&ctx.tr);
    return 0;
}

typedef struct {
    uint64_t Z;
    int dim;
    int L;
    int k;
    int flip;
    uint64_t mask;
    int npts;
    int pts[32];
    int nrf;
    int rf_idx[31];
    int use_trace;
    Trace tr;
} Node;

static Node NODES[512];
static int NNODES = 0;

static void print_node_json(const Node *nd, int idx) {
    printf("{\"idx\":%d,\"Z\":%llu,\"L\":%d,\"k\":%d,\"flip\":%s,\"mask\":%llu,\"pts\":[",
           idx, (unsigned long long)nd->Z, nd->L, nd->k, nd->flip ? "true" : "false", (unsigned long long)nd->mask);
    for (int i = 0; i < nd->npts; i++) printf("%s%d", i ? "," : "", nd->pts[i]);
    printf("],\"rf_idx\":[");
    for (int i = 0; i < nd->nrf; i++) printf("%s%d", i ? "," : "", nd->rf_idx[i]);
    printf("],\"use_trace\":%s,\"tr\":[", nd->use_trace ? "true" : "false");
    if (nd->use_trace) {
        size_t nwords = (nd->tr.len + 9) / 10;
        for (size_t w = 0; w < nwords; w++) {
            uint64_t val = 0;
            for (int j = 9; j >= 0; j--) {
                size_t pos = w * 10 + j;
                uint64_t tag = (pos < nd->tr.len) ? nd->tr.data[pos] : 0;
                val = (val << 6) | (tag & 63ULL);
            }
            printf("%s%llu", w ? "," : "", (unsigned long long)val);
        }
    }
    printf("]}");
}

static uint64_t subcube_mask(int fixed_mask, int fixed_vals) {
    uint64_t Z = 0;
    for (int p = 0; p < 64; p++) {
        if ((p & fixed_mask) == fixed_vals) Z |= (1ULL << p);
    }
    return Z;
}

/* Recursively collect needed dependency nodes in topological order */
static int emit_map[512];
static int emit_order[512];
static int nemit = 0;

static void collect_deps(int idx) {
    if (emit_map[idx] >= 0) return;
    for (int i = 0; i < NODES[idx].nrf; i++) collect_deps(NODES[idx].rf_idx[i]);
    emit_map[idx] = nemit;
    emit_order[nemit++] = idx;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <T_u64> <target_L> [time_limit_ms]\n", argv[0]);
        return 2;
    }
    uint64_t T = strtoull(argv[1], NULL, 10);
    int target_L = atoi(argv[2]);
    double total_ms = (argc >= 4) ? atof(argv[3]) : 8000.0;
    double t_start = now_ms();

    /* Step 1: Enumerate all 3-var (dim=3), 4-var (dim=4), and 5-var (dim=5) subcubes and prove exact max L */
    /* Dim 3: fix 3 vars (C(6,3)*8 = 160 subcubes) */
    for (int fm = 0; fm < 64; fm++) {
        int pc = __builtin_popcount(fm);
        if (pc != 3) continue;
        for (int fv = fm; ; fv = (fv - 1) & fm) {
            uint64_t Z = subcube_mask(fm, fv);
            if (!trivW(Z, T)) {
                int best_k = -1, flip = 0, npts = 0, pts[32];
                uint64_t mask = 0;
                for (int k = 3; k >= 1; k--) {
                    if (prove_Z(Z, T, k, NULL, NULL, 0, 0, 0, 5.0, &flip, &mask, pts, &npts, NULL)) {
                        best_k = k; break;
                    }
                }
                if (best_k >= 2 && NNODES < 480) {
                    Node *nd = &NODES[NNODES++];
                    memset(nd, 0, sizeof(*nd));
                    nd->Z = Z; nd->dim = 3; nd->L = best_k + 1; nd->k = best_k;
                    nd->flip = flip; nd->mask = mask; nd->npts = npts;
                    memcpy(nd->pts, pts, sizeof(int) * npts);
                }
            }
            if (fv == 0) break;
        }
    }

    /* Dim 4: fix 2 vars (C(6,2)*4 = 60 subcubes), using best dim-3 subcubes as RF */
    for (int fm = 0; fm < 64; fm++) {
        if (__builtin_popcount(fm) != 2) continue;
        for (int fv = fm; ; fv = (fv - 1) & fm) {
            uint64_t Z = subcube_mask(fm, fv);
            if (!trivW(Z, T)) {
                /* Gather dim-3 subcubes strictly inside Z, sorted by L desc */
                int idxs[32], nrf = 0;
                for (int i = 0; i < NNODES; i++) {
                    if (NODES[i].dim == 3 && (NODES[i].Z & Z) == NODES[i].Z) {
                        if (nrf < 31) idxs[nrf++] = i;
                    }
                }
                for (int i = 0; i < nrf; i++)
                    for (int j = i + 1; j < nrf; j++)
                        if (NODES[idxs[j]].L > NODES[idxs[i]].L) { int t = idxs[i]; idxs[i] = idxs[j]; idxs[j] = t; }
                if (nrf > 8) nrf = 8;
                uint64_t rfZ[8]; int rfL[8];
                for (int i = 0; i < nrf; i++) { rfZ[i] = NODES[idxs[i]].Z; rfL[i] = NODES[idxs[i]].L; }

                int best_k = -1, flip = 0, npts = 0, pts[32], use_tr = 0;
                uint64_t mask = 0;
                Trace tr; tr_init(&tr);
                for (int k = 5; k >= 2; k--) {
                    int want_tr = (k >= 4) ? 1 : 0;
                    Trace tr_try; tr_init(&tr_try);
                    if (prove_Z(Z, T, k, rfZ, rfL, nrf, want_tr, 4000, 15.0, &flip, &mask, pts, &npts, &tr_try)) {
                        best_k = k; use_tr = want_tr; tr = tr_try; break;
                    }
                }
                if (best_k >= 3 && NNODES < 480) {
                    Node *nd = &NODES[NNODES++];
                    memset(nd, 0, sizeof(*nd));
                    nd->Z = Z; nd->dim = 4; nd->L = best_k + 1; nd->k = best_k;
                    nd->flip = flip; nd->mask = mask; nd->npts = npts;
                    memcpy(nd->pts, pts, sizeof(int) * npts);
                    nd->nrf = nrf;
                    for (int i = 0; i < nrf; i++) nd->rf_idx[i] = idxs[i];
                    nd->use_trace = use_tr; nd->tr = tr;
                } else {
                    tr_free(&tr);
                }
            }
            if (fv == 0) break;
        }
    }

    /* Dim 5: fix 1 var (12 subcubes), using best dim-4 (and dim-3) subcubes as RF */
    int dim5_idxs[12], ndim5 = 0;
    for (int v = 0; v < 6; v++) {
        for (int bit = 0; bit < 2; bit++) {
            if (now_ms() - t_start > total_ms * 0.65) break;
            uint64_t Z = subcube_mask(1 << v, bit ? (1 << v) : 0);
            if (trivW(Z, T)) continue;
            int idxs[64], nrf = 0;
            for (int i = 0; i < NNODES; i++) {
                if ((NODES[i].dim == 4 || NODES[i].dim == 3) && (NODES[i].Z & Z) == NODES[i].Z) {
                    if (nrf < 64) idxs[nrf++] = i;
                }
            }
            for (int i = 0; i < nrf; i++)
                for (int j = i + 1; j < nrf; j++)
                    if (NODES[idxs[j]].L > NODES[idxs[i]].L || (NODES[idxs[j]].L == NODES[idxs[i]].L && NODES[idxs[j]].dim > NODES[idxs[i]].dim)) {
                        int t = idxs[i]; idxs[i] = idxs[j]; idxs[j] = t;
                    }
            if (nrf > 10) nrf = 10;
            uint64_t rfZ[10]; int rfL[10];
            for (int i = 0; i < nrf; i++) { rfZ[i] = NODES[idxs[i]].Z; rfL[i] = NODES[idxs[i]].L; }

            int max_try = target_L - 1;
            if (max_try > 10) max_try = 10;
            int best_k = -1, flip = 0, npts = 0, pts[32];
            uint64_t mask = 0;
            Trace tr; tr_init(&tr);
            for (int k = max_try; k >= 5; k--) {
                Trace tr_try; tr_init(&tr_try);
                if (prove_Z(Z, T, k, rfZ, rfL, nrf, 1, 35000, 450.0, &flip, &mask, pts, &npts, &tr_try)) {
                    best_k = k; tr = tr_try; break;
                }
            }
            if (best_k >= 5 && NNODES < 500) {
                int idx = NNODES++;
                Node *nd = &NODES[idx];
                memset(nd, 0, sizeof(*nd));
                nd->Z = Z; nd->dim = 5; nd->L = best_k + 1; nd->k = best_k;
                nd->flip = flip; nd->mask = mask; nd->npts = npts;
                memcpy(nd->pts, pts, sizeof(int) * npts);
                nd->nrf = nrf;
                for (int i = 0; i < nrf; i++) nd->rf_idx[i] = idxs[i];
                nd->use_trace = 1; nd->tr = tr;
                dim5_idxs[ndim5++] = idx;
                /* Fast win: if a single 5-var subcube already proves L = target_L - 1, try root immediately! */
                if (nd->L >= target_L - 1) {
                    uint64_t rZ[1] = { nd->Z }; int rL[1] = { nd->L };
                    int rflip = 0, rnpts = 0, rpts[32]; uint64_t rmask = 0;
                    Trace rtr; tr_init(&rtr);
                    int ok_direct = prove_Z(FULL64, T, target_L - 1, rZ, rL, 1, 0, 0, 200.0, &rflip, &rmask, rpts, &rnpts, NULL);
                    int ok_tr = 0;
                    if (!ok_direct) {
                        ok_tr = prove_Z(FULL64, T, target_L - 1, rZ, rL, 1, 1, 40000, 600.0, &rflip, &rmask, rpts, &rnpts, &rtr);
                    }
                    if (ok_direct || ok_tr) {
                        Node root; memset(&root, 0, sizeof(root));
                        root.Z = FULL64; root.dim = 6; root.L = target_L; root.k = target_L - 1;
                        root.flip = rflip; root.mask = rmask; root.npts = rnpts;
                        memcpy(root.pts, rpts, sizeof(int) * rnpts);
                        root.nrf = 1; root.rf_idx[0] = idx;
                        root.use_trace = ok_tr; root.tr = rtr;
                        for (int i = 0; i < 512; i++) emit_map[i] = -1;
                        collect_deps(idx);
                        root.rf_idx[0] = emit_map[idx];
                        printf("{\"ok\":true,\"L\":%d,\"ms\":%.1f,\"nodes\":[", target_L, now_ms() - t_start);
                        for (int i = 0; i < nemit; i++) {
                            Node tmp = NODES[emit_order[i]];
                            for (int j = 0; j < tmp.nrf; j++) tmp.rf_idx[j] = emit_map[tmp.rf_idx[j]];
                            if (i) printf(",");
                            print_node_json(&tmp, i);
                        }
                        printf("],\"root\":");
                        print_node_json(&root, nemit);
                        printf("}\n");
                        return 0;
                    }
                }
            } else {
                tr_free(&tr);
            }
        }
    }

    /* Step 1.5: 1-point Z33 extensions: for each best dim-5 subcube Z (x_v=b, L=L5),
     * any single point p outside Z where T(p) != T(p ^ (1<<v)) yields LowU(Z | {p}, L5 + 1)
     * in 0.0 ms with 0 trace tags (rootFail at depth 0)! */
    for (int i = 0; i < ndim5; i++)
        for (int j = i + 1; j < ndim5; j++)
            if (NODES[dim5_idxs[j]].L > NODES[dim5_idxs[i]].L) { int t = dim5_idxs[i]; dim5_idxs[i] = dim5_idxs[j]; dim5_idxs[j] = t; }

    int root_idxs[31], nrf = 0;
    int best5L = ndim5 ? NODES[dim5_idxs[0]].L : 0;
    for (int i = 0; i < ndim5 && nrf < 24; i++) {
        int d5i = dim5_idxs[i];
        if (NODES[d5i].L < best5L) break;
        uint64_t Z5 = NODES[d5i].Z;
        int L5 = NODES[d5i].L;
        /* Find which variable v is fixed on Z5 */
        int fv = -1;
        for (int v = 0; v < 6; v++) if (trivW(Z5, VARTABS[v])) { fv = v; break; }
        if (fv < 0) continue;
        int added = 0;
        for (int p = 0; p < 64 && added < 10 && nrf < 24 && NNODES < 508; p++) {
            if ((Z5 >> p) & 1ULL) continue;
            int q = p ^ (1 << fv);
            if (((T >> p) & 1ULL) == ((T >> q) & 1ULL)) continue;
            uint64_t Z33 = Z5 | (1ULL << p);
            uint64_t rZ1[1] = { Z5 }; int rL1[1] = { L5 };
            int fl = 0, np = 0, pts[32]; uint64_t msk = 0;
            if (prove_Z(Z33, T, L5, rZ1, rL1, 1, 0, 0, 20.0, &fl, &msk, pts, &np, NULL)) {
                int zidx = NNODES++;
                Node *nd = &NODES[zidx];
                memset(nd, 0, sizeof(*nd));
                nd->Z = Z33; nd->dim = 6; nd->L = L5 + 1; nd->k = L5;
                nd->flip = fl; nd->mask = msk; nd->npts = np;
                memcpy(nd->pts, pts, sizeof(int) * np);
                nd->nrf = 1; nd->rf_idx[0] = d5i;
                nd->use_trace = 0;
                root_idxs[nrf++] = zidx;
                added++;
            }
        }
    }
    for (int i = 0; i < ndim5 && nrf < 30; i++) root_idxs[nrf++] = dim5_idxs[i];

    uint64_t rfZ[31]; int rfL[31];
    for (int i = 0; i < nrf; i++) { rfZ[i] = NODES[root_idxs[i]].Z; rfL[i] = NODES[root_idxs[i]].L; }

    int rflip = 0, rnpts = 0, rpts[32]; uint64_t rmask = 0;
    Trace rtr; tr_init(&rtr);
    double rem_ms = total_ms - (now_ms() - t_start);
    if (rem_ms < 500.0) rem_ms = 500.0;
    int ok = prove_Z(FULL64, T, target_L - 1, rfZ, rfL, nrf, 1, 135000, rem_ms, &rflip, &rmask, rpts, &rnpts, &rtr);
    if (!ok) {
        printf("{\"ok\":false,\"L\":%d,\"ms\":%.1f,\"ndim5\":%d,\"best5\":%d}\n",
               target_L, now_ms() - t_start, ndim5, best5L);
        return 1;
    }

    Node root; memset(&root, 0, sizeof(root));
    root.Z = FULL64; root.dim = 6; root.L = target_L; root.k = target_L - 1;
    root.flip = rflip; root.mask = rmask; root.npts = rnpts;
    memcpy(root.pts, rpts, sizeof(int) * rnpts);
    root.nrf = nrf;
    for (int i = 0; i < 512; i++) emit_map[i] = -1;
    for (int i = 0; i < nrf; i++) {
        collect_deps(root_idxs[i]);
        root.rf_idx[i] = emit_map[root_idxs[i]];
    }
    root.use_trace = 1; root.tr = rtr;

    printf("{\"ok\":true,\"L\":%d,\"ms\":%.1f,\"nodes\":[", target_L, now_ms() - t_start);
    for (int i = 0; i < nemit; i++) {
        Node tmp = NODES[emit_order[i]];
        for (int j = 0; j < tmp.nrf; j++) tmp.rf_idx[j] = emit_map[tmp.rf_idx[j]];
        if (i) printf(",");
        print_node_json(&tmp, i);
    }
    printf("],\"root\":");
    print_node_json(&root, nemit);
    printf("}\n");
    return 0;
}
