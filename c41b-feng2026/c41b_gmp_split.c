/*
 * Clean-room Engine 2 for C_41b [Feng2026c41b] (4317/2500 = 1.7268):
 * Completely orthogonal exact arbitrary-precision GMP (mpq_t) verifier:
 *  - ZERO fixed-point rounding, ZERO floating point.
 *  - U_fat(P) computed by RECURSIVE CONVEX POLYGON SPLITTING (subtracting each
 *    shrunk inner quadrant Q_k = {h1 < 0, h2 < 0} by splitting pieces into
 *    {h1 >= 0} U ({h1 <= 0} cap {h2 >= 0})) — NO inclusion-exclusion!
 *  - U_tan(P) computed in exact mpq_t (exact rational polygon areas, exact rational
 *    edge lengths |E| = (v_b - v_a).t_i, exact rational gradients & m_sigma^2/(4*a_sigma)),
 *    returning the EXACT reduced rational worst-case leaf bound!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <gmp.h>
#ifdef _OPENMP
#include <omp.h>
#endif

typedef __int128 i128;
typedef unsigned __int128 u128;

#define Q_DEN   1217LL
#define C_INT   992LL
#define S_INT   705LL
#define D_P     (12170LL * (1LL << 14))
#define M_SCALE (Q_DEN * D_P)

typedef struct { int32_t A, B; int64_t C; } Line;
typedef struct { i128 X, Y; int64_t D; } Pt;
#define MAX_V 24
typedef struct { int n; Pt v[MAX_V]; Line e[MAX_V]; } Poly;

static inline void mpz_set_i128(mpz_t out, i128 v) {
    int neg = (v < 0);
    u128 uv = neg ? (u128)(-(v + 1)) + 1 : (u128)v;
    uint64_t limbs[2] = {(uint64_t)uv, (uint64_t)(uv >> 64)};
    mpz_import(out, 2, -1, sizeof(uint64_t), -1, 0, limbs);
    if (neg) mpz_neg(out, out);
}

static inline Pt intersect_lines(Line l1, Line l2) {
    int64_t det = (int64_t)l1.A * (int64_t)l2.B - (int64_t)l2.A * (int64_t)l1.B;
    i128 X = (i128)l1.C * (i128)l2.B - (i128)l2.C * (i128)l1.B;
    i128 Y = (i128)l1.A * (i128)l2.C - (i128)l2.A * (i128)l1.C;
    if (det < 0) { det = -det; X = -X; Y = -Y; }
    return (Pt){X, Y, det};
}

static Poly init_strip_poly(void) {
    Line btm = {0, -Q_DEN, 0};
    Line rgt = {Q_DEN, 0, 20LL * M_SCALE};
    Line top = {0, Q_DEN, M_SCALE};
    Line lft = {-Q_DEN, 0, 20LL * M_SCALE};
    Poly P; P.n = 4;
    P.e[0] = btm; P.e[1] = rgt; P.e[2] = top; P.e[3] = lft;
    P.v[0] = intersect_lines(lft, btm);
    P.v[1] = intersect_lines(btm, rgt);
    P.v[2] = intersect_lines(rgt, top);
    P.v[3] = intersect_lines(top, lft);
    return P;
}

static Poly clip_poly(const Poly *P, Line L) {
    Poly out; out.n = 0;
    if (P->n < 3) return out;
    i128 vals[MAX_V];
    int has_neg = 0, has_pos = 0;
    for (int i = 0; i < P->n; i++) {
        i128 v = (i128)L.A * P->v[i].X + (i128)L.B * P->v[i].Y - (i128)L.C * (i128)P->v[i].D;
        vals[i] = v;
        if (v < 0) has_neg = 1; else if (v > 0) has_pos = 1;
    }
    if (!has_neg) return out;
    if (!has_pos) return *P;
    int n = P->n;
    for (int i = 0; i < n; i++) {
        int j = (i + 1 == n) ? 0 : (i + 1);
        i128 v1 = vals[i], v2 = vals[j];
        if (v1 <= 0) {
            if (v2 <= 0) { out.v[out.n] = P->v[i]; out.e[out.n] = P->e[i]; out.n++; }
            else if (v1 < 0) {
                out.v[out.n] = P->v[i]; out.e[out.n] = P->e[i]; out.n++;
                out.v[out.n] = intersect_lines(P->e[i], L); out.e[out.n] = L; out.n++;
            } else { out.v[out.n] = P->v[i]; out.e[out.n] = L; out.n++; }
        } else if (v2 < 0) {
            out.v[out.n] = intersect_lines(P->e[i], L); out.e[out.n] = P->e[i]; out.n++;
        }
    }
    if (out.n < 3) out.n = 0;
    return out;
}

/* Exact rational polygon area into mpq_t (no rounding!) */
static void poly_area_mpq(const Poly *P, mpq_t out, mpq_t tmp, mpz_t znum, mpz_t zden) {
    mpq_set_ui(out, 0, 1);
    if (P->n < 3) return;
    i128 denom0 = (i128)D_P * (i128)P->v[0].D;
    int64_t x_ref = (int64_t)(P->v[0].X / denom0);
    i128 twoD2 = (i128)2 * (i128)D_P * (i128)D_P;
    int n = P->n;
    for (int i = 0; i < n; i++) {
        int j = (i + 1 == n) ? 0 : (i + 1);
        i128 xi = P->v[i].X - (i128)x_ref * (i128)D_P * (i128)P->v[i].D;
        i128 yi = P->v[i].Y;
        i128 xj = P->v[j].X - (i128)x_ref * (i128)D_P * (i128)P->v[j].D;
        i128 yj = P->v[j].Y;
        i128 cross = xi * yj - xj * yi;
        if (cross == 0) continue;
        i128 den = twoD2 * (i128)P->v[i].D * (i128)P->v[j].D;
        mpz_set_i128(znum, cross);
        mpz_set_i128(zden, den);
        mpq_set_num(tmp, znum);
        mpq_set_den(tmp, zden);
        mpq_canonicalize(tmp);
        mpq_add(out, out, tmp);
    }
    if (mpq_sgn(out) < 0) mpq_neg(out, out);
}

typedef struct { int is_L; int64_t c, s; } CorSpec;
static const CorSpec COR[4] = {
    {1, C_INT, S_INT}, {0, S_INT, C_INT}, {1, S_INT, C_INT}, {0, C_INT, S_INT}
};
typedef struct { int64_t lo[7], hi[7]; } Box;

/* Recursive convex splitting for U_fat (orthogonal to inclusion-exclusion!) */
static void compute_u_fat_split_mpq(const Box *B, mpq_t out, mpq_t tmp, mpq_t pa, mpz_t zn, mpz_t zd) {
    int64_t p0[7], r[7];
    for (int d = 0; d < 7; d++) { p0[d] = (B->lo[d] + B->hi[d]) / 2; r[d] = (B->hi[d] - B->lo[d]) / 2; }
    Poly outer = init_strip_poly();
    Line qline[4][2];
    for (int k = 0; k < 4; k++) {
        int64_t xk = (k == 0) ? 0 : p0[2*k - 1], rx = (k == 0) ? 0 : r[2*k - 1];
        int64_t hk = (k == 0) ? p0[0] : p0[2*k], rh = (k == 0) ? r[0] : r[2*k];
        int64_t c = COR[k].c, s = COR[k].s;
        int64_t U0 = c * xk - s * hk, dU = c * rx + s * rh;
        int64_t W0 = s * xk + c * hk, dW = s * rx + c * rh;
        if (COR[k].is_L) {
            outer = clip_poly(&outer, (Line){(int32_t)c, (int32_t)(-s), U0 + dU});
            outer = clip_poly(&outer, (Line){(int32_t)(-s), (int32_t)(-c), -(W0 - dW)});
            qline[k][0] = (Line){(int32_t)c, (int32_t)(-s), U0 - dU - M_SCALE};
            qline[k][1] = (Line){(int32_t)(-s), (int32_t)(-c), -(W0 + dW + M_SCALE)};
        } else {
            outer = clip_poly(&outer, (Line){(int32_t)(-c), (int32_t)s, -(U0 - dU)});
            outer = clip_poly(&outer, (Line){(int32_t)s, (int32_t)c, W0 + dW});
            qline[k][0] = (Line){(int32_t)(-c), (int32_t)s, -(U0 + dU + M_SCALE)};
            qline[k][1] = (Line){(int32_t)s, (int32_t)c, W0 - dW - M_SCALE};
        }
    }
    mpq_set_ui(out, 0, 1);
    if (outer.n < 3) return;
    Poly cur[16], nxt[16];
    cur[0] = outer; int nc = 1;
    for (int k = 0; k < 4; k++) {
        Line h1 = qline[k][0], h2 = qline[k][1];
        Line nh1 = {-h1.A, -h1.B, -h1.C};
        Line nh2 = {-h2.A, -h2.B, -h2.C};
        int nn = 0;
        for (int i = 0; i < nc; i++) {
            Poly pA = clip_poly(&cur[i], nh1);
            if (pA.n >= 3) nxt[nn++] = pA;
            Poly pB = clip_poly(&cur[i], h1);
            if (pB.n >= 3) {
                pB = clip_poly(&pB, nh2);
                if (pB.n >= 3) nxt[nn++] = pB;
            }
        }
        nc = nn;
        for (int i = 0; i < nc; i++) cur[i] = nxt[i];
        if (nc == 0) return;
    }
    for (int i = 0; i < nc; i++) {
        poly_area_mpq(&cur[i], pa, tmp, zn, zd);
        mpq_add(out, out, pa);
    }
}

typedef struct { Line L0, Lfat; int64_t rad; int32_t g[7]; } ArmHP;

/* Exact rational U_tan(P) in mpq_t (zero rounding!) */
static void compute_u_tan_mpq(const Box *B, const mpq_t T_mpq, mpq_t best_out) {
    int64_t p0[7], r[7];
    for (int d = 0; d < 7; d++) { p0[d] = (B->lo[d] + B->hi[d]) / 2; r[d] = (B->hi[d] - B->lo[d]) / 2; }
    ArmHP arm[4][2][3];
    for (int k = 0; k < 4; k++) {
        int64_t xk = (k == 0) ? 0 : p0[2*k - 1], rx = (k == 0) ? 0 : r[2*k - 1];
        int64_t hk = (k == 0) ? p0[0] : p0[2*k], rh = (k == 0) ? r[0] : r[2*k];
        int ix = (k == 0) ? -1 : (2*k - 1), ih = (k == 0) ? 0 : (2*k);
        int64_t c = COR[k].c, s = COR[k].s;
        int64_t U0 = c * xk - s * hk, dU = c * rx + s * rh;
        int64_t W0 = s * xk + c * hk, dW = s * rx + c * rh;
        int32_t gU[7] = {0}, ngU[7] = {0}, gW[7] = {0}, ngW[7] = {0};
        if (ix >= 0) { gU[ix] = (int32_t)c; ngU[ix] = (int32_t)(-c); gW[ix] = (int32_t)s; ngW[ix] = (int32_t)(-s); }
        gU[ih] = (int32_t)(-s); ngU[ih] = (int32_t)s; gW[ih] = (int32_t)c; ngW[ih] = (int32_t)(-c);
        if (COR[k].is_L) {
            arm[k][0][0] = (ArmHP){{(int32_t)c,(int32_t)(-s),U0-M_SCALE}, {(int32_t)c,(int32_t)(-s),U0-M_SCALE+dU}, dU, {0}};
            memcpy(arm[k][0][0].g, gU, sizeof(gU));
            arm[k][0][1] = (ArmHP){{(int32_t)(-s),(int32_t)(-c),-W0}, {(int32_t)(-s),(int32_t)(-c),-W0+dW}, dW, {0}};
            memcpy(arm[k][0][1].g, ngW, sizeof(ngW));
            arm[k][0][2] = (ArmHP){{(int32_t)s,(int32_t)c,W0+M_SCALE}, {(int32_t)s,(int32_t)c,W0+M_SCALE+dW}, dW, {0}};
            memcpy(arm[k][0][2].g, gW, sizeof(gW));
            arm[k][1][0] = (ArmHP){{(int32_t)(-c),(int32_t)s,M_SCALE-U0}, {(int32_t)(-c),(int32_t)s,M_SCALE-U0+dU}, dU, {0}};
            memcpy(arm[k][1][0].g, ngU, sizeof(ngU));
            arm[k][1][1] = (ArmHP){{(int32_t)c,(int32_t)(-s),U0}, {(int32_t)c,(int32_t)(-s),U0+dU}, dU, {0}};
            memcpy(arm[k][1][1].g, gU, sizeof(gU));
            arm[k][1][2] = (ArmHP){{(int32_t)(-s),(int32_t)(-c),-W0}, {(int32_t)(-s),(int32_t)(-c),-W0+dW}, dW, {0}};
            memcpy(arm[k][1][2].g, ngW, sizeof(ngW));
        } else {
            arm[k][0][0] = (ArmHP){{(int32_t)(-c),(int32_t)s,-U0-M_SCALE}, {(int32_t)(-c),(int32_t)s,-U0-M_SCALE+dU}, dU, {0}};
            memcpy(arm[k][0][0].g, ngU, sizeof(ngU));
            arm[k][0][1] = (ArmHP){{(int32_t)s,(int32_t)c,W0}, {(int32_t)s,(int32_t)c,W0+dW}, dW, {0}};
            memcpy(arm[k][0][1].g, gW, sizeof(gW));
            arm[k][0][2] = (ArmHP){{(int32_t)(-s),(int32_t)(-c),M_SCALE-W0}, {(int32_t)(-s),(int32_t)(-c),M_SCALE-W0+dW}, dW, {0}};
            memcpy(arm[k][0][2].g, ngW, sizeof(ngW));
            arm[k][1][0] = (ArmHP){{(int32_t)(-c),(int32_t)s,-U0}, {(int32_t)(-c),(int32_t)s,-U0+dU}, dU, {0}};
            memcpy(arm[k][1][0].g, ngU, sizeof(ngU));
            arm[k][1][1] = (ArmHP){{(int32_t)c,(int32_t)(-s),U0+M_SCALE}, {(int32_t)c,(int32_t)(-s),U0+M_SCALE+dU}, dU, {0}};
            memcpy(arm[k][1][1].g, gU, sizeof(gU));
            arm[k][1][2] = (ArmHP){{(int32_t)s,(int32_t)c,W0}, {(int32_t)s,(int32_t)c,W0+dW}, dW, {0}};
            memcpy(arm[k][1][2].g, gW, sizeof(gW));
        }
    }

    Poly base = init_strip_poly();
    ArmHP h0 = {{0, -Q_DEN, 0}, {0, -Q_DEN, 0}, 0, {0}};
    ArmHP h1 = {{0, Q_DEN, M_SCALE}, {0, Q_DEN, M_SCALE}, 0, {0}};

    mpq_t a0[16], fat[16], qterm[16], gam[16][7], r_q[7], tmp, cand_v, gtot[7], msum;
    mpz_t zn, zd;
    mpz_inits(zn, zd, NULL);
    mpq_inits(tmp, cand_v, msum, NULL);
    for (int d = 0; d < 7; d++) {
        mpq_init(r_q[d]); mpq_set_si(r_q[d], r[d], D_P); mpq_canonicalize(r_q[d]);
        mpq_init(gtot[d]);
    }
    int active_mask = 0;
    for (int m = 0; m < 16; m++) {
        mpq_inits(a0[m], fat[m], qterm[m], NULL);
        for (int d = 0; d < 7; d++) mpq_init(gam[m][d]);
        ArmHP hps[14];
        hps[0] = h0; hps[1] = h1;
        for (int k = 0; k < 4; k++) {
            int bit = (m >> k) & 1;
            hps[2+3*k] = arm[k][bit][0]; hps[2+3*k+1] = arm[k][bit][1]; hps[2+3*k+2] = arm[k][bit][2];
        }
        Poly P0 = base, Pf = base;
        for (int i = 2; i < 14; i++) { P0 = clip_poly(&P0, hps[i].L0); Pf = clip_poly(&Pf, hps[i].Lfat); }
        poly_area_mpq(&Pf, fat[m], tmp, zn, zd);
        poly_area_mpq(&P0, a0[m], tmp, zn, zd);
        if (mpq_sgn(a0[m]) > 0) {
            active_mask |= (1 << m);
            int n = P0.n;
            for (int i = 0; i < n; i++) {
                int j = (i + 1 == n) ? 0 : (i + 1);
                Pt p1 = P0.v[i], p2 = P0.v[j];
                int best_h = -1; int64_t best_rad = INT64_MAX;
                i128 best_dot = 0, best_den = 1;
                for (int h = 0; h < 14; h++) {
                    Line L = hps[h].L0;
                    if ((i128)L.A*p1.X + (i128)L.B*p1.Y - (i128)L.C*p1.D != 0) continue;
                    if ((i128)L.A*p2.X + (i128)L.B*p2.Y - (i128)L.C*p2.D != 0) continue;
                    i128 dx = p2.X * p1.D - p1.X * p2.D;
                    i128 dy = p2.Y * p1.D - p1.Y * p2.D;
                    i128 dot = -(i128)L.B * dx + (i128)L.A * dy;
                    if (dot > 0 && hps[h].rad < best_rad) {
                        best_rad = hps[h].rad; best_h = h;
                        best_dot = dot;
                        best_den = (i128)M_SCALE * (i128)p1.D * (i128)p2.D;
                    }
                }
                if (best_h < 0) continue;
                i128 gden = best_den * (i128)Q_DEN;
                for (int d = 0; d < 7; d++) {
                    int32_t gd = hps[best_h].g[d];
                    if (gd == 0) continue;
                    mpz_set_i128(zn, best_dot * (i128)gd);
                    mpz_set_i128(zd, gden);
                    mpq_set_num(tmp, zn); mpq_set_den(tmp, zd); mpq_canonicalize(tmp);
                    mpq_add(gam[m][d], gam[m][d], tmp);
                }
            }
            mpq_set_ui(msum, 0, 1);
            for (int d = 0; d < 7; d++) {
                mpq_abs(tmp, gam[m][d]);
                mpq_mul(tmp, tmp, r_q[d]);
                mpq_add(msum, msum, tmp);
            }
            mpq_mul(qterm[m], msum, msum);
            mpq_mul_2exp(tmp, a0[m], 2);
            mpq_div(qterm[m], qterm[m], tmp);
        }
    }

    #define EVAL_MPQ(SMASK, OUTQ) do { \
        mpq_set_ui((OUTQ), 0, 1); \
        for (int _d = 0; _d < 7; _d++) mpq_set_ui(gtot[_d], 0, 1); \
        for (int _m = 0; _m < 16; _m++) { \
            if ((SMASK) & (1 << _m)) { \
                mpq_add((OUTQ), (OUTQ), a0[_m]); \
                mpq_add((OUTQ), (OUTQ), qterm[_m]); \
                for (int _d = 0; _d < 7; _d++) mpq_add(gtot[_d], gtot[_d], gam[_m][_d]); \
            } else { \
                mpq_add((OUTQ), (OUTQ), fat[_m]); \
            } \
        } \
        for (int _d = 0; _d < 7; _d++) { \
            mpq_abs(tmp, gtot[_d]); \
            mpq_mul(tmp, tmp, r_q[_d]); \
            mpq_add((OUTQ), (OUTQ), tmp); \
        } \
    } while(0)

    int cur = active_mask;
    EVAL_MPQ(cur, best_out);
    if (mpq_cmp(best_out, T_mpq) >= 0) {
        for (;;) {
            int imp = 0;
            for (int m = 0; m < 16; m++) {
                if (!(cur & (1 << m))) continue;
                int c = cur ^ (1 << m);
                EVAL_MPQ(c, cand_v);
                if (mpq_cmp(cand_v, best_out) < 0) { mpq_set(best_out, cand_v); cur = c; imp = 1; }
            }
            if (!imp || mpq_cmp(best_out, T_mpq) < 0) break;
        }
    }
    if (mpq_cmp(best_out, T_mpq) >= 0) {
        int bits[16], nb = 0;
        for (int m = 0; m < 16; m++) if (active_mask & (1 << m)) bits[nb++] = m;
        if (nb <= 12) {
            for (int sub = 0; sub < (1 << nb); sub++) {
                int sm = 0;
                for (int j = 0; j < nb; j++) if (sub & (1 << j)) sm |= (1 << bits[j]);
                EVAL_MPQ(sm, cand_v);
                if (mpq_cmp(cand_v, best_out) < 0) {
                    mpq_set(best_out, cand_v);
                    if (mpq_cmp(best_out, T_mpq) < 0) break;
                }
            }
        }
    }

    for (int m = 0; m < 16; m++) {
        mpq_clears(a0[m], fat[m], qterm[m], NULL);
        for (int d = 0; d < 7; d++) mpq_clear(gam[m][d]);
    }
    for (int d = 0; d < 7; d++) { mpq_clear(r_q[d]); mpq_clear(gtot[d]); }
    mpq_clears(tmp, cand_v, msum, NULL);
    mpz_clears(zn, zd, NULL);
}

int main(int argc, char **argv) {
    if (argc != 4) { fprintf(stderr, "Usage: %s <tree.bin> <T_num> <T_den>\n", argv[0]); return 1; }
    uint64_t T_num = strtoull(argv[2], NULL, 10);
    uint64_t T_den = strtoull(argv[3], NULL, 10);
    mpq_t T_mpq; mpq_init(T_mpq); mpq_set_ui(T_mpq, T_num, T_den); mpq_canonicalize(T_mpq);

    FILE *fp = fopen(argv[1], "rb");
    if (!fp) { perror("fopen"); return 1; }
    fseek(fp, 0, SEEK_END); long fsz = ftell(fp); rewind(fp);
    uint8_t *data = (uint8_t *)malloc((size_t)fsz);
    if (!data || fread(data, 1, (size_t)fsz, fp) != (size_t)fsz) return 1;
    fclose(fp);

    const int64_t S14 = (1LL << 14);
    Box root = {
        { -1697LL*10*S14, -34LL*1217*S14, 0, -51LL*1217*S14, -1697LL*10*S14, -51LL*1217*S14, 0 },
        {  1217LL*10*S14,  34LL*1217*S14, 2914LL*10*S14, 17LL*1217*S14, 1217LL*10*S14, 17LL*1217*S14, 2914LL*10*S14 }
    };
    size_t cap_leaves = (size_t)fsz / 2 + 16;
    Box *leaves = (Box *)malloc(cap_leaves * sizeof(Box));
    Box stack[256]; int sp = 0; stack[sp++] = root;
    size_t idx = 0, n_nodes = 0, n_leaves = 0;
    while (sp > 0) {
        if (idx >= (size_t)fsz) return 3;
        Box cur = stack[--sp]; uint8_t op = data[idx++]; n_nodes++;
        if (op == 0) { leaves[n_leaves++] = cur; }
        else if (op >= 1 && op <= 7) {
            int dim = (int)(op - 1);
            int64_t diff = cur.hi[dim] - cur.lo[dim];
            if (diff & 1LL) return 4;
            int64_t mid = cur.lo[dim] + (diff >> 1);
            Box hb = cur, lb = cur; hb.lo[dim] = mid; lb.hi[dim] = mid;
            stack[sp++] = hb; stack[sp++] = lb;
        } else return 6;
    }
    free(data);
    if (idx != (size_t)fsz) return 7;

    size_t closed_fat = 0, closed_tan = 0, failed = 0, worst_leaf = 0;
    mpq_t global_worst; mpq_init(global_worst); mpq_set_ui(global_worst, 0, 1);

    #pragma omp parallel
    {
        size_t l_fat = 0, l_tan = 0, l_fail = 0, l_wleaf = 0;
        mpq_t l_worst, uf, ut, tmp, pa; mpz_t zn, zd;
        mpq_inits(l_worst, uf, ut, tmp, pa, NULL); mpz_inits(zn, zd, NULL);
        #pragma omp for schedule(dynamic, 4096)
        for (size_t i = 0; i < n_leaves; i++) {
            compute_u_fat_split_mpq(&leaves[i], uf, tmp, pa, zn, zd);
            if (mpq_cmp(uf, T_mpq) < 0) {
                l_fat++;
                if (mpq_cmp(uf, l_worst) > 0) { mpq_set(l_worst, uf); l_wleaf = i + 1; }
            } else {
                compute_u_tan_mpq(&leaves[i], T_mpq, ut);
                if (mpq_cmp(ut, T_mpq) < 0) l_tan++; else l_fail++;
                if (mpq_cmp(ut, uf) < 0) mpq_set(tmp, ut); else mpq_set(tmp, uf);
                if (mpq_cmp(tmp, l_worst) > 0) { mpq_set(l_worst, tmp); l_wleaf = i + 1; }
            }
        }
        #pragma omp critical
        {
            closed_fat += l_fat; closed_tan += l_tan; failed += l_fail;
            if (mpq_cmp(l_worst, global_worst) > 0) { mpq_set(global_worst, l_worst); worst_leaf = l_wleaf; }
        }
        mpq_clears(l_worst, uf, ut, tmp, pa, NULL); mpz_clears(zn, zd, NULL);
    }

    char *w_num = mpz_get_str(NULL, 10, mpq_numref(global_worst));
    char *w_den = mpz_get_str(NULL, 10, mpq_denref(global_worst));
    /* Format 18-digit floor decimal of worst exact rational without float */
    mpz_t sc, qd; mpz_inits(sc, qd, NULL);
    mpz_ui_pow_ui(sc, 10, 18);
    mpz_mul(sc, sc, mpq_numref(global_worst));
    mpz_tdiv_q(qd, sc, mpq_denref(global_worst));
    char *qstr = mpz_get_str(NULL, 10, qd);
    size_t ql = strlen(qstr);

    printf("{\n");
    printf("  \"engine\": \"c99_gmp_mpq_recursive_split\",\n");
    printf("  \"T_num\": %" PRIu64 ",\n", T_num);
    printf("  \"T_den\": %" PRIu64 ",\n", T_den);
    printf("  \"n_nodes\": %zu,\n", n_nodes);
    printf("  \"n_leaves\": %zu,\n", n_leaves);
    printf("  \"closed_by_u_fat_split\": %zu,\n", closed_fat);
    printf("  \"closed_by_u_tan\": %zu,\n", closed_tan);
    printf("  \"failed_leaves\": %zu,\n", failed);
    printf("  \"worst_leaf_1based\": %zu,\n", worst_leaf);
    printf("  \"worst_exact_num\": \"%s\",\n", w_num);
    printf("  \"worst_exact_den\": \"%s\",\n", w_den);
    if (ql > 18) printf("  \"worst_dec18_floor\": \"%.*s.%s\",\n", (int)(ql-18), qstr, qstr + (ql-18));
    else printf("  \"worst_dec18_floor\": \"0.%s\",\n", qstr);
    printf("  \"pass\": %s\n", (failed == 0) ? "true" : "false");
    printf("}\n");

    free(w_num); free(w_den); free(qstr); free(leaves);
    mpz_clears(sc, qd, NULL); mpq_clears(T_mpq, global_worst, NULL);
    return (failed == 0) ? 0 : 10;
}
