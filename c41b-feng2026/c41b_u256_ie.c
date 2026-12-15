/*
 * Clean-room Engine 1 for C_41b [Feng2026c41b] (4317/2500 = 1.7268):
 * Zero-float, zero-GMP, zero-external-dependency ISO C99 verifier.
 * Parallelism: OpenMP when compiled with -fopenmp; POSIX pthreads otherwise
 * (portable to both Linux x86_64 and macOS ARM64 with zero third-party deps).
 *
 * Geometry:
 *  - Exact __int128 Cramer-rule polygon clipping (denominators stay <= 1,481,089 forever).
 *  - U_fat(P): 16-subset inclusion-exclusion over the 4 shrunk inner quadrants with
 *    strict outward-rounded 2^108-scaled exact u256 arithmetic (no floats).
 *  - U_tan(P): Exact Brunn-Minkowski tangent bound (Lemmas 5-7) with exact rational edge
 *    lengths |E| = (v_b - v_a) . t_i (no sqrt) and strictly outward-rounded 2^108-scaled
 *    exact u256 arithmetic (a_sigma rounded DOWN in denominator, all positive terms UP).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#else
#include <pthread.h>
#include <unistd.h>
#endif

typedef __int128 i128;
typedef unsigned __int128 u128;

#define Q_DEN   1217LL
#define C_INT   992LL
#define S_INT   705LL
#define D_P     (12170LL * (1LL << 14))
#define M_SCALE (Q_DEN * D_P)
#define FP_SHIFT 108

typedef struct { uint64_t w[4]; } u256;

static inline u256 u256_zero(void) { u256 r = {{0,0,0,0}}; return r; }
static inline u256 u256_from_u128(u128 v) { u256 r = {{(uint64_t)v, (uint64_t)(v >> 64), 0, 0}}; return r; }
static inline u256 u256_add(u256 a, u256 b) {
    u256 r; u128 c = 0;
    for (int i = 0; i < 4; i++) { u128 s = (u128)a.w[i] + b.w[i] + c; r.w[i] = (uint64_t)s; c = s >> 64; }
    return r;
}
static inline u256 u256_sub(u256 a, u256 b) {
    u256 r; u128 borrow = 0;
    for (int i = 0; i < 4; i++) {
        u128 bi = (u128)b.w[i] + borrow;
        if (a.w[i] >= bi) { r.w[i] = (uint64_t)(a.w[i] - bi); borrow = 0; }
        else { r.w[i] = (uint64_t)(((u128)1 << 64) + a.w[i] - bi); borrow = 1; }
    }
    return r;
}
static inline int u256_cmp(u256 a, u256 b) {
    for (int i = 3; i >= 0; i--) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}
static inline int u256_is_zero(u256 a) { return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) == 0; }
static inline u256 u256_shl(u256 a, int sh) {
    u256 r = u256_zero();
    int ws = sh / 64, bs = sh % 64;
    for (int i = 0; i < 4; i++) {
        if (i + ws < 4) r.w[i + ws] |= a.w[i] << bs;
        if (bs > 0 && i + ws + 1 < 4) r.w[i + ws + 1] |= a.w[i] >> (64 - bs);
    }
    return r;
}
static inline u256 u256_mul_u128_u128(u128 a, u128 b) {
    u128 a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64);
    u128 b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
    u128 p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    u256 r;
    r.w[0] = (uint64_t)p00;
    u128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    r.w[1] = (uint64_t)mid;
    u128 hi = (mid >> 64) + (p01 >> 64) + (p10 >> 64) + (uint64_t)p11;
    r.w[2] = (uint64_t)hi;
    r.w[3] = (uint64_t)((hi >> 64) + (p11 >> 64));
    return r;
}

static u256 u256_divmod_u128(u256 a, u128 b, u128 *rem_out) {
    u256 q = u256_zero();
    u128 rem = 0;
    int top = 3;
    while (top > 0 && a.w[top] == 0) top--;
    if ((b >> 64) == 0) {
        uint64_t d = (uint64_t)b;
        for (int i = top; i >= 0; i--) {
            u128 cur = (rem << 64) | a.w[i];
            q.w[i] = (uint64_t)(cur / d);
            rem = cur % d;
        }
        if (rem_out) *rem_out = rem;
        return q;
    }
    int nbits = top * 64 + 64 - __builtin_clzll(a.w[top]);
    for (int bit = nbits - 1; bit >= 0; bit--) {
        int wi = bit >> 6, bi = bit & 63;
        u128 carry = rem >> 127;
        rem = (rem << 1) | ((a.w[wi] >> bi) & 1ULL);
        if (carry || rem >= b) { rem -= b; q.w[wi] |= (1ULL << bi); }
    }
    if (rem_out) *rem_out = rem;
    return q;
}

static inline void div_to_fp_bounds(u128 num, u128 den, u256 *lo_out, u256 *hi_out) {
    u256 sh = u256_shl(u256_from_u128(num), FP_SHIFT);
    u128 rem = 0;
    u256 q = u256_divmod_u128(sh, den, &rem);
    *lo_out = q;
    if (rem != 0) { u256 one = {{1, 0, 0, 0}}; *hi_out = u256_add(q, one); }
    else { *hi_out = q; }
}

static inline u256 quad_term_ceil(u256 m_hi, u256 a_lo) {
    if (m_hi.w[2] || m_hi.w[3] || a_lo.w[2] || a_lo.w[3]) { u256 huge = {{0, 0, 1, 0}}; return huge; }
    u128 mv = ((u128)m_hi.w[1] << 64) | m_hi.w[0];
    u128 av = ((u128)a_lo.w[1] << 64) | a_lo.w[0];
    if (av == 0) { u256 huge = {{0, 0, 1, 0}}; return huge; }
    u256 num = u256_mul_u128_u128(mv, mv);
    u128 den = av << 2;
    u128 rem = 0;
    u256 q = u256_divmod_u128(num, den, &rem);
    if (rem != 0) { u256 one = {{1, 0, 0, 0}}; q = u256_add(q, one); }
    return q;
}

static void fp_to_dec(u256 v, char *buf, size_t bufsz) {
    uint64_t int_part = (v.w[1] >> 44) | (v.w[2] << 20);
    u256 frac = v;
    frac.w[1] &= ((1ULL << 44) - 1);
    frac.w[2] = 0; frac.w[3] = 0;
    u128 fv = ((u128)frac.w[1] << 64) | frac.w[0];
    u256 scaled = u256_mul_u128_u128(fv, 1000000000000000000ULL);
    uint64_t dec18 = (scaled.w[1] >> 44) | (scaled.w[2] << 20);
    snprintf(buf, bufsz, "%" PRIu64 ".%018" PRIu64, int_part, dec18);
}

typedef struct { int32_t A, B; int64_t C; } Line;
typedef struct { i128 X, Y; int64_t D; } Pt;
#define MAX_V 24
typedef struct { int n; Pt v[MAX_V]; Line e[MAX_V]; } Poly;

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

static void poly_area_fp(const Poly *P, u256 *lo_out, u256 *hi_out) {
    if (P->n < 3) { *lo_out = u256_zero(); *hi_out = u256_zero(); return; }
    i128 denom0 = (i128)D_P * (i128)P->v[0].D;
    int64_t x_ref = (int64_t)(P->v[0].X / denom0);
    u256 pos_lo = u256_zero(), pos_hi = u256_zero();
    u256 neg_lo = u256_zero(), neg_hi = u256_zero();
    u128 twoD2 = (u128)2 * (u128)D_P * (u128)D_P;
    int n = P->n;
    for (int i = 0; i < n; i++) {
        int j = (i + 1 == n) ? 0 : (i + 1);
        i128 xi = P->v[i].X - (i128)x_ref * (i128)D_P * (i128)P->v[i].D;
        i128 yi = P->v[i].Y;
        i128 xj = P->v[j].X - (i128)x_ref * (i128)D_P * (i128)P->v[j].D;
        i128 yj = P->v[j].Y;
        i128 cross = xi * yj - xj * yi;
        if (cross == 0) continue;
        u128 den = twoD2 * (u128)(uint64_t)P->v[i].D * (u128)(uint64_t)P->v[j].D;
        u256 t_lo, t_hi;
        if (cross > 0) {
            div_to_fp_bounds((u128)cross, den, &t_lo, &t_hi);
            pos_lo = u256_add(pos_lo, t_lo); pos_hi = u256_add(pos_hi, t_hi);
        } else {
            div_to_fp_bounds((u128)(-cross), den, &t_lo, &t_hi);
            neg_lo = u256_add(neg_lo, t_lo); neg_hi = u256_add(neg_hi, t_hi);
        }
    }
    *lo_out = (u256_cmp(pos_lo, neg_hi) > 0) ? u256_sub(pos_lo, neg_hi) : u256_zero();
    *hi_out = (u256_cmp(pos_hi, neg_lo) > 0) ? u256_sub(pos_hi, neg_lo) : u256_zero();
}

typedef struct { int is_L; int64_t c, s; } CorSpec;
static int DROP_COR3 = 0;
static CorSpec COR[4] = {
    {1, C_INT, S_INT},
    {0, S_INT, C_INT},
    {1, S_INT, C_INT},
    {0, C_INT, S_INT}
};
typedef struct { int64_t lo[7], hi[7]; } Box;

static u256 compute_u_fat_ie(const Box *B) {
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
        if (DROP_COR3 && k == 3) {
            qline[k][0] = (Line){Q_DEN, 0, -25LL * M_SCALE};
            qline[k][1] = (Line){Q_DEN, 0, -25LL * M_SCALE};
            continue;
        }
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
    if (outer.n < 3) return u256_zero();
    u256 even_hi = u256_zero(), odd_lo = u256_zero();
    Poly sub[16];
    sub[0] = outer;
    for (int mask = 0; mask < 16; mask++) {
        if (mask > 0) {
            int k = __builtin_ctz(mask);
            int prev = mask ^ (1 << k);
            Poly p = clip_poly(&sub[prev], qline[k][0]);
            p = clip_poly(&p, qline[k][1]);
            sub[mask] = p;
        }
        if (sub[mask].n < 3) continue;
        u256 lo, hi;
        poly_area_fp(&sub[mask], &lo, &hi);
        if ((__builtin_popcount(mask) & 1) == 0) even_hi = u256_add(even_hi, hi);
        else odd_lo = u256_add(odd_lo, lo);
    }
    return (u256_cmp(even_hi, odd_lo) > 0) ? u256_sub(even_hi, odd_lo) : u256_zero();
}

typedef struct { Line L0, Lfat; int64_t rad; int32_t g[7]; } ArmHP;

static u256 compute_u_tan(const Box *B, u256 T_fp_lo) {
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
        if (DROP_COR3 && k == 3) {
            Line triv = {Q_DEN, 0, 20LL * M_SCALE};
            Line emp  = {Q_DEN, 0, -25LL * M_SCALE};
            for (int z = 0; z < 3; z++) {
                arm[k][0][z] = (ArmHP){triv, triv, 0, {0}};
                arm[k][1][z] = (ArmHP){emp, emp, 0, {0}};
            }
            continue;
        }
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
    u256 a0_lo[16], a0_hi[16], fat_hi[16], qterm_hi[16];
    u256 gp_lo[16][7], gp_hi[16][7], gn_lo[16][7], gn_hi[16][7];
    int active_mask = 0;

    for (int mask = 0; mask < 16; mask++) {
        ArmHP hps[14];
        hps[0] = h0; hps[1] = h1;
        for (int k = 0; k < 4; k++) {
            int bit = (mask >> k) & 1;
            hps[2+3*k] = arm[k][bit][0]; hps[2+3*k+1] = arm[k][bit][1]; hps[2+3*k+2] = arm[k][bit][2];
        }
        Poly P0 = base, Pf = base;
        for (int i = 2; i < 14; i++) { P0 = clip_poly(&P0, hps[i].L0); Pf = clip_poly(&Pf, hps[i].Lfat); }
        u256 flo_unused;
        poly_area_fp(&Pf, &flo_unused, &fat_hi[mask]);
        poly_area_fp(&P0, &a0_lo[mask], &a0_hi[mask]);
        for (int d = 0; d < 7; d++) gp_lo[mask][d] = gp_hi[mask][d] = gn_lo[mask][d] = gn_hi[mask][d] = u256_zero();
        qterm_hi[mask] = u256_zero();

        if (!u256_is_zero(a0_lo[mask])) {
            active_mask |= (1 << mask);
            int n = P0.n;
            for (int i = 0; i < n; i++) {
                int j = (i + 1 == n) ? 0 : (i + 1);
                Pt p1 = P0.v[i], p2 = P0.v[j];
                int best_h = -1; int64_t best_rad = INT64_MAX;
                u128 best_el_num = 0, best_el_den = 1;
                for (int h = 0; h < 14; h++) {
                    Line L = hps[h].L0;
                    if ((i128)L.A * p1.X + (i128)L.B * p1.Y - (i128)L.C * (i128)p1.D != 0) continue;
                    if ((i128)L.A * p2.X + (i128)L.B * p2.Y - (i128)L.C * (i128)p2.D != 0) continue;
                    i128 dx = p2.X * (i128)p1.D - p1.X * (i128)p2.D;
                    i128 dy = p2.Y * (i128)p1.D - p1.Y * (i128)p2.D;
                    i128 dot = -(i128)L.B * dx + (i128)L.A * dy;
                    if (dot > 0 && hps[h].rad < best_rad) {
                        best_rad = hps[h].rad; best_h = h;
                        best_el_num = (u128)dot;
                        best_el_den = (u128)M_SCALE * (u128)(uint64_t)p1.D * (u128)(uint64_t)p2.D;
                    }
                }
                if (best_h < 0) continue;
                u128 gden = best_el_den * (u128)Q_DEN;
                for (int d = 0; d < 7; d++) {
                    int32_t gd = hps[best_h].g[d];
                    if (gd == 0) continue;
                    u256 t_lo, t_hi;
                    if (gd > 0) {
                        div_to_fp_bounds(best_el_num * (u128)(uint32_t)gd, gden, &t_lo, &t_hi);
                        gp_lo[mask][d] = u256_add(gp_lo[mask][d], t_lo);
                        gp_hi[mask][d] = u256_add(gp_hi[mask][d], t_hi);
                    } else {
                        div_to_fp_bounds(best_el_num * (u128)(uint32_t)(-gd), gden, &t_lo, &t_hi);
                        gn_lo[mask][d] = u256_add(gn_lo[mask][d], t_lo);
                        gn_hi[mask][d] = u256_add(gn_hi[mask][d], t_hi);
                    }
                }
            }
            u256 m_hi = u256_zero();
            for (int d = 0; d < 7; d++) {
                u256 mag1 = (u256_cmp(gp_hi[mask][d], gn_lo[mask][d]) > 0) ? u256_sub(gp_hi[mask][d], gn_lo[mask][d]) : u256_zero();
                u256 mag2 = (u256_cmp(gn_hi[mask][d], gp_lo[mask][d]) > 0) ? u256_sub(gn_hi[mask][d], gp_lo[mask][d]) : u256_zero();
                u256 mag = (u256_cmp(mag1, mag2) >= 0) ? mag1 : mag2;
                if (!u256_is_zero(mag) && r[d] > 0) {
                    u128 mag_u = ((u128)mag.w[1] << 64) | mag.w[0];
                    u256 prod = u256_mul_u128_u128(mag_u, (u128)(uint64_t)r[d]);
                    u128 rem = 0;
                    u256 q = u256_divmod_u128(prod, (u128)D_P, &rem);
                    if (rem) { u256 one = {{1,0,0,0}}; q = u256_add(q, one); }
                    m_hi = u256_add(m_hi, q);
                }
            }
            qterm_hi[mask] = quad_term_ceil(m_hi, a0_lo[mask]);
        }
    }

    #define EVAL_SUBSET(SMASK, OUT_VAL) do { \
        u256 _val = u256_zero(); \
        u256 _sp_lo[7], _sp_hi[7], _sn_lo[7], _sn_hi[7]; \
        for (int _d = 0; _d < 7; _d++) _sp_lo[_d] = _sp_hi[_d] = _sn_lo[_d] = _sn_hi[_d] = u256_zero(); \
        for (int _m = 0; _m < 16; _m++) { \
            if ((SMASK) & (1 << _m)) { \
                _val = u256_add(_val, u256_add(a0_hi[_m], qterm_hi[_m])); \
                for (int _d = 0; _d < 7; _d++) { \
                    _sp_lo[_d] = u256_add(_sp_lo[_d], gp_lo[_m][_d]); \
                    _sp_hi[_d] = u256_add(_sp_hi[_d], gp_hi[_m][_d]); \
                    _sn_lo[_d] = u256_add(_sn_lo[_d], gn_lo[_m][_d]); \
                    _sn_hi[_d] = u256_add(_sn_hi[_d], gn_hi[_m][_d]); \
                } \
            } else { _val = u256_add(_val, fat_hi[_m]); } \
        } \
        for (int _d = 0; _d < 7; _d++) { \
            u256 _m1 = (u256_cmp(_sp_hi[_d], _sn_lo[_d]) > 0) ? u256_sub(_sp_hi[_d], _sn_lo[_d]) : u256_zero(); \
            u256 _m2 = (u256_cmp(_sn_hi[_d], _sp_lo[_d]) > 0) ? u256_sub(_sn_hi[_d], _sp_lo[_d]) : u256_zero(); \
            u256 _mg = (u256_cmp(_m1, _m2) >= 0) ? _m1 : _m2; \
            if (!u256_is_zero(_mg) && r[_d] > 0) { \
                u128 _mu = ((u128)_mg.w[1] << 64) | _mg.w[0]; \
                u256 _pr = u256_mul_u128_u128(_mu, (u128)(uint64_t)r[_d]); \
                u128 _rm = 0; \
                u256 _qq = u256_divmod_u128(_pr, (u128)D_P, &_rm); \
                if (_rm) { u256 _one = {{1,0,0,0}}; _qq = u256_add(_qq, _one); } \
                _val = u256_add(_val, _qq); \
            } \
        } \
        (OUT_VAL) = _val; \
    } while(0)

    int cur = active_mask;
    u256 best;
    EVAL_SUBSET(cur, best);
    for (;;) {
        int improved = 0;
        for (int m = 0; m < 16; m++) {
            if (!(cur & (1 << m))) continue;
            int cand = cur ^ (1 << m);
            u256 v;
            EVAL_SUBSET(cand, v);
            if (u256_cmp(v, best) < 0) { best = v; cur = cand; improved = 1; }
        }
        if (!improved) break;
    }
    if (u256_cmp(best, T_fp_lo) >= 0) {
        int bits[16], nb = 0;
        for (int m = 0; m < 16; m++) if (active_mask & (1 << m)) bits[nb++] = m;
        if (nb <= 12) {
            for (int sub = 0; sub < (1 << nb); sub++) {
                int sm = 0;
                for (int j = 0; j < nb; j++) if (sub & (1 << j)) sm |= (1 << bits[j]);
                u256 v;
                EVAL_SUBSET(sm, v);
                if (u256_cmp(v, best) < 0) best = v;
            }
        }
    }
    return best;
}

static int run_selftest(void) {
    /* 1. Verify init_strip_poly area == 40 exactly */
    Poly strip = init_strip_poly();
    u256 lo, hi, ref_lo, ref_hi;
    poly_area_fp(&strip, &lo, &hi);
    div_to_fp_bounds(40, 1, &ref_lo, &ref_hi);
    if (u256_cmp(lo, ref_lo) != 0 || u256_cmp(hi, ref_hi) != 0) {
        fprintf(stderr, "SELFTEST FAIL: strip area != 40\n");
        return 1;
    }
    /* 2. Verify clipping half of strip x <= 0 gives exact area == 20 */
    Poly half = clip_poly(&strip, (Line){Q_DEN, 0, 0});
    poly_area_fp(&half, &lo, &hi);
    div_to_fp_bounds(20, 1, &ref_lo, &ref_hi);
    if (u256_cmp(lo, ref_lo) != 0 || u256_cmp(hi, ref_hi) != 0) {
        fprintf(stderr, "SELFTEST FAIL: half strip area != 20\n");
        return 1;
    }
    /* 3. Verify parallelogram of two unit strips at angle alpha (sin=705/1217) has area 1217/705 */
    Poly para = strip;
    /* Band 0 <= s*x + c*y <= 1 => -s*x - c*y <= 0 and s*x + c*y <= M_SCALE */
    para = clip_poly(&para, (Line){(int32_t)(-S_INT), (int32_t)(-C_INT), 0});
    para = clip_poly(&para, (Line){(int32_t)S_INT, (int32_t)C_INT, M_SCALE});
    poly_area_fp(&para, &lo, &hi);
    div_to_fp_bounds(1217, 705, &ref_lo, &ref_hi);
    if (u256_cmp(lo, ref_hi) > 0 || u256_cmp(hi, ref_lo) < 0) {
        fprintf(stderr, "SELFTEST FAIL: parallelogram area != 1217/705\n");
        return 1;
    }
    fprintf(stderr, "SELFTEST PASS: strip=40, half=20, parallelogram=1217/705\n");
    return 0;
}

#ifndef _OPENMP
typedef struct {
    const Box *leaves;
    size_t start, end;
    u256 T_fp_lo;
    size_t closed_fat, closed_tan, failed, worst_leaf, first_fail;
    u256 worst_val;
} WorkerArgs;

static void *worker_fn(void *arg) {
    WorkerArgs *w = (WorkerArgs *)arg;
    w->closed_fat = w->closed_tan = w->failed = w->worst_leaf = w->first_fail = 0;
    w->worst_val = u256_zero();
    for (size_t i = w->start; i < w->end; i++) {
        u256 uf = compute_u_fat_ie(&w->leaves[i]);
        u256 used = uf;
        if (u256_cmp(uf, w->T_fp_lo) < 0) {
            w->closed_fat++;
        } else {
            u256 ut = compute_u_tan(&w->leaves[i], w->T_fp_lo);
            if (u256_cmp(ut, uf) < 0) used = ut;
            if (u256_cmp(ut, w->T_fp_lo) < 0) w->closed_tan++;
            else { if (w->failed == 0) w->first_fail = i + 1; w->failed++; }
        }
        if (u256_cmp(used, w->worst_val) > 0) { w->worst_val = used; w->worst_leaf = i + 1; }
    }
    return NULL;
}
#endif

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--selftest") == 0) return run_selftest();
    if (argc < 4 || argc > 5) {
        fprintf(stderr, "Usage: %s <tree.bin> <T_num> <T_den> [--drop-cor3]\n", argv[0]);
        return 1;
    }
    const char *tree_path = argv[1];
    uint64_t T_num = strtoull(argv[2], NULL, 10);
    uint64_t T_den = strtoull(argv[3], NULL, 10);
    if (T_den == 0) return 1;
    if (argc == 5 && strcmp(argv[4], "--drop-cor3") == 0) {
        DROP_COR3 = 1; /* Negative control: relax corridor 3 to trivial universal box */
    }

    u256 T_fp_lo, T_fp_hi;
    div_to_fp_bounds((u128)T_num, (u128)T_den, &T_fp_lo, &T_fp_hi);

    FILE *fp = fopen(tree_path, "rb");
    if (!fp) { perror("fopen"); return 1; }
    fseek(fp, 0, SEEK_END); long fsz = ftell(fp); rewind(fp);
    uint8_t *data = (uint8_t *)malloc((size_t)fsz);
    if (!data || fread(data, 1, (size_t)fsz, fp) != (size_t)fsz) { fprintf(stderr, "read err\n"); return 1; }
    fclose(fp);

    const int64_t S14 = (1LL << 14);
    Box root = {
        { -1697LL*10*S14, -34LL*1217*S14, 0, -51LL*1217*S14, -1697LL*10*S14, -51LL*1217*S14, 0 },
        {  1217LL*10*S14,  34LL*1217*S14, 2914LL*10*S14, 17LL*1217*S14, 1217LL*10*S14, 17LL*1217*S14, 2914LL*10*S14 }
    };

    size_t cap_leaves = (size_t)fsz / 2 + 16;
    Box *leaves = (Box *)malloc(cap_leaves * sizeof(Box));
    if (!leaves) return 2;
    Box stack[256]; int sp = 0; stack[sp++] = root;
    size_t idx = 0, n_nodes = 0, n_leaves = 0;

    while (sp > 0) {
        if (idx >= (size_t)fsz) { fprintf(stderr, "ERROR: truncated tree\n"); return 3; }
        Box cur = stack[--sp]; uint8_t op = data[idx++]; n_nodes++;
        if (op == 0) { if (n_leaves >= cap_leaves) return 3; leaves[n_leaves++] = cur; }
        else if (op >= 1 && op <= 7) {
            int dim = (int)(op - 1);
            int64_t diff = cur.hi[dim] - cur.lo[dim];
            if ((diff & 1LL) != 0) { fprintf(stderr, "ERROR: depth exceeded\n"); return 4; }
            int64_t mid = cur.lo[dim] + (diff >> 1);
            Box hb = cur, lb = cur; hb.lo[dim] = mid; lb.hi[dim] = mid;
            if (sp + 2 > 256) return 5;
            stack[sp++] = hb; stack[sp++] = lb;
        } else { fprintf(stderr, "ERROR: invalid opcode\n"); return 6; }
    }
    free(data);
    if (idx != (size_t)fsz) { fprintf(stderr, "ERROR: trailing bytes\n"); return 7; }

    size_t closed_fat = 0, closed_tan = 0, failed = 0, worst_leaf = 0, first_fail = 0;
    u256 worst_val = u256_zero();

#ifdef _OPENMP
    #pragma omp parallel
    {
        size_t l_fat = 0, l_tan = 0, l_fail = 0, l_wleaf = 0, l_ffail = 0;
        u256 l_worst = u256_zero();
        #pragma omp for schedule(dynamic, 4096)
        for (size_t i = 0; i < n_leaves; i++) {
            u256 uf = compute_u_fat_ie(&leaves[i]);
            u256 used = uf;
            if (u256_cmp(uf, T_fp_lo) < 0) {
                l_fat++;
            } else {
                u256 ut = compute_u_tan(&leaves[i], T_fp_lo);
                if (u256_cmp(ut, uf) < 0) used = ut;
                if (u256_cmp(ut, T_fp_lo) < 0) l_tan++;
                else { if (l_fail == 0) l_ffail = i + 1; l_fail++; }
            }
            if (u256_cmp(used, l_worst) > 0) { l_worst = used; l_wleaf = i + 1; }
        }
        #pragma omp critical
        {
            closed_fat += l_fat; closed_tan += l_tan;
            if (l_fail > 0 && (failed == 0 || l_ffail < first_fail)) first_fail = l_ffail;
            failed += l_fail;
            if (u256_cmp(l_worst, worst_val) > 0) { worst_val = l_worst; worst_leaf = l_wleaf; }
        }
    }
#else
    long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
    int nt = (ncpu > 1) ? (int)ncpu : 1;
    if (nt > 12) nt = 12;
    if ((size_t)nt > n_leaves) nt = (int)n_leaves;
    if (nt < 1) nt = 1;
    pthread_t tids[12];
    WorkerArgs wargs[12];
    for (int t = 0; t < nt; t++) {
        wargs[t].leaves = leaves;
        wargs[t].start = (n_leaves * (size_t)t) / (size_t)nt;
        wargs[t].end = (n_leaves * (size_t)(t + 1)) / (size_t)nt;
        wargs[t].T_fp_lo = T_fp_lo;
        pthread_create(&tids[t], NULL, worker_fn, &wargs[t]);
    }
    for (int t = 0; t < nt; t++) {
        pthread_join(tids[t], NULL);
        closed_fat += wargs[t].closed_fat;
        closed_tan += wargs[t].closed_tan;
        if (wargs[t].failed > 0 && (failed == 0 || wargs[t].first_fail < first_fail)) first_fail = wargs[t].first_fail;
        failed += wargs[t].failed;
        if (u256_cmp(wargs[t].worst_val, worst_val) > 0) { worst_val = wargs[t].worst_val; worst_leaf = wargs[t].worst_leaf; }
    }
#endif

    char w_dec[64], t_dec[64];
    fp_to_dec(worst_val, w_dec, sizeof(w_dec));
    fp_to_dec(T_fp_lo, t_dec, sizeof(t_dec));
    printf("{\n");
    printf("  \"engine\": \"c99_u256_ie_zero_gmp\",\n");
    printf("  \"T_num\": %" PRIu64 ",\n", T_num);
    printf("  \"T_den\": %" PRIu64 ",\n", T_den);
    printf("  \"T_fp_floor\": \"%s\",\n", t_dec);
    printf("  \"n_nodes\": %zu,\n", n_nodes);
    printf("  \"n_leaves\": %zu,\n", n_leaves);
    printf("  \"closed_by_u_fat_ie\": %zu,\n", closed_fat);
    printf("  \"closed_by_u_tan\": %zu,\n", closed_tan);
    printf("  \"failed_leaves\": %zu,\n", failed);
    printf("  \"first_failed_leaf\": %zu,\n", first_fail);
    printf("  \"worst_leaf_1based\": %zu,\n", worst_leaf);
    printf("  \"worst_upper_bound_dec\": \"%s\",\n", w_dec);
    printf("  \"pass\": %s\n", (failed == 0) ? "true" : "false");
    printf("}\n");

    free(leaves);
    return (failed == 0) ? 0 : 10;
}
