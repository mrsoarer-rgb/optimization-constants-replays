/*
 * Zero-float 128-bit outward-rounded fixed-point (SHIFT=60) C99 verifier
 * for C_22a [Gu2026] Helicity lower bound (eq. 8 & 9 of PROOF.md).
 *
 * Strictly zero float/double, zero <math.h>, zero signed negative shifts,
 * portable bit-for-bit across x86_64 and ARM64.
 *
 * Compile: cc -O3 -std=c99 -Wall -Wextra -Werror c22a_gu_quad.c -o c22a_gu_quad
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

#define SHIFT 60
#define ONE_S ((i128)1 << SHIFT)
#define MASK60 (((u128)1 << SHIFT) - 1)

typedef struct {
    i128 lo;
    i128 hi;
} iv_t;

static inline iv_t iv_mk(i128 lo, i128 hi) {
    iv_t r;
    r.lo = lo;
    r.hi = hi;
    return r;
}

static inline iv_t iv_int(int64_t k) {
    i128 v = (i128)k * ONE_S;
    return iv_mk(v, v);
}

static inline iv_t iv_add(iv_t a, iv_t b) {
    return iv_mk(a.lo + b.lo, a.hi + b.hi);
}

static inline iv_t iv_sub(iv_t a, iv_t b) {
    return iv_mk(a.lo - b.hi, a.hi - b.lo);
}

static inline iv_t iv_neg(iv_t a) {
    return iv_mk(-a.hi, -a.lo);
}

static inline i128 rshift_floor(i128 x, int s) {
    if (x >= 0) return (i128)((u128)x >> s);
    u128 ax = (u128)(-x);
    u128 q = ax >> s;
    u128 rem = ax & (((u128)1 << s) - 1);
    return -(i128)(q + (rem ? 1 : 0));
}

static inline i128 rshift_ceil(i128 x, int s) {
    return -rshift_floor(-x, s);
}

static inline iv_t iv_div2k(iv_t a, int k) {
    return iv_mk(rshift_floor(a.lo, k), rshift_ceil(a.hi, k));
}

static inline iv_t iv_mul_int(iv_t a, int64_t k) {
    if (k >= 0) return iv_mk(a.lo * (i128)k, a.hi * (i128)k);
    return iv_mk(a.hi * (i128)k, a.lo * (i128)k);
}

/* Exact unsigned 128x128 -> floor/ceil((a*b)/2^60), zero overflow up to |x|<2^64 */
static inline u128 umul_rshift60(u128 a, u128 b, int round_up) {
    uint64_t a0 = (uint64_t)a;
    uint64_t a1 = (uint64_t)(a >> 64);
    uint64_t b0 = (uint64_t)b;
    uint64_t b1 = (uint64_t)(b >> 64);

    u128 p00 = (u128)a0 * (u128)b0;
    u128 p01 = (u128)a0 * (u128)b1;
    u128 p10 = (u128)a1 * (u128)b0;
    u128 p11 = (u128)a1 * (u128)b1;

    uint64_t w0 = (uint64_t)p00;
    u128 c1 = (p00 >> 64) + (u128)(uint64_t)p01 + (u128)(uint64_t)p10;
    uint64_t w1 = (uint64_t)c1;
    u128 c2 = (c1 >> 64) + (p01 >> 64) + (p10 >> 64) + (u128)(uint64_t)p11;
    uint64_t w2 = (uint64_t)c2;
    u128 c3 = (c2 >> 64) + (p11 >> 64);

    if (c3 != 0 || (w2 >> 60) != 0) {
        fprintf(stderr, "FATAL: umul_rshift60 overflow\n");
        exit(2);
    }

    uint64_t r0 = (w0 >> 60) | (w1 << 4);
    uint64_t r1 = (w1 >> 60) | (w2 << 4);
    u128 q = ((u128)r1 << 64) | (u128)r0;
    uint64_t rem = w0 & (((uint64_t)1 << 60) - 1);
    if (round_up && rem != 0) q += 1;
    return q;
}

static inline i128 smul_floor(i128 a, i128 b) {
    if (a == 0 || b == 0) return 0;
    int neg = (a < 0) ^ (b < 0);
    u128 ua = (a < 0) ? (u128)(-a) : (u128)a;
    u128 ub = (b < 0) ? (u128)(-b) : (u128)b;
    if (!neg) return (i128)umul_rshift60(ua, ub, 0);
    return -(i128)umul_rshift60(ua, ub, 1);
}

static inline i128 smul_ceil(i128 a, i128 b) {
    if (a == 0 || b == 0) return 0;
    int neg = (a < 0) ^ (b < 0);
    u128 ua = (a < 0) ? (u128)(-a) : (u128)a;
    u128 ub = (b < 0) ? (u128)(-b) : (u128)b;
    if (!neg) return (i128)umul_rshift60(ua, ub, 1);
    return -(i128)umul_rshift60(ua, ub, 0);
}

static inline iv_t iv_mul(iv_t a, iv_t b) {
    i128 l0 = smul_floor(a.lo, b.lo);
    i128 l1 = smul_floor(a.lo, b.hi);
    i128 l2 = smul_floor(a.hi, b.lo);
    i128 l3 = smul_floor(a.hi, b.hi);
    i128 lo = l0;
    if (l1 < lo) lo = l1;
    if (l2 < lo) lo = l2;
    if (l3 < lo) lo = l3;

    i128 h0 = smul_ceil(a.lo, b.lo);
    i128 h1 = smul_ceil(a.lo, b.hi);
    i128 h2 = smul_ceil(a.hi, b.lo);
    i128 h3 = smul_ceil(a.hi, b.hi);
    i128 hi = h0;
    if (h1 > hi) hi = h1;
    if (h2 > hi) hi = h2;
    if (h3 > hi) hi = h3;
    return iv_mk(lo, hi);
}

static inline iv_t iv_sq(iv_t a) {
    if (a.lo >= 0) {
        return iv_mk(smul_floor(a.lo, a.lo), smul_ceil(a.hi, a.hi));
    }
    if (a.hi <= 0) {
        return iv_mk(smul_floor(a.hi, a.hi), smul_ceil(a.lo, a.lo));
    }
    i128 m = (-a.lo > a.hi) ? -a.lo : a.hi;
    return iv_mk(0, smul_ceil(m, m));
}

/* Exact unsigned (num * 2^60) / den with floor or ceil */
static u128 udiv_lshift60(u128 num, u128 den, int round_up) {
    if (den == 0) {
        fprintf(stderr, "FATAL: division by zero\n");
        exit(2);
    }
    u128 q_int = num / den;
    u128 rem = num % den;
    /* Compute (rem * 2^60) / den safely */
    u128 q_frac = 0;
    u128 r_final = 0;
    if (den < ((u128)1 << 66)) {
        u128 shifted = rem << SHIFT;
        q_frac = shifted / den;
        r_final = shifted % den;
    } else {
        /* Exact 60-bit binary long division */
        for (int b = SHIFT - 1; b >= 0; b--) {
            /* Compare 2*rem vs den without overflow */
            if (rem >= den - rem) {
                rem = rem - (den - rem);
                q_frac |= ((u128)1 << b);
            } else {
                rem = rem << 1;
            }
        }
        r_final = rem;
    }
    u128 res = (q_int << SHIFT) + q_frac;
    if (round_up && r_final != 0) res += 1;
    return res;
}

static iv_t iv_ratio(i128 num, i128 den) {
    if (den < 0) { num = -num; den = -den; }
    if (num >= 0) {
        u128 lo = udiv_lshift60((u128)num, (u128)den, 0);
        u128 hi = udiv_lshift60((u128)num, (u128)den, 1);
        return iv_mk((i128)lo, (i128)hi);
    } else {
        u128 lo_abs = udiv_lshift60((u128)(-num), (u128)den, 1);
        u128 hi_abs = udiv_lshift60((u128)(-num), (u128)den, 0);
        return iv_mk(-(i128)lo_abs, -(i128)hi_abs);
    }
}

static iv_t iv_div(iv_t a, iv_t b) {
    if (b.lo <= 0 && b.hi >= 0) {
        fprintf(stderr, "FATAL: interval divisor straddles zero\n");
        exit(2);
    }
    if (b.hi < 0) return iv_div(iv_neg(a), iv_neg(b));
    /* b.lo > 0 */
    i128 nums[2] = {a.lo, a.hi};
    i128 dens[2] = {b.lo, b.hi};
    i128 lo = 0, hi = 0;
    int first = 1;
    for (int i = 0; i < 2; i++) {
        for (int j = 0; j < 2; j++) {
            iv_t q = iv_ratio(nums[i], dens[j]);
            if (first || q.lo < lo) lo = q.lo;
            if (first || q.hi > hi) hi = q.hi;
            first = 0;
        }
    }
    return iv_mk(lo, hi);
}

/* Exact u128 floor sqrt via Newton */
static u128 u128_isqrt(u128 n) {
    if (n < 2) return n;
    int bits = 0;
    u128 tmp = n;
    while (tmp) { bits++; tmp >>= 1; }
    u128 x = (u128)1 << ((bits + 1) >> 1);
    for (;;) {
        u128 y = (x + n / x) >> 1;
        if (y >= x) break;
        x = y;
    }
    return x;
}

/* Outward-rounded sqrt of iv_t >= 0: sqrt(x / 2^60) * 2^60 = sqrt(x * 2^60) */
static iv_t iv_sqrt(iv_t a) {
    if (a.lo < 0) {
        fprintf(stderr, "FATAL: iv_sqrt negative\n");
        exit(2);
    }
    /* Compute floor(sqrt(a.lo * 2^60)) and ceil(sqrt(a.hi * 2^60)) */
    /* Note: for a <= 2^66, a << 60 fits in u128! Check bound. */
    if ((u128)a.hi >= ((u128)1 << 68)) {
        fprintf(stderr, "FATAL: iv_sqrt arg too large\n");
        exit(2);
    }
    u128 n_lo = (u128)a.lo << SHIFT;
    u128 r_lo = u128_isqrt(n_lo);
    u128 n_hi = (u128)a.hi << SHIFT;
    u128 r_hi = u128_isqrt(n_hi);
    if (r_hi * r_hi < n_hi) r_hi += 1;
    return iv_mk((i128)r_lo, (i128)r_hi);
}

/* Machin pi = 16*atan(1/5) - 4*atan(1/239) with exact alternating remainder */
static iv_t iv_atan_recip(int64_t m, int even_terms) {
    iv_t s = iv_mk(0, 0);
    i128 m2 = (i128)m * (i128)m;
    i128 mp = (i128)m;
    for (int k = 0; k < even_terms; k++) {
        iv_t t = iv_ratio(1, (i128)(2 * k + 1) * mp);
        if ((k & 1) == 0) s = iv_add(s, t);
        else s = iv_sub(s, t);
        mp *= m2;
    }
    /* even_terms even => next term (k=even_terms) is positive, strictly bounds remainder */
    iv_t rem = iv_ratio(1, (i128)(2 * even_terms + 1) * mp);
    s.hi += rem.hi;
    return s;
}

static iv_t PI_IV;

static void init_pi(void) {
    iv_t a5 = iv_atan_recip(5, 16);    /* 5^33 ~ 1.1e23, err < 10^-24 << 2^-60 */
    iv_t a239 = iv_atan_recip(239, 6); /* 239^13 ~ 8.2e30, err < 10^-32 << 2^-60 */
    PI_IV = iv_sub(iv_mul_int(a5, 16), iv_mul_int(a239, 4));
}

/* Taylor sin/cos on y in [0, pi/4 + eps], 14 terms -> err < 10^-32 << 2^-60 */
static void sin_cos_small(iv_t y, iv_t *out_s, iv_t *out_c) {
    iv_t y2 = iv_sq(y);
    iv_t sc = iv_int(1);
    iv_t ss = y;
    iv_t tc = iv_int(1);
    iv_t ts = y;
    for (int k = 1; k <= 14; k++) {
        int64_t d1 = (int64_t)(2 * k - 1) * (2 * k);
        int64_t d2 = (int64_t)(2 * k) * (2 * k + 1);
        tc = iv_div(iv_mul(tc, y2), iv_int(d1));
        ts = iv_div(iv_mul(ts, y2), iv_int(d2));
        if ((k & 1) == 0) {
            sc = iv_add(sc, tc);
            ss = iv_add(ss, ts);
        } else {
            sc = iv_sub(sc, tc);
            ss = iv_sub(ss, ts);
        }
    }
    /* Strict alternating tail pad + 2 ulps */
    sc.lo -= 2; sc.hi += 2;
    ss.lo -= 2; ss.hi += 2;
    if (sc.lo < -ONE_S) sc.lo = -ONE_S;
    if (sc.hi > ONE_S) sc.hi = ONE_S;
    if (ss.lo < -ONE_S) ss.lo = -ONE_S;
    if (ss.hi > ONE_S) ss.hi = ONE_S;
    *out_s = ss;
    *out_c = sc;
}

static void cos_sin_rat_pi(int64_t num, int64_t den, iv_t *out_c, iv_t *out_s) {
    int64_t period = 2 * den;
    int64_t r = num % period;
    if (r < 0) r += period;
    if (r == 0) { *out_c = iv_int(1); *out_s = iv_int(0); return; }
    if (r == den) { *out_c = iv_int(-1); *out_s = iv_int(0); return; }
    if (2 * r == den) { *out_c = iv_int(0); *out_s = iv_int(1); return; }
    if (2 * r == 3 * den) { *out_c = iv_int(0); *out_s = iv_int(-1); return; }
    int sign_c = 1, sign_s = 1;
    if (r > den) {
        r = period - r;
        sign_s = -1;
    }
    if (2 * r > den) {
        r = den - r;
        sign_c = -1;
    }
    int swap = 0;
    if (4 * r > den) {
        r = den - 2 * r;
        den = 2 * den;
        swap = 1;
    }
    iv_t y = iv_mul(iv_ratio(r, den), PI_IV);
    iv_t ss, sc;
    sin_cos_small(y, &ss, &sc);
    iv_t c_val = swap ? ss : sc;
    iv_t s_val = swap ? sc : ss;
    if (sign_c < 0) c_val = iv_neg(c_val);
    if (sign_s < 0) s_val = iv_neg(s_val);
    *out_c = c_val;
    *out_s = s_val;
}

typedef struct {
    int period;
    iv_t *c_tab;
    iv_t *s_tab;
} trig_tab_t;

static trig_tab_t make_trig_tab(int den) {
    trig_tab_t tt;
    tt.period = 2 * den;
    tt.c_tab = (iv_t *)calloc((size_t)tt.period, sizeof(iv_t));
    tt.s_tab = (iv_t *)calloc((size_t)tt.period, sizeof(iv_t));
    for (int r = 0; r < tt.period; r++) {
        cos_sin_rat_pi((int64_t)r, (int64_t)den, &tt.c_tab[r], &tt.s_tab[r]);
    }
    return tt;
}

static void free_trig_tab(trig_tab_t *tt) {
    free(tt->c_tab);
    free(tt->s_tab);
}

/* Global polynomial coefficients g[0..14] and y[0..16][0..7], scaled by d=10^11 */
static iv_t G_COEFF[15];
static iv_t Y_COEFF[17][8];

static void load_coeffs_from_file(const char *path) {
    FILE *fp = fopen(path, "r");
    if (!fp) { fprintf(stderr, "Cannot open %s\n", path); exit(2); }
    int64_t d = 100000000000LL;
    for (int i = 0; i < 15; i++) {
        long long v = 0;
        if (fscanf(fp, "%lld", &v) != 1) { fprintf(stderr, "Bad g[%d]\n", i); exit(2); }
        G_COEFF[i] = iv_ratio((i128)v, (i128)d);
    }
    for (int i = 0; i < 17; i++) {
        for (int j = 0; j < 8; j++) {
            long long v = 0;
            if (fscanf(fp, "%lld", &v) != 1) { fprintf(stderr, "Bad y[%d][%d]\n", i, j); exit(2); }
            Y_COEFF[i][j] = iv_ratio((i128)v, (i128)d);
        }
    }
    fclose(fp);
}

static void build_cheb_nodes_and_T(
    int N, int max_deg, iv_t *x_out, iv_t *C_out, iv_t *Cd_out
) {
    int stride = max_deg + 1;
    trig_tab_t tt = make_trig_tab(2 * N);
    int per = tt.period;
    for (int a = 0; a < N; a++) {
        int64_t m = 2 * (int64_t)a + 1;
        iv_t c1 = tt.c_tab[m % per];
        iv_t s1 = tt.s_tab[m % per];
        x_out[a] = iv_div2k(iv_add(iv_int(1), c1), 1);
        iv_t inv_s1 = Cd_out ? iv_div(iv_int(1), s1) : iv_int(0);
        for (int i = 0; i <= max_deg; i++) {
            int64_t idx = (m * (int64_t)i) % per;
            C_out[(size_t)a * stride + i] = tt.c_tab[idx];
            if (Cd_out) {
                if (i == 0) {
                    Cd_out[(size_t)a * stride + i] = iv_int(0);
                } else {
                    Cd_out[(size_t)a * stride + i] = iv_mul_int(iv_mul(tt.s_tab[idx], inv_s1), 2 * i);
                }
            }
        }
    }
    free_trig_tab(&tt);
}

/* Compute exact Clenshaw-Curtis weights omega_a^(N,k) and self-check moments! */
static int build_weights_and_check(int N, int k_mult, iv_t *w_out) {
    iv_t *mult_ell = (iv_t *)calloc((size_t)N, sizeof(iv_t));
    for (int i = 0; i < N; i++) {
        int64_t ki = (int64_t)k_mult * i;
        if ((ki & 1) == 1) {
            mult_ell[i] = iv_int(0);
        } else {
            int64_t factor = (i == 0) ? 1 : 2;
            mult_ell[i] = iv_ratio((i128)factor, (i128)(1 - ki * ki));
        }
    }
    trig_tab_t tt = make_trig_tab(2 * N);
    int per = tt.period;
    iv_t inv_N = iv_ratio(1, (i128)N);
    for (int a = 0; a < N; a++) {
        int64_t m = 2 * (int64_t)a + 1;
        iv_t acc = iv_int(0);
        for (int i = 0; i < N; i++) {
            if (mult_ell[i].lo == 0 && mult_ell[i].hi == 0) continue;
            int64_t idx = (m * (int64_t)i) % per;
            acc = iv_add(acc, iv_mul(mult_ell[i], tt.c_tab[idx]));
        }
        w_out[a] = iv_mul(acc, inv_N);
    }
    /* Self-check: verify ALL N moments sum_a w_a * cos((2a+1)*i*pi/(2N)) contain exact ell_{k*i}! */
    int ok = 1;
    for (int i = 0; i < N; i++) {
        iv_t acc = iv_int(0);
        for (int a = 0; a < N; a++) {
            int64_t idx = ((2 * (int64_t)a + 1) * (int64_t)i) % per;
            acc = iv_add(acc, iv_mul(w_out[a], tt.c_tab[idx]));
        }
        int64_t ki = (int64_t)k_mult * i;
        iv_t exact = ((ki & 1) == 1) ? iv_int(0) : iv_ratio(1, (i128)(1 - ki * ki));
        if (acc.hi < exact.lo || acc.lo > exact.hi) {
            ok = 0;
            break;
        }
    }
    free_trig_tab(&tt);
    free(mult_ell);
    return ok;
}

/* Evaluate K(u_a, w_b) and E(u_a, w_b) (optional) on grid Nu x Nw */
static void eval_grid_K_E(
    int Nu, int Nw,
    iv_t *u_arr, iv_t *w_arr,
    iv_t *K_out, iv_t *E_out, iv_t *lam_out
) {
    iv_t *Cu = (iv_t *)calloc((size_t)Nu * 17, sizeof(iv_t));
    iv_t *Cdu = (iv_t *)calloc((size_t)Nu * 17, sizeof(iv_t));
    iv_t *Cw = (iv_t *)calloc((size_t)Nw * 8, sizeof(iv_t));
    iv_t *Cdw = (iv_t *)calloc((size_t)Nw * 8, sizeof(iv_t));

    build_cheb_nodes_and_T(Nu, 16, u_arr, Cu, Cdu);
    build_cheb_nodes_and_T(Nw, 7, w_arr, Cw, Cdw);

    iv_t *G_v = (iv_t *)calloc((size_t)Nu, sizeof(iv_t));
    iv_t *Gp_v = (iv_t *)calloc((size_t)Nu, sizeof(iv_t));
    iv_t *L_v = (iv_t *)calloc((size_t)Nu, sizeof(iv_t));
    iv_t *lam_v = (iv_t *)calloc((size_t)Nu, sizeof(iv_t));
    iv_t *lamp_v = (iv_t *)calloc((size_t)Nu, sizeof(iv_t));
    iv_t *r_v = (iv_t *)calloc((size_t)Nu, sizeof(iv_t));
    iv_t *h_v = (iv_t *)calloc((size_t)Nu, sizeof(iv_t));
    iv_t *q_v = (iv_t *)calloc((size_t)Nu, sizeof(iv_t));

    /* Precompute Yu_tmp[a][j] = sum_i Cu[a][i]*Y[i][j] and Ydu_tmp[a][j] */
    iv_t *Y_tmp = (iv_t *)calloc((size_t)Nu * 8, sizeof(iv_t));
    iv_t *Yu_tmp = (iv_t *)calloc((size_t)Nu * 8, sizeof(iv_t));

    iv_t one = iv_int(1);
    iv_t inv250 = iv_ratio(1, 250);
    iv_t c552_250 = iv_ratio(552, 250);

    for (int a = 0; a < Nu; a++) {
        iv_t u = u_arr[a];
        iv_t r = iv_sq(u);
        iv_t omr = iv_sub(one, r);
        iv_t h = iv_mul(r, omr);
        iv_t q = iv_mul(u, omr);
        r_v[a] = r; h_v[a] = h; q_v[a] = q;

        iv_t gval = iv_int(0), gpval = iv_int(0);
        for (int i = 0; i < 15; i++) {
            gval = iv_add(gval, iv_mul(Cu[a * 17 + i], G_COEFF[i]));
            gpval = iv_add(gpval, iv_mul(Cdu[a * 17 + i], G_COEFF[i]));
        }
        G_v[a] = gval; Gp_v[a] = gpval;
        L_v[a] = iv_add(iv_mul(iv_sub(one, iv_mul_int(r, 2)), gval), iv_mul(q, gpval));

        /* (1-u)^22 and (1-u)^23 via exact binary powering */
        iv_t omu = iv_sub(one, u);
        iv_t p2 = iv_sq(omu);
        iv_t p4 = iv_sq(p2);
        iv_t p8 = iv_sq(p4);
        iv_t p16 = iv_sq(p8);
        iv_t p22 = iv_mul(iv_mul(p16, p4), p2);
        iv_t p23 = iv_mul(p22, omu);
        iv_t lam = iv_sub(one, iv_mul(inv250, iv_mul(p23, iv_add(one, iv_mul_int(u, 23)))));
        iv_t lamp = iv_mul(c552_250, iv_mul(u, p22));
        lam_v[a] = lam;
        lamp_v[a] = lamp;
        if (lam_out) lam_out[a] = lam;

        for (int j = 0; j < 8; j++) {
            iv_t s0 = iv_int(0), s1 = iv_int(0);
            for (int i = 0; i < 17; i++) {
                s0 = iv_add(s0, iv_mul(Cu[a * 17 + i], Y_COEFF[i][j]));
                s1 = iv_add(s1, iv_mul(Cdu[a * 17 + i], Y_COEFF[i][j]));
            }
            Y_tmp[a * 8 + j] = s0;
            Yu_tmp[a * 8 + j] = s1;
        }
    }

    for (int a = 0; a < Nu; a++) {
        iv_t u = u_arr[a];
        iv_t r = r_v[a];
        iv_t omr = iv_sub(one, r);
        iv_t h = h_v[a];
        iv_t q = q_v[a];
        iv_t gval = G_v[a];
        iv_t g2 = iv_sq(gval);
        iv_t lval = L_v[a];
        iv_t lam = lam_v[a];
        iv_t lamp = lamp_v[a];
        iv_t two_m_3r = iv_sub(iv_int(2), iv_mul_int(r, 3));
        iv_t u_h_deriv = iv_mul_int(iv_sub(u, iv_mul_int(iv_mul(u, r), 2)), 2); /* 2u - 4u^3 */
        iv_t fac_E = E_out ? iv_div(iv_add(one, u), iv_sub(one, u)) : iv_int(0);

        for (int b = 0; b < Nw; b++) {
            iv_t w = w_arr[b];
            iv_t t = iv_sub(one, w);
            iv_t opw = iv_add(one, w);
            iv_t opw2 = iv_sq(opw);

            iv_t Y = iv_int(0), Yu = iv_int(0), Yw = iv_int(0);
            for (int j = 0; j < 8; j++) {
                Y = iv_add(Y, iv_mul(Y_tmp[a * 8 + j], Cw[b * 8 + j]));
                Yu = iv_add(Yu, iv_mul(Yu_tmp[a * 8 + j], Cw[b * 8 + j]));
                Yw = iv_add(Yw, iv_mul(Y_tmp[a * 8 + j], Cdw[b * 8 + j]));
            }
            iv_t p = iv_add(iv_add(iv_div2k(iv_mul(omr, opw2), 2), r), iv_mul(h, Y));
            iv_t pu = iv_add(
                iv_add(iv_sub(iv_mul_int(u, 2), iv_div2k(iv_mul(u, opw2), 1)), iv_mul(u_h_deriv, Y)),
                iv_mul(h, Yu)
            );
            iv_t pw = iv_add(iv_div2k(iv_mul(omr, opw), 1), iv_mul(h, Yw));
            iv_t B = iv_sub(p, iv_div2k(iv_mul(t, pw), 1));
            iv_t U = iv_add(
                iv_mul(lam, iv_add(iv_mul(two_m_3r, p), iv_div2k(iv_mul(q, pu), 2))),
                iv_div2k(iv_mul(iv_mul(q, p), lamp), 1)
            );
            iv_t lamB = iv_mul(lam, B);
            iv_t X = iv_add(iv_mul(iv_mul(gval, t), U), iv_mul(iv_mul(lval, w), lamB));
            iv_t K = iv_sub(
                iv_sub(iv_mul(g2, p), iv_sq(X)),
                iv_mul_int(iv_mul(iv_mul(h, w), iv_sq(lamB)), 4)
            );
            K_out[(size_t)a * Nw + b] = K;
            if (E_out) {
                E_out[(size_t)a * Nw + b] = iv_mul(K, fac_E);
            }
        }
    }

    free(Cu); free(Cdu); free(Cw); free(Cdw);
    free(G_v); free(Gp_v); free(L_v); free(lam_v); free(lamp_v);
    free(r_v); free(h_v); free(q_v); free(Y_tmp); free(Yu_tmp);
}

static iv_t alpha_coeff(int i, int N) {
    if (i == 0) return iv_int(1);
    if (2 * i <= N) return iv_int(2);
    /* y = 2i/N - 1; 2*(1-y)^4*(1 + 4y + 10y^2 + 20y^3) */
    iv_t y = iv_ratio((i128)(2 * i - N), (i128)N);
    iv_t omy = iv_sub(iv_int(1), y);
    iv_t omy4 = iv_sq(iv_sq(omy));
    iv_t y2 = iv_sq(y);
    iv_t y3 = iv_mul(y2, y);
    iv_t poly = iv_add(
        iv_add(iv_int(1), iv_mul_int(y, 4)),
        iv_add(iv_mul_int(y2, 10), iv_mul_int(y3, 20))
    );
    return iv_mul_int(iv_mul(omy4, poly), 2);
}

static void print_iv_dec(const char *label, iv_t x) {
    /* Print exact 15-digit outward decimal */
    i128 scale15 = (i128)1000000000000000LL;
    i128 vals[2] = {x.lo, x.hi};
    printf("%s", label);
    for (int side = 0; side < 2; side++) {
        i128 v = vals[side];
        int neg = (v < 0);
        u128 av = neg ? (u128)(-v) : (u128)v;
        /* (av * 10^15) / 2^60 */
        int round_up = (side == 1) ? (!neg) : neg;
        u128 scaled = umul_rshift60(av, (u128)scale15, round_up);
        uint64_t ip = (uint64_t)(scaled / (u128)scale15);
        uint64_t fp = (uint64_t)(scaled % (u128)scale15);
        printf("%s%s%llu.%015llu", (side == 0 ? " " : " "), (neg && (ip || fp) ? "-" : ""),
               (unsigned long long)ip, (unsigned long long)fp);
    }
    printf("\n");
}

/*
 * Run one complete H lower bound certification for (n, m, Z, Nu, Nw, corrupt_a00).
 */
static int run_cert(
    const char *tag, int n, int m, int64_t Z, int Nu, int Nw, int64_t corrupt_a00
) {
    /* Step 1: Compute A[i][j] via eq. (9) on 2n x 2m grid */
    int N2u = 2 * n, N2w = 2 * m;
    iv_t *u2 = (iv_t *)calloc((size_t)N2u, sizeof(iv_t));
    iv_t *w2 = (iv_t *)calloc((size_t)N2w, sizeof(iv_t));
    iv_t *K2 = (iv_t *)calloc((size_t)N2u * N2w, sizeof(iv_t));
    iv_t *E2 = (iv_t *)calloc((size_t)N2u * N2w, sizeof(iv_t));
    eval_grid_K_E(N2u, N2w, u2, w2, K2, E2, NULL);

    /* F[a][b] = E2[a][b]^(-1/4) */
    iv_t *F = (iv_t *)calloc((size_t)N2u * N2w, sizeof(iv_t));
    for (size_t idx = 0; idx < (size_t)N2u * N2w; idx++) {
        iv_t s4 = iv_sqrt(iv_sqrt(E2[idx]));
        F[idx] = iv_div(iv_int(1), s4);
    }

    iv_t *C2n = (iv_t *)calloc((size_t)N2u * n, sizeof(iv_t));
    iv_t *C2m = (iv_t *)calloc((size_t)N2w * m, sizeof(iv_t));
    build_cheb_nodes_and_T(N2u, n - 1, u2, C2n, NULL);
    build_cheb_nodes_and_T(N2w, m - 1, w2, C2m, NULL);

    /* T1[i][b] = sum_a C2n[a][i] * F[a][b] */
    iv_t *T1 = (iv_t *)calloc((size_t)n * N2w, sizeof(iv_t));
    for (int i = 0; i < n; i++) {
        for (int b = 0; b < N2w; b++) {
            iv_t acc = iv_int(0);
            for (int a = 0; a < N2u; a++) {
                acc = iv_add(acc, iv_mul(C2n[(size_t)a * n + i], F[(size_t)a * N2w + b]));
            }
            T1[(size_t)i * N2w + b] = acc;
        }
    }

    iv_t *au = (iv_t *)calloc((size_t)n, sizeof(iv_t));
    iv_t *aw = (iv_t *)calloc((size_t)m, sizeof(iv_t));
    for (int i = 0; i < n; i++) au[i] = alpha_coeff(i, n);
    for (int j = 0; j < m; j++) aw[j] = alpha_coeff(j, m);

    iv_t *A_iv = (iv_t *)calloc((size_t)n * m, sizeof(iv_t));
    iv_t scale_Z = iv_ratio((i128)Z, (i128)(4 * n * m));
    int unique_floors = 1;
    i128 half_s = ONE_S >> 1;
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < m; j++) {
            iv_t acc = iv_int(0);
            for (int b = 0; b < N2w; b++) {
                acc = iv_add(acc, iv_mul(T1[(size_t)i * N2w + b], C2m[(size_t)b * m + j]));
            }
            iv_t val = iv_mul(iv_mul(iv_mul(au[i], aw[j]), scale_Z), acc);
            i128 fl_lo = rshift_floor(val.lo + half_s, SHIFT);
            i128 fl_hi = rshift_floor(val.hi + half_s, SHIFT);
            if (fl_lo != fl_hi) unique_floors = 0;
            i128 aij = fl_lo;
            if (i == 0 && j == 0) aij += (i128)corrupt_a00;
            A_iv[(size_t)i * m + j] = iv_ratio(aij, (i128)Z);
        }
    }

    free(u2); free(w2); free(K2); free(E2); free(F);
    free(C2n); free(C2m); free(T1); free(au); free(aw);

    /* Step 2: Evaluate exact polynomial integral eq. (8) on Nu x Nw grid
     * using exact division-free cancellation:
     *   W(u)(1-w)(3 E P^2 - E^2 P^6)
     *     = u^6 (1+u)^2 lam(u) (1-w) * (3(1-u) K P^2 - (1+u) (K P^2)^2 P^2)
     */
    iv_t *u_arr = (iv_t *)calloc((size_t)Nu, sizeof(iv_t));
    iv_t *w_arr = (iv_t *)calloc((size_t)Nw, sizeof(iv_t));
    iv_t *K_grid = (iv_t *)calloc((size_t)Nu * Nw, sizeof(iv_t));
    iv_t *lam_u = (iv_t *)calloc((size_t)Nu, sizeof(iv_t));
    eval_grid_K_E(Nu, Nw, u_arr, w_arr, K_grid, NULL, lam_u);

    iv_t *Cu = (iv_t *)calloc((size_t)Nu * n, sizeof(iv_t));
    iv_t *Cw = (iv_t *)calloc((size_t)Nw * m, sizeof(iv_t));
    build_cheb_nodes_and_T(Nu, n - 1, u_arr, Cu, NULL);
    build_cheb_nodes_and_T(Nw, m - 1, w_arr, Cw, NULL);

    iv_t *wu = (iv_t *)calloc((size_t)Nu, sizeof(iv_t));
    iv_t *ww = (iv_t *)calloc((size_t)Nw, sizeof(iv_t));
    int wu_ok = build_weights_and_check(Nu, 1, wu);
    int ww_ok = build_weights_and_check(Nw, 2, ww);

    /* M[a][j] = sum_{i=0}^{n-1} Cu[a][i] * A[i][j] */
    iv_t *M = (iv_t *)calloc((size_t)Nu * m, sizeof(iv_t));
    for (int a = 0; a < Nu; a++) {
        for (int j = 0; j < m; j++) {
            iv_t acc = iv_int(0);
            for (int i = 0; i < n; i++) {
                acc = iv_add(acc, iv_mul(Cu[(size_t)a * n + i], A_iv[(size_t)i * m + j]));
            }
            M[(size_t)a * m + j] = acc;
        }
    }

    iv_t one = iv_int(1);
    iv_t total_int = iv_int(0);
    for (int a = 0; a < Nu; a++) {
        iv_t u = u_arr[a];
        iv_t u2_v = iv_sq(u);
        iv_t u6_v = iv_mul(iv_sq(u2_v), u2_v);
        iv_t opu = iv_add(one, u);
        iv_t omu = iv_sub(one, u);
        iv_t u_pref = iv_mul(iv_mul(iv_mul(u6_v, iv_sq(opu)), lam_u[a]), wu[a]);
        iv_t three_omu = iv_mul_int(omu, 3);

        iv_t row_acc = iv_int(0);
        for (int b = 0; b < Nw; b++) {
            iv_t Pval = iv_int(0);
            for (int j = 0; j < m; j++) {
                Pval = iv_add(Pval, iv_mul(M[(size_t)a * m + j], Cw[(size_t)b * m + j]));
            }
            iv_t P2 = iv_sq(Pval);
            iv_t Kval = K_grid[(size_t)a * Nw + b];
            iv_t KP2 = iv_mul(Kval, P2);
            iv_t term = iv_sub(
                iv_mul(three_omu, KP2),
                iv_mul(opu, iv_mul(iv_sq(KP2), P2))
            );
            iv_t w_fac = iv_mul(iv_sub(one, w_arr[b]), ww[b]);
            row_acc = iv_add(row_acc, iv_mul(w_fac, term));
        }
        total_int = iv_add(total_int, iv_mul(u_pref, row_acc));
    }

    iv_t H_iv = iv_mul(iv_mul_int(PI_IV, 8), total_int);
    printf("TAG %s n=%d m=%d Nu=%d Nw=%d unique_floors=%d wu_ok=%d ww_ok=%d\n",
           tag, n, m, Nu, Nw, unique_floors, wu_ok, ww_ok);
    print_iv_dec("H_IV", H_iv);
    /* Also print exact raw 60-bit integers for exact Python cross-multiplication */
    printf("H_RAW %lld %lld\n", (long long)H_iv.lo, (long long)H_iv.hi);

    free(A_iv); free(u_arr); free(w_arr); free(K_grid); free(lam_u);
    free(Cu); free(Cw); free(wu); free(ww); free(M);
    return (wu_ok && ww_ok) ? 0 : 1;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <coeffs.txt>\n", argv[0]);
        return 2;
    }
    init_pi();
    load_coeffs_from_file(argv[1]);

    int rc = 0;
    /* Route A: Full paper certificate (144, 88), Z=10^14, Nu=1132, Nw=556 */
    rc |= run_cert("ROUTE_A_144_88", 144, 88, 100000000000000LL, 1132, 556, 0);
    /* Route B: Independent smaller certificate (96, 56), Z=10^10, prime nodes Nu=853, Nw=373 */
    rc |= run_cert("ROUTE_B_96_56", 96, 56, 10000000000LL, 853, 373, 0);
    /* Red control RC5: Corrupt a_{0,0} of Route B by +10^9 (+0.1) */
    rc |= run_cert("RC5_CORRUPT_P", 96, 56, 10000000000LL, 853, 373, 1000000000LL);
    /* Red control RC6: Under-resolved (32, 20), Z=10^10, Nu=460, Nw=148 */
    rc |= run_cert("RC6_UNDER_32_20", 32, 20, 10000000000LL, 460, 148, 0);
    return rc;
}
