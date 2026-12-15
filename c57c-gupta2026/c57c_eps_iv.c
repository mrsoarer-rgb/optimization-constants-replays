/*
 * Zero-dependency ISO C99 rigorous interval Taylor integrator for C_57c [GuptaC57c2026]
 * Stage (C2): upper bounds for eps_j = int_0^1 |Im(tau(sigma) * sqrt(-V_j(sigma)))| d_sigma.
 *
 * Numerical stability & outward rounding discipline:
 *   - Evaluates X(t), X'(t), M_re(t) = (X(t)-b_j)/t, and L_re(t) = (X(t)-X(1))/(t-1)
 *     DIRECTLY in the well-conditioned real Bernstein basis via de Casteljau's algorithm
 *     on Taylor series (condition number O(1), avoiding deg-28 power-basis cancellation).
 *   - Compiled with -O2 -std=c99 -ffp-contract=off -Wall -Wextra -Werror.
 *   - Every IEEE-754 double scalar operation is materialized into a volatile double
 *     (preventing algebraic reassociation and FMA contraction) and widened outward by
 *     1 full ULP via nextafter(..., -INFINITY / +INFINITY), strictly enclosing the exact
 *     real value since IEEE-754 rounding error is <= 0.5 ULP for every finite operation.
 *   - All input rational Bernstein coefficients are supplied as exact Fraction-verified
 *     outward-rounded hex-float double intervals.
 *   - All bisection endpoints are exact dyadic rationals (exact in IEEE-754 binary64).
 */

#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#define MAX_ARCS 16
#define MAX_POLY 40
#define MAX_SER  12

typedef struct {
    double lo;
    double hi;
} iv_t;

typedef struct {
    iv_t re;
    iv_t im;
} civ_t;

static inline double rd_dn(double x) {
    return nextafter(x, -INFINITY);
}

static inline double rd_up(double x) {
    return nextafter(x, INFINITY);
}

static inline iv_t iv_check(iv_t x) {
    if (!isfinite(x.lo) || !isfinite(x.hi) || x.lo > x.hi) {
        fprintf(stderr, "FATAL: invalid interval [%g, %g]\n", x.lo, x.hi);
        exit(2);
    }
    return x;
}

static inline iv_t iv_exact(double v) {
    iv_t r = { v, v };
    return iv_check(r);
}

static inline iv_t iv_add(iv_t a, iv_t b) {
    volatile double l = a.lo + b.lo;
    volatile double h = a.hi + b.hi;
    iv_t r = { rd_dn(l), rd_up(h) };
    return iv_check(r);
}

static inline iv_t iv_sub(iv_t a, iv_t b) {
    volatile double l = a.lo - b.hi;
    volatile double h = a.hi - b.lo;
    iv_t r = { rd_dn(l), rd_up(h) };
    return iv_check(r);
}

static inline iv_t iv_neg(iv_t a) {
    iv_t r = { -a.hi, -a.lo };
    return r;
}

static inline iv_t iv_mul(iv_t a, iv_t b) {
    volatile double p1 = a.lo * b.lo;
    volatile double p2 = a.lo * b.hi;
    volatile double p3 = a.hi * b.lo;
    volatile double p4 = a.hi * b.hi;
    double mn = p1;
    if (p2 < mn) mn = p2;
    if (p3 < mn) mn = p3;
    if (p4 < mn) mn = p4;
    double mx = p1;
    if (p2 > mx) mx = p2;
    if (p3 > mx) mx = p3;
    if (p4 > mx) mx = p4;
    iv_t r = { rd_dn(mn), rd_up(mx) };
    return iv_check(r);
}

static inline iv_t iv_sqr(iv_t a) {
    if (a.lo >= 0.0) {
        volatile double l = a.lo * a.lo;
        volatile double h = a.hi * a.hi;
        double lo = (l == 0.0) ? 0.0 : rd_dn(l);
        if (lo < 0.0) lo = 0.0;
        iv_t r = { lo, rd_up(h) };
        return iv_check(r);
    }
    if (a.hi <= 0.0) {
        volatile double l = a.hi * a.hi;
        volatile double h = a.lo * a.lo;
        double lo = (l == 0.0) ? 0.0 : rd_dn(l);
        if (lo < 0.0) lo = 0.0;
        iv_t r = { lo, rd_up(h) };
        return iv_check(r);
    }
    volatile double p1 = a.lo * a.lo;
    volatile double p2 = a.hi * a.hi;
    double mx = (p1 > p2) ? p1 : p2;
    iv_t r = { 0.0, rd_up(mx) };
    return iv_check(r);
}

static inline int iv_div_safe(iv_t a, iv_t b, iv_t *out) {
    if (b.lo <= 0.0 && b.hi >= 0.0) return 0;
    volatile double q1 = a.lo / b.lo;
    volatile double q2 = a.lo / b.hi;
    volatile double q3 = a.hi / b.lo;
    volatile double q4 = a.hi / b.hi;
    double mn = q1;
    if (q2 < mn) mn = q2;
    if (q3 < mn) mn = q3;
    if (q4 < mn) mn = q4;
    double mx = q1;
    if (q2 > mx) mx = q2;
    if (q3 > mx) mx = q3;
    if (q4 > mx) mx = q4;
    iv_t r = { rd_dn(mn), rd_up(mx) };
    *out = iv_check(r);
    return 1;
}

static inline int iv_sqrt_safe(iv_t a, iv_t *out) {
    if (a.lo < 0.0) return 0;
    volatile double sl = sqrt(a.lo);
    volatile double sh = sqrt(a.hi);
    double lo = (sl == 0.0) ? 0.0 : rd_dn(sl);
    if (lo < 0.0) lo = 0.0;
    iv_t r = { lo, rd_up(sh) };
    *out = iv_check(r);
    return 1;
}

static inline double iv_abs_hi(iv_t a) {
    double x = fabs(a.lo);
    double y = fabs(a.hi);
    return (x > y) ? x : y;
}

static inline civ_t civ_zero(void) {
    civ_t z = { {0.0, 0.0}, {0.0, 0.0} };
    return z;
}

static inline civ_t civ_add(civ_t a, civ_t b) {
    civ_t r = { iv_add(a.re, b.re), iv_add(a.im, b.im) };
    return r;
}

static inline civ_t civ_sub(civ_t a, civ_t b) {
    civ_t r = { iv_sub(a.re, b.re), iv_sub(a.im, b.im) };
    return r;
}

static inline civ_t civ_mul(civ_t a, civ_t b) {
    civ_t r = {
        iv_sub(iv_mul(a.re, b.re), iv_mul(a.im, b.im)),
        iv_add(iv_mul(a.re, b.im), iv_mul(a.im, b.re))
    };
    return r;
}

static inline int civ_inv_safe(civ_t a, civ_t *out) {
    iv_t n2 = iv_add(iv_sqr(a.re), iv_sqr(a.im));
    if (n2.lo <= 0.0) return 0;
    iv_t re, im;
    if (!iv_div_safe(a.re, n2, &re)) return 0;
    if (!iv_div_safe(iv_neg(a.im), n2, &im)) return 0;
    out->re = re;
    out->im = im;
    return 1;
}

static inline int civ_sqrt_rhp_safe(civ_t w, civ_t *out) {
    if (w.re.lo <= 0.0) return 0;
    iv_t n2 = iv_add(iv_sqr(w.re), iv_sqr(w.im));
    iv_t r, re, two_re, im;
    if (!iv_sqrt_safe(n2, &r)) return 0;
    iv_t half_r_plus_u = iv_mul(iv_add(r, w.re), iv_exact(0.5));
    if (!iv_sqrt_safe(half_r_plus_u, &re)) return 0;
    if (re.lo <= 0.0) return 0;
    two_re = iv_mul(iv_exact(2.0), re);
    if (!iv_div_safe(w.im, two_re, &im)) return 0;
    out->re = re;
    out->im = im;
    return 1;
}

/* Real interval Taylor series of length n = K_deg + 1 */
static void rser_mul(const iv_t *a, const iv_t *b, iv_t *out, int n) {
    iv_t tmp[MAX_SER];
    for (int i = 0; i < n; i++) tmp[i] = iv_exact(0.0);
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n - i; j++) {
            tmp[i + j] = iv_add(tmp[i + j], iv_mul(a[i], b[j]));
        }
    }
    for (int i = 0; i < n; i++) out[i] = tmp[i];
}

/* Exact point de Casteljau split of Bernstein polynomial c[0..deg] on [0, 1] at u in [0, 1]:
 *   left[0..deg]  = Bernstein coeffs on [0, u]
 *   right[0..deg] = Bernstein coeffs on [u, 1]
 */
static void bernstein_split_point(const iv_t *c, int deg, iv_t u, iv_t *left, iv_t *right) {
    iv_t omu = iv_sub(iv_exact(1.0), u);
    iv_t tri[MAX_POLY];
    for (int k = 0; k <= deg; k++) tri[k] = c[k];
    if (left) left[0] = tri[0];
    if (right) right[deg] = tri[deg];
    for (int r = 1; r <= deg; r++) {
        for (int k = 0; k <= deg - r; k++) {
            tri[k] = iv_add(iv_mul(omu, tri[k]), iv_mul(u, tri[k + 1]));
        }
        if (left) left[r] = tri[0];
        if (right) right[deg - r] = tri[deg - r];
    }
}

/* Compute f^(r)(t)/r! for r = 0..n-1 enclosed on t in [t_lo, t_hi] (or at point t_lo == t_hi),
 * then compose with delta(v) = -2*sig*v - v^2 (delta(0) = 0!) to get Taylor series of f(tau(sig+v)).
 * Uses 2 exact point de Casteljau splits + exact Bernstein convex hull -> ZERO wrapping & O(1) cond!
 */
static void rser_eval_bernstein_composed(
    const iv_t *c, int deg, double t_lo_d, double t_hi_d, iv_t sig_iv, iv_t *out, int n
) {
    /* 1. Compute exact Bernstein coefficients of f^(r)/r! on [0, 1] for r = 0..n-1,
     *    restrict each to [t_lo, t_hi] by exact point splits, and take Bernstein convex hull [min, max]!
     *    Wait: even simpler & exact:
     *    If d_r(t) = f^(r)(t)/r!, its Bernstein coeffs on [0, 1] are:
     *      c^{(0)}_k = c_k (deg d)
     *      c^{(r)}_k = (d - r + 1)/r * (c^{(r-1)}_{k+1} - c^{(r-1)}_k) (deg d - r)
     *    Restricting c^{(r)} to [t_lo, t_hi] via 2 exact point splits gives exact convex-hull enclosure
     *    of f^(r)(t)/r! on [t_lo, t_hi] with ZERO interval wrapping!
     */
    iv_t deriv_b[MAX_POLY];
    for (int k = 0; k <= deg; k++) deriv_b[k] = c[k];

    iv_t ftaylor[MAX_SER];
    for (int r = 0; r < MAX_SER; r++) ftaylor[r] = iv_exact(0.0);
    for (int r = 0; r < n; r++) {
        int d_cur = deg - r;
        if (d_cur < 0) {
            ftaylor[r] = iv_exact(0.0);
        } else if (t_lo_d == t_hi_d) {
            /* Point evaluation via exact point de Casteljau */
            iv_t right[MAX_POLY];
            bernstein_split_point(deriv_b, d_cur, iv_exact(t_lo_d), NULL, right);
            ftaylor[r] = right[0];
        } else {
            /* Restrict to [t_lo, t_hi] via 2 exact point splits -> exact convex hull */
            iv_t sub[MAX_POLY];
            if (t_lo_d > 0.0) {
                iv_t right[MAX_POLY];
                bernstein_split_point(deriv_b, d_cur, iv_exact(t_lo_d), NULL, right);
                if (t_hi_d < 1.0) {
                    iv_t u_s = iv_exact(0.0);
                    if (!iv_div_safe(iv_sub(iv_exact(t_hi_d), iv_exact(t_lo_d)),
                                     iv_sub(iv_exact(1.0), iv_exact(t_lo_d)), &u_s)) exit(6);
                    if (u_s.lo < 0.0) u_s.lo = 0.0;
                    if (u_s.hi > 1.0) u_s.hi = 1.0;
                    bernstein_split_point(right, d_cur, u_s, sub, NULL);
                } else {
                    for (int k = 0; k <= d_cur; k++) sub[k] = right[k];
                }
            } else {
                if (t_hi_d < 1.0) {
                    bernstein_split_point(deriv_b, d_cur, iv_exact(t_hi_d), sub, NULL);
                } else {
                    for (int k = 0; k <= d_cur; k++) sub[k] = deriv_b[k];
                }
            }
            double mn = sub[0].lo, mx = sub[0].hi;
            for (int k = 1; k <= d_cur; k++) {
                if (sub[k].lo < mn) mn = sub[k].lo;
                if (sub[k].hi > mx) mx = sub[k].hi;
            }
            ftaylor[r] = iv_check((iv_t){ mn, mx });
        }
        /* Advance deriv_b to (r+1)-th Taylor coeff: c^{(r+1)}_k = (d_cur / (r+1)) * (c^{(r)}_{k+1} - c^{(r)}_k) */
        if (r + 1 < n && d_cur > 0) {
            iv_t scale = iv_exact(0.0);
            if (!iv_div_safe(iv_exact((double)d_cur), iv_exact((double)(r + 1)), &scale)) exit(6);
            for (int k = 0; k < d_cur; k++) {
                deriv_b[k] = iv_mul(scale, iv_sub(deriv_b[k + 1], deriv_b[k]));
            }
        }
    }

    /* 2. Compose sum_{r=0}^{n-1} ftaylor[r] * delta(v)^r mod v^n, where delta(v) = -2*sig*v - v^2 */
    iv_t delta[MAX_SER];
    for (int i = 0; i < n; i++) delta[i] = iv_exact(0.0);
    if (n > 1) delta[1] = iv_mul(iv_exact(-2.0), sig_iv);
    if (n > 2) delta[2] = iv_exact(-1.0);

    for (int i = 0; i < n; i++) out[i] = iv_exact(0.0);
    out[0] = ftaylor[n - 1];
    for (int r = n - 2; r >= 0; r--) {
        rser_mul(out, delta, out, n);
        out[0] = iv_add(out[0], ftaylor[r]);
    }
}

/* Complex interval truncated Taylor series of length n = K_deg + 1 */
static void cser_mul(const civ_t *a, const civ_t *b, civ_t *out, int n) {
    civ_t tmp[MAX_SER];
    for (int i = 0; i < n; i++) tmp[i] = civ_zero();
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n - i; j++) {
            tmp[i + j] = civ_add(tmp[i + j], civ_mul(a[i], b[j]));
        }
    }
    for (int i = 0; i < n; i++) out[i] = tmp[i];
}

static int cser_inv(const civ_t *a, civ_t *out, int n) {
    civ_t inv0;
    if (!civ_inv_safe(a[0], &inv0)) return 0;
    civ_t tmp[MAX_SER];
    tmp[0] = inv0;
    for (int k = 1; k < n; k++) {
        civ_t acc = civ_zero();
        for (int j = 1; j <= k; j++) {
            acc = civ_add(acc, civ_mul(a[j], tmp[k - j]));
        }
        civ_t neg_acc = { iv_neg(acc.re), iv_neg(acc.im) };
        tmp[k] = civ_mul(neg_acc, inv0);
    }
    for (int i = 0; i < n; i++) out[i] = tmp[i];
    return 1;
}

static int cser_sqrt_rhp(const civ_t *a, civ_t *out, int n) {
    civ_t s0, two_s0, inv2s0;
    if (!civ_sqrt_rhp_safe(a[0], &s0)) return 0;
    two_s0.re = iv_mul(iv_exact(2.0), s0.re);
    two_s0.im = iv_mul(iv_exact(2.0), s0.im);
    if (!civ_inv_safe(two_s0, &inv2s0)) return 0;
    civ_t tmp[MAX_SER];
    tmp[0] = s0;
    for (int k = 1; k < n; k++) {
        civ_t acc = civ_zero();
        for (int j = 1; j < k; j++) {
            acc = civ_add(acc, civ_mul(tmp[j], tmp[k - j]));
        }
        tmp[k] = civ_mul(civ_sub(a[k], acc), inv2s0);
    }
    for (int i = 0; i < n; i++) out[i] = tmp[i];
    return 1;
}

typedef struct {
    civ_t base;
    civ_t tip;
    civ_t tip_conj;
    iv_t y;
    int deg_X, deg_Xp, deg_M, deg_L;
    iv_t X_bern[MAX_POLY];
    iv_t Xp_bern[MAX_POLY];
    iv_t M_bern[MAX_POLY];
    iv_t L_bern[MAX_POLY];
} arc_t;

static arc_t g_arcs[MAX_ARCS];
static int g_n_arcs = 0;
static int g_K_deg = 6;

static int eval_psi_bernstein(int j, iv_t sig_iv, civ_t *out) {
    int n = g_K_deg + 1;
    const arc_t *aj = &g_arcs[j];
    iv_t t_ser[MAX_SER];
    for (int i = 0; i < n; i++) t_ser[i] = iv_exact(0.0);
    /* tau(sig + v) = (1 - sig^2) - 2*sig*v - v^2 */
    t_ser[0] = iv_sub(iv_exact(1.0), iv_sqr(sig_iv));
    t_ser[1] = iv_mul(iv_exact(-2.0), sig_iv);
    if (n > 2) t_ser[2] = iv_exact(-1.0);

    iv_t t_lo_iv = { t_ser[0].lo < 0.0 ? 0.0 : t_ser[0].lo, t_ser[0].hi > 1.0 ? 1.0 : t_ser[0].hi };
    iv_t xr[MAX_SER], xpr[MAX_SER], mr[MAX_SER], lr[MAX_SER];
    rser_eval_bernstein_composed(aj->X_bern, aj->deg_X, t_lo_iv.lo, t_lo_iv.hi, sig_iv, xr, n);
    rser_eval_bernstein_composed(aj->Xp_bern, aj->deg_Xp, t_lo_iv.lo, t_lo_iv.hi, sig_iv, xpr, n);
    rser_eval_bernstein_composed(aj->M_bern, aj->deg_M, t_lo_iv.lo, t_lo_iv.hi, sig_iv, mr, n);
    rser_eval_bernstein_composed(aj->L_bern, aj->deg_L, t_lo_iv.lo, t_lo_iv.hi, sig_iv, lr, n);

    /* Lift to complex series:
     *   z(t)  = X(t) + i * y * t
     *   z'(t) = X'(t) + i * y
     *   M(t)  = (X(t)-b_j)/t + i * y
     *   L(t)  = (X(t)-X(1))/(t-1) + i * y
     */
    civ_t zs[MAX_SER], zps[MAX_SER], Ms[MAX_SER], Ls[MAX_SER], tau_c[MAX_SER];
    for (int i = 0; i < n; i++) {
        zs[i].re = xr[i];
        zs[i].im = iv_mul(aj->y, t_ser[i]);
        zps[i].re = xpr[i];
        zps[i].im = (i == 0) ? aj->y : iv_exact(0.0);
        Ms[i].re = mr[i];
        Ms[i].im = (i == 0) ? aj->y : iv_exact(0.0);
        Ls[i].re = lr[i];
        Ls[i].im = (i == 0) ? aj->y : iv_exact(0.0);
        tau_c[i].re = t_ser[i];
        tau_c[i].im = iv_exact(0.0);
    }

    civ_t Pt[MAX_SER], tmp[MAX_SER];
    for (int i = 0; i < n; i++) Pt[i] = civ_zero();
    Pt[0].re = iv_exact(1.0);
    for (int k = 0; k < g_n_arcs; k++) {
        if (k == j) continue;
        for (int i = 0; i < n; i++) tmp[i] = zs[i];
        tmp[0] = civ_sub(tmp[0], g_arcs[k].base);
        cser_mul(Pt, tmp, Pt, n);
    }

    civ_t core[MAX_SER], num[MAX_SER];
    cser_mul(Ms, Pt, core, n);
    cser_mul(core, zps, core, n);
    cser_mul(core, core, num, n);
    for (int i = 0; i < n; i++) {
        num[i].re = iv_mul(iv_exact(4.0), num[i].re);
        num[i].im = iv_mul(iv_exact(4.0), num[i].im);
    }

    civ_t den[MAX_SER];
    for (int i = 0; i < n; i++) tmp[i] = zs[i];
    tmp[0].re = iv_sub(tmp[0].re, iv_exact(1.0));
    cser_mul(zs, tmp, den, n);
    cser_mul(den, Ls, den, n);
    for (int i = 0; i < n; i++) tmp[i] = zs[i];
    tmp[0] = civ_sub(tmp[0], aj->tip_conj);
    cser_mul(den, tmp, den, n);
    for (int k = 0; k < g_n_arcs; k++) {
        if (k == j) continue;
        for (int i = 0; i < n; i++) tmp[i] = zs[i];
        tmp[0] = civ_sub(tmp[0], g_arcs[k].tip);
        cser_mul(den, tmp, den, n);
        for (int i = 0; i < n; i++) tmp[i] = zs[i];
        tmp[0] = civ_sub(tmp[0], g_arcs[k].tip_conj);
        cser_mul(den, tmp, den, n);
    }

    civ_t inv_den[MAX_SER], neg_V[MAX_SER], sq[MAX_SER];
    if (!cser_inv(den, inv_den, n)) return 0;
    cser_mul(num, inv_den, neg_V, n);
    if (!cser_sqrt_rhp(neg_V, sq, n)) return 0;

    cser_mul(tau_c, sq, out, n);
    return 1;
}

static int g_cells = 0;
static int g_max_depth = 0;

static iv_t integrate_cell(int j, double s_lo_d, double s_hi_d, double tol_rem, int depth) {
    double s_mid_d = 0.5 * (s_lo_d + s_hi_d);
    double h_d = 0.5 * (s_hi_d - s_lo_d);
    iv_t s_mid = iv_exact(s_mid_d);
    iv_t s_box = { s_lo_d, s_hi_d };
    iv_t h = iv_exact(h_d);

    civ_t g_mid[MAX_SER], g_box[MAX_SER];
    int ok_m = eval_psi_bernstein(j, s_mid, g_mid);
    int ok_b = ok_m ? eval_psi_bernstein(j, s_box, g_box) : 0;
    if (!ok_b) {
        if (depth >= 16) {
            fprintf(stderr, "FATAL: sqrt/inv failed at max depth on arc %d [%g, %g]\n", j, s_lo_d, s_hi_d);
            exit(3);
        }
        iv_t L = integrate_cell(j, s_lo_d, s_mid_d, 0.5 * tol_rem, depth + 1);
        iv_t R = integrate_cell(j, s_mid_d, s_hi_d, 0.5 * tol_rem, depth + 1);
        return iv_add(L, R);
    }

    iv_t h_pow = h;
    for (int k = 1; k <= g_K_deg; k++) h_pow = iv_mul(h_pow, h);
    iv_t rem_fac = iv_exact(0.0);
    if (!iv_div_safe(iv_mul(iv_exact(2.0), h_pow), iv_exact((double)(g_K_deg + 1)), &rem_fac)) exit(6);
    iv_t rem_im = { 0.0, iv_abs_hi(g_box[g_K_deg].im) };
    iv_t rem_term = iv_mul(rem_im, rem_fac);

    if (rem_term.hi > tol_rem && depth < 16) {
        iv_t L = integrate_cell(j, s_lo_d, s_mid_d, 0.5 * tol_rem, depth + 1);
        iv_t R = integrate_cell(j, s_mid_d, s_hi_d, 0.5 * tol_rem, depth + 1);
        return iv_add(L, R);
    }

    g_cells++;
    if (depth > g_max_depth) g_max_depth = depth;

    iv_t acc = iv_exact(0.0);
    iv_t hp = h;
    for (int k = 0; k < g_K_deg; k++) {
        iv_t fac = iv_exact(0.0);
        if (!iv_div_safe(iv_mul(iv_exact(2.0), hp), iv_exact((double)(k + 1)), &fac)) exit(6);
        iv_t im_abs = { 0.0, iv_abs_hi(g_mid[k].im) };
        acc = iv_add(acc, iv_mul(im_abs, fac));
        hp = iv_mul(hp, h);
    }
    return iv_add(acc, rem_term);
}

static void read_rpoly(iv_t *poly, int *deg_out) {
    int deg = 0;
    if (scanf("%d", &deg) != 1 || deg < 0 || deg >= MAX_POLY) {
        fprintf(stderr, "FATAL: bad poly deg\n");
        exit(4);
    }
    *deg_out = deg;
    for (int i = 0; i <= deg; i++) {
        if (scanf("%lf %lf", &poly[i].lo, &poly[i].hi) != 2) {
            fprintf(stderr, "FATAL: bad rpoly coeff\n");
            exit(4);
        }
        iv_check(poly[i]);
    }
}

int main(void) {
    int M_init = 128;
    double tol_arc = 1e-13;
    if (scanf("%d %d %d %lf", &g_n_arcs, &g_K_deg, &M_init, &tol_arc) != 4) {
        fprintf(stderr, "FATAL: bad header\n");
        return 1;
    }
    if (g_n_arcs <= 0 || g_n_arcs > MAX_ARCS || g_K_deg < 2 || g_K_deg >= MAX_SER) {
        fprintf(stderr, "FATAL: out of bounds params\n");
        return 1;
    }
    if (M_init <= 0 || (M_init & (M_init - 1)) != 0) {
        fprintf(stderr, "FATAL: M_init must be power of 2\n");
        return 1;
    }

    for (int j = 0; j < g_n_arcs; j++) {
        arc_t *a = &g_arcs[j];
        double br_l, br_h, tr_l, tr_h, ti_l, ti_h;
        if (scanf("%lf %lf %lf %lf %lf %lf", &br_l, &br_h, &tr_l, &tr_h, &ti_l, &ti_h) != 6) {
            fprintf(stderr, "FATAL: bad arc endpoints\n");
            return 1;
        }
        a->base.re = iv_check((iv_t){ br_l, br_h });
        a->base.im = iv_exact(0.0);
        a->tip.re = iv_check((iv_t){ tr_l, tr_h });
        a->tip.im = iv_check((iv_t){ ti_l, ti_h });
        a->y = a->tip.im;
        a->tip_conj.re = a->tip.re;
        a->tip_conj.im = iv_neg(a->tip.im);
        read_rpoly(a->X_bern, &a->deg_X);
        read_rpoly(a->Xp_bern, &a->deg_Xp);
        read_rpoly(a->M_bern, &a->deg_M);
        read_rpoly(a->L_bern, &a->deg_L);
    }

    double sample_s[3] = { 0.125, 0.5, 0.875 };
    iv_t total_eps = iv_exact(0.0);

    for (int j = 0; j < g_n_arcs; j++) {
        g_cells = 0;
        g_max_depth = 0;
        iv_t arc_eps = iv_exact(0.0);
        double inv_M = 1.0 / (double)M_init;
        double tol_cell = tol_arc * inv_M;
        for (int m = 0; m < M_init; m++) {
            double s_lo = (double)m * inv_M;
            double s_hi = (double)(m + 1) * inv_M;
            iv_t cell = integrate_cell(j, s_lo, s_hi, tol_cell, 0);
            arc_eps = iv_add(arc_eps, cell);
        }
        total_eps = iv_add(total_eps, arc_eps);
        printf("ARC %d %a %d %d\n", j, arc_eps.hi, g_cells, g_max_depth);

        for (int si = 0; si < 3; si++) {
            double sd = sample_s[si];
            civ_t g_pt[MAX_SER];
            if (!eval_psi_bernstein(j, iv_exact(sd), g_pt)) {
                fprintf(stderr, "FATAL: sample eval failed\n");
                return 5;
            }
            printf("SAMPLE %d %a %a %a %a %a\n",
                   j, sd, g_pt[0].re.lo, g_pt[0].re.hi, g_pt[0].im.lo, g_pt[0].im.hi);
        }
    }

    iv_t two_sum = iv_mul(iv_exact(2.0), total_eps);
    printf("TOTAL %a\n", two_sum.hi);
    return 0;
}
