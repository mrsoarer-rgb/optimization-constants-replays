/*
 * Clean-room zero-float Q60 outward-rounded interval engine (C99)
 * for independent verification of Brun's constant upper bound (C_81a).
 *
 * Strictly integer-only (__int128 / uint64_t / int64_t); zero floating-point
 * types, zero floating-point literals, zero <math.h> usage.
 * Scale: S = 2^60 (~1.1529215e18). Every interval [lo, hi] rigorously
 * encloses the exact real value x in [lo / 2^60, hi / 2^60].
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

#define Q_SHIFT 60
#define Q_ONE   (((i128)1) << Q_SHIFT)
#define Q_MASK  ((((u128)1) << Q_SHIFT) - 1U)

typedef struct {
    i128 lo;
    i128 hi;
} iv_t;

static void die_msg(const char *msg) {
    fprintf(stderr, "FATAL_ENGINE_ERROR: %s\n", msg);
    exit(2);
}

static iv_t iv_from_i64(int64_t v) {
    iv_t r;
    r.lo = ((i128)v) << Q_SHIFT;
    r.hi = r.lo;
    return r;
}

static iv_t iv_add(iv_t a, iv_t b) {
    iv_t r;
    r.lo = a.lo + b.lo;
    r.hi = a.hi + b.hi;
    return r;
}

static iv_t iv_sub(iv_t a, iv_t b) {
    iv_t r;
    r.lo = a.lo - b.hi;
    r.hi = a.hi - b.lo;
    return r;
}

static iv_t iv_neg(iv_t a) {
    iv_t r;
    r.lo = -a.hi;
    r.hi = -a.lo;
    return r;
}

/* Exact floor(a*b / 2^60) and ceil(a*b / 2^60) via 60-bit limb split. */
static void mul_q60_bounds(i128 a, i128 b, i128 *out_lo, i128 *out_hi) {
    int neg = 0;
    u128 ua, ub;
    if (a == 0 || b == 0) {
        *out_lo = 0;
        *out_hi = 0;
        return;
    }
    if (a < 0) { neg ^= 1; ua = (u128)(-a); } else { ua = (u128)a; }
    if (b < 0) { neg ^= 1; ub = (u128)(-b); } else { ub = (u128)b; }

    u128 a1 = ua >> Q_SHIFT;
    u128 a0 = ua & Q_MASK;
    u128 b1 = ub >> Q_SHIFT;
    u128 b0 = ub & Q_MASK;

    if (a1 >= ((u128)1 << 33) || b1 >= ((u128)1 << 33)) {
        die_msg("mul_q60_bounds magnitude overflow");
    }

    u128 p00 = a0 * b0;
    u128 p10 = a1 * b0;
    u128 p01 = a0 * b1;
    u128 p11 = a1 * b1;

    u128 q = (p11 << Q_SHIFT) + p10 + p01 + (p00 >> Q_SHIFT);
    u128 rem = p00 & Q_MASK;

    if (q >= ((u128)1 << 124)) {
        die_msg("mul_q60_bounds result overflow");
    }

    if (!neg) {
        *out_lo = (i128)q;
        *out_hi = (i128)(q + (rem != 0 ? 1U : 0U));
    } else {
        *out_lo = -(i128)(q + (rem != 0 ? 1U : 0U));
        *out_hi = -(i128)q;
    }
}

static iv_t iv_mul(iv_t a, iv_t b) {
    i128 l0, h0, l1, h1, l2, h2, l3, h3;
    mul_q60_bounds(a.lo, b.lo, &l0, &h0);
    mul_q60_bounds(a.lo, b.hi, &l1, &h1);
    mul_q60_bounds(a.hi, b.lo, &l2, &h2);
    mul_q60_bounds(a.hi, b.hi, &l3, &h3);
    i128 lo = l0;
    if (l1 < lo) lo = l1;
    if (l2 < lo) lo = l2;
    if (l3 < lo) lo = l3;
    i128 hi = h0;
    if (h1 > hi) hi = h1;
    if (h2 > hi) hi = h2;
    if (h3 > hi) hi = h3;
    iv_t r;
    r.lo = lo;
    r.hi = hi;
    return r;
}

/* Exact floor((a * 2^60) / b) and ceil((a * 2^60) / b) for b > 0. */
static void div_q60_pos_bounds(i128 a, u128 ub, i128 *out_lo, i128 *out_hi) {
    if (ub == 0) die_msg("div_q60_pos_bounds divide by zero");
    if (ub >= ((u128)1 << 96)) die_msg("div_q60_pos_bounds divisor too large");
    int neg = 0;
    u128 ua;
    if (a == 0) { *out_lo = 0; *out_hi = 0; return; }
    if (a < 0) { neg = 1; ua = (u128)(-a); } else { ua = (u128)a; }

    u128 q0 = ua / ub;
    u128 r0 = ua % ub;
    u128 t1 = r0 << 30;
    u128 q1 = t1 / ub;
    u128 r1 = t1 % ub;
    u128 t2 = r1 << 30;
    u128 q2 = t2 / ub;
    u128 r2 = t2 % ub;

    if (q0 >= ((u128)1 << 64)) die_msg("div_q60_pos_bounds quotient overflow");
    u128 q = (q0 << Q_SHIFT) + (q1 << 30) + q2;

    if (!neg) {
        *out_lo = (i128)q;
        *out_hi = (i128)(q + (r2 != 0 ? 1U : 0U));
    } else {
        *out_lo = -(i128)(q + (r2 != 0 ? 1U : 0U));
        *out_hi = -(i128)q;
    }
}

/* Exact rational num / den as Q60 interval (den > 0). */
static iv_t iv_rat(i128 num, u128 den) {
    iv_t r;
    div_q60_pos_bounds(num, den, &r.lo, &r.hi);
    return r;
}

/* Divide interval a by interval b where 0 not in b. */
static iv_t iv_div(iv_t a, iv_t b) {
    if (b.lo <= 0 && b.hi >= 0) die_msg("iv_div across zero");
    if (b.hi < 0) {
        return iv_div(iv_neg(a), iv_neg(b));
    }
    /* Now 0 < b.lo <= b.hi */
    i128 l0, h0, l1, h1, l2, h2, l3, h3;
    div_q60_pos_bounds(a.lo, (u128)b.lo, &l0, &h0);
    div_q60_pos_bounds(a.lo, (u128)b.hi, &l1, &h1);
    div_q60_pos_bounds(a.hi, (u128)b.lo, &l2, &h2);
    div_q60_pos_bounds(a.hi, (u128)b.hi, &l3, &h3);
    i128 lo = l0;
    if (l1 < lo) lo = l1;
    if (l2 < lo) lo = l2;
    if (l3 < lo) lo = l3;
    i128 hi = h0;
    if (h1 > hi) hi = h1;
    if (h2 > hi) hi = h2;
    if (h3 > hi) hi = h3;
    iv_t r;
    r.lo = lo;
    r.hi = hi;
    return r;
}

/* Divide interval a by positive integer d (exact outward rounding). */
static iv_t iv_div_u64(iv_t a, uint64_t d) {
    if (d == 0) die_msg("iv_div_u64 zero");
    iv_t r;
    u128 ud = (u128)d;
    if (a.lo >= 0) {
        r.lo = (i128)((u128)a.lo / ud);
    } else {
        u128 ua = (u128)(-a.lo);
        u128 q = ua / ud;
        u128 rem = ua % ud;
        r.lo = -(i128)(q + (rem != 0 ? 1U : 0U));
    }
    if (a.hi >= 0) {
        u128 ua = (u128)a.hi;
        u128 q = ua / ud;
        u128 rem = ua % ud;
        r.hi = (i128)(q + (rem != 0 ? 1U : 0U));
    } else {
        r.hi = -(i128)((u128)(-a.hi) / ud);
    }
    return r;
}

/* Exact sqrt of non-negative Q60 interval via integer isqrt of x * 2^60. */
static u128 isqrt_u128(u128 n) {
    if (n == 0) return 0;
    u128 x = ((u128)1) << 64;
    /* Tighten initial guess */
    int bits = 0;
    u128 tmp = n;
    while (tmp > 0) { tmp >>= 1; bits++; }
    x = ((u128)1) << ((bits + 1) / 2);
    for (;;) {
        u128 nx = (x + n / x) >> 1;
        if (nx >= x) break;
        x = nx;
    }
    while ((x + 1) * (x + 1) <= n) x++;
    while (x * x > n) x--;
    return x;
}

static iv_t iv_sqrt_pos(iv_t a) {
    if (a.lo < 0) die_msg("iv_sqrt_pos negative");
    /* Use Newton on Q60 intervals for general a up to 2^64 */
    if (a.hi == 0) { iv_t z = {0, 0}; return z; }
    /* Scale by 2^(2k) so a is in [1/4, 1) * 2^60, then isqrt(val << 60) fits in u128! */
    iv_t r;
    for (int side = 0; side < 2; side++) {
        u128 v = (u128)(side == 0 ? a.lo : a.hi);
        if (v == 0) {
            if (side == 0) r.lo = 0; else r.hi = 0;
            continue;
        }
        int k = 0;
        while (v >= ((u128)1 << 66)) { v >>= 2; k++; }
        /* Note: shifting right by 2k drops bits; for upper bound add 1 if any bit dropped! */
        u128 orig = (u128)(side == 0 ? a.lo : a.hi);
        u128 scaled = orig >> (2 * k);
        if (side == 1 && (scaled << (2 * k)) < orig) scaled++;
        u128 target = scaled << Q_SHIFT;
        u128 sq = isqrt_u128(target);
        if (side == 0) {
            r.lo = (i128)(sq << k);
        } else {
            if (sq * sq < target) sq++;
            r.hi = (i128)(sq << k);
        }
    }
    return r;
}

/* Global certified Q60 constants computed from scratch on init */
static iv_t C_PI;
static iv_t C_LN2;

/* Machin formula: pi = 16*atan(1/5) - 4*atan(1/239) via strictly alternating series */
static iv_t iv_atan_inv(uint64_t m) {
    iv_t acc = {0, 0};
    iv_t term = iv_rat(1, (u128)m);
    uint64_t m2 = m * m;
    for (uint64_t k = 0; k < 60; k++) {
        iv_t contrib = iv_div_u64(term, 2 * k + 1);
        if ((k & 1U) == 0) {
            acc = iv_add(acc, contrib);
        } else {
            acc = iv_sub(acc, contrib);
        }
        if (contrib.hi <= 1) {
            /* Strictly alternating tail enclosed in [0, next] or [-next, 0] */
            iv_t next_t = iv_div_u64(term, m2);
            iv_t rem = iv_div_u64(next_t, 2 * k + 3);
            if ((k & 1U) == 0) {
                acc.lo -= rem.hi;
            } else {
                acc.hi += rem.hi;
            }
            break;
        }
        term = iv_div_u64(term, m2);
    }
    return acc;
}

/* 2 * atanh(num / den) for 0 <= num < den, den > 0, via positive series with geometric tail */
static iv_t iv_2atanh_rat(uint64_t num, uint64_t den) {
    if (num == 0) { iv_t z = {0, 0}; return z; }
    iv_t x = iv_rat((i128)num, (u128)den);
    iv_t x2 = iv_mul(x, x);
    iv_t acc = {0, 0};
    iv_t p = x;
    for (uint64_t k = 0; k < 80; k++) {
        iv_t term = iv_div_u64(p, 2 * k + 1);
        acc = iv_add(acc, term);
        if (term.hi <= 1) {
            /* Tail <= term * x^2 / (1 - x^2) */
            iv_t one = iv_from_i64(1);
            iv_t tail = iv_div(iv_mul(term, x2), iv_sub(one, x2));
            acc.hi += tail.hi;
            break;
        }
        p = iv_mul(p, x2);
    }
    iv_t two = iv_from_i64(2);
    return iv_mul(two, acc);
}

/* 2 * atanh(z) for Q60 interval z with |z| <= 1/2 */
static iv_t iv_2atanh_iv(iv_t z) {
    iv_t z2 = iv_mul(z, z);
    iv_t acc = {0, 0};
    iv_t p = z;
    for (uint64_t k = 0; k < 60; k++) {
        iv_t term = iv_div_u64(p, 2 * k + 1);
        acc = iv_add(acc, term);
        i128 mag = term.hi > -term.lo ? term.hi : -term.lo;
        if (mag <= 1) {
            /* Tail magnitude <= mag * |z|^2 / (1 - |z|^2) <= mag */
            acc.lo -= 2;
            acc.hi += 2;
            break;
        }
        p = iv_mul(p, z2);
    }
    iv_t two = iv_from_i64(2);
    return iv_mul(two, acc);
}

static void init_constants(void) {
    iv_t a5 = iv_atan_inv(5);
    iv_t a239 = iv_atan_inv(239);
    C_PI = iv_sub(iv_mul(iv_from_i64(16), a5), iv_mul(iv_from_i64(4), a239));
    C_LN2 = iv_2atanh_rat(1, 3);
}

/* ln(n) for positive integer n >= 1 */
static iv_t iv_ln_u64(uint64_t n) {
    if (n == 0) die_msg("iv_ln_u64 zero");
    if (n == 1) { iv_t z = {0, 0}; return z; }
    int e = 0;
    uint64_t t = n;
    while (t >= 2) { t >>= 1; e++; }
    /* Scale n into [2/3, 4/3] by choosing e so 2^e is closest power of 2 to n */
    u128 p2 = ((u128)1) << e;
    if (3 * (u128)n > 4 * p2) {
        e++;
        p2 <<= 1;
    }
    /* Now n / 2^e in [2/3, 4/3], so z = (n - 2^e)/(n + 2^e) has |z| <= 1/5 */
    i128 num = (i128)n - (i128)p2;
    u128 den = (u128)n + p2;
    iv_t z = iv_rat(num, den);
    iv_t lnr = iv_2atanh_iv(z);
    return iv_add(iv_mul(iv_from_i64(e), C_LN2), lnr);
}

/* ln(x) for positive Q60 interval x > 0 */
static iv_t iv_ln_iv(iv_t x) {
    if (x.lo <= 0) die_msg("iv_ln_iv non-positive");
    /* Monotone: evaluate at endpoints lo and hi */
    iv_t out;
    for (int side = 0; side < 2; side++) {
        u128 v = (u128)(side == 0 ? x.lo : x.hi);
        int e = 0;
        /* Find integer e such that 2^(60+e) is closest to v */
        int bits = 0;
        u128 tmp = v;
        while (tmp > 0) { tmp >>= 1; bits++; }
        e = (bits - 1) - Q_SHIFT;
        /* Compare 3*v with 4 * 2^(60+e) */
        if (e >= 0) {
            u128 p2 = ((u128)Q_ONE) << e;
            if (3 * v > 4 * p2) { e++; p2 <<= 1; }
            iv_t z = iv_rat((i128)v - (i128)p2, v + p2);
            iv_t res = iv_add(iv_mul(iv_from_i64(e), C_LN2), iv_2atanh_iv(z));
            if (side == 0) out.lo = res.lo; else out.hi = res.hi;
        } else {
            u128 p2 = ((u128)Q_ONE) >> (-e);
            if (p2 == 0) die_msg("iv_ln_iv underflow");
            if (3 * v > 4 * p2) { e++; p2 <<= 1; }
            iv_t z = iv_rat((i128)v - (i128)p2, v + p2);
            iv_t res = iv_add(iv_mul(iv_from_i64(e), C_LN2), iv_2atanh_iv(z));
            if (side == 0) out.lo = res.lo; else out.hi = res.hi;
        }
    }
    return out;
}

/* -ln(1 - 1/m) = ln(m / (m - 1)) = 2 * atanh(1 / (2m - 1)) for integer m >= 2 */
static iv_t iv_neg_ln_1m_inv(uint64_t m) {
    return iv_2atanh_rat(1, 2 * m - 1);
}

/* ln(1 + x) for Q60 interval x >= 0 (uses 2*atanh(x/(2+x))) */
static iv_t iv_ln1p_pos(iv_t x) {
    if (x.lo < 0) die_msg("iv_ln1p_pos negative");
    iv_t two = iv_from_i64(2);
    /* Monotone in x: evaluate endpoints */
    iv_t z_lo = iv_div((iv_t){x.lo, x.lo}, iv_add(two, (iv_t){x.lo, x.lo}));
    iv_t z_hi = iv_div((iv_t){x.hi, x.hi}, iv_add(two, (iv_t){x.hi, x.hi}));
    iv_t r_lo = iv_2atanh_iv(z_lo);
    iv_t r_hi = iv_2atanh_iv(z_hi);
    iv_t out = {r_lo.lo, r_hi.hi};
    return out;
}

/* Exact 5th root of positive integer p >= 2 in Q60 via Newton on x^5 = p */
static iv_t iv_p_pow_fifths(uint64_t p, int k_fifths) {
    /* Compute r = p^(1/5) in Q60, verified rigorously by r_lo^5 <= p <= r_hi^5 */
    /* Binary search for floor(p^(1/5) * 2^60) using exact integer powers is huge;
       instead compute exp((1/5)*ln(p))? Better: binary search on Q60 via iv_mul! */
    iv_t lo_b = iv_from_i64(1);
    iv_t hi_b = iv_from_i64(64); /* since p <= 10^6 < 16^5 = 1048576 < 64^5 */
    i128 L = lo_b.lo;
    i128 R = hi_b.hi;
    i128 target = ((i128)p) << Q_SHIFT;
    while (R - L > 2) {
        i128 M = L + ((R - L) >> 1);
        iv_t mv = {M, M};
        iv_t m2 = iv_mul(mv, mv);
        iv_t m4 = iv_mul(m2, m2);
        iv_t m5 = iv_mul(m4, mv);
        if (m5.hi <= target) {
            L = M;
        } else if (m5.lo >= target) {
            R = M;
        } else {
            break;
        }
    }
    /* Expand slightly until rigorously m5(L).hi <= target and m5(R).lo >= target */
    while (1) {
        iv_t lv = {L, L};
        iv_t l2 = iv_mul(lv, lv);
        iv_t l5 = iv_mul(iv_mul(l2, l2), lv);
        if (l5.hi <= target) break;
        L--;
    }
    while (1) {
        iv_t rv = {R, R};
        iv_t r2 = iv_mul(rv, rv);
        iv_t r5 = iv_mul(iv_mul(r2, r2), rv);
        if (r5.lo >= target) break;
        R++;
    }
    iv_t r = {L, R};
    iv_t res = iv_from_i64(1);
    for (int i = 0; i < k_fifths; i++) res = iv_mul(res, r);
    return res;
}

/* sin(theta) and cos(theta) for |theta| <= pi/4 + eps via strictly alternating Taylor */
static iv_t iv_sin_small(iv_t th) {
    iv_t th2 = iv_mul(th, th);
    iv_t acc = th;
    iv_t term = th;
    for (uint64_t k = 1; k <= 12; k++) {
        term = iv_div_u64(iv_mul(term, th2), (2 * k) * (2 * k + 1));
        if ((k & 1U) == 1) acc = iv_sub(acc, term);
        else acc = iv_add(acc, term);
    }
    /* Remainder <= |th|^27 / 27! < (0.8)^27 / 1e28 < 10^-30 << 2^-60 */
    acc.lo -= 2;
    acc.hi += 2;
    return acc;
}

static iv_t iv_cos_small(iv_t th) {
    iv_t th2 = iv_mul(th, th);
    iv_t acc = iv_from_i64(1);
    iv_t term = iv_from_i64(1);
    for (uint64_t k = 1; k <= 12; k++) {
        term = iv_div_u64(iv_mul(term, th2), (2 * k - 1) * (2 * k));
        if ((k & 1U) == 1) acc = iv_sub(acc, term);
        else acc = iv_add(acc, term);
    }
    acc.lo -= 2;
    acc.hi += 2;
    return acc;
}

/* sinc(v) = sin(pi * v) / (pi * v) for |v| <= 1/4 via strictly alternating Taylor */
static iv_t iv_sinc_small(iv_t v) {
    iv_t pv = iv_mul(C_PI, v);
    iv_t pv2 = iv_mul(pv, pv);
    iv_t acc = iv_from_i64(1);
    iv_t term = iv_from_i64(1);
    for (uint64_t k = 1; k <= 12; k++) {
        term = iv_div_u64(iv_mul(term, pv2), (2 * k) * (2 * k + 1));
        if ((k & 1U) == 1) acc = iv_sub(acc, term);
        else acc = iv_add(acc, term);
    }
    acc.lo -= 2;
    acc.hi += 2;
    return acc;
}

/* Exact sin(pi * u) for exact rational u = num / den (den > 0) using exact integer reduction */
static iv_t iv_sin_pi_rat(i128 num, u128 den) {
    /* Reduce num mod (2 * den) to r in [0, 2*den) */
    u128 two_den = 2 * den;
    int sign = 1;
    u128 rem;
    if (num >= 0) {
        rem = (u128)num % two_den;
    } else {
        u128 mag = (u128)(-num) % two_den;
        rem = (mag == 0) ? 0 : (two_den - mag);
    }
    /* Now sin(pi * rem / den) with rem in [0, 2*den) */
    if (rem >= den) {
        rem -= den;
        sign = -sign;
    }
    /* Now rem in [0, den), fold around den/2: sin(pi*(1 - t)) = sin(pi*t) */
    if (2 * rem > den) {
        rem = den - rem;
    }
    /* Now rem/den in [0, 1/2]. If rem/den <= 1/4, use sin(pi*r); else cos(pi*(1/2 - r)) */
    iv_t res;
    if (4 * rem <= den) {
        iv_t r = iv_rat((i128)rem, den);
        res = iv_sin_small(iv_mul(C_PI, r));
    } else {
        /* 1/2 - rem/den = (den - 2*rem) / (2*den) in [0, 1/4] */
        i128 dnum = (i128)den - 2 * (i128)rem;
        iv_t r = iv_rat(dnum, 2 * den);
        res = iv_cos_small(iv_mul(C_PI, r));
    }
    return (sign < 0) ? iv_neg(res) : res;
}

/* Evaluate majorant f_k(x) at exact rational x = x_num / x_den (x >= 0) */
static iv_t eval_majorant_rat(const int64_t *nums, int m_deg, int64_t c_den,
                              i128 x_num, u128 x_den) {
    /* 2*x = (2 * x_num) / x_den */
    i128 two_x_num = 2 * x_num;
    /* Precompute s_over_pi = sin(2*pi*x) / pi = sin(pi * (2x)) / pi */
    iv_t s_pi = iv_div(iv_sin_pi_rat(two_x_num, x_den), C_PI);

    /* j = 0 term: 2 * a0 * sinc(2x) */
    iv_t a0 = iv_rat((i128)nums[0], (u128)c_den);
    iv_t t0;
    if (4 * two_x_num <= (i128)x_den) {
        iv_t v0 = iv_rat(two_x_num, x_den);
        t0 = iv_mul(iv_from_i64(2), iv_mul(a0, iv_sinc_small(v0)));
    } else {
        /* 2 * a0 * sin(2*pi*x) / (2*pi*x) = a0 * (sin(2*pi*x)/pi) / x */
        iv_t xv = iv_rat(x_num, x_den);
        t0 = iv_div(iv_mul(a0, s_pi), xv);
    }

    iv_t total = t0;
    for (int j = 1; j <= m_deg; j++) {
        iv_t aj = iv_rat((i128)nums[j], (u128)c_den);
        i128 j_scaled = (i128)j * (i128)x_den;
        i128 d_minus = two_x_num - j_scaled;
        i128 d_plus  = two_x_num + j_scaled;

        /* sinc(2x - j) */
        iv_t s1;
        i128 abs_dm = d_minus < 0 ? -d_minus : d_minus;
        if (4 * abs_dm <= (i128)x_den) {
            iv_t vm = iv_rat(d_minus, x_den);
            s1 = iv_sinc_small(vm);
        } else {
            iv_t vm = iv_rat(d_minus, x_den);
            iv_t signed_s = ((j & 1) == 0) ? s_pi : iv_neg(s_pi);
            s1 = iv_div(signed_s, vm);
        }

        /* sinc(2x + j): 2x + j >= 1 > 1/4 always */
        iv_t vp = iv_rat(d_plus, x_den);
        iv_t signed_s = ((j & 1) == 0) ? s_pi : iv_neg(s_pi);
        iv_t s2 = iv_div(signed_s, vp);

        total = iv_add(total, iv_mul(aj, iv_add(s1, s2)));
    }
    return total;
}

/* Print signed __int128 in decimal */
static void print_i128(i128 v) {
    if (v == 0) { putchar('0'); return; }
    if (v < 0) { putchar('-'); v = -v; }
    char buf[64];
    int n = 0;
    u128 u = (u128)v;
    while (u > 0) {
        buf[n++] = (char)('0' + (int)(u % 10U));
        u /= 10U;
    }
    for (int i = n - 1; i >= 0; i--) putchar(buf[i]);
}

static void print_iv_pair(const char *tag, iv_t v) {
    printf("%s ", tag);
    print_i128(v.lo);
    putchar(' ');
    print_i128(v.hi);
    putchar('\n');
}

/* Sieve primes up to N */
static uint32_t *sieve_primes(uint32_t N, size_t *out_count) {
    uint8_t *is_comp = (uint8_t *)calloc((size_t)N + 1U, 1);
    if (!is_comp) die_msg("sieve OOM");
    for (uint32_t i = 2; (uint64_t)i * i <= N; i++) {
        if (!is_comp[i]) {
            for (uint32_t j = i * i; j <= N; j += i) is_comp[j] = 1;
        }
    }
    size_t cnt = 0;
    for (uint32_t i = 2; i <= N; i++) if (!is_comp[i]) cnt++;
    uint32_t *pr = (uint32_t *)malloc(cnt * sizeof(uint32_t));
    if (!pr) die_msg("primes OOM");
    size_t k = 0;
    for (uint32_t i = 2; i <= N; i++) if (!is_comp[i]) pr[k++] = i;
    free(is_comp);
    *out_count = cnt;
    return pr;
}

/* Mode 1: Stage 1 prime sums up to P (default 1000000) */
static int run_stage1(uint32_t P) {
    size_t npr = 0;
    uint32_t *pr = sieve_primes(P, &npr);

    /* log(C_prod) = log(2) + sum_{3<=p<=P} log(1 - 1/(p-1)^2) */
    iv_t log_C = C_LN2;
    iv_t Lp = {0, 0};
    iv_t Lpp = {0, 0};
    iv_t logH = {0, 0};

    /* p = 2, 3 terms for Lp, Lpp */
    iv_t ln2 = C_LN2;
    iv_t ln3 = iv_ln_u64(3);
    /* Lp: 2*ln(2)/(2-1) + 2*ln(3)/(3-1) */
    Lp = iv_add(iv_mul(iv_from_i64(2), ln2), ln3);
    /* Lpp: -2*2*ln(2)^2/1 - 2*3*ln(3)^2/4 */
    iv_t ln2_sq = iv_mul(ln2, ln2);
    iv_t ln3_sq = iv_mul(ln3, ln3);
    Lpp = iv_sub(iv_neg(iv_mul(iv_from_i64(4), ln2_sq)),
                 iv_div_u64(iv_mul(iv_from_i64(6), ln3_sq), 4));

    /* H6 p=2, 3 factors */
    iv_t two25 = iv_p_pow_fifths(2, 2);
    iv_t two45 = iv_mul(two25, two25);
    iv_t f2 = iv_add(iv_from_i64(1), iv_add(two25, iv_div_u64(two45, 4)));
    iv_t thr25 = iv_p_pow_fifths(3, 2);
    iv_t thr45 = iv_mul(thr25, thr25);
    iv_t f3 = iv_add(iv_from_i64(1),
                     iv_add(iv_div_u64(iv_mul(iv_from_i64(2), thr25), 3),
                            iv_div_u64(thr45, 9)));
    logH = iv_add(iv_ln_iv(f2), iv_ln_iv(f3));

    /* Also compute sum_{p<=P} (-ln(1 - 1/p) - 1/p) for Meissel-Mertens cross-check */
    iv_t mm_sum = {0, 0};

    for (size_t idx = 0; idx < npr; idx++) {
        uint64_t p = pr[idx];
        /* Meissel-Mertens prime term: -ln(1 - 1/p) - 1/p */
        iv_t nl1p = iv_neg_ln_1m_inv(p);
        iv_t invp = iv_rat(1, (u128)p);
        mm_sum = iv_add(mm_sum, iv_sub(nl1p, invp));

        if (p == 2) continue;

        /* Twin prime factor: ln(1 - 1/(p-1)^2) = -(-ln(1 - 1/(p-1)^2)) */
        uint64_t pm1 = p - 1;
        uint64_t pm1_sq = pm1 * pm1;
        log_C = iv_sub(log_C, iv_neg_ln_1m_inv(pm1_sq));

        if (p == 3) continue;

        iv_t lnp = iv_ln_u64(p);
        iv_t lnp2 = iv_mul(lnp, lnp);

        /* u_p'(0) = 2 * ln(p) / (p * (p - 1)) */
        iv_t up = iv_div_u64(iv_div_u64(iv_mul(iv_from_i64(2), lnp), p), p - 1);
        Lp = iv_add(Lp, up);

        /* u_p''(0) = -2*(4p^2 - 5p + 2)*ln(p)^2 / (p^2 * (p-1)^2)
         * Write (4p^2 - 5p + 2)/(p*(p-1)) = 4 - (p-2)/(p*(p-1)) to stay small! */
        iv_t num_r = iv_sub(iv_from_i64(4),
                            iv_div_u64(iv_div_u64(iv_from_i64((int64_t)(p - 2)), p), p - 1));
        iv_t upp = iv_div_u64(iv_div_u64(iv_mul(iv_from_i64(2), iv_mul(num_r, lnp2)), p), p - 1);
        Lpp = iv_sub(Lpp, upp);

        /* H6 term t_H(p) = (4 p^(2/5))/(p(p-2)) + ((3p+2) p^(4/5))/(p^2(p-2)) + (2 p^(6/5))/(p^2(p-2)) */
        iv_t p25 = iv_p_pow_fifths(p, 2);
        iv_t p45 = iv_mul(p25, p25);
        iv_t p65 = iv_mul(p45, p25);
        iv_t t1 = iv_div_u64(iv_div_u64(iv_mul(iv_from_i64(4), p25), p), p - 2);
        /* (3p+2)/p = 3 + 2/p */
        iv_t c2 = iv_add(iv_from_i64(3), iv_rat(2, (u128)p));
        iv_t t2 = iv_div_u64(iv_div_u64(iv_mul(c2, p45), p), p - 2);
        iv_t t3 = iv_div_u64(iv_div_u64(iv_div_u64(iv_mul(iv_from_i64(2), p65), p), p), p - 2);
        iv_t tH = iv_add(t1, iv_add(t2, t3));
        logH = iv_add(logH, iv_ln1p_pos(tH));
    }

    printf("STAGE1_OK %u %zu\n", P, npr);
    print_iv_pair("LOG_C", log_C);
    print_iv_pair("LP", Lp);
    print_iv_pair("LPP", Lpp);
    print_iv_pair("LOG_H", logH);
    print_iv_pair("MM_SUM", mm_sum);
    free(pr);
    return 0;
}

/* Mode 2: Stage 2 verify majorants from stdin.
 * Input format:
 *   N_MAJ
 *   For each majorant:
 *     idx lam_num lam_den deg c_den n_iv M_num M_den
 *     a_0 a_1 ... a_deg
 */
static int run_stage2(void) {
    int n_maj = 0;
    if (scanf("%d", &n_maj) != 1 || n_maj <= 0) die_msg("bad n_maj");

    uint64_t total_intervals = 0;
    uint64_t total_bisections = 0;
    i128 global_min_lb = ((i128)10) << Q_SHIFT;
    int worst_idx = -1;

    /* Precompute 4 * pi^2 */
    iv_t four_pi2 = iv_mul(iv_from_i64(4), iv_mul(C_PI, C_PI));

    for (int k = 0; k < n_maj; k++) {
        int idx, deg;
        int64_t lam_num, lam_den, c_den, n_iv, M_num, M_den;
        if (scanf("%d %lld %lld %d %lld %lld %lld %lld",
                  &idx, (long long *)&lam_num, (long long *)&lam_den, &deg,
                  (long long *)&c_den, (long long *)&n_iv,
                  (long long *)&M_num, (long long *)&M_den) != 8) {
            die_msg("bad majorant header");
        }
        if (deg < 0 || deg > 512 || n_iv <= 0 || lam_den <= 0 || c_den <= 0 || M_den <= 0) {
            die_msg("invalid majorant params");
        }
        int64_t nums[513];
        for (int j = 0; j <= deg; j++) {
            long long tmp;
            if (scanf("%lld", &tmp) != 1) die_msg("bad coeff");
            nums[j] = (int64_t)tmp;
        }

        /* B2 = 4 * pi^2 * sqrt(2 * M / 5) */
        iv_t M_iv = iv_rat((i128)M_num, (u128)M_den);
        iv_t two_M_5 = iv_div_u64(iv_mul(iv_from_i64(2), M_iv), 5);
        iv_t B2 = iv_mul(four_pi2, iv_sqrt_pos(two_M_5));

        /* Adaptive stack on dyadic subdivisions of uniform grid [i, i+1] * lam / n_iv.
         * Point represented by exact rational (p_num * lam_num) / (p_den * lam_den). */
        u128 base_den = (u128)lam_den * (u128)n_iv;
        iv_t prev_val = eval_majorant_rat(nums, deg, c_den, 0, base_den);
        i128 maj_min_lb = ((i128)10) << Q_SHIFT;
        uint64_t maj_iv = 0;

        for (int64_t i = 0; i < n_iv; i++) {
            iv_t next_val = eval_majorant_rat(nums, deg, c_den,
                                              (i128)(i + 1) * (i128)lam_num, base_den);

            /* Stack-based adaptive bisection if linear-secant bound <= 1 */
            typedef struct {
                int64_t a_p;   /* x_a = a_p * lam_num / (base_den << depth) */
                int depth;
                iv_t fa;
                iv_t fb;
            } seg_t;
            seg_t stack[64];
            int sp = 0;
            stack[sp].a_p = i;
            stack[sp].depth = 0;
            stack[sp].fa = prev_val;
            stack[sp].fb = next_val;
            sp++;

            while (sp > 0) {
                seg_t cur = stack[--sp];
                /* h = lam_num / (base_den << cur.depth) */
                u128 d_cur = base_den << cur.depth;
                iv_t h = iv_rat((i128)lam_num, d_cur);
                iv_t h2 = iv_mul(h, h);
                iv_t pen = iv_div_u64(iv_mul(B2, h2), 8);
                i128 end_min = cur.fa.lo < cur.fb.lo ? cur.fa.lo : cur.fb.lo;
                i128 lb = end_min - pen.hi;
                if (lb > Q_ONE) {
                    maj_iv++;
                    if (lb < maj_min_lb) maj_min_lb = lb;
                } else {
                    if (cur.depth >= 14) {
                        printf("STAGE2_FAIL idx=%d seg=%lld depth=%d lb=",
                               idx, (long long)cur.a_p, cur.depth);
                        print_i128(lb);
                        putchar('\n');
                        return 1;
                    }
                    total_bisections++;
                    int nd = cur.depth + 1;
                    int64_t mid_p = 2 * cur.a_p + 1;
                    u128 d_new = base_den << nd;
                    iv_t fmid = eval_majorant_rat(nums, deg, c_den,
                                                  (i128)mid_p * (i128)lam_num, d_new);
                    if (sp + 2 > 64) die_msg("bisection stack overflow");
                    stack[sp].a_p = mid_p;
                    stack[sp].depth = nd;
                    stack[sp].fa = fmid;
                    stack[sp].fb = cur.fb;
                    sp++;
                    stack[sp].a_p = 2 * cur.a_p;
                    stack[sp].depth = nd;
                    stack[sp].fa = cur.fa;
                    stack[sp].fb = fmid;
                    sp++;
                }
            }
            prev_val = next_val;
        }

        total_intervals += maj_iv;
        if (maj_min_lb < global_min_lb) {
            global_min_lb = maj_min_lb;
            worst_idx = idx;
        }
    }

    printf("STAGE2_OK %d %llu %llu %d ", n_maj,
           (unsigned long long)total_intervals,
           (unsigned long long)total_bisections, worst_idx);
    print_i128(global_min_lb);
    putchar('\n');
    return 0;
}

/* Mode 3: Stage 4 all-pairs continuum eps(Q) over odd primes <= W (default 2000000).
 * Stdin:
 *   W N_SETS
 *   For each set:
 *     u0 n_extra
 *     ex_0 ex_1 ... ex_{n_extra-1}
 */
static int run_stage4(void) {
    uint32_t W = 0;
    int n_sets = 0;
    if (scanf("%u %d", &W, &n_sets) != 2 || W < 100 || n_sets <= 0) {
        die_msg("bad stage4 header");
    }
    size_t npr = 0;
    uint32_t *pr = sieve_primes(W, &npr);
    size_t n_odd = npr - 1; /* skip p=2 */

    /* Precompute a_p = -ln(1 - 1/(p-1)), lnp = ln(p), llnp = ln(ln(p)), diff_s */
    iv_t *ap_arr = (iv_t *)malloc(n_odd * sizeof(iv_t));
    iv_t *lnp_arr = (iv_t *)malloc(n_odd * sizeof(iv_t));
    iv_t *llnp_arr = (iv_t *)malloc(n_odd * sizeof(iv_t));
    if (!ap_arr || !lnp_arr || !llnp_arr) die_msg("stage4 OOM");

    iv_t diff_s = {0, 0};
    iv_t mm_W_sum = {0, 0};
    /* Include p=2 in mm_W_sum: -ln(1-1/2) - 1/2 = ln(2) - 1/2 */
    mm_W_sum = iv_sub(C_LN2, iv_rat(1, 2));

    for (size_t i = 0; i < n_odd; i++) {
        uint64_t p = pr[i + 1];
        ap_arr[i] = iv_neg_ln_1m_inv(p - 1);
        lnp_arr[i] = iv_ln_u64(p);
        llnp_arr[i] = iv_ln_iv(lnp_arr[i]);
        iv_t invp = iv_rat(1, (u128)p);
        diff_s = iv_add(diff_s, iv_sub(ap_arr[i], invp));
        mm_W_sum = iv_add(mm_W_sum, iv_sub(iv_neg_ln_1m_inv(p), invp));
    }
    iv_t llnW = iv_ln_iv(iv_ln_u64(W));

    printf("STAGE4_HDR %u %zu\n", W, n_odd);
    print_iv_pair("DIFF_S", diff_s);
    print_iv_pair("MM_W_SUM", mm_W_sum);

    uint8_t *ex_mark = (uint8_t *)calloc((size_t)W + 1U, 1);
    if (!ex_mark) die_msg("ex_mark OOM");

    for (int s = 0; s < n_sets; s++) {
        uint32_t u0 = 0;
        int n_ex = 0;
        if (scanf("%u %d", &u0, &n_ex) != 2) die_msg("bad qset");
        uint32_t *ex_list = NULL;
        if (n_ex > 0) {
            ex_list = (uint32_t *)malloc((size_t)n_ex * sizeof(uint32_t));
            for (int j = 0; j < n_ex; j++) {
                if (scanf("%u", &ex_list[j]) != 1) die_msg("bad ex prime");
                if (ex_list[j] <= W) ex_mark[ex_list[j]] = 1;
            }
        }

        iv_t S_bef = {0, 0};
        iv_t rem_s = {0, 0};
        iv_t logQ = {0, 0};
        iv_t S_ret = {0, 0};

        iv_t lln_u0 = iv_ln_iv(iv_ln_u64(u0));
        i128 min_F_lo = -lln_u0.hi; /* rigorous lower bound on min_{u in (1, t]} F_Q(u) */
        i128 max_g_hi = 0;          /* rigorous upper bound on max_{u<w<=W} (F_Q(w) - F_Q(u)) */

        for (size_t i = 0; i < n_odd; i++) {
            uint32_t p = pr[i + 1];
            if (p < u0) {
                S_bef = iv_add(S_bef, ap_arr[i]);
                logQ = iv_add(logQ, lnp_arr[i]);
            } else {
                /* F_Q(p-) = S_ret - ln(ln(p)) */
                i128 F_minus_lo = S_ret.lo - llnp_arr[i].hi;
                if (F_minus_lo < min_F_lo) min_F_lo = F_minus_lo;

                if (ex_mark[p]) {
                    rem_s = iv_add(rem_s, ap_arr[i]);
                    logQ = iv_add(logQ, lnp_arr[i]);
                } else {
                    S_ret = iv_add(S_ret, ap_arr[i]);
                    i128 F_plus_hi = S_ret.hi - llnp_arr[i].lo;
                    i128 diff_hi = F_plus_hi - min_F_lo;
                    if (diff_hi > max_g_hi) max_g_hi = diff_hi;
                }
            }
        }
        /* Endpoint W */
        i128 F_W_lo = S_ret.lo - llnW.hi;
        if (F_W_lo < min_F_lo) min_F_lo = F_W_lo;

        printf("QSET %d ", s);
        print_i128(S_bef.lo); putchar(' '); print_i128(S_bef.hi); putchar(' ');
        print_i128(rem_s.lo); putchar(' '); print_i128(rem_s.hi); putchar(' ');
        print_i128(logQ.lo);  putchar(' '); print_i128(logQ.hi);  putchar(' ');
        print_i128(min_F_lo); putchar(' '); print_i128(max_g_hi); putchar('\n');

        if (ex_list) {
            for (int j = 0; j < n_ex; j++) {
                if (ex_list[j] <= W) ex_mark[ex_list[j]] = 0;
            }
            free(ex_list);
        }
    }

    free(ex_mark);
    free(ap_arr);
    free(lnp_arr);
    free(llnp_arr);
    free(pr);
    return 0;
}

int main(int argc, char **argv) {
    init_constants();
    if (argc < 2) die_msg("usage: engine <stage1|stage2|stage4|spot>");
    if (strcmp(argv[1], "stage1") == 0) {
        uint32_t P = (argc >= 3) ? (uint32_t)strtoul(argv[2], NULL, 10) : 1000000U;
        return run_stage1(P);
    } else if (strcmp(argv[1], "stage2") == 0) {
        return run_stage2();
    } else if (strcmp(argv[1], "stage4") == 0) {
        return run_stage4();
    } else if (strcmp(argv[1], "spot") == 0) {
        /* Spot-check single majorant evaluation at x_num/x_den for cross-check with Python 320-bit IV */
        int deg = 0;
        long long c_den = 0, x_num = 0, x_den = 0;
        if (scanf("%d %lld %lld %lld", &deg, &c_den, &x_num, &x_den) != 4) die_msg("bad spot");
        int64_t nums[513];
        for (int j = 0; j <= deg; j++) {
            long long t;
            if (scanf("%lld", &t) != 1) die_msg("bad spot coeff");
            nums[j] = (int64_t)t;
        }
        iv_t v = eval_majorant_rat(nums, deg, (int64_t)c_den, (i128)x_num, (u128)x_den);
        print_iv_pair("SPOT", v);
        return 0;
    }
    die_msg("unknown mode");
    return 2;
}
