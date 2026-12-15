/* Clean-room zero-float ISO C99 128-bit fixed-point (scale 2^116) point-by-point
 * degree verifier for C_68a (Korenblum's constant c_2 >= 0.52755, [Wik2026b]).
 *
 * ZERO floating-point types or operations anywhere.
 * Every multiplication, division, and power is strictly outwardly rounded in 2^116 fixed-point
 * (34.9 decimal digits on [0, 4096)), with exact binary-exponentiation re-anchoring every 4096 steps.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;

#define SCALE_BITS 116
#define REANCHOR_STEP 4096
#define MAX_ATOMS 64

static inline u128 scale_one(void) {
    return ((u128)1) << SCALE_BITS;
}

static int parse_hex_u128(const char *s, u128 *out) {
    u128 v = 0;
    if (!s || !*s) return -1;
    if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) s += 2;
    while (*s) {
        char c = *s++;
        uint64_t d;
        if (c >= '0' && c <= '9') d = (uint64_t)(c - '0');
        else if (c >= 'a' && c <= 'f') d = (uint64_t)(c - 'a' + 10);
        else if (c >= 'A' && c <= 'F') d = (uint64_t)(c - 'A' + 10);
        else return -1;
        v = (v << 4) | (u128)d;
    }
    *out = v;
    return 0;
}

static void print_hex_u128(u128 v) {
    uint64_t hi = (uint64_t)(v >> 64);
    uint64_t lo = (uint64_t)v;
    printf("0x%016llx%016llx", (unsigned long long)hi, (unsigned long long)lo);
}

/* Exact 256-bit product (a * b) >> 116 with floor (round_up=0) or ceil (round_up=1). */
static inline u128 mul_shr116(u128 a, u128 b, int round_up) {
    uint64_t a0 = (uint64_t)a;
    uint64_t a1 = (uint64_t)(a >> 64);
    uint64_t b0 = (uint64_t)b;
    uint64_t b1 = (uint64_t)(b >> 64);

    u128 p00 = (u128)a0 * (u128)b0;
    u128 p01 = (u128)a0 * (u128)b1;
    u128 p10 = (u128)a1 * (u128)b0;
    u128 p11 = (u128)a1 * (u128)b1;

    uint64_t w0 = (uint64_t)p00;
    u128 t1 = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    uint64_t w1 = (uint64_t)t1;
    u128 t2 = (t1 >> 64) + (p01 >> 64) + (p10 >> 64) + (uint64_t)p11;
    uint64_t w2 = (uint64_t)t2;
    u128 t3 = (t2 >> 64) + (p11 >> 64);
    uint64_t w3 = (uint64_t)t3;

    if ((t3 >> 64) != 0 || (w3 >> 52) != 0) {
        fprintf(stderr, "FATAL: u128 fixed-point overflow in mul_shr116\n");
        exit(2);
    }

    uint64_t res_lo = (w1 >> 52) | (w2 << 12);
    uint64_t res_hi = (w2 >> 52) | (w3 << 12);
    u128 res = ((u128)res_hi << 64) | (u128)res_lo;

    if (round_up) {
        uint64_t mask52 = ((uint64_t)1 << 52) - 1;
        if (w0 != 0 || (w1 & mask52) != 0) {
            if (res == ~(u128)0) {
                fprintf(stderr, "FATAL: u128 overflow on ceil\n");
                exit(2);
            }
            res += 1;
        }
    }
    return res;
}

static inline u128 mul_dn(u128 a, u128 b) { return mul_shr116(a, b, 0); }
static inline u128 mul_up(u128 a, u128 b) { return mul_shr116(a, b, 1); }

static inline u128 div_u64_dn(u128 a, uint64_t d) { return a / (u128)d; }
static inline u128 div_u64_up(u128 a, uint64_t d) {
    u128 q = a / (u128)d;
    if ((a % (u128)d) != 0) q += 1;
    return q;
}

static u128 pow_u128(u128 base, uint64_t exp, int round_up) {
    u128 res = scale_one();
    u128 b = base;
    uint64_t e = exp;
    while (e > 0) {
        if (e & 1ULL) res = mul_shr116(res, b, round_up);
        e >>= 1;
        if (e > 0) b = mul_shr116(b, b, round_up);
    }
    return res;
}

/* Ratio floor(num * 10^15 / den) using integer scaling for sharp minimum relative margin tracking. */
static uint64_t rel_margin_e15(u128 num, u128 den) {
    if (den == 0) return 0;
    u128 scale = 1000000000000000ULL;
    u128 n = num, d = den;
    while (n > (~(u128)0) / scale) {
        n >>= 1;
        d >>= 1;
        if (d == 0) return 0;
    }
    u128 q = (n * scale) / d;
    return (q > (u128)UINT64_MAX) ? UINT64_MAX : (uint64_t)q;
}

int main(void) {
    /* Self-test mul_shr116 exactness */
    u128 one = scale_one();
    if (mul_dn(one, one) != one || mul_up(one, one) != one) {
        fprintf(stderr, "FATAL: mul_shr116 unit self-test failed\n");
        return 2;
    }
    if (mul_dn((u128)3, (u128)5) != 0 || mul_up((u128)3, (u128)5) != 1) {
        fprintf(stderr, "FATAL: mul_shr116 rounding self-test failed\n");
        return 2;
    }

    uint64_t k_start, kA_max, kB_max, R_den, R_num;
    int n_atoms;
    char s_R_lo[64], s_R_hi[64], s_gamma_lo[64], s_nu_hi[64];

    if (scanf("%llu %llu %llu %llu %llu %d %63s %63s %63s %63s",
              (unsigned long long *)&k_start,
              (unsigned long long *)&kA_max,
              (unsigned long long *)&kB_max,
              (unsigned long long *)&R_num,
              (unsigned long long *)&R_den,
              &n_atoms,
              s_R_lo, s_R_hi, s_gamma_lo, s_nu_hi) != 10) {
        fprintf(stderr, "FATAL: bad header\n");
        return 2;
    }
    if (n_atoms <= 0 || n_atoms > MAX_ATOMS || R_num >= R_den) {
        fprintf(stderr, "FATAL: invalid parameters\n");
        return 2;
    }

    u128 R_lo, R_hi, gamma_lo, nu_const_hi;
    if (parse_hex_u128(s_R_lo, &R_lo) || parse_hex_u128(s_R_hi, &R_hi) ||
        parse_hex_u128(s_gamma_lo, &gamma_lo) || parse_hex_u128(s_nu_hi, &nu_const_hi)) {
        fprintf(stderr, "FATAL: bad hex header values\n");
        return 2;
    }
    uint64_t one_minus_R_num = R_den - R_num;

    u128 t_lo[MAX_ATOMS], t_hi[MAX_ATOMS];
    u128 w_lo[MAX_ATOMS], w_hi[MAX_ATOMS];
    u128 wb_hi[MAX_ATOMS]; /* upper bound on w_i * beta_c(t_i) */

    for (int i = 0; i < n_atoms; ++i) {
        char st_lo[64], st_hi[64], sw_lo[64], sw_hi[64], swb_hi[64];
        if (scanf("%63s %63s %63s %63s %63s", st_lo, st_hi, sw_lo, sw_hi, swb_hi) != 5) {
            fprintf(stderr, "FATAL: bad atom line %d\n", i);
            return 2;
        }
        if (parse_hex_u128(st_lo, &t_lo[i]) || parse_hex_u128(st_hi, &t_hi[i]) ||
            parse_hex_u128(sw_lo, &w_lo[i]) || parse_hex_u128(sw_hi, &w_hi[i]) ||
            parse_hex_u128(swb_hi, &wb_hi[i])) {
            fprintf(stderr, "FATAL: bad atom hex %d\n", i);
            return 2;
        }
    }

    u128 p_lo[MAX_ATOMS], p_hi[MAX_ATOMS];
    u128 Rk_lo = 0, Rk_hi = 0;

    uint64_t minA_e12 = UINT64_MAX, minA_k = 0;
    uint64_t minB_e12 = UINT64_MAX, minB_k = 0;
    uint64_t checked_A = 0, checked_B = 0;
    int fail_A = 0, fail_B = 0;
    uint64_t fail_A_k = 0, fail_B_k = 0;

    uint64_t k_max = (kA_max > kB_max) ? kA_max : kB_max;

    for (uint64_t k = k_start; k <= k_max; ++k) {
        if ((k - k_start) % REANCHOR_STEP == 0) {
            for (int i = 0; i < n_atoms; ++i) {
                p_lo[i] = pow_u128(t_lo[i], k, 0);
                p_hi[i] = pow_u128(t_hi[i], k, 1);
            }
            Rk_lo = pow_u128(R_lo, k, 0);
            Rk_hi = pow_u128(R_hi, k, 1);
        }

        /* R^{k+1} bounds */
        u128 Rkp1_lo = mul_dn(Rk_lo, R_lo);
        u128 Rkp1_hi = mul_up(Rk_hi, R_hi);

        /* tau_k = R^{k+1} / (k + 1) */
        u128 tau_lo = div_u64_dn(Rkp1_lo, k + 1);
        u128 tau_hi = div_u64_up(Rkp1_hi, k + 1);

        if (k <= kA_max) {
            u128 sum_A_lo = 0;
            for (int i = 0; i < n_atoms; ++i) {
                sum_A_lo += mul_dn(w_lo[i], p_lo[i]);
            }
            /* Conservative: drop nu_hat(k) >= 0 */
            if (sum_A_lo <= tau_hi) {
                fail_A = 1;
                fail_A_k = k;
                break;
            }
            u128 margin_A = sum_A_lo - tau_hi;
            uint64_t rel = rel_margin_e15(margin_A, tau_hi);
            if (rel < minA_e12) {
                minA_e12 = rel;
                minA_k = k;
            }
            checked_A++;
        }

        if (k <= kB_max) {
            /* J_k_lo = gamma_lo * (1 - R^{k+1} * (1 + (k+1)*(1 - R))) / ((k+1)*(k+2)) */
            /* Exact factor f_k = (R_den + (k+1)*one_minus_R_num) / R_den.
             * Upper bound on R^{k+1} * f_k: ceil(Rkp1_hi * f_num / R_den).
             * Since f_num = R_den + (k+1)*one_minus_R_num <= 10^5 + 3*10^6 < 4*10^6,
             * scale f_k into u128 safely via exact integer multiply & divide! */
            uint64_t f_num = R_den + (k + 1) * one_minus_R_num;
            /* Exact two-step long division for ceil(f_num * 2^116 / R_den) with zero overflow:
             * f_num < 2^22 => (f_num << 58) < 2^80 << 2^128. */
            u128 step1 = ((u128)f_num) << 58;
            u128 q_hi = step1 / (u128)R_den;
            u128 r_hi = step1 % (u128)R_den;
            u128 step2 = r_hi << 58;
            u128 q_lo = div_u64_up(step2, R_den);
            u128 f_hi = (q_hi << 58) + q_lo;
            u128 prod_hi = mul_up(Rkp1_hi, f_hi);
            u128 J_lo = 0;
            if (prod_hi < one) {
                u128 num_lo = one - prod_hi;
                u128 g_num = mul_dn(gamma_lo, num_lo);
                J_lo = div_u64_dn(div_u64_dn(g_num, k + 1), k + 2);
            }
            u128 lhs_B_lo = J_lo + tau_lo;
            /* Upper bound on sum w_i beta_c(t_i) t_i^k + nu_hat(k), using monotone upper bound nu_const_hi >= nu_hat(k_start) >= nu_hat(k) */
            u128 rhs_B_hi = nu_const_hi;
            for (int i = 0; i < n_atoms; ++i) {
                rhs_B_hi += mul_up(wb_hi[i], p_hi[i]);
            }
            if (lhs_B_lo <= rhs_B_hi) {
                fail_B = 1;
                fail_B_k = k;
                break;
            }
            u128 margin_B = lhs_B_lo - rhs_B_hi;
            uint64_t rel = rel_margin_e15(margin_B, tau_hi);
            if (rel < minB_e12) {
                minB_e12 = rel;
                minB_k = k;
            }
            checked_B++;
        }

        /* Advance powers to k + 1 */
        for (int i = 0; i < n_atoms; ++i) {
            p_lo[i] = mul_dn(p_lo[i], t_lo[i]);
            p_hi[i] = mul_up(p_hi[i], t_hi[i]);
        }
        Rk_lo = Rkp1_lo;
        Rk_hi = Rkp1_hi;
    }

    printf("{\"pass\": %s, \"fail_A\": %d, \"fail_A_k\": %llu, \"fail_B\": %d, \"fail_B_k\": %llu, "
           "\"checked_A\": %llu, \"checked_B\": %llu, "
           "\"minA_rel_e15\": %llu, \"minA_k\": %llu, \"minB_rel_e15\": %llu, \"minB_k\": %llu}\n",
           (!fail_A && !fail_B) ? "true" : "false",
           fail_A, (unsigned long long)fail_A_k,
           fail_B, (unsigned long long)fail_B_k,
           (unsigned long long)checked_A, (unsigned long long)checked_B,
           (unsigned long long)minA_e12, (unsigned long long)minA_k,
           (unsigned long long)minB_e12, (unsigned long long)minB_k);
    (void)print_hex_u128;
    return (!fail_A && !fail_B) ? 0 : 1;
}
