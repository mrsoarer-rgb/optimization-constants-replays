#!/usr/bin/env python3
"""
Clean-Room Independent Verifier for C_57a Upper Bound [Gu2026]:
    Classical Bloch Constant B < 0.47185675*

Authoritative mathematical specification (ZERO author verifier code read/run):
    FireflySentinel/optimization-constants-llm-experiment @ 93d0b95156ebb653abf58e8f7fa80616efc75eb7
    File: bloch-constant/PROOF.md
    SHA-256: dfd1e81f462094a175bfc7d4f5b7d430affafb4775903ce778aea5d00f667579

Method:
  - Uses ONLY Python stdlib + mpmath (185-bit / 55-decimal-digit real interval arithmetic
    mpmath.iv — no python-flint / Arb dependency, portable across x86_64 and ARM64).
  - Rigorous Gamma(x) via exact rational Bernoulli numbers (B_0..B_42) + Stirling's
    asymptotic theorem with exact alternating remainder bracket at z = x + 64,
    self-tested against Gamma(1)=1, Gamma(1/2)=sqrt(pi), and Euler reflection identities.
  - Verifies EVERY numerical inequality and table entry across Sections 2, 6, 7, 8, 9, 10, 11:
      (S2/S6) Ahlfors-Grunsky constant A < 0.471861654, a_t, b_t, ||L||_op < 1.008 at t=3/400.
      (S7)    Strip axis coordinates (u_1, v_1), (u_2, v_2), Cauchy bound |d_n| <= 17 p^|n|,
              2x2 linear system for (d_1, d_2), Laurent inversion for c_1, c_2, |c_n| < 0.004,
              eq. (11) kernel integrals + infinite tail => q(U^(1)) + q(U^(2)) > 0.00045706.
      (S8)    Logarithmic area W via 48 geodesic edges (22 + 22 + 4), 8 subintervals each,
              degree-64 Taylor log integrals + certified truncation & infinite strip tails
              => W < 0.500746.
      (S9)    Vertex local derivative bounds M < 0.393|c|, T_0 < 1.6e-5, |f_1 r_m^12 - a_1|
              < 3.1e-5, |A_0_bar/A_0 - S_0| < 0.000161.
      (S10)   All 8 vertex classes (42 disjoint disks, multiplicities 3,3,6,6,6,6,6,6):
              truncation (16) < 1e-6, eq. (18) X_0 > 0.21767, eq. (20) 0.086738 < E_0 < 0.086739
              (using exact integer Kronecker polynomial squaring + rigorous L^2(x dx)
              Hilbert-space triangle inequality residual), eq. (19) X > 0.21761.
      (S11)   log k < -10395/10^9 and B <= B_f < A * exp(-10395/10^9) < 0.47185675.
  - Runs 4 mandatory red negative controls that must fail for the intended reasons.
"""

from __future__ import annotations

import hashlib
import json
import os
import time
from fractions import Fraction

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
PROOF_PATH = os.path.join(HERE, "data", "PROOF.md")
RECEIPT_PATH = os.path.join(HERE, "c57a_gu2026_replay_receipt.json")
EXP_PROOF_SHA = "dfd1e81f462094a175bfc7d4f5b7d430affafb4775903ce778aea5d00f667579"

IV_DPS = 55
KRON_SHIFT = 180


# --- Exact Rational & Complex Interval Primitives ---

def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def q_iv(p: int, q: int = 1):
    return mp.iv.mpf(p) / mp.iv.mpf(q)


def frac_iv(f: Fraction):
    return mp.iv.mpf(f.numerator) / mp.iv.mpf(f.denominator)


def iv_str(x, digits: int = 20) -> str:
    return f"[{mp.nstr(mp.mpf(x.a), digits)}, {mp.nstr(mp.mpf(x.b), digits)}]"


def c_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def c_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def c_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def c_conj(a):
    return (a[0], -a[1])


def c_scale(a, s):
    return (a[0] * s, a[1] * s)


def c_abs2(a):
    return a[0] ** 2 + a[1] ** 2


def c_abs(a):
    return mp.iv.sqrt(c_abs2(a))


def c_inv(a):
    n2 = c_abs2(a)
    assert n2.a > 0, f"Complex interval inversion hit zero: {n2}"
    return (a[0] / n2, -a[1] / n2)


def c_div(a, b):
    return c_mul(a, c_inv(b))


def c_exp(a):
    er = mp.iv.exp(a[0])
    return (er * mp.iv.cos(a[1]), er * mp.iv.sin(a[1]))


def c_expi(theta):
    return (mp.iv.cos(theta), mp.iv.sin(theta))


def iv_acosh(x):
    assert x.a > 1, f"acosh requires x > 1, got {x}"
    return mp.iv.log(x + mp.iv.sqrt(x ** 2 - 1))


def iv_asinh(x):
    return mp.iv.log(x + mp.iv.sqrt(x ** 2 + 1))


def iv_atanh(x):
    assert x.a > -1 and x.b < 1, f"atanh requires |x| < 1, got {x}"
    return mp.iv.log((1 + x) / (1 - x)) / 2


def iv_sinh(x):
    # sinh(x) = (e^x - e^{-x}) / 2, strictly increasing on R
    lo = ((mp.iv.exp(mp.iv.mpf(x.a)) - mp.iv.exp(-mp.iv.mpf(x.a))) / 2).a
    hi = ((mp.iv.exp(mp.iv.mpf(x.b)) - mp.iv.exp(-mp.iv.mpf(x.b))) / 2).b
    return mp.iv.mpf([lo, hi])


def iv_cosh(x):
    # cosh(x) = (e^x + e^{-x}) / 2; handle monotone and straddling 0 cleanly
    if x.a >= 0:
        lo = ((mp.iv.exp(mp.iv.mpf(x.a)) + mp.iv.exp(-mp.iv.mpf(x.a))) / 2).a
        hi = ((mp.iv.exp(mp.iv.mpf(x.b)) + mp.iv.exp(-mp.iv.mpf(x.b))) / 2).b
        return mp.iv.mpf([lo, hi])
    if x.b <= 0:
        lo = ((mp.iv.exp(mp.iv.mpf(x.b)) + mp.iv.exp(-mp.iv.mpf(x.b))) / 2).a
        hi = ((mp.iv.exp(mp.iv.mpf(x.a)) + mp.iv.exp(-mp.iv.mpf(x.a))) / 2).b
        return mp.iv.mpf([lo, hi])
    mx = max(abs(mp.mpf(x.a)), abs(mp.mpf(x.b)))
    hi = ((mp.iv.exp(mp.iv.mpf(mx)) + mp.iv.exp(-mp.iv.mpf(mx))) / 2).b
    return mp.iv.mpf([mp.mpf(1), hi])


def iv_tan(x):
    c = mp.iv.cos(x)
    assert c.a > 0 or c.b < 0, f"tan hits pole: cos({x})={c}"
    return mp.iv.sin(x) / c


def iv_tanh(x):
    # tanh(x) = (e^{2x} - 1)/(e^{2x} + 1) = 1 - 2/(e^{2x} + 1), monotone increasing!
    e_lo = mp.iv.exp(2 * mp.iv.mpf(x.a))
    e_hi = mp.iv.exp(2 * mp.iv.mpf(x.b))
    lo = (1 - 2 / (e_lo + 1)).a
    hi = (1 - 2 / (e_hi + 1)).b
    return mp.iv.mpf([lo, hi])


# --- Rigorous Gamma(x) via Exact Rational Bernoulli Numbers & Stirling Remainder ---

def compute_bernoulli_exact(n_max: int) -> list[Fraction]:
    """Exact rational Bernoulli numbers B_0..B_{n_max} via recurrence."""
    B = [Fraction(0)] * (n_max + 1)
    B[0] = Fraction(1)
    comb = [[1]]
    for n in range(1, n_max + 2):
        row = [1]
        for k in range(1, n):
            row.append(comb[n - 1][k - 1] + comb[n - 1][k])
        row.append(1)
        comb.append(row)
    for m in range(1, n_max + 1):
        s = Fraction(0)
        for k in range(m):
            s += comb[m + 1][k] * B[k]
        B[m] = -s / (m + 1)
    return B


def iv_log_gamma_rational(x_frac: Fraction, B: list[Fraction], shift: int = 64, K: int = 20):
    """Rigorous enclosure of log Gamma(x) for positive rational x via shifted Stirling series.

    For real z > 0, the Stirling remainder R_K(z) has the same sign as the first omitted term
    T_{K+1}(z) = B_{2K+2} / ((2K+2)(2K+1) z^{2K+1}) and satisfies |R_K(z)| <= |T_{K+1}(z)|.
    """
    assert x_frac > 0
    z_frac = x_frac + shift
    z = frac_iv(z_frac)
    acc = (z - q_iv(1, 2)) * mp.iv.log(z) - z + mp.iv.log(2 * mp.iv.pi) / 2
    inv_z = 1 / z
    inv_z2 = inv_z * inv_z
    pow_inv_z = inv_z
    for k in range(1, K + 1):
        coeff = frac_iv(B[2 * k] / Fraction(2 * k * (2 * k - 1)))
        acc = acc + coeff * pow_inv_z
        pow_inv_z = pow_inv_z * inv_z2
    # Alternating remainder lies strictly between 0 and the (K+1)-th term
    next_coeff = frac_iv(B[2 * (K + 1)] / Fraction((2 * K + 2) * (2 * K + 1)))
    t_next = next_coeff * pow_inv_z
    rem_lo = min(mp.mpf(0), mp.mpf(t_next.a))
    rem_hi = max(mp.mpf(0), mp.mpf(t_next.b))
    acc = acc + mp.iv.mpf([rem_lo, rem_hi])
    # Shift down: log Gamma(x) = log Gamma(x + shift) - sum_{m=0}^{shift-1} log(x + m)
    for m in range(shift):
        acc = acc - mp.iv.log(frac_iv(x_frac + m))
    return acc


def iv_gamma_rational(x_frac: Fraction, B: list[Fraction]):
    return mp.iv.exp(iv_log_gamma_rational(x_frac, B))


def self_test_gamma(B: list[Fraction]):
    """Cross-check our rigorous Stirling Gamma against exact analytical identities."""
    g1 = iv_gamma_rational(Fraction(1), B)
    assert g1.a <= 1 <= g1.b, f"Gamma(1) failed: {g1}"
    g_half = iv_gamma_rational(Fraction(1, 2), B)
    sq_pi = mp.iv.sqrt(mp.iv.pi)
    assert g_half.a <= sq_pi.b and sq_pi.a <= g_half.b, f"Gamma(1/2) failed: {g_half} vs {sq_pi}"
    # Euler reflection: Gamma(1/3)*Gamma(2/3) = 2*pi/sqrt(3)
    lhs3 = iv_gamma_rational(Fraction(1, 3), B) * iv_gamma_rational(Fraction(2, 3), B)
    rhs3 = 2 * mp.iv.pi / mp.iv.sqrt(3)
    assert lhs3.a <= rhs3.b and rhs3.a <= lhs3.b, "Gamma(1/3)Gamma(2/3) reflection failed"
    # Euler reflection: Gamma(1/4)*Gamma(3/4) = pi*sqrt(2)
    lhs4 = iv_gamma_rational(Fraction(1, 4), B) * iv_gamma_rational(Fraction(3, 4), B)
    rhs4 = mp.iv.pi * mp.iv.sqrt(2)
    assert lhs4.a <= rhs4.b and rhs4.a <= lhs4.b, "Gamma(1/4)Gamma(3/4) reflection failed"
    # Euler reflection: Gamma(1/12)*Gamma(11/12) = pi / sin(pi/12)
    lhs12 = iv_gamma_rational(Fraction(1, 12), B) * iv_gamma_rational(Fraction(11, 12), B)
    rhs12 = mp.iv.pi / mp.iv.sin(mp.iv.pi / 12)
    assert lhs12.a <= rhs12.b and rhs12.a <= lhs12.b, "Gamma(1/12)Gamma(11/12) reflection failed"


# --- Exact Integer Kronecker Polynomial Squaring + Rigorous L^2(x dx) Norm ---

def exact_nonneg_poly_mul_kronecker(p: list[int], q: list[int]) -> list[int]:
    """Exact integer convolution of two non-negative integer lists via Kronecker packing."""
    n = len(p)
    m = len(q)
    if n == 0 or m == 0:
        return []
    max_p = max(p)
    max_q = max(q)
    if max_p == 0 or max_q == 0:
        return [0] * (n + m - 1)
    max_coeff = min(n, m) * max_p * max_q
    W = max_coeff.bit_length() + 2
    P_int = 0
    for idx in range(n - 1, -1, -1):
        P_int = (P_int << W) | p[idx]
    Q_int = 0
    for idx in range(m - 1, -1, -1):
        Q_int = (Q_int << W) | q[idx]
    prod = P_int * Q_int
    mask = (1 << W) - 1
    out = [0] * (n + m - 1)
    for k in range(n + m - 1):
        out[k] = prod & mask
        prod >>= W
    assert prod == 0, "Kronecker carry overflow!"
    return out


def exact_signed_poly_square_kronecker(a: list[int]) -> list[int]:
    """Exact coefficients of (sum a_n x^n)^2 for arbitrary signed integers via P - Q split."""
    pos = [v if v > 0 else 0 for v in a]
    neg = [-v if v < 0 else 0 for v in a]
    p2 = exact_nonneg_poly_mul_kronecker(pos, pos)
    q2 = exact_nonneg_poly_mul_kronecker(neg, neg)
    pq = exact_nonneg_poly_mul_kronecker(pos, neg)
    return [p2[k] + q2[k] - 2 * pq[k] for k in range(len(p2))]


def self_test_kronecker():
    test_a = [17, -42, 0, 1234567890123456789012345, -9876543210987654321, 5, -3]
    got = exact_signed_poly_square_kronecker(test_a)
    exp = [0] * (2 * len(test_a) - 1)
    for i, ai in enumerate(test_a):
        for j, aj in enumerate(test_a):
            exp[i + j] += ai * aj
    assert got == exp, "Kronecker exact polynomial squaring self-test failed!"


def poly_l2_xdx_iv(coeffs_c: list[tuple]) -> object:
    """Rigorous enclosure of int_0^1 |sum_{n=0}^M c_n x^n|^2 x dx.

    Splits each real/imag part into an exact dyadic midpoint A_n / 2^S plus rigorous error
    |delta_n| <= e_n, computes int_0^1 |P_mid(x)|^2 x dx EXACTLY via Kronecker integer
    squaring, and bounds | ||P||^2 - ||P_mid||^2 | <= 2 ||P_mid|| ||dP|| + ||dP||^2 using
    the L^2([0,1], x dx) triangle inequality ||dP|| <= sum_n |delta_n| / sqrt(2n+2).
    """
    S = KRON_SHIFT
    scale_iv = mp.iv.mpf(1 << S)
    scale2_iv = mp.iv.mpf(1 << (2 * S))

    R_ints = []
    I_ints = []
    err_l2_hi = mp.iv.mpf(0)

    with mp.workdps(70):
        for n, (re_iv, im_iv) in enumerate(coeffs_c):
            rm = (mp.mpf(re_iv.a) + mp.mpf(re_iv.b)) / 2
            im = (mp.mpf(im_iv.a) + mp.mpf(im_iv.b)) / 2
            ri = int(mp.nint(mp.ldexp(rm, S)))
            ii = int(mp.nint(mp.ldexp(im, S)))
            R_ints.append(ri)
            I_ints.append(ii)
            dr = abs(re_iv - mp.iv.mpf(ri) / scale_iv)
            di = abs(im_iv - mp.iv.mpf(ii) / scale_iv)
            en = mp.iv.sqrt(dr ** 2 + di ** 2)
            err_l2_hi = err_l2_hi + en / mp.iv.sqrt(2 * n + 2)

    cr = exact_signed_poly_square_kronecker(R_ints)
    ci = exact_signed_poly_square_kronecker(I_ints)

    mid_int = mp.iv.mpf(0)
    for k in range(len(cr)):
        ck = cr[k] + ci[k]
        if ck != 0:
            mid_int = mid_int + mp.iv.mpf(ck) / (mp.iv.mpf(k + 2) * scale2_iv)

    # Guarantee non-negative under sqrt
    z0 = mp.iv.mpf(0)
    mid_lo = mid_int.a if mid_int.a >= z0 else z0
    mid_hi = mid_int.b if mid_int.b >= z0 else z0
    norm_mid_hi = mp.iv.sqrt(mp.iv.mpf([mid_lo, mid_hi]))
    rad = (2 * norm_mid_hi * err_l2_hi + err_l2_hi ** 2).b
    out = mid_int + mp.iv.mpf([-rad, rad])
    # Exact integral is non-negative
    out_lo = out.a if out.a >= z0 else z0
    out_hi = out.b if out.b >= z0 else z0
    return mp.iv.mpf([out_lo, out_hi])


# --- Core Proof Verification Engine ---

# Section 9.1 Table (verbatim from PROOF.md lines 439-448)
VERTEX_TABLE = [
    ("P", 3, 0, True, 240, [(3, 5, 3, -1), (5, 9, 1, 1), (9, 11, -1, -1)]),
    ("Q", 3, 0, True, 64, [(1, 7, 1, 1)]),
    ("E_5", 6, 5, False, 64, [(-6, -2, -1, -1), (-2, 0, 1, 1), (0, 4, 3, -1)]),
    ("E_7", 6, 7, False, 64, [(-4, -2, 3, -1), (-2, 2, 1, 1), (2, 4, -1, -1)]),
    ("E_9", 6, 9, False, 64, [(-4, 0, -1, -1), (0, 2, 1, 1), (2, 6, 3, -1)]),
    ("E_11", 6, 11, False, 64, [(0, 6, -1, -1)]),
    ("Q_5", 6, 5, False, 64, [(-4, 2, 1, 1)]),
    ("Q_7", 6, 7, False, 64, [(0, 6, 1, 1)]),
]

PROOF_TABLE_REF = {
    "P": (Fraction(103254837, 10**9), Fraction(51619258, 10**9)),
    "Q": (Fraction(56263615, 10**9), Fraction(20295528, 10**9)),
    "E_5": (Fraction(22040152, 10**9), Fraction(6934896, 10**9)),
    "E_7": (Fraction(16956562, 10**9), Fraction(2103959, 10**9)),
    "E_9": (Fraction(6534541, 10**9), Fraction(2151449, 10**9)),
    "E_11": (Fraction(5384927, 10**9), Fraction(1256799, 10**9)),
    "Q_5": (Fraction(5084839, 10**9), Fraction(1843541, 10**9)),
    "Q_7": (Fraction(2152085, 10**9), Fraction(533113, 10**9)),
}


def eval_strip_edge_group(edges: list[tuple], u_j, v_j, r_m) -> tuple:
    """Section 8: Evaluate counterclockwise boundary integral (2*pi)^(-1) int log|z| d arg z
    over a list of directed geodesic edges a -> b' in right half-plane e^s coordinates.
    """
    z_center = c_exp((u_j, -v_j))
    mu_expected = 2 * r_m / (1 + r_m ** 2)
    Delta = r_m / 8
    total = mp.iv.mpf(0)
    max_logz0 = mp.mpf(0)
    max_D = mp.mpf(0)
    max_P_l1 = mp.mpf(0)
    max_Pp_l1 = mp.mpf(0)
    n_sub = 0

    for a, bp in edges:
        # phi(w) = (w - a) / (w + conj(a))
        def phi(w):
            return c_div(c_sub(w, a), c_add(w, c_conj(a)))

        phi_bp = phi(bp)
        abs_phi_bp = c_abs(phi_bp)
        # Verify edge really has hyperbolic length arcosh(C)
        assert abs_phi_bp.a <= mu_expected.b and mu_expected.a <= abs_phi_bp.b, (
            f"Edge length mismatch: |phi(b')|={abs_phi_bp} vs mu={mu_expected}"
        )
        # Phi(w) = phi(w) * |phi(b')| / phi(b')
        rot = c_scale(c_inv(phi_bp), abs_phi_bp)
        Phi_c = c_mul(phi(z_center), rot)
        # q = (Phi(e^{u_j - i v_j}) - r_m) / (1 - r_m * Phi(e^{u_j - i v_j}))
        q = c_div(
            (Phi_c[0] - r_m, Phi_c[1]),
            (1 - r_m * Phi_c[0], -r_m * Phi_c[1]),
        )
        q_bar = c_conj(q)

        for seg in range(8):
            x0 = -r_m + (2 * seg + 1) * Delta
            # z(x0) = (x0 - q) / (1 - conj(q) * x0)
            num0 = (x0 - q[0], -q[1])
            den0 = (1 - q_bar[0] * x0, -q_bar[1] * x0)
            z0 = c_div(num0, den0)
            log_abs_z0 = mp.iv.log(c_abs(z0))
            logz0_hi = mp.mpf(abs(log_abs_z0).b)
            assert logz0_hi < 2, f"|log|z(x0)|| >= 2: {log_abs_z0}"
            if logz0_hi > max_logz0:
                max_logz0 = logz0_hi

            D1 = c_div((Delta, mp.iv.mpf(0)), num0)
            D2 = c_div((-Delta * q_bar[0], -Delta * q_bar[1]), den0)
            aD1 = mp.mpf(c_abs(D1).b)
            aD2 = mp.mpf(c_abs(D2).b)
            assert aD1 < mp.mpf("0.5") and aD2 < mp.mpf("0.5"), f"|D_i| >= 1/2: {aD1}, {aD2}"
            if max(aD1, aD2) > max_D:
                max_D = max(aD1, aD2)

            # Build P(y) = sum_{n=0}^{64} p_n y^n
            p_re = [mp.iv.mpf(0)] * 65
            p_im = [mp.iv.mpf(0)] * 65
            p_re[0] = log_abs_z0
            pow1 = (mp.iv.mpf(1), mp.iv.mpf(0))
            pow2 = (mp.iv.mpf(1), mp.iv.mpf(0))
            p_l1 = abs(log_abs_z0)
            pp_l1 = mp.iv.mpf(0)
            for n in range(1, 65):
                pow1 = c_mul(pow1, D1)
                pow2 = c_mul(pow2, D2)
                diff = c_sub(pow1, pow2)
                sgn = 1 if (n % 2 == 1) else -1
                cn = c_scale(diff, mp.iv.mpf(sgn) / mp.iv.mpf(n))
                p_re[n] = cn[0]
                p_im[n] = cn[1]
                acn = c_abs(cn)
                p_l1 = p_l1 + acn
                pp_l1 = pp_l1 + n * acn

            p_l1_hi = mp.mpf(p_l1.b)
            pp_l1_hi = mp.mpf(pp_l1.b)
            assert p_l1_hi < 4, f"||P||_l1 >= 4: {p_l1_hi}"
            assert pp_l1_hi <= 2, f"||P'||_l1 > 2: {pp_l1_hi}"
            if p_l1_hi > max_P_l1:
                max_P_l1 = p_l1_hi
            if pp_l1_hi > max_Pp_l1:
                max_Pp_l1 = pp_l1_hi

            # Exact integral int_{-1}^1 Re(P(y)) * Im(P'(y)) dy
            # Term (n, k) gives Re(p_n) * (k * Im(p_k)) * int_{-1}^1 y^{n+k-1} dy
            # Nonzero only when (n + k - 1) is even, i.e., n and k have opposite parity!
            seg_int = mp.iv.mpf(0)
            for n in range(65):
                pr_n = p_re[n]
                # k starts at 1 if n even, 2 if n odd, step 2
                k_start = 1 if (n % 2 == 0) else 2
                for k in range(k_start, 65, 2):
                    seg_int = seg_int + pr_n * (mp.iv.mpf(k) * p_im[k]) * (mp.iv.mpf(2) / mp.iv.mpf(n + k))
            total = total + seg_int
            n_sub += 1

    # Rigorous truncation error per subinterval:
    # |Delta P| <= 2 * (1/2)^65 / (65 * (1 - 1/2)) = 2^{-63}/65
    # |Delta P'| <= 2 * (1/2)^65 / (1 - 1/2) = 2^{-63}
    # Over [-1, 1]: 2 * (|dP|*|P'| + |P|*|dP'| + |dP|*|dP'|) <= 2 * (2*2^{-63}/65 + 4*2^{-63} + 2^{-126}/65) < 1e-16
    err_per_sub = 2 * (2 * q_iv(1, 65 << 63) + 4 * q_iv(1, 1 << 63) + q_iv(1, 65 << 126))
    assert err_per_sub.b < mp.mpf("1e-16")
    err_tot = (n_sub * err_per_sub).b
    val_with_err = (total + mp.iv.mpf([-err_tot, err_tot])) / (2 * mp.iv.pi)
    val_poly_only = total / (2 * mp.iv.pi)
    return val_poly_only, val_with_err, {
        "n_edges": len(edges),
        "n_sub": n_sub,
        "max_logz0": mp.nstr(max_logz0, 8),
        "max_D": mp.nstr(max_D, 8),
        "max_P_l1": mp.nstr(max_P_l1, 8),
        "max_Pp_l1": mp.nstr(max_Pp_l1, 8),
    }


def angular_fourier_coeffs(intervals: list[tuple], j_rot: int, q_min: int, q_max: int, d_iv, t_iv, bt_iv):
    """Precompute [chi]_q, [H_0]_q, and C_q = [i D_0 / d - t b_t H_0 / 2]_q for q in [q_min, q_max]."""
    pi_12 = mp.iv.pi / 12
    pi_3 = mp.iv.pi / 3
    two_pi = 2 * mp.iv.pi
    inv_d = 1 / d_iv
    half_t_bt = t_iv * bt_iv / 2

    chi_q = {}
    H0_q = {}
    C_q = {}

    # Precompute per-interval H_0 and (i D_0 / d - t b_t H_0 / 2)
    iv_data = []
    for a, bp, kp, eps in intervals:
        H0_val = c_expi((kp - j_rot) * pi_3)
        D0_val = c_scale(H0_val, mp.iv.mpf(eps))
        # i * D0 = (-Im(D0), Re(D0))
        iD0_d = (-D0_val[1] * inv_d, D0_val[0] * inv_d)
        C_val = c_sub(iD0_d, c_scale(H0_val, half_t_bt))
        iv_data.append((a, bp, H0_val, C_val))

    for q in range(q_min, q_max + 1):
        sc = (mp.iv.mpf(0), mp.iv.mpf(0))
        sh = (mp.iv.mpf(0), mp.iv.mpf(0))
        sC = (mp.iv.mpf(0), mp.iv.mpf(0))
        for a, bp, H0_val, C_val in iv_data:
            if q == 0:
                ind = (q_iv(bp - a, 24), mp.iv.mpf(0))
            else:
                e_b = c_expi(q * bp * pi_12)
                e_a = c_expi(q * a * pi_12)
                diff = c_sub(e_b, e_a)
                # divide by (2*pi*i*q): (u + i v) / (i * R) = (v - i u) / R
                denom = two_pi * q
                ind = (diff[1] / denom, -diff[0] / denom)
            sc = c_add(sc, ind)
            sh = c_add(sh, c_mul(H0_val, ind))
            sC = c_add(sC, c_mul(C_val, ind))
        chi_q[q] = sc
        H0_q[q] = sh
        C_q[q] = sC

    return chi_q, H0_q, C_q


def compute_geometry(verbose: bool = True) -> dict:
    """Compute all t-independent triangulation, strip-axis, logarithmic-area, and local-derivative
    enclosures (Sections 2, 7, 8, 9 of PROOF.md) in 185-bit mpmath.iv arithmetic.
    """
    mp.iv.dps = IV_DPS
    mp.mp.dps = IV_DPS + 15
    B = compute_bernoulli_exact(42)
    self_test_gamma(B)
    self_test_kronecker()

    # --- Section 2: Fundamental Constants ---
    sqrt3 = mp.iv.sqrt(3)
    h = sqrt3 / 2
    R = 1 / sqrt3
    sigma = 1 / mp.iv.sqrt(1 + sqrt3)
    C_hyp = 3 + 2 * sqrt3
    b_hyp = (1 + sqrt3) / 2
    ell = 2 * iv_acosh(b_hyp)
    kappa = 2 * mp.iv.pi / ell

    cos_alpha = mp.iv.sqrt((1 + b_hyp) / (1 + C_hyp))
    sin_alpha = mp.iv.sqrt(1 - cos_alpha ** 2)
    alpha = mp.iv.atan2(sin_alpha, cos_alpha)
    sin_beta = sin_alpha / b_hyp
    assert sin_beta.a <= sigma.b and sigma.a <= sin_beta.b, "sin(beta) != sigma!"

    d_v = 2 * iv_atanh(sigma)
    d_e = iv_asinh(iv_sinh(d_v) * mp.iv.sin(mp.iv.pi / 12))
    assert iv_cosh(d_v + d_e).a > 2, "Section 2.2: cosh(d_v + d_e) <= 2!"

    # Ahlfors-Grunsky constant A
    g_1_3 = iv_gamma_rational(Fraction(1, 3), B)
    g_11_12 = iv_gamma_rational(Fraction(11, 12), B)
    g_1_4 = iv_gamma_rational(Fraction(1, 4), B)
    A = (g_1_3 * g_11_12) / (mp.iv.sqrt(1 + sqrt3) * g_1_4)
    assert A.b < q_iv(471861654, 10**9).a, f"A >= 0.471861654: {A}"
    c_star = R / A
    if verbose:
        print(f"  [S2]    A in {iv_str(A, 15)} (< 0.471861654)", flush=True)

    # --- Section 7: Axis coordinates, Fourier coefficients, q(U^(1)) + q(U^(2)) ---
    sin_gamma = iv_tanh(iv_atanh(sin_beta) - d_e)
    cos_gamma = mp.iv.sqrt(1 - sin_gamma ** 2)
    gamma_ang = mp.iv.atan2(sin_gamma, cos_gamma)

    B0 = 1 / sin_beta

    def refl_r(Z):
        denom = (Z[0], -Z[1] - B0)
        term = c_div((B0 ** 2 - 1, mp.iv.mpf(0)), denom)
        return (term[0], term[1] - B0)

    P1 = refl_r(c_exp((ell / 2, gamma_ang)))
    P2 = refl_r(c_exp((ell, -gamma_ang)))
    u1 = ell / 2 + mp.iv.log(c_abs(P1))
    v1 = -mp.iv.atan2(P1[1], P1[0])
    u2 = ell / 2 + mp.iv.log(c_abs(P2))
    v2 = -mp.iv.atan2(P2[1], P2[0])

    assert alpha.b < v1.a and v1.b < (mp.iv.pi / 2).a
    assert alpha.b < v2.a and v2.b < (mp.iv.pi / 2).a
    assert q_iv(111529874, 10**8).b < u1.a and u1.b < q_iv(111529876, 10**8).a
    assert q_iv(126457215, 10**8).b < v1.a and v1.b < q_iv(126457218, 10**8).a
    assert q_iv(133550075, 10**8).b < u2.a and u2.b < q_iv(133550078, 10**8).a
    assert q_iv(136777928, 10**8).b < v2.a and v2.b < q_iv(136777932, 10**8).a

    cauchy_const = 1 / (2 * iv_tanh(d_e / 2))
    assert cauchy_const.b < q_iv(22, 10).a
    y_shift = q_iv(144, 100)
    assert (q_iv(22, 10) / mp.iv.cos(y_shift)).b <= 17
    p_bound = q_iv(434, 100000)
    assert mp.iv.exp(-y_shift * kappa).b <= p_bound.a

    vartheta = mp.iv.atan2(sin_alpha, iv_sinh(ell / 4))
    m0 = iv_tan(vartheta - mp.iv.pi / 3)
    assert m0.a > 0 and m0.b < 1

    f_c = c_star / (2 * cos_gamma)
    eta = kappa * gamma_ang
    p_star = p_bound * mp.iv.exp(eta)
    E1 = 17 * (p_bound ** 3) / (1 - p_bound)
    E2 = 17 * (p_star ** 3) / (1 - p_star)
    assert E1.b < q_iv(141, 10**8).a
    assert E2.b < q_iv(179, 10**7).a

    R1 = -m0 / (2 * ell) + mp.iv.mpf([-E1.b, E1.b])
    R2 = (f_c - 1 / ell) / 2 + mp.iv.mpf([-E2.b, E2.b])
    det_D = iv_cosh(2 * eta) - m0 * iv_sinh(eta)
    assert det_D.a > 0
    d1 = (iv_cosh(2 * eta) * R1 + m0 * R2) / det_D
    d2 = (iv_sinh(eta) * R1 + R2) / det_D

    Y_poly = {1: ell * d1, -1: -ell * d1, 2: ell * d2, -2: ell * d2}

    def laurent_mul(A_p: dict, B_p: dict) -> dict:
        out = {}
        for ka, va in A_p.items():
            for kb, vb in B_p.items():
                k = ka + kb
                out[k] = out[k] + va * vb if k in out else va * vb
        return out

    N_approx = {0: mp.iv.mpf(1)}
    negY = {k: -v for k, v in Y_poly.items()}
    cur = {0: mp.iv.mpf(1)}
    for _ in range(1, 6):
        cur = laurent_mul(cur, negY)
        for k, v in cur.items():
            N_approx[k] = N_approx[k] + v if k in N_approx else v
    for k in N_approx:
        N_approx[k] = ell * N_approx[k]

    y0 = 2 * ell * (abs(d1) + abs(d2))
    z0 = 34 * ell * (p_bound ** 3) / (1 - p_bound)
    assert (y0 + z0).b < q_iv(47, 1000).a
    err_N = ell * (z0 / ((1 - y0 - z0) ** 2) + (y0 ** 6) / (1 - y0))
    assert err_N.b < q_iv(86, 10**7).a

    c1 = N_approx[1] + mp.iv.mpf([-err_N.b, err_N.b])
    c2 = N_approx[2] + mp.iv.mpf([-err_N.b, err_N.b])
    assert c1.a > q_iv(3814, 10**5).b and c1.b < q_iv(3818, 10**5).a
    assert c2.a > q_iv(95, 10**5).b and c2.b < q_iv(102, 10**5).a
    c_tail_bound = ell * (z0 + ((y0 + z0) ** 2) / (1 - y0 - z0))
    assert c_tail_bound.b < q_iv(4, 1000).a

    assert (2 / (1 - mp.iv.exp(-3 * mp.iv.pi * kappa))).b < q_iv(201, 100).a

    def strip_q(u_j, v_j, tail_ref_cap: Fraction):
        assert (3 * kappa).a > iv_tan(v_j).b
        r_j = mp.iv.exp(-kappa * v_j)
        tail_factor = q_iv(201, 100) * kappa * (r_j ** 3) * (3 - 2 * r_j) / ((1 - r_j) ** 2)
        assert tail_factor.b < frac_iv(tail_ref_cap).a
        tail_abs = q_iv(4, 1000) * h * tail_factor
        acc = mp.iv.mpf(0)
        for n, cn in [(1, c1), (2, c2)]:
            nu = n * kappa
            tv = iv_tan(v_j)
            Ln = ((nu - tv) * mp.iv.exp(-nu * v_j) + (nu + tv) * mp.iv.exp(-nu * (mp.iv.pi - v_j))) / (
                1 - mp.iv.exp(-2 * mp.iv.pi * nu)
            )
            sgn = -1 if (n % 2 == 1) else 1
            acc = acc + cn * (sgn - mp.iv.exp(-mp.iv.pi * nu)) * Ln * mp.iv.sin(nu * u_j)
        return h * acc + mp.iv.mpf([-tail_abs.b, tail_abs.b])

    q1 = strip_q(u1, v1, Fraction(1372, 10**8))
    q2 = strip_q(u2, v2, Fraction(425, 10**8))
    q_sum = q1 + q2
    assert q_sum.a > q_iv(45706, 10**8).b, f"q1 + q2 <= 0.00045706: {q_sum}"
    if verbose:
        print(f"  [S7]    c1 in {iv_str(c1, 10)}, c2 in {iv_str(c2, 10)}", flush=True)
        print(f"          q(U^(1)) + q(U^(2)) in {iv_str(q_sum, 12)} (> 0.00045706)", flush=True)

    # --- Section 8: Logarithmic area W < 0.500746 ---
    L0 = q_iv(78, 10)
    assert (q_iv(11, 2) * ell - mp.iv.mpf([min(u1.a, u2.a), max(u1.b, u2.b)])).a > L0.b
    for vj in (v1, v2):
        arg_coeff = 2 * mp.iv.cos(vj) / (1 - 2 * mp.iv.sin(vj) * sin_alpha * mp.iv.exp(-L0))
        assert arg_coeff.b < q_iv(64, 100).a
        u_max = q_iv(64, 100) * mp.iv.exp(-L0)
        assert (q_iv(64, 100) / (1 - u_max ** 2)).b < q_iv(65, 100).a
        kv_coeff = 2 * mp.iv.cos(vj) / (cos_alpha * (1 - mp.iv.exp(-2 * L0)))
        assert kv_coeff.b < q_iv(11, 10).a
    edge_len = iv_acosh(C_hyp)
    assert edge_len.b < q_iv(256, 100).a
    W_strip_tail = (4 * q_iv(65, 100) * q_iv(11, 10) * q_iv(256, 100) / (2 * mp.iv.pi)) * (
        mp.iv.exp(-2 * L0) / (1 - mp.iv.exp(-2 * ell))
    )
    assert W_strip_tail.b < q_iv(21, 10**8).a

    r_m = iv_tanh(edge_len / 4)

    def B_pt(n: int):
        return c_exp((n * ell, -alpha))

    def H_pt(n: int):
        return c_exp(((n + q_iv(1, 2)) * ell, alpha))

    strip_edges = [(B_pt(n), B_pt(n + 1)) for n in range(-5, 6)] + [(H_pt(n), H_pt(n - 1)) for n in range(-5, 6)]
    quad_edges = [(B_pt(0), B_pt(1)), (B_pt(1), H_pt(1)), (H_pt(1), H_pt(0)), (H_pt(0), B_pt(0))]

    W1_poly, W1_int, W1_meta = eval_strip_edge_group(strip_edges, u1, v1, r_m)
    W2_poly, W2_int, W2_meta = eval_strip_edge_group(strip_edges, u2, v2, r_m)
    WR_poly, WR_int, WR_meta = eval_strip_edge_group(quad_edges, u2, v2, r_m)

    assert abs(W1_poly - q_iv(737004350035, 10**13)).b < mp.mpf("1e-12")
    assert abs(W2_poly - q_iv(337073029160, 10**13)).b < mp.mpf("1e-12")
    assert abs(WR_poly - q_iv(239506065060, 10**13)).b < mp.mpf("1e-12")

    tail_iv = mp.iv.mpf([-W_strip_tail.b, W_strip_tail.b])
    W = 6 * ((W1_int + tail_iv) + (W2_int + tail_iv) - WR_int)
    assert W.b < q_iv(500746, 10**6).a, f"W >= 0.500746: {W}"
    if verbose:
        print(f"  [S8]    W1_poly={mp.nstr(mp.mpf(W1_poly.a), 14)}, W2_poly={mp.nstr(mp.mpf(W2_poly.a), 14)}, WR_poly={mp.nstr(mp.mpf(WR_poly.a), 14)}", flush=True)
        print(f"          W in {iv_str(W, 12)} (< 0.500746)", flush=True)

    # --- Section 9: Local estimate of F'_xi on vertex disks ---
    rho = q_iv(56375, 10**5)
    assert rho.b < r_m.a
    e_num = mp.iv.exp(1)
    s12 = sigma ** 12
    sigma_sum = e_num * (6 * s12 / ((1 - s12) ** 2) + q_iv(3, 2) * s12 / (1 - s12))
    assert sigma_sum.b < q_iv(5, 100).a
    M_ratio_ub = (2 / (3 * sqrt3)) / (1 - (2 / (3 * sqrt3)) * q_iv(5, 100))
    assert M_ratio_ub.b < q_iv(393, 1000).a

    a1 = -(1 - 3 * (r_m ** 2)) / (13 - 15 * (r_m ** 2))
    x12 = r_m ** 12
    s_0 = (x12 ** 2) / (1 - x12)
    s_1 = (x12 ** 2) * (2 - x12) / ((1 - x12) ** 2)
    s_2 = (x12 ** 2) * (4 - 3 * x12 + x12 ** 2) / ((1 - x12) ** 3)
    T0 = q_iv(393, 1000) * e_num * (6 * s_1 + q_iv(3, 2) * s_0)
    T1 = q_iv(393, 1000) * e_num * (6 * s_2 + q_iv(3, 2) * s_1)
    assert T0.b < q_iv(16, 10**6).a
    f1_err = abs(a1) * T0 + 12 * (1 - r_m ** 2) * T1 / (13 - 15 * (r_m ** 2))
    assert f1_err.b < q_iv(31, 10**6).a

    a_star_mag = a1 * ((rho / r_m) ** 12)
    a0_diff_ub = f1_err * ((rho / r_m) ** 12) + T0 * ((rho / r_m) ** 24)
    assert (f1_err + T0).b < q_iv(47, 10**6).a
    assert a0_diff_ub.b < q_iv(47, 10**6).a
    a0_m1_ub = abs(a_star_mag) + q_iv(47, 10**6)
    assert a0_m1_ub.b < q_iv(57, 10**4).a
    e_s = 2 * q_iv(47, 10**6) + 2 * (q_iv(57, 10**4) ** 2) / (1 - q_iv(57, 10**4))
    assert e_s.b < q_iv(161, 10**6).a
    q_center_alt = iv_tanh(d_v / 2 + d_e)
    assert q_center_alt.a <= sin_alpha.b and sin_alpha.a <= q_center_alt.b, "tanh(d_v/2 + d_e) != sin(alpha)!"
    if verbose:
        print(f"  [S9]    M/|c| <= {mp.nstr(mp.mpf(M_ratio_ub.b), 8)}, T0 <= {mp.nstr(mp.mpf(T0.b), 6)}, e_s <= {mp.nstr(mp.mpf(e_s.b), 8)} (< 0.000161)", flush=True)

    return {
        "A": A, "sigma": sigma, "sin_alpha": sin_alpha, "r_m": r_m, "rho": rho,
        "u1": u1, "v1": v1, "u2": u2, "v2": v2, "c1": c1, "c2": c2, "q_sum": q_sum,
        "W1_poly": W1_poly, "W2_poly": W2_poly, "WR_poly": WR_poly, "W": W,
        "W_meta": {"W1": W1_meta, "W2": W2_meta, "WR": WR_meta},
        "a_star_mag": a_star_mag, "e_s": e_s,
    }


def eval_vertices_at_t(geom: dict, t_frac: Fraction, verbose: bool = True) -> dict:
    """Compute Section 6 deformation parameters and Section 10 per-vertex (X0_v, E0_v) at given t."""
    mp.iv.dps = IV_DPS
    mp.mp.dps = IV_DPS + 15
    t_iv = frac_iv(t_frac)
    d_iv = (1 + 2 * mp.iv.sqrt(1 - q_iv(9, 4) * (t_iv ** 2))) / 3
    a_t = (1 - d_iv) / (d_iv * (t_iv ** 2))
    b_t = (1 - d_iv ** 2 - t_iv ** 2) / (d_iv * (t_iv ** 2))
    L_op_ub = 1 + t_iv / d_iv + a_t * (t_iv ** 2)

    if t_frac == Fraction(3, 400):
        assert a_t.a > q_iv(75, 100).b and a_t.b < q_iv(7501, 10000).a
        assert b_t.a > q_iv(5, 10).b and b_t.b < q_iv(501, 1000).a
        assert L_op_ub.b < q_iv(1008, 1000).a
    if verbose:
        print(f"  [S6]    t={t_frac}: a_t in {iv_str(a_t, 12)}, b_t in {iv_str(b_t, 12)}, ||L||_op <= {mp.nstr(mp.mpf(L_op_ub.b), 10)}", flush=True)

    sigma = geom["sigma"]
    sin_alpha = geom["sin_alpha"]
    r_m = geom["r_m"]
    rho = geom["rho"]
    a_star_mag = geom["a_star_mag"]
    mu_edge = 2 * r_m / (1 + r_m ** 2)
    pi_12 = mp.iv.pi / 12
    tb_coeff = t_iv * (a_t - b_t / 2)

    per_vertex = {}
    max_g_trunc = mp.mpf(0)

    for name, mult, j_rot, is_pq, N_deg, raw_ivs in VERTEX_TABLE:
        if name == "P":
            p_prime = (sigma, mp.iv.mpf(0))
            a_star = -a_star_mag
        elif name == "Q":
            p_prime = (sin_alpha, mp.iv.mpf(0))
            a_star = -a_star_mag
        else:
            p0 = sigma if name.startswith("E_") else sin_alpha
            rot_m = c_expi(-j_rot * pi_12)
            p_prime = c_div(
                (mu_edge - p0 * rot_m[0], -p0 * rot_m[1]),
                (1 - mu_edge * p0 * rot_m[0], -mu_edge * p0 * rot_m[1]),
            )
            a_star = a_star_mag

        abs_p = c_abs(p_prime)
        assert abs_p.a > rho.b, f"Disk {name} hits origin: |p'|={abs_p} <= rho={rho}"
        g_trunc = ((rho / abs_p) ** (N_deg + 1)) / (abs_p - rho) + (rho ** (N_deg + 1)) / (1 - rho)
        g_trunc_hi = mp.mpf(g_trunc.b)
        assert g_trunc_hi < mp.mpf("1e-6"), f"eq. (16) failed for {name}: {g_trunc}"
        if g_trunc_hi > max_g_trunc:
            max_g_trunc = g_trunc_hi

        intervals = list(raw_ivs)
        if is_pq:
            for a, bp, kp, eps in raw_ivs:
                intervals.append((-bp, -a, -kp, -eps))

        inv_p = c_inv(p_prime)
        p_bar = c_conj(p_prime)
        g_list = []
        inv_p_pow = inv_p
        p_bar_pow = p_bar
        rho_pow = mp.iv.mpf(1)
        for n in range(N_deg + 1):
            g_list.append(c_scale(c_sub(inv_p_pow, p_bar_pow), rho_pow))
            inv_p_pow = c_mul(inv_p_pow, inv_p)
            p_bar_pow = c_mul(p_bar_pow, p_bar)
            rho_pow = rho_pow * rho

        q_min = -(N_deg + 115)
        q_max = max(2 * N_deg + 15, N_deg + 115)
        chi_q, H0_q, C_q = angular_fourier_coeffs(intervals, j_rot, q_min, q_max, d_iv, t_iv, b_t)

        term1 = mp.iv.mpf(0)
        chi0_re = chi_q[0][0]
        for n in range(N_deg + 1):
            gn = g_list[n]
            term1 = term1 + c_abs2(gn) * chi0_re / mp.iv.mpf(2 * n + 2)
            for l in range(n):
                prod = c_mul(c_mul(gn, c_conj(g_list[l])), chi_q[n - l])
                term1 = term1 + (2 * prod[0]) / mp.iv.mpf(n + l + 2)

        s_list = [(mp.iv.mpf(0), mp.iv.mpf(0))] * (2 * N_deg + 1)
        for n in range(N_deg + 1):
            gn = g_list[n]
            s_list[2 * n] = c_add(s_list[2 * n], c_mul(gn, gn))
            for l in range(n + 1, N_deg + 1):
                s_list[n + l] = c_add(s_list[n + l], c_scale(c_mul(gn, g_list[l]), mp.iv.mpf(2)))

        term2 = mp.iv.mpf(0)
        for n in range(2 * N_deg + 1):
            w1 = c_scale(H0_q[n - 2], 1 / mp.iv.mpf(n + 2))
            w2 = c_scale(c_sub(H0_q[n - 14], H0_q[n + 10]), a_star / mp.iv.mpf(n + 14))
            term2 = term2 + c_mul(s_list[n], c_add(w1, w2))[0]

        X0_v = mult * (rho ** 2 / 2) * (term1 + term2)

        M_deg = N_deg + 12

        def build_Bm(m: int) -> list[tuple]:
            bm = [(mp.iv.mpf(0), mp.iv.mpf(0))] * (M_deg + 1)
            for n in range(N_deg + 1):
                gn = g_list[n]
                gn_bar = c_conj(gn)
                t1 = c_mul(gn, C_q[n - 3 - m])
                t2 = c_scale(c_mul(gn_bar, chi_q[-n - 1 - m]), tb_coeff)
                bm[n] = c_add(bm[n], c_add(t1, t2))
                t3 = c_scale(c_mul(gn, c_sub(C_q[n - 15 - m], C_q[n + 9 - m])), a_star)
                bm[n + 12] = c_add(bm[n + 12], t3)
            return bm

        B0_poly = build_Bm(0)
        E_disk = (rho ** 2) * poly_l2_xdx_iv([(c[0], mp.iv.mpf(0)) for c in B0_poly])

        for m in range(1, 97):
            Bm = build_Bm(m)
            B_neg_m = build_Bm(-m)
            alpha_poly = [(mp.iv.mpf(0), mp.iv.mpf(0))] * (M_deg + 1)
            for n in range(M_deg + 1):
                if n == m - 1:
                    continue
                alpha_poly[n] = c_add(c_scale(Bm[n], q_iv(n + m + 1, n - m + 1)), c_conj(B_neg_m[n]))
            beta = c_scale(Bm[m - 1], mp.iv.mpf(2 * m)) if (m - 1 <= M_deg) else (mp.iv.mpf(0), mp.iv.mpf(0))

            int_poly2 = poly_l2_xdx_iv(alpha_poly)
            cross_sum = (mp.iv.mpf(0), mp.iv.mpf(0))
            proj_sum = (mp.iv.mpf(0), mp.iv.mpf(0))
            for n in range(M_deg + 1):
                if n == m - 1:
                    continue
                d_nm = mp.iv.mpf(n + m + 1)
                an = alpha_poly[n]
                proj_sum = c_add(proj_sum, c_scale(an, 1 / d_nm))
                cross_sum = c_add(cross_sum, c_scale(an, 1 / (d_nm ** 2)))
            int_J2 = int_poly2 - 2 * c_mul(c_conj(beta), cross_sum)[0] + 2 * c_abs2(beta) / mp.iv.mpf((2 * m) ** 3)
            int_J_xm = c_sub(proj_sum, c_scale(beta, 1 / mp.iv.mpf((2 * m) ** 2)))
            E_disk = E_disk + (rho ** 2 / 2) * (int_J2 - (2 * m) * c_abs2(int_J_xm))

        E0_v = mult * E_disk
        if t_frac == Fraction(3, 400):
            x_ref, e_ref = PROOF_TABLE_REF[name]
            assert abs(X0_v - frac_iv(x_ref)).b < mp.mpf("1e-9"), f"X0[{name}] mismatch: {X0_v}"
            assert abs(E0_v - frac_iv(e_ref)).b < mp.mpf("1e-9"), f"E0[{name}] mismatch: {E0_v}"

        per_vertex[name] = {"mult": mult, "N_deg": N_deg, "X0_iv": X0_v, "E0_iv": E0_v}
        if verbose:
            print(f"  [S10]   {name:4s} (x{mult}, N={N_deg:3d}): X0={mp.nstr(mp.mpf(X0_v.a), 10)}, E0={mp.nstr(mp.mpf(E0_v.a), 10)}", flush=True)

    return {
        "t_frac": t_frac, "t_iv": t_iv, "d_iv": d_iv, "a_t": a_t, "b_t": b_t,
        "L_op_ub": L_op_ub, "per_vertex": per_vertex, "max_g_trunc": max_g_trunc,
    }


def evaluate_final_bound(
    geom: dict,
    vdata: dict,
    target_frac: Fraction = Fraction(47185675, 10**8),
    omit_vertices: set[str] | None = None,
    flip_q_sign: bool = False,
) -> dict:
    """Combine geometry + vertex potentials into eq. (19), (21), and final Section 11 bound."""
    mp.iv.dps = IV_DPS
    mp.mp.dps = IV_DPS + 15
    omit_set = omit_vertices or set()

    t_frac = vdata["t_frac"]
    t_iv = vdata["t_iv"]
    d_iv = vdata["d_iv"]
    a_t = vdata["a_t"]
    b_t = vdata["b_t"]
    L_op_ub = vdata["L_op_ub"]
    L_op_cap = max(q_iv(1008, 1000), mp.iv.mpf(L_op_ub.b))

    X0_total = mp.iv.mpf(0)
    E0_total = mp.iv.mpf(0)
    n_disks = 0
    vertex_receipts = {}
    for name, info in vdata["per_vertex"].items():
        if name in omit_set:
            continue
        X0_total = X0_total + info["X0_iv"]
        E0_total = E0_total + info["E0_iv"]
        n_disks += info["mult"]
        vertex_receipts[name] = {
            "mult": info["mult"],
            "N_deg": info["N_deg"],
            "X0": iv_str(info["X0_iv"], 13),
            "E0": iv_str(info["E0_iv"], 13),
        }

    rho = geom["rho"]
    W = geom["W"]
    e_s = geom["e_s"]
    A = geom["A"]
    q_sum = -geom["q_sum"] if flip_q_sign else geom["q_sum"]

    e_g = q_iv(1, 10**6) * rho * mp.iv.sqrt(q_iv(n_disks, 2))
    sqrt_W = mp.iv.sqrt(W)
    X_err = (2 * sqrt_W + e_g) * e_g + e_s * ((sqrt_W + e_g) ** 2) / 2
    X_lb = X0_total - X_err
    b_err = (1 / d_iv + t_iv * b_t / 2) * (e_s * (sqrt_W + e_g) + e_g) + t_iv * (a_t - b_t / 2) * e_g

    if t_frac == Fraction(3, 400) and not omit_set:
        assert X0_total.a > q_iv(21767, 10**5).b
        assert E0_total.a > q_iv(86738, 10**6).b and E0_total.b < q_iv(86739, 10**6).a
        assert X_err.b < q_iv(6, 10**5).a
        assert b_err.b < q_iv(14, 10**5).a
        assert X_lb.a > q_iv(21761, 10**5).b

    z0 = mp.iv.mpf(0)
    E0_pos = mp.iv.mpf([E0_total.a if E0_total.a >= z0 else z0, E0_total.b if E0_total.b >= z0 else z0])
    sqrt_E0 = mp.iv.sqrt(E0_pos)
    log_k_ub_iv = (
        -(6 * t_iv / d_iv) * q_sum
        + (t_iv ** 2) * (a_t * W - b_t * X_lb)
        - ((t_iv ** 2) / L_op_cap) * (E0_pos - 2 * b_err * sqrt_E0)
    )
    B_ub_iv = A * mp.iv.exp(log_k_ub_iv)
    target_iv = frac_iv(target_frac)
    pass_target = bool(B_ub_iv.b < target_iv.a)
    paper_log_k_ok = bool(log_k_ub_iv.b < q_iv(-10395, 10**9).a)

    return {
        "pass": pass_target,
        "paper_log_k_ok": paper_log_k_ok,
        "t": str(t_frac),
        "target": str(target_frac),
        "A_iv": iv_str(A, 16),
        "a_t_iv": iv_str(a_t, 12),
        "b_t_iv": iv_str(b_t, 12),
        "L_op_ub": mp.nstr(mp.mpf(L_op_ub.b), 12),
        "u1_iv": iv_str(geom["u1"], 13),
        "v1_iv": iv_str(geom["v1"], 13),
        "u2_iv": iv_str(geom["u2"], 13),
        "v2_iv": iv_str(geom["v2"], 13),
        "c1_iv": iv_str(geom["c1"], 12),
        "c2_iv": iv_str(geom["c2"], 12),
        "q1_plus_q2_iv": iv_str(q_sum, 13),
        "W1_poly": mp.nstr(mp.mpf(geom["W1_poly"].a), 15),
        "W2_poly": mp.nstr(mp.mpf(geom["W2_poly"].a), 15),
        "WR_poly": mp.nstr(mp.mpf(geom["WR_poly"].a), 15),
        "W_iv": iv_str(W, 13),
        "X0_iv": iv_str(X0_total, 13),
        "E0_iv": iv_str(E0_total, 13),
        "X_lb": mp.nstr(mp.mpf(X_lb.a), 13),
        "b_err_ub": mp.nstr(mp.mpf(b_err.b), 10),
        "log_k_ub": mp.nstr(mp.mpf(log_k_ub_iv.b), 14),
        "B_ub": mp.nstr(mp.mpf(B_ub_iv.b), 15),
        "margin_to_target": mp.nstr(mp.mpf((target_iv - B_ub_iv).a), 8),
        "max_g_trunc": mp.nstr(vdata["max_g_trunc"], 8),
        "edge_meta": geom["W_meta"],
        "vertices": vertex_receipts,
    }


def main():
    t0 = time.time()
    proof_sha = sha256_file(PROOF_PATH)
    assert proof_sha == EXP_PROOF_SHA, f"PROOF.md SHA mismatch: {proof_sha}"
    print(f"[SHA-256] PASS: PROOF.md = {proof_sha}", flush=True)

    # 1. Primary full clean-room certification
    t1 = time.time()
    geom = compute_geometry(verbose=True)
    vdata_main = eval_vertices_at_t(geom, Fraction(3, 400), verbose=True)
    primary = evaluate_final_bound(geom, vdata_main, Fraction(47185675, 10**8))
    dt_primary = round(time.time() - t1, 2)
    assert primary["pass"] and primary["paper_log_k_ok"]
    print(
        f"[PRIMARY — Gu2026 Classical Bloch B < 0.47185675] PASS ({dt_primary}s):\n"
        f"  A       = {primary['A_iv']}\n"
        f"  q1 + q2 = {primary['q1_plus_q2_iv']} (> 0.00045706)\n"
        f"  W       = {primary['W_iv']} (< 0.500746)\n"
        f"  X0      = {primary['X0_iv']} (> 0.21767), X >= {primary['X_lb']} (> 0.21761)\n"
        f"  E0      = {primary['E0_iv']} (in (0.086738, 0.086739))\n"
        f"  log k  <= {primary['log_k_ub']} (< -1.0395e-5)\n"
        f"  B      <= {primary['B_ub']} < 0.47185675 (margin = +{primary['margin_to_target']})",
        flush=True,
    )

    # 2. Four mandatory red negative controls
    print("\n=== MANDATORY RED NEGATIVE CONTROLS ===", flush=True)

    # Red 1: Tighter target 0.47185670 -> MUST FAIL
    red1 = evaluate_final_bound(geom, vdata_main, target_frac=Fraction(47185670, 10**8))
    assert not red1["pass"], "RED 1 failed: tighter target 0.47185670 was not refused!"
    print(f"  [RED 1 PASS] Tighter target 0.47185670 strictly refused (B_ub={red1['B_ub']}).", flush=True)

    # Red 2: Suboptimal deformation parameter t = 1/50 (full Section 6 + Section 10 recomputation) -> MUST FAIL
    vdata_bad_t = eval_vertices_at_t(geom, Fraction(1, 50), verbose=False)
    red2 = evaluate_final_bound(geom, vdata_bad_t, target_frac=Fraction(47185675, 10**8))
    assert not red2["pass"], "RED 2 failed: large t=1/50 was not refused!"
    print(f"  [RED 2 PASS] Over-large deformation t=1/50 refused (log_k_ub={red2['log_k_ub']}, B_ub={red2['B_ub']}).", flush=True)

    # Red 3: Omit primary vertex disk P (kills most of X_0 and E_0) -> MUST FAIL
    red3 = evaluate_final_bound(geom, vdata_main, target_frac=Fraction(47185675, 10**8), omit_vertices={"P"})
    assert not red3["pass"], "RED 3 failed: omitting vertex P was not refused!"
    print(f"  [RED 3 PASS] Omitting vertex disk P refused (log_k_ub={red3['log_k_ub']}, B_ub={red3['B_ub']}).", flush=True)

    # Red 4: Flip sign of strip first-order term q1 + q2 -> MUST FAIL
    red4 = evaluate_final_bound(geom, vdata_main, target_frac=Fraction(47185675, 10**8), flip_q_sign=True)
    assert not red4["pass"], "RED 4 failed: flipped q1+q2 sign was not refused!"
    print(f"  [RED 4 PASS] Flipped sign on q(U^(1))+q(U^(2)) refused (log_k_ub={red4['log_k_ub']}, B_ub={red4['B_ub']}).", flush=True)

    receipt = {
        "constant": "C_57a",
        "bound_type": "upper",
        "claim": "B < 0.47185675",
        "upstream_ref": "[Gu2026]",
        "upstream_repo": "FireflySentinel/optimization-constants-llm-experiment",
        "upstream_commit": "93d0b95156ebb653abf58e8f7fa80616efc75eb7",
        "upstream_spec_file": "bloch-constant/PROOF.md",
        "upstream_spec_sha256": proof_sha,
        "author_verifier_read_or_run": False,
        "verifier_script": "replay_c57a_gu2026.py",
        "interval_precision_dps": IV_DPS,
        "primary": primary,
        "red_controls": {
            "red1_tighter_target_047185670_refused": not red1["pass"],
            "red2_overlarge_t_1_over_50_refused": not red2["pass"],
            "red3_omit_vertex_P_refused": not red3["pass"],
            "red4_flipped_q_sign_refused": not red4["pass"],
        },
        "all_red_controls_passed": True,
        "honest_scope_note": (
            "Independently certifies every finite numerical inequality, Stirling Gamma enclosure for A, "
            "strip axis coordinates, Laurent series Fourier coefficients c_1,c_2 and tail bounds, "
            "all 48 degree-64 geodesic edge integrals and strip tails for W, local vertex derivative "
            "bounds, and all 8 vertex disk classes (42 disks, m=0..96) for X_0, E_0, log k, and "
            "B < A*exp(log k) < 0.47185675 in 185-bit mpmath.iv interval arithmetic with zero shared "
            "author code. Inherits the analytic triangulation/quasiconformal straightening framework "
            "of [Zha2026] (Lemmas 2.5, 3.1, Prop. 3.2) and Ahlfors-Bers (Theorems 5, 6) as proven "
            "in PROOF.md Sections 2-6."
        ),
        "elapsed_seconds": round(time.time() - t0, 2),
    }
    with open(RECEIPT_PATH, "w", encoding="utf-8") as fh:
        json.dump(receipt, fh, indent=2)
    print(f"\n[DONE] Receipt written to c57a_gu2026_replay_receipt.json ({receipt['elapsed_seconds']}s total).", flush=True)


if __name__ == "__main__":
    main()
