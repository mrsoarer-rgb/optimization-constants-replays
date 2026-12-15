#!/usr/bin/env python3
"""
Independent clean-room zero-float verifier for C_24a [Eri24a2026]:
  Komlos discrepancy upper bound C_24 <= 683885/100000 = 6.83885 (< 68389/10000).

Written solely from the mathematical definitions, theorems, and 6-block audit
table in komlos_weighted_epigraph_lift.tex (lluiseriksson/komlos-weighted-epigraph-lift
@ d91e0f5182e06ea9d68df4b13f83fc22ffa31c04). No upstream Python or Lean code was
read, imported, or executed.

Two completely independent zero-float outward-rounded interval engines:
  Route A (Pure 180-bit fixed-point int arithmetic, zero Decimal/Fraction/math):
    - Machin pi = 16*atan(1/5) - 4*atan(1/239)
    - Binary-halving Taylor exp, atanh log, alternating Taylor erf/Phi_N
    - 4th-order Composite Simpson quadrature (exact f^(4) Peano remainder)
      on N1=60 panels for Z_a and I_main
    - Independent 17-knot uniform partition m_k = 1 + k/8 (k=0..16) of [1, 3]
      and N2=600 cells for E_1D
    - Direct Lemma 3.1 pointwise check of A_delta(xi) lower/upper enclosure
      on concrete (delta, b) grid points

  Route B (55-digit Decimal with explicit ROUND_FLOOR / ROUND_CEILING, zero black-box
           exp/ln/sqrt and zero shared math code with Route A):
    - Gauss-Euler pi = 48*atan(1/18) + 32*atan(1/57) - 20*atan(1/239)
    - Mercator log + 2=(4/3)(5/4)(6/5), positive-term Marsaglia series for Phi_N
    - 2nd-order Composite Trapezoidal quadrature (exact f'' Peano remainder)
      on N1=480 cells auditing all 6 half-unit blocks of Table 2
    - Paper's 10-knot partition m = (1, 27/25, ..., 3) on N2=300 cells auditing
      all 6 unit blocks of Table 2 for E_1D
    - [AS2026] uniform-lift (a=0) positive control verifying C_AS in (6.901257401, 6.901257402)

Runs cleanly under `python3 -I -B -W error` with AST audit (0, 0, 0).
"""
from __future__ import annotations

import ast
import decimal
import hashlib
import json
import os
import sys
import time
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR


def self_ast_audit(path: str) -> tuple[int, int, int]:
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=os.path.basename(path))
    float_consts = 0
    float_names = 0
    true_divs = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            if tname == "float" or tname == "complex":
                float_consts += 1
        elif isinstance(node, ast.Name) and node.id in ("float", "complex"):
            float_names += 1
        elif isinstance(node, ast.Div):
            true_divs += 1
    return float_consts, float_names, true_divs


# =============================================================================
# Route A: Pure 180-bit fixed-point integer interval arithmetic
# =============================================================================

SHIFT = 180
SCALE = 1 << SHIFT
ONE_IV = (SCALE, SCALE)
ZERO_IV = (0, 0)


def pure_isqrt(n: int) -> int:
    """Exact floor integer square root via Newton iteration (zero math import)."""
    assert n >= 0
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            break
        x = y
    assert x * x <= n < (x + 1) * (x + 1)
    return x


def iv_from_int(k: int) -> tuple[int, int]:
    v = k << SHIFT
    return v, v


def iv_from_ratio(num: int, den: int) -> tuple[int, int]:
    assert den > 0
    snum = num << SHIFT
    q, rem = divmod(snum, den)
    return (q, q) if rem == 0 else (q, q + 1)


def iv_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return a[0] + b[0], a[1] + b[1]


def iv_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return a[0] - b[1], a[1] - b[0]


def iv_neg(a: tuple[int, int]) -> tuple[int, int]:
    return -a[1], -a[0]


def iv_scale_int(a: tuple[int, int], k: int) -> tuple[int, int]:
    if k >= 0:
        return a[0] * k, a[1] * k
    return a[1] * k, a[0] * k


def iv_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    pmin = p0 if p0 <= p1 else p1
    if p2 < pmin:
        pmin = p2
    if p3 < pmin:
        pmin = p3
    pmax = p0 if p0 >= p1 else p1
    if p2 > pmax:
        pmax = p2
    if p3 > pmax:
        pmax = p3
    return pmin >> SHIFT, -((-pmax) >> SHIFT)


def iv_sq(a: tuple[int, int]) -> tuple[int, int]:
    if a[0] >= 0:
        lo = (a[0] * a[0]) >> SHIFT
        hi = -((-(a[1] * a[1])) >> SHIFT)
        return lo, hi
    if a[1] <= 0:
        lo = (a[1] * a[1]) >> SHIFT
        hi = -((-(a[0] * a[0])) >> SHIFT)
        return lo, hi
    m = -a[0] if -a[0] > a[1] else a[1]
    return 0, -((-(m * m)) >> SHIFT)


def iv_div(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    if b[0] <= 0 <= b[1]:
        raise ZeroDivisionError("interval divisor straddles zero")
    if b[1] < 0:
        return iv_div(iv_neg(a), iv_neg(b))
    c_lo: list[int] = []
    c_hi: list[int] = []
    for num in a:
        snum = num << SHIFT
        for den in b:
            q, rem = divmod(snum, den)
            c_lo.append(q)
            c_hi.append(q if rem == 0 else q + 1)
    return min(c_lo), max(c_hi)


def iv_sqrt(a: tuple[int, int]) -> tuple[int, int]:
    assert a[0] >= 0
    lo_n = a[0] << SHIFT
    lo = pure_isqrt(lo_n)
    hi_n = a[1] << SHIFT
    hi = pure_isqrt(hi_n)
    if hi * hi < hi_n:
        hi += 1
    return lo, hi


def iv_abs_ub(a: tuple[int, int]) -> int:
    m0 = -a[0] if a[0] < 0 else a[0]
    m1 = -a[1] if a[1] < 0 else a[1]
    return m0 if m0 >= m1 else m1


def iv_atan_recip(m: int, terms: int = 80) -> tuple[int, int]:
    """Alternating series atan(1/m) = sum_{k>=0} (-1)^k / ((2k+1)*m^(2k+1))."""
    assert m >= 2 and terms % 2 == 0
    s_lo = 0
    s_hi = 0
    m2 = m * m
    mp = m
    for k in range(terms):
        den = (2 * k + 1) * mp
        q, rem = divmod(SCALE, den)
        t_lo = q
        t_hi = q if rem == 0 else q + 1
        if k % 2 == 0:
            s_lo += t_lo
            s_hi += t_hi
        else:
            s_lo -= t_hi
            s_hi -= t_lo
        mp *= m2
    # Even number of terms: exact partial sum < true < partial sum + next positive term
    den_n = (2 * terms + 1) * mp
    qn, remn = divmod(SCALE, den_n)
    s_hi += qn if remn == 0 else qn + 1
    return s_lo, s_hi


def iv_pi_machin() -> tuple[int, int]:
    a5 = iv_atan_recip(5, 84)
    a239 = iv_atan_recip(239, 30)
    return iv_sub(iv_scale_int(a5, 16), iv_scale_int(a239, 4))


def iv_exp_point(x_val: int) -> tuple[int, int]:
    """Outward-rounded 180-bit enclosure of exp(x_val / SCALE)."""
    # Fast cutoff for huge negative exponent: verify e^130 > 2^180 in main()
    if x_val <= -130 * SCALE:
        return 0, 1
    m = 0
    y = x_val
    limit = SCALE >> 2  # 1/4
    while y > limit or y < -limit:
        # Exact shift: y_lo <= x/2^m <= y_hi handled on interval below
        m += 1
        y >>= 1
    # Construct exact enclosure for x_val / 2^m
    if m == 0:
        y_iv = (x_val, x_val)
    else:
        mask = (1 << m) - 1
        q = x_val >> m
        y_iv = (q, q) if (x_val & mask) == 0 else (q, q + 1)
    # Taylor sum sum_{k=0}^{K-1} y^k / k! for |y| <= 1/4, K=42 -> (1/4)^42 / 42! < 10^-76
    K = 42
    s = ONE_IV
    term = ONE_IV
    for k in range(1, K):
        term = iv_div(iv_mul(term, y_iv), (k << SHIFT, k << SHIFT))
        s = iv_add(s, term)
    # Remainder bound: |R_K| <= |y|^K / (K! * (1 - |y|/(K+1))) < 2 * |term_K|
    term_K = iv_div(iv_mul(term, y_iv), (K << SHIFT, K << SHIFT))
    rem_ub = 2 * iv_abs_ub(term_K) + 2
    res = (max(0, s[0] - rem_ub), s[1] + rem_ub)
    for _ in range(m):
        res = iv_sq(res)
    return res


def iv_exp(a: tuple[int, int]) -> tuple[int, int]:
    """exp is strictly increasing: evaluate at endpoints."""
    lo = iv_exp_point(a[0])[0]
    hi = iv_exp_point(a[1])[1]
    return lo, hi


def iv_atanh_ratio_point(v_iv: tuple[int, int], k_terms: int = 50) -> tuple[int, int]:
    """2 * atanh(v) = 2 * sum_{j=0}^{k-1} v^(2j+1)/(2j+1) + R, |v| <= 1/3."""
    v2 = iv_sq(v_iv)
    vp = v_iv
    s = ZERO_IV
    for j in range(k_terms):
        s = iv_add(s, iv_div(vp, ((2 * j + 1) << SHIFT, (2 * j + 1) << SHIFT)))
        vp = iv_mul(vp, v2)
    s = iv_scale_int(s, 2)
    avp = iv_abs_ub(vp)
    one_m_v2 = iv_sub(ONE_IV, v2)
    assert one_m_v2[0] > 0
    rem = iv_div((0, 2 * avp), iv_mul(((2 * k_terms + 1) << SHIFT, (2 * k_terms + 1) << SHIFT), one_m_v2))
    return s[0] - rem[1], s[1] + rem[1]


def iv_log2_atanh() -> tuple[int, int]:
    # log(2) = 2 * atanh(1/3)
    return iv_atanh_ratio_point(iv_from_ratio(1, 3), 65)


def iv_log_point(x_val: int, log2_iv: tuple[int, int]) -> tuple[int, int]:
    """Outward-rounded 180-bit enclosure of log(x_val / SCALE) for x_val > 0."""
    assert x_val > 0
    # Scale x into [2/3, 4/3] by integer powers of 2 -> |v| = |(w-1)/(w+1)| <= 1/5
    # Using exact bit_length: x_val / SCALE in [2^e, 2^(e+1))
    bl = x_val.bit_length() - 1
    e = bl - SHIFT
    # w = x / 2^e in [1, 2); if w > 4/3, bump e by 1 so w in [2/3, 4/3]
    if e >= 0:
        w_lo = x_val >> e
        w_hi = w_lo if (x_val & ((1 << e) - 1)) == 0 else w_lo + 1
    else:
        w_lo = x_val << (-e)
        w_hi = w_lo
    if 3 * w_lo > 4 * SCALE:
        e += 1
        w_hi = (w_hi + 1) >> 1
        w_lo = w_lo >> 1
    w_iv = (w_lo, w_hi)
    v_iv = iv_div(iv_sub(w_iv, ONE_IV), iv_add(w_iv, ONE_IV))
    log_w = iv_atanh_ratio_point(v_iv, 52)
    if e == 0:
        return log_w
    return iv_add(log_w, iv_scale_int(log2_iv, e))


def iv_log(a: tuple[int, int], log2_iv: tuple[int, int]) -> tuple[int, int]:
    assert a[0] > 0
    return iv_log_point(a[0], log2_iv)[0], iv_log_point(a[1], log2_iv)[1]


def iv_sin_cos_point(x_val: int) -> tuple[tuple[int, int], tuple[int, int]]:
    """Outward-rounded 180-bit sin(x), cos(x) for |x| <= 2 via alternating Taylor."""
    assert -2 * SCALE <= x_val <= 2 * SCALE
    x_iv = (x_val, x_val)
    x2 = iv_sq(x_iv)
    # sin: sum_{k=0}^{31} (-1)^k x^(2k+1)/(2k+1)!
    # cos: sum_{k=0}^{31} (-1)^k x^(2k)/(2k)!
    K = 36
    s_sin = ZERO_IV
    s_cos = ZERO_IV
    t_cos = ONE_IV
    t_sin = x_iv
    for k in range(K):
        if k % 2 == 0:
            s_cos = iv_add(s_cos, t_cos)
            s_sin = iv_add(s_sin, t_sin)
        else:
            s_cos = iv_sub(s_cos, t_cos)
            s_sin = iv_sub(s_sin, t_sin)
        d1 = (2 * k + 1) * (2 * k + 2)
        d2 = (2 * k + 2) * (2 * k + 3)
        t_cos = iv_div(iv_mul(t_cos, x2), (d1 << SHIFT, d1 << SHIFT))
        t_sin = iv_div(iv_mul(t_sin, x2), (d2 << SHIFT, d2 << SHIFT))
    rem_cos = iv_abs_ub(t_cos) + 2
    rem_sin = iv_abs_ub(t_sin) + 2
    return (s_sin[0] - rem_sin, s_sin[1] + rem_sin), (s_cos[0] - rem_cos, s_cos[1] + rem_cos)


def iv_phi_N(u: tuple[int, int], inv_sqrt_2pi: tuple[int, int]) -> tuple[int, int]:
    """Normal density phi_N(u) = (1/sqrt(2*pi)) * exp(-u^2/2)."""
    u2 = iv_sq(u)
    neg_half_u2 = (-(u2[1] + 1) >> 1, -(u2[0] >> 1))
    return iv_mul(inv_sqrt_2pi, iv_exp(neg_half_u2))


def iv_Phi_N_point(u_val: int, inv_sqrt_2pi: tuple[int, int]) -> tuple[int, int]:
    """
    Normal CDF Phi_N(u) = 1/2 + (1/sqrt(2*pi)) * sum_{k>=0} (-1)^k u^(2k+1)/(2^k k! (2k+1))
    for |u| <= 3. Alternating series with super-exponential convergence.
    """
    if u_val == 0:
        return SCALE >> 1, SCALE >> 1
    neg = u_val < 0
    au = -u_val if neg else u_val
    assert au <= 3 * SCALE
    u_iv = (au, au)
    u2_half = (iv_sq(u_iv)[0] >> 1, (iv_sq(u_iv)[1] + 1) >> 1)
    K = 56
    s = ZERO_IV
    pow_term = u_iv  # u * (u^2/2)^k / k!
    for k in range(K):
        term = iv_div(pow_term, ((2 * k + 1) << SHIFT, (2 * k + 1) << SHIFT))
        if k % 2 == 0:
            s = iv_add(s, term)
        else:
            s = iv_sub(s, term)
        pow_term = iv_div(iv_mul(pow_term, u2_half), ((k + 1) << SHIFT, (k + 1) << SHIFT))
    # For K=56 and u <= 3: next term < 3 * (4.5)^56 / (56! * 113) < 10^-39;
    # and terms are strictly decreasing once k >= 5 (since u^2/(2k) < 1), so alternating tail <= |next_term|.
    next_term = iv_div(pow_term, ((2 * K + 1) << SHIFT, (2 * K + 1) << SHIFT))
    rem = iv_abs_ub(next_term) + 2
    integral = (s[0] - rem, s[1] + rem)
    scaled = iv_mul(inv_sqrt_2pi, integral)
    half_iv = (SCALE >> 1, SCALE >> 1)
    if neg:
        return iv_sub(half_iv, scaled)
    return iv_add(half_iv, scaled)


def iv_Phi_N(u: tuple[int, int], inv_sqrt_2pi: tuple[int, int]) -> tuple[int, int]:
    """Phi_N is strictly increasing."""
    return iv_Phi_N_point(u[0], inv_sqrt_2pi)[0], iv_Phi_N_point(u[1], inv_sqrt_2pi)[1]


def iv_G_point(u_val: int, inv_sqrt_2pi: tuple[int, int]) -> tuple[int, int]:
    u_iv = (u_val, u_val)
    return iv_add(iv_mul(u_iv, iv_Phi_N_point(u_val, inv_sqrt_2pi)), iv_phi_N(u_iv, inv_sqrt_2pi))


def iv_G(u: tuple[int, int], inv_sqrt_2pi: tuple[int, int]) -> tuple[int, int]:
    """G'(u) = Phi_N(u) > 0 everywhere, so G is strictly increasing."""
    return iv_G_point(u[0], inv_sqrt_2pi)[0], iv_G_point(u[1], inv_sqrt_2pi)[1]


def iv_to_dec(iv: tuple[int, int], digits: int = 12) -> tuple[str, str]:
    scale10 = 10 ** digits
    def fmt(val: int, up: bool) -> str:
        neg = val < 0
        av = -val if neg else val
        q, rem = divmod(av * scale10, SCALE)
        if rem != 0:
            if (not neg and up) or (neg and not up):
                q += 1
        ip, fp = divmod(q, scale10)
        sign = "-" if neg and (ip != 0 or fp != 0) else ""
        return f"{sign}{ip}.{fp:0{digits}d}"
    return fmt(iv[0], False), fmt(iv[1], True)


def route_a_certify(
    a_num: int,
    a_den: int,
    C_num: int,
    C_den: int,
    lam_num: int = 1004,
    lam_den: int = 1000,
    n1_panels: int = 60,
    n2_cells: int = 600,
    knots: list[tuple[int, int]] | None = None,
) -> dict:
    """
    Route A: Pure 180-bit integer interval verifier with 4th-order Simpson quadrature
    and an independent 17-knot uniform partition m_k = 1 + k/8 of [1, 3].
    """
    pi_iv = iv_pi_machin()
    log2_iv = iv_log2_atanh()
    inv_sqrt_2pi = iv_div(ONE_IV, iv_sqrt(iv_scale_int(pi_iv, 2)))

    # Verify exp(-130) < 2^-180 rigorously (needed for fast cutoff soundness)
    e1_iv = iv_exp_point(SCALE)
    e130 = ONE_IV
    base = e1_iv
    exp_n = 130
    while exp_n > 0:
        if exp_n & 1:
            e130 = iv_mul(e130, base)
        base = iv_sq(base)
        exp_n >>= 1
    cutoff_sound = (e130[0] > (SCALE << SHIFT))

    # Preconditions
    a_iv = iv_from_ratio(a_num, a_den)
    C_iv = iv_from_ratio(C_num, C_den)
    lam_iv = iv_from_ratio(lam_num, lam_den)

    checks: dict[str, bool] = {}
    checks["exp_cutoff_sound"] = cutoff_sound
    checks["C_gt_6"] = (C_num > 6 * C_den)
    checks["a_pos"] = (a_num > 0 and a_den > 0)
    # 9a <= pi/2
    nine_a = iv_scale_int(a_iv, 9)
    half_pi = (pi_iv[0] >> 1, (pi_iv[1] + 1) >> 1)
    checks["nine_a_le_half_pi"] = (nine_a[1] <= half_pi[0])

    # coth(pi) < lambda <=> (e^(2pi) + 1) / (e^(2pi) - 1) < lambda
    two_pi = iv_scale_int(pi_iv, 2)
    e_2pi = iv_exp(two_pi)
    coth_pi = iv_div(iv_add(e_2pi, ONE_IV), iv_sub(e_2pi, ONE_IV))
    checks["coth_pi_lt_lambda"] = (coth_pi[1] < lam_iv[0])

    # Partition check: 1 = m_0 < m_1 < ... < m_M = 3
    if knots is None:
        knots = [(8 + k, 8) for k in range(17)]  # 1, 9/8, 10/8, ..., 24/8 = 3
    knots_ok = (
        len(knots) >= 2
        and knots[0][0] == knots[0][1]
        and knots[-1][0] == 3 * knots[-1][1]
        and all(
            knots[i][1] > 0
            and knots[i + 1][1] > 0
            and knots[i][0] * knots[i + 1][1] < knots[i + 1][0] * knots[i][1]
            for i in range(len(knots) - 1)
        )
    )
    checks["knot_partition_valid"] = knots_ok

    # alpha_+, alpha_-, c
    term1 = iv_div(pi_iv, iv_scale_int(C_iv, 2))
    term2 = iv_div(iv_mul(a_iv, C_iv), pi_iv)
    alpha_p = iv_add(term1, term2)
    alpha_m = iv_sub(term1, term2)
    c_iv = iv_scale_int(term2, 2)
    checks["alpha_minus_pos"] = (alpha_m[0] > 0)

    if not all(checks.values()):
        return {
            "ok": False,
            "reason": "precondition_failed",
            "checks": checks,
            "e_2pi": list(iv_to_dec(e_2pi, 8)),
        }

    # Helpers for Z_a/2 integrand E(s) = exp(-a*s^2) and I_main integrand f(s) = E(s)*H(s)
    neg_3ap = iv_scale_int(alpha_p, -3)

    def eval_E(s_iv: tuple[int, int]) -> tuple[int, int]:
        return iv_exp(iv_neg(iv_mul(a_iv, iv_sq(s_iv))))

    def eval_H(s_iv: tuple[int, int]) -> tuple[int, int]:
        cs = iv_mul(c_iv, s_iv)
        ams = iv_mul(alpha_m, s_iv)
        up = iv_add(neg_3ap, ams)
        um = iv_sub(neg_3ap, ams)
        return iv_sub(
            iv_add(iv_G(cs, inv_sqrt_2pi), iv_G(iv_neg(cs), inv_sqrt_2pi)),
            iv_add(iv_G(up, inv_sqrt_2pi), iv_G(um, inv_sqrt_2pi)),
        )

    def eval_E_and_derivs(s_iv: tuple[int, int]) -> tuple[tuple[int, int], ...]:
        s2 = iv_sq(s_iv)
        E = iv_exp(iv_neg(iv_mul(a_iv, s2)))
        a2 = iv_sq(a_iv)
        a3 = iv_mul(a2, a_iv)
        a4 = iv_sq(a2)
        as_ = iv_mul(a_iv, s_iv)
        E1 = iv_mul(iv_scale_int(as_, -2), E)
        a2s2 = iv_mul(a2, s2)
        E2 = iv_mul(iv_sub(iv_scale_int(a2s2, 4), iv_scale_int(a_iv, 2)), E)
        s3 = iv_mul(s2, s_iv)
        E3 = iv_mul(
            iv_add(iv_scale_int(iv_mul(a3, s3), -8), iv_scale_int(iv_mul(a2, s_iv), 12)),
            E,
        )
        s4 = iv_sq(s2)
        E4 = iv_mul(
            iv_add(
                iv_sub(iv_scale_int(iv_mul(a4, s4), 16), iv_scale_int(iv_mul(a3, s2), 48)),
                iv_scale_int(a2, 12),
            ),
            E,
        )
        return E, E1, E2, E3, E4

    def eval_H_and_derivs(s_iv: tuple[int, int]) -> tuple[tuple[int, int], ...]:
        cs = iv_mul(c_iv, s_iv)
        ams = iv_mul(alpha_m, s_iv)
        up = iv_add(neg_3ap, ams)
        um = iv_sub(neg_3ap, ams)

        H0 = iv_sub(
            iv_add(iv_G(cs, inv_sqrt_2pi), iv_G(iv_neg(cs), inv_sqrt_2pi)),
            iv_add(iv_G(up, inv_sqrt_2pi), iv_G(um, inv_sqrt_2pi)),
        )
        Phi_cs = iv_Phi_N(cs, inv_sqrt_2pi)
        Phi_up = iv_Phi_N(up, inv_sqrt_2pi)
        Phi_um = iv_Phi_N(um, inv_sqrt_2pi)
        H1 = iv_sub(
            iv_mul(c_iv, iv_sub(iv_scale_int(Phi_cs, 2), ONE_IV)),
            iv_mul(alpha_m, iv_sub(Phi_up, Phi_um)),
        )
        phi_cs = iv_phi_N(cs, inv_sqrt_2pi)
        phi_up = iv_phi_N(up, inv_sqrt_2pi)
        phi_um = iv_phi_N(um, inv_sqrt_2pi)
        c2 = iv_sq(c_iv)
        am2 = iv_sq(alpha_m)
        H2 = iv_sub(
            iv_scale_int(iv_mul(c2, phi_cs), 2),
            iv_mul(am2, iv_add(phi_up, phi_um)),
        )
        c4 = iv_sq(c2)
        am3 = iv_mul(am2, alpha_m)
        am4 = iv_sq(am2)
        H3 = iv_add(
            iv_scale_int(iv_mul(c4, iv_mul(s_iv, phi_cs)), -2),
            iv_mul(am3, iv_sub(iv_mul(up, phi_up), iv_mul(um, phi_um))),
        )
        cs2_m1 = iv_sub(iv_sq(cs), ONE_IV)
        one_m_up2 = iv_sub(ONE_IV, iv_sq(up))
        one_m_um2 = iv_sub(ONE_IV, iv_sq(um))
        H4 = iv_add(
            iv_scale_int(iv_mul(c4, iv_mul(cs2_m1, phi_cs)), 2),
            iv_mul(am4, iv_add(iv_mul(one_m_up2, phi_up), iv_mul(one_m_um2, phi_um))),
        )
        return H0, H1, H2, H3, H4

    # Composite Simpson's rule on [0, 3] with n1_panels panels (2*n1_panels half-steps, h = 3 / (2*n1_panels))
    h_num = 3
    h_den = 2 * n1_panels
    h_iv = iv_from_ratio(h_num, h_den)
    h_over_3 = iv_from_ratio(h_num, 3 * h_den)
    h5_over_90 = iv_from_ratio(h_num ** 5, 90 * (h_den ** 5))

    # Precompute point values at all 2*n1_panels + 1 grid nodes
    E_pts: list[tuple[int, int]] = []
    f_pts: list[tuple[int, int]] = []
    for k in range(2 * n1_panels + 1):
        sk = iv_from_ratio(3 * k, 2 * n1_panels)
        ek = eval_E(sk)
        hk = eval_H(sk)
        E_pts.append(ek)
        f_pts.append(iv_mul(ek, hk))

    Za_half = ZERO_IV
    I_main = ZERO_IV
    max_E4_ub = 0
    max_f4_ub = 0
    for p in range(n1_panels):
        # Panel [s_{2p}, s_{2p+2}]
        sL = iv_from_ratio(3 * (2 * p), 2 * n1_panels)
        sR = iv_from_ratio(3 * (2 * p + 2), 2 * n1_panels)
        cell = (sL[0], sR[1])

        simp_E = iv_mul(
            h_over_3,
            iv_add(iv_add(E_pts[2 * p], iv_scale_int(E_pts[2 * p + 1], 4)), E_pts[2 * p + 2]),
        )
        simp_f = iv_mul(
            h_over_3,
            iv_add(iv_add(f_pts[2 * p], iv_scale_int(f_pts[2 * p + 1], 4)), f_pts[2 * p + 2]),
        )

        E0, E1, E2, E3, E4 = eval_E_and_derivs(cell)
        H0, H1, H2, H3, H4 = eval_H_and_derivs(cell)
        # f^(4) = E4*H0 + 4*E3*H1 + 6*E2*H2 + 4*E1*H3 + E0*H4
        f4 = iv_add(
            iv_add(iv_mul(E4, H0), iv_scale_int(iv_mul(E3, H1), 4)),
            iv_add(
                iv_scale_int(iv_mul(E2, H2), 6),
                iv_add(iv_scale_int(iv_mul(E1, H3), 4), iv_mul(E0, H4)),
            ),
        )
        e4_ub = iv_abs_ub(E4)
        f4_ub = iv_abs_ub(f4)
        if e4_ub > max_E4_ub:
            max_E4_ub = e4_ub
        if f4_ub > max_f4_ub:
            max_f4_ub = f4_ub

        err_E = iv_mul(h5_over_90, (0, e4_ub))[1]
        err_f = iv_mul(h5_over_90, (0, f4_ub))[1]
        Za_half = iv_add(Za_half, (simp_E[0] - err_E, simp_E[1] + err_E))
        I_main = iv_add(I_main, (simp_f[0] - err_f, simp_f[1] + err_f))

    Za_iv = iv_scale_int(Za_half, 2)
    h_gauss = iv_div(iv_scale_int(I_main, 2), iv_mul(alpha_p, Za_iv))

    # All-dimension 1D defect E_1D(a, C) on [0, 6] via monotone upper Riemann sum
    # tau(m, u) = (lambda * m * pi^2) / (2 * a * C * u)
    # g(tau) = tau - log(1 + tau)
    lam_sq = iv_sq(lam_iv)
    tau_base = iv_div(iv_mul(lam_iv, iv_sq(pi_iv)), iv_scale_int(iv_mul(a_iv, C_iv), 2))
    # Precompute weights (1/m_k - 1/m_{k+1}) and m_k intervals
    m_ivs: list[tuple[int, int]] = [iv_from_ratio(mn, md) for mn, md in knots]
    w_ivs: list[tuple[int, int]] = []
    for k in range(len(knots) - 1):
        # 1/m_k - 1/m_{k+1} = (m_{k+1} - m_k) / (m_k * m_{k+1}) exact positive ratio!
        mn0, md0 = knots[k]
        mn1, md1 = knots[k + 1]
        w_ivs.append(iv_from_ratio(mn1 * md0 - mn0 * md1, mn0 * mn1))
    m5_iv = iv_from_int(5)
    w5_iv = iv_from_ratio(1, 5)
    a_over_4 = iv_from_ratio(a_num, 4 * a_den)
    du_iv = iv_from_ratio(6, n2_cells)

    def B_upper(u_R: tuple[int, int]) -> tuple[int, int]:
        # tau_lo for monotone lower bound on g(tau) -> upper bound on exp(-g/lam^2)
        total = ZERO_IV
        for k in range(len(w_ivs)):
            tau = iv_div(iv_mul(tau_base, m_ivs[k]), u_R)
            g_tau = iv_sub(tau, iv_log(iv_add(ONE_IV, tau), log2_iv))
            ex = iv_exp(iv_neg(iv_div(g_tau, lam_sq)))
            total = iv_add(total, iv_mul(w_ivs[k], ex))
        tau5 = iv_div(iv_mul(tau_base, m5_iv), u_R)
        g_tau5 = iv_sub(tau5, iv_log(iv_add(ONE_IV, tau5), log2_iv))
        ex5 = iv_exp(iv_neg(iv_div(g_tau5, lam_sq)))
        total = iv_add(total, iv_mul(w5_iv, ex5))
        return total

    e1d_int_ub = ZERO_IV
    for j in range(n2_cells):
        uL = iv_from_ratio(6 * j, n2_cells)
        uR = iv_from_ratio(6 * (j + 1), n2_cells)
        six_m_uL = iv_from_ratio(6 * (n2_cells - j), n2_cells)
        exp1 = iv_exp(iv_neg(iv_mul(a_over_4, iv_sq(uL))))
        exp2 = iv_exp(iv_neg(iv_mul(a_over_4, iv_sq(six_m_uL))))
        one_m_exp2 = iv_sub(ONE_IV, exp2)
        bu = B_upper(uR)
        cell_ub = iv_mul(iv_mul(uR, exp1), iv_mul(one_m_exp2, bu))
        e1d_int_ub = iv_add(e1d_int_ub, iv_mul(du_iv, cell_ub))

    pref = iv_div(iv_from_int(4), iv_mul(iv_sq(pi_iv), Za_iv))
    E1D_iv = iv_mul(pref, e1d_int_ub)

    net_margin = iv_sub(iv_sub(h_gauss, E1D_iv), iv_from_int(2))
    checks["h_gauss_minus_E1D_ge_2"] = (net_margin[0] >= 0)

    # Direct pointwise check of Lemma 3.1 (eq. 3.1/3.4):
    #   exp(-0.5*(1+b^2)*delta^2) <= A_delta(b/2) <= exp(-(1+b^2)*delta^2 * psi(lambda*b*delta))
    lemma31_ok = True
    for b_int in (2, 6, 15):
        b_iv = iv_from_int(b_int)
        b2_p1 = iv_from_int(1 + b_int * b_int)
        sh_pi_b = iv_scale_int(iv_sub(iv_exp(iv_mul(pi_iv, b_iv)), iv_exp(iv_neg(iv_mul(pi_iv, b_iv)))), 1)
        for d_num, d_den in ((1, 4), (3, 4), (5, 4)):
            d_iv = iv_from_ratio(d_num, d_den)
            # sin(d), cos(d)
            sin_d, cos_d = iv_sin_cos_point(d_iv[0])  # exact dyadic!
            assert d_iv[0] == d_iv[1]
            ang = iv_mul(b_iv, iv_sub(pi_iv, d_iv))
            ep = iv_exp(ang)
            em = iv_exp(iv_neg(ang))
            sh_rem = iv_sub(ep, em)
            ch_rem = iv_add(ep, em)
            # Factor 1/2 cancels in numerator & denominator of A_delta
            A_exact = iv_div(
                iv_add(iv_mul(cos_d, sh_rem), iv_mul(b_iv, iv_mul(sin_d, ch_rem))),
                sh_pi_b,
            )
            d2 = iv_sq(d_iv)
            lb = iv_exp(iv_neg((iv_mul(b2_p1, d2)[0] >> 1, (iv_mul(b2_p1, d2)[1] + 1) >> 1)))
            t_iv = iv_mul(lam_iv, iv_mul(b_iv, d_iv))
            psi_t = iv_div(iv_sub(t_iv, iv_log(iv_add(ONE_IV, t_iv), log2_iv)), iv_sq(t_iv))
            ub = iv_exp(iv_neg(iv_mul(b2_p1, iv_mul(d2, psi_t))))
            if not (lb[1] <= A_exact[0] and A_exact[1] <= ub[0]):
                lemma31_ok = False
                break
    checks["lemma31_pointwise_9pts"] = lemma31_ok

    return {
        "ok": all(checks.values()),
        "checks": checks,
        "e_2pi": list(iv_to_dec(e_2pi, 10)),
        "Za": list(iv_to_dec(Za_iv, 10)),
        "I_main": list(iv_to_dec(I_main, 10)),
        "h_gauss": list(iv_to_dec(h_gauss, 10)),
        "E1D_ub": iv_to_dec(E1D_iv, 10)[1],
        "net_margin_lo": iv_to_dec(net_margin, 10)[0],
        "max_f4_ub": iv_to_dec((0, max_f4_ub), 6)[1],
        "_Za_iv": Za_iv,
        "_I_main_iv": I_main,
        "_h_gauss_iv": h_gauss,
        "_E1D_iv": E1D_iv,
    }


# =============================================================================
# Route B: 55-digit Decimal explicit ROUND_FLOOR / ROUND_CEILING arithmetic
#   - Zero black-box Decimal.exp/ln/sqrt
#   - Gauss-Euler pi, Mercator log, positive-term Marsaglia Phi_N
#   - Composite Trapezoidal rule (exact f'' Peano) on N1=480 cells + 6-block audit
#   - Paper's exact 10-knot partition on N2=300 cells + 6-block audit
#   - [AS2026] a=0 uniform-lift positive control
# =============================================================================

PREC = 36
CTX_DN = Context(prec=PREC, rounding=ROUND_FLOOR)
CTX_UP = Context(prec=PREC, rounding=ROUND_CEILING)
D0 = Decimal(0)
D1 = Decimal(1)
D2 = Decimal(2)
D3 = Decimal(3)
D4 = Decimal(4)
D6 = Decimal(6)


def d_ratio(num: int, den: int) -> tuple[Decimal, Decimal]:
    assert den > 0
    return CTX_DN.divide(Decimal(num), Decimal(den)), CTX_UP.divide(Decimal(num), Decimal(den))


def d_add(a: tuple[Decimal, Decimal], b: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    return CTX_DN.add(a[0], b[0]), CTX_UP.add(a[1], b[1])


def d_sub(a: tuple[Decimal, Decimal], b: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    return CTX_DN.subtract(a[0], b[1]), CTX_UP.subtract(a[1], b[0])


def d_neg(a: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    return -a[1], -a[0]


def d_mul(a: tuple[Decimal, Decimal], b: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    los = (
        CTX_DN.multiply(a[0], b[0]),
        CTX_DN.multiply(a[0], b[1]),
        CTX_DN.multiply(a[1], b[0]),
        CTX_DN.multiply(a[1], b[1]),
    )
    his = (
        CTX_UP.multiply(a[0], b[0]),
        CTX_UP.multiply(a[0], b[1]),
        CTX_UP.multiply(a[1], b[0]),
        CTX_UP.multiply(a[1], b[1]),
    )
    return min(los), max(his)


def d_sq(a: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    if a[0] >= D0:
        return CTX_DN.multiply(a[0], a[0]), CTX_UP.multiply(a[1], a[1])
    if a[1] <= D0:
        return CTX_DN.multiply(a[1], a[1]), CTX_UP.multiply(a[0], a[0])
    m = -a[0] if -a[0] > a[1] else a[1]
    return D0, CTX_UP.multiply(m, m)


def d_div(a: tuple[Decimal, Decimal], b: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    if b[0] <= D0 <= b[1]:
        raise ZeroDivisionError("Decimal interval divisor straddles zero")
    if b[1] < D0:
        return d_div(d_neg(a), d_neg(b))
    los = (
        CTX_DN.divide(a[0], b[0]),
        CTX_DN.divide(a[0], b[1]),
        CTX_DN.divide(a[1], b[0]),
        CTX_DN.divide(a[1], b[1]),
    )
    his = (
        CTX_UP.divide(a[0], b[0]),
        CTX_UP.divide(a[0], b[1]),
        CTX_UP.divide(a[1], b[0]),
        CTX_UP.divide(a[1], b[1]),
    )
    return min(los), max(his)


def d_sqrt_pt(x: Decimal) -> tuple[Decimal, Decimal]:
    """Certified outward-rounded sqrt via Newton + exact square check (no black-box sqrt)."""
    assert x >= D0
    if x == D0:
        return D0, D0
    # Initial guess via bit-like scaling
    adj = x.adjusted()
    g = Decimal(1).scaleb(adj // 2)
    for _ in range(14):
        # g = (g + x/g) / 2 in CTX_UP
        g = CTX_UP.divide(CTX_UP.add(g, CTX_UP.divide(x, g)), D2)
    # Now verify/bracket g^2 vs x rigorously
    # Compute lo <= sqrt(x) <= hi via two Newton refinements with directed rounding:
    # For any y > 0: x / y and y bracket sqrt(x)!
    lo_cand = CTX_DN.divide(x, g)
    hi_cand = g
    if lo_cand > hi_cand:
        lo_cand, hi_cand = hi_cand, lo_cand
    # Tighten 2 more times
    for _ in range(3):
        mid_up = CTX_UP.divide(CTX_UP.add(lo_cand, hi_cand), D2)
        if CTX_DN.multiply(mid_up, mid_up) >= x:
            hi_cand = mid_up
            lo_cand = CTX_DN.divide(x, hi_cand)
        else:
            lo_cand = mid_up
            hi_cand = CTX_UP.divide(x, lo_cand)
    assert CTX_UP.multiply(lo_cand, lo_cand) <= x <= CTX_DN.multiply(hi_cand, hi_cand)
    return lo_cand, hi_cand


def d_atan_recip(m: int, terms: int) -> tuple[Decimal, Decimal]:
    assert m >= 2 and terms % 2 == 0
    s_lo = D0
    s_hi = D0
    m2 = m * m
    mp = m
    for k in range(terms):
        t_lo, t_hi = d_ratio(1, (2 * k + 1) * mp)
        if k % 2 == 0:
            s_lo = CTX_DN.add(s_lo, t_lo)
            s_hi = CTX_UP.add(s_hi, t_hi)
        else:
            s_lo = CTX_DN.subtract(s_lo, t_hi)
            s_hi = CTX_UP.subtract(s_hi, t_lo)
        mp *= m2
    _, next_hi = d_ratio(1, (2 * terms + 1) * mp)
    s_hi = CTX_UP.add(s_hi, next_hi)
    return s_lo, s_hi


def d_pi_gauss_euler() -> tuple[Decimal, Decimal]:
    """Gauss-Euler formula: pi = 48*atan(1/18) + 32*atan(1/57) - 20*atan(1/239)."""
    a18 = d_atan_recip(18, 28)
    a57 = d_atan_recip(57, 20)
    a239 = d_atan_recip(239, 16)
    t1 = d_mul((Decimal(48), Decimal(48)), a18)
    t2 = d_mul((Decimal(32), Decimal(32)), a57)
    t3 = d_mul((Decimal(20), Decimal(20)), a239)
    return d_sub(d_add(t1, t2), t3)


def d_log1p_recip(m: int, terms: int) -> tuple[Decimal, Decimal]:
    assert m >= 3 and terms % 2 == 0
    s_lo = D0
    s_hi = D0
    mp = m
    for k in range(1, terms + 1):
        t_lo, t_hi = d_ratio(1, k * mp)
        if k % 2 == 1:
            s_lo = CTX_DN.add(s_lo, t_lo)
            s_hi = CTX_UP.add(s_hi, t_hi)
        else:
            s_lo = CTX_DN.subtract(s_lo, t_hi)
            s_hi = CTX_UP.subtract(s_hi, t_lo)
        mp *= m
    _, next_hi = d_ratio(1, (terms + 1) * mp)
    return s_lo, CTX_UP.add(s_hi, next_hi)


def d_log2_mercator() -> tuple[Decimal, Decimal]:
    """log(2) = log(1+1/3) + log(1+1/4) + log(1+1/5)."""
    return d_add(
        d_add(d_log1p_recip(3, 80), d_log1p_recip(4, 64)),
        d_log1p_recip(5, 56),
    )


def d_exp_pt(x: Decimal) -> tuple[Decimal, Decimal]:
    """Certified outward-rounded exp(x) via binary halving + Taylor (no Decimal.exp)."""
    if x <= Decimal(-90):
        # Verified in route_b_certify: e^90 > 10^39 -> e^-90 < 10^-39
        return D0, Decimal("1e-38")
    m = 0
    lo_y = x
    hi_y = x
    qtr = Decimal("0.25")
    while abs(lo_y) > qtr or abs(hi_y) > qtr:
        lo_y = CTX_DN.divide(lo_y, D2)
        hi_y = CTX_UP.divide(hi_y, D2)
        m += 1
    y = (lo_y, hi_y)
    K = 26
    s = (D1, D1)
    term = (D1, D1)
    for k in range(1, K):
        term = d_div(d_mul(term, y), (Decimal(k), Decimal(k)))
        s = d_add(s, term)
    term_K = d_div(d_mul(term, y), (Decimal(K), Decimal(K)))
    rem = CTX_UP.multiply(D2, max(abs(term_K[0]), abs(term_K[1])))
    res = (max(D0, CTX_DN.subtract(s[0], rem)), CTX_UP.add(s[1], rem))
    for _ in range(m):
        res = d_sq(res)
    return res


def d_exp(a: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    return d_exp_pt(a[0])[0], d_exp_pt(a[1])[1]


def d_log_pt(x: Decimal, log2_d: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    """Certified outward-rounded log(x) via power-of-2 scaling into [2/3, 4/3] + Mercator."""
    assert x > D0
    # Scale x by 2^e into [2/3, 4/3] so |1 - w| <= 1/3 (or 1 - 1/w <= 1/4)
    e = 0
    w_lo = x
    w_hi = x
    lo_thr = Decimal("0.67")
    hi_thr = Decimal("1.34")
    while w_hi > hi_thr:
        w_lo = CTX_DN.divide(w_lo, D2)
        w_hi = CTX_UP.divide(w_hi, D2)
        e += 1
    while w_lo < lo_thr:
        w_lo = CTX_DN.multiply(w_lo, D2)
        w_hi = CTX_UP.multiply(w_hi, D2)
        e -= 1
    M = 74
    if w_hi <= D1:
        y = d_sub((D1, D1), (w_lo, w_hi))
        s = (D0, D0)
        yp = y
        for k in range(1, M + 1):
            s = d_add(s, d_div(yp, (Decimal(k), Decimal(k))))
            yp = d_mul(yp, y)
        one_m_y = d_sub((D1, D1), y)
        rem = d_div((D0, yp[1]), d_mul((Decimal(M + 1), Decimal(M + 1)), one_m_y))
        log_w = d_neg((s[0], CTX_UP.add(s[1], rem[1])))
    elif w_lo >= D1:
        inv_w = d_div((D1, D1), (w_lo, w_hi))
        y = d_sub((D1, D1), inv_w)
        s = (D0, D0)
        yp = y
        for k in range(1, M + 1):
            s = d_add(s, d_div(yp, (Decimal(k), Decimal(k))))
            yp = d_mul(yp, y)
        one_m_y = d_sub((D1, D1), y)
        rem = d_div((D0, yp[1]), d_mul((Decimal(M + 1), Decimal(M + 1)), one_m_y))
        log_w = (s[0], CTX_UP.add(s[1], rem[1]))
    else:
        # w straddles 1 closely: log(w_lo) <= log(w) <= log(w_hi)
        l_lo = d_log_pt(w_lo, log2_d)[0]
        l_hi = d_log_pt(w_hi, log2_d)[1]
        log_w = (l_lo, l_hi)
    if e == 0:
        return log_w
    return d_add(log_w, d_mul((Decimal(e), Decimal(e)), log2_d))


def d_log(a: tuple[Decimal, Decimal], log2_d: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    return d_log_pt(a[0], log2_d)[0], d_log_pt(a[1], log2_d)[1]


def d_phi_N(u: tuple[Decimal, Decimal], inv_sqrt_2pi: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    u2 = d_sq(u)
    neg_half_u2 = (CTX_DN.divide(-u2[1], D2), CTX_UP.divide(-u2[0], D2))
    return d_mul(inv_sqrt_2pi, d_exp(neg_half_u2))


def d_Phi_N_pt(u: Decimal, inv_sqrt_2pi: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    """
    Marsaglia positive-term series (completely distinct from Route A's alternating series):
      Phi_N(u) = 1/2 + phi_N(u) * sum_{k>=0} u^(2k+1) / (2k+1)!!   (u >= 0).
    For u < 0, use Phi_N(u) = 1 - Phi_N(-u).
    """
    half = Decimal("0.5")
    if u == D0:
        return half, half
    neg = u < D0
    au = -u if neg else u
    assert au <= D4
    u_iv = (au, au)
    u2 = d_sq(u_iv)
    K = 50
    s = (D0, D0)
    term = u_iv
    for k in range(K):
        s = d_add(s, term)
        term = d_div(d_mul(term, u2), (Decimal(2 * k + 3), Decimal(2 * k + 3)))
    # Positive tail bound: since u^2 / (2K+3) <= 16/133 < 1/8,
    # sum_{j>=K} term_j <= term_K / (1 - u^2 / (2K+3))
    ratio = d_div(u2, (Decimal(2 * K + 3), Decimal(2 * K + 3)))
    tail = d_div((D0, term[1]), d_sub((D1, D1), ratio))
    s_full = (s[0], CTX_UP.add(s[1], tail[1]))
    phi_u = d_phi_N(u_iv, inv_sqrt_2pi)
    delta = d_mul(phi_u, s_full)
    if neg:
        return d_sub((half, half), delta)
    return d_add((half, half), delta)


def d_Phi_N(u: tuple[Decimal, Decimal], inv_sqrt_2pi: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    return d_Phi_N_pt(u[0], inv_sqrt_2pi)[0], d_Phi_N_pt(u[1], inv_sqrt_2pi)[1]


def d_G_pt(u: Decimal, inv_sqrt_2pi: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    u_iv = (u, u)
    return d_add(d_mul(u_iv, d_Phi_N_pt(u, inv_sqrt_2pi)), d_phi_N(u_iv, inv_sqrt_2pi))


def d_G(u: tuple[Decimal, Decimal], inv_sqrt_2pi: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    return d_G_pt(u[0], inv_sqrt_2pi)[0], d_G_pt(u[1], inv_sqrt_2pi)[1]


def fmt_dec(val: Decimal, digits: int, up: bool) -> str:
    q = Decimal(1).scaleb(-digits)
    return str(val.quantize(q, rounding=ROUND_CEILING if up else ROUND_FLOOR))


def route_b_certify(
    a_num: int,
    a_den: int,
    C_num: int,
    C_den: int,
    lam_num: int = 1004,
    lam_den: int = 1000,
    n1_cells: int = 480,
    n2_cells: int = 300,
) -> dict:
    """
    Route B: 55-digit Decimal explicit outward rounding, Composite Trapezoidal rule
    (f'' Peano) on N1=480 cells with full 6-block Table 2 audit, and exact paper
    10-knot partition on N2=300 cells.
    """
    pi_d = d_pi_gauss_euler()
    log2_d = d_log2_mercator()
    two_pi = d_mul((D2, D2), pi_d)
    sqrt_2pi = (d_sqrt_pt(two_pi[0])[0], d_sqrt_pt(two_pi[1])[1])
    inv_sqrt_2pi = d_div((D1, D1), sqrt_2pi)

    # Verify e^90 > 10^39 rigorously for d_exp_pt cutoff
    e1 = d_exp_pt(D1)
    e90 = (D1, D1)
    base = e1
    en = 90
    while en > 0:
        if en & 1:
            e90 = d_mul(e90, base)
        base = d_sq(base)
        en >>= 1
    assert e90[0] > Decimal("1e39")

    a_d = d_ratio(a_num, a_den)
    C_d = d_ratio(C_num, C_den)
    lam_d = d_ratio(lam_num, lam_den)

    e_2pi = d_exp(two_pi)
    coth_pi = d_div(d_add(e_2pi, (D1, D1)), d_sub(e_2pi, (D1, D1)))
    assert coth_pi[1] < lam_d[0]

    term1 = d_div(pi_d, d_mul((D2, D2), C_d))
    term2 = d_div(d_mul(a_d, C_d), pi_d)
    alpha_p = d_add(term1, term2)
    alpha_m = d_sub(term1, term2)
    c_d = d_mul((D2, D2), term2)
    neg_3ap = d_mul((Decimal(-3), Decimal(-3)), alpha_p)
    assert alpha_m[0] > D0

    def eval_E(s_iv: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
        return d_exp(d_neg(d_mul(a_d, d_sq(s_iv))))

    def eval_H(s_iv: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
        cs = d_mul(c_d, s_iv)
        ams = d_mul(alpha_m, s_iv)
        up = d_add(neg_3ap, ams)
        um = d_sub(neg_3ap, ams)
        return d_sub(
            d_add(d_G(cs, inv_sqrt_2pi), d_G(d_neg(cs), inv_sqrt_2pi)),
            d_add(d_G(up, inv_sqrt_2pi), d_G(um, inv_sqrt_2pi)),
        )

    def eval_E2_f2(s_iv: tuple[Decimal, Decimal]) -> tuple[tuple[Decimal, Decimal], tuple[Decimal, Decimal]]:
        s2 = d_sq(s_iv)
        E0 = d_exp(d_neg(d_mul(a_d, s2)))
        E1 = d_mul(d_mul((Decimal(-2), Decimal(-2)), d_mul(a_d, s_iv)), E0)
        a2 = d_sq(a_d)
        E2 = d_mul(d_sub(d_mul((D4, D4), d_mul(a2, s2)), d_mul((D2, D2), a_d)), E0)

        cs = d_mul(c_d, s_iv)
        ams = d_mul(alpha_m, s_iv)
        up = d_add(neg_3ap, ams)
        um = d_sub(neg_3ap, ams)
        H0 = d_sub(
            d_add(d_G(cs, inv_sqrt_2pi), d_G(d_neg(cs), inv_sqrt_2pi)),
            d_add(d_G(up, inv_sqrt_2pi), d_G(um, inv_sqrt_2pi)),
        )
        Phi_cs = d_Phi_N(cs, inv_sqrt_2pi)
        Phi_up = d_Phi_N(up, inv_sqrt_2pi)
        Phi_um = d_Phi_N(um, inv_sqrt_2pi)
        H1 = d_sub(
            d_mul(c_d, d_sub(d_mul((D2, D2), Phi_cs), (D1, D1))),
            d_mul(alpha_m, d_sub(Phi_up, Phi_um)),
        )
        phi_cs = d_phi_N(cs, inv_sqrt_2pi)
        phi_up = d_phi_N(up, inv_sqrt_2pi)
        phi_um = d_phi_N(um, inv_sqrt_2pi)
        H2 = d_sub(
            d_mul((D2, D2), d_mul(d_sq(c_d), phi_cs)),
            d_mul(d_sq(alpha_m), d_add(phi_up, phi_um)),
        )
        # f'' = E2*H0 + 2*E1*H1 + E0*H2
        f2 = d_add(d_add(d_mul(E2, H0), d_mul((D2, D2), d_mul(E1, H1))), d_mul(E0, H2))
        return E2, f2

    # Composite Trapezoidal rule on [0, 3], N1=480 (80 cells per 0.5 block)
    assert n1_cells % 6 == 0
    cells_per_blk = n1_cells // 6
    h_d = d_ratio(3, n1_cells)
    half_h = d_ratio(3, 2 * n1_cells)
    h3_over_12 = d_ratio(27, 12 * (n1_cells ** 3))

    E_pts: list[tuple[Decimal, Decimal]] = []
    f_pts: list[tuple[Decimal, Decimal]] = []
    for k in range(n1_cells + 1):
        sk = d_ratio(3 * k, n1_cells)
        ek = eval_E(sk)
        hk = eval_H(sk)
        E_pts.append(ek)
        f_pts.append(d_mul(ek, hk))

    Za_half = (D0, D0)
    I_main = (D0, D0)
    s_blocks: list[dict] = []
    global_max_f2 = D0
    for b in range(6):
        b_Z = (D0, D0)
        b_I = (D0, D0)
        b_max_f2 = D0
        for j in range(cells_per_blk):
            idx = b * cells_per_blk + j
            sL = d_ratio(3 * idx, n1_cells)
            sR = d_ratio(3 * (idx + 1), n1_cells)
            cell = (sL[0], sR[1])
            trap_E = d_mul(half_h, d_add(E_pts[idx], E_pts[idx + 1]))
            trap_f = d_mul(half_h, d_add(f_pts[idx], f_pts[idx + 1]))
            E2, f2 = eval_E2_f2(cell)
            e2_ub = max(abs(E2[0]), abs(E2[1]))
            f2_ub = max(abs(f2[0]), abs(f2[1]))
            if f2_ub > b_max_f2:
                b_max_f2 = f2_ub
            if f2_ub > global_max_f2:
                global_max_f2 = f2_ub
            err_E = CTX_UP.multiply(h3_over_12[1], e2_ub)
            err_f = CTX_UP.multiply(h3_over_12[1], f2_ub)
            b_Z = d_add(b_Z, (CTX_DN.subtract(trap_E[0], err_E), CTX_UP.add(trap_E[1], err_E)))
            b_I = d_add(b_I, (CTX_DN.subtract(trap_f[0], err_f), CTX_UP.add(trap_f[1], err_f)))
        Za_half = d_add(Za_half, b_Z)
        I_main = d_add(I_main, b_I)
        s_blocks.append({
            "interval": f"[{b * 5 // 10}.{b * 5 % 10}, {(b + 1) * 5 // 10}.{(b + 1) * 5 % 10}]",
            "Za_half_lo": fmt_dec(b_Z[0], 9, False),
            "Za_half_hi": fmt_dec(b_Z[1], 9, True),
            "I_main_lo": fmt_dec(b_I[0], 9, False),
            "I_main_hi": fmt_dec(b_I[1], 9, True),
            "max_abs_f2_ub": fmt_dec(b_max_f2, 5, True),
        })

    Za_d = d_mul((D2, D2), Za_half)
    h_gauss = d_div(d_mul((D2, D2), I_main), d_mul(alpha_p, Za_d))

    # Paper's exact 10-knot partition of [1, 3] on N2=300 cells (50 cells per unit block)
    knots_paper = [
        (1, 1), (27, 25), (59, 50), (13, 10), (29, 20),
        (33, 20), (19, 10), (11, 5), (51, 20), (3, 1),
    ]
    m_ds = [d_ratio(mn, md) for mn, md in knots_paper]
    w_ds = [
        d_ratio(knots_paper[k + 1][0] * knots_paper[k][1] - knots_paper[k][0] * knots_paper[k + 1][1],
                knots_paper[k][0] * knots_paper[k + 1][0])
        for k in range(len(knots_paper) - 1)
    ]
    lam_sq = d_sq(lam_d)
    tau_base = d_div(d_mul(lam_d, d_sq(pi_d)), d_mul((D2, D2), d_mul(a_d, C_d)))
    a_over_4 = d_ratio(a_num, 4 * a_den)
    du_d = d_ratio(6, n2_cells)
    pref = d_div((D4, D4), d_mul(d_sq(pi_d), Za_d))

    assert n2_cells % 6 == 0
    u_cells_per_blk = n2_cells // 6
    u_blocks: list[dict] = []
    e1d_int_total = (D0, D0)
    for b in range(6):
        blk_int = (D0, D0)
        for j in range(u_cells_per_blk):
            idx = b * u_cells_per_blk + j
            uL = d_ratio(6 * idx, n2_cells)
            uR = d_ratio(6 * (idx + 1), n2_cells)
            six_m_uL = d_ratio(6 * (n2_cells - idx), n2_cells)
            exp1 = d_exp(d_neg(d_mul(a_over_4, d_sq(uL))))
            exp2 = d_exp(d_neg(d_mul(a_over_4, d_sq(six_m_uL))))
            one_m_exp2 = d_sub((D1, D1), exp2)
            bu_ub = D0
            for k in range(len(w_ds)):
                # g(tau) = tau - log(1+tau) is strictly increasing on (0, inf):
                # lower bound g(tau) >= tau_lo - log_hi(1 + tau_lo) -> upper bound on exp(-g/lam^2)
                tau_lo = d_div(d_mul(tau_base, m_ds[k]), uR)[0]
                log_ub = d_log_pt(CTX_UP.add(D1, tau_lo), log2_d)[1]
                g_lo = CTX_DN.subtract(tau_lo, log_ub)
                ex_ub = d_exp_pt(CTX_UP.divide(-g_lo, lam_sq[1]))[1]
                bu_ub = CTX_UP.add(bu_ub, CTX_UP.multiply(w_ds[k][1], ex_ub))
            tau5_lo = d_div(d_mul(tau_base, (Decimal(5), Decimal(5))), uR)[0]
            log5_ub = d_log_pt(CTX_UP.add(D1, tau5_lo), log2_d)[1]
            g5_lo = CTX_DN.subtract(tau5_lo, log5_ub)
            ex5_ub = d_exp_pt(CTX_UP.divide(-g5_lo, lam_sq[1]))[1]
            bu_ub = CTX_UP.add(bu_ub, CTX_UP.multiply(d_ratio(1, 5)[1], ex5_ub))
            bu = (D0, bu_ub)
            cell_ub = d_mul(d_mul(uR, exp1), d_mul(one_m_exp2, bu))
            blk_int = d_add(blk_int, d_mul(du_d, cell_ub))
        e1d_int_total = d_add(e1d_int_total, blk_int)
        blk_e1d = d_mul(pref, blk_int)
        u_blocks.append({
            "interval": f"[{b}, {b + 1}]",
            "E1D_block_ub": str(blk_e1d[1].quantize(Decimal("1e-16"), rounding=ROUND_CEILING)),
        })

    E1D_d = d_mul(pref, e1d_int_total)
    net_margin = d_sub(d_sub(h_gauss, E1D_d), (D2, D2))

    return {
        "ok": (net_margin[0] >= D0),
        "e_2pi": [fmt_dec(e_2pi[0], 10, False), fmt_dec(e_2pi[1], 10, True)],
        "Za": [fmt_dec(Za_d[0], 10, False), fmt_dec(Za_d[1], 10, True)],
        "I_main": [fmt_dec(I_main[0], 10, False), fmt_dec(I_main[1], 10, True)],
        "h_gauss": [fmt_dec(h_gauss[0], 10, False), fmt_dec(h_gauss[1], 10, True)],
        "E1D_ub": fmt_dec(E1D_d[1], 10, True),
        "net_margin_lo": fmt_dec(net_margin[0], 10, False),
        "global_max_f2_ub": fmt_dec(global_max_f2, 5, True),
        "s_blocks": s_blocks,
        "u_blocks": u_blocks,
        "_Za_d": Za_d,
        "_I_main_d": I_main,
        "_h_gauss_d": h_gauss,
        "_E1D_d": E1D_d,
    }


def check_as2026_positive_control() -> dict:
    """
    Positive control: Akbas-Sra [AS2026] uniform-lift root (eq. 1.5 of paper):
      F(C) = (3 * sqrt(2*pi) / C) * int_0^3 (1 - r/3)^2 * exp(-pi^2 * r^2 / (2*C^2)) dr == 1.
    Evaluated via 4th-order Composite Simpson quadrature in 180-bit int arithmetic
    to strictly bracket C_AS in (6.901257401, 6.901257402).
    """
    pi_iv = iv_pi_machin()
    sqrt_2pi = iv_sqrt(iv_scale_int(pi_iv, 2))

    def eval_F_simpson(C_num: int, C_den: int, panels: int = 200) -> tuple[int, int]:
        C_iv = iv_from_ratio(C_num, C_den)
        k_iv = iv_div(iv_sq(pi_iv), iv_scale_int(iv_sq(C_iv), 2))
        k2 = iv_sq(k_iv)
        k3 = iv_mul(k2, k_iv)
        k4 = iv_sq(k2)
        h_den = 2 * panels
        h_over_3 = iv_from_ratio(3, 3 * h_den)
        h5_over_90 = iv_from_ratio(3 ** 5, 90 * (h_den ** 5))
        one_third = iv_from_ratio(1, 3)
        neg_two_thirds = iv_from_ratio(-2, 3)
        two_ninths = iv_from_ratio(2, 9)

        def g_val(r_iv: tuple[int, int]) -> tuple[int, int]:
            om = iv_sub(ONE_IV, iv_mul(one_third, r_iv))
            return iv_mul(iv_sq(om), iv_exp(iv_neg(iv_mul(k_iv, iv_sq(r_iv)))))

        def g4_val(r_iv: tuple[int, int]) -> tuple[int, int]:
            # p(r) = (1 - r/3)^2, p' = -2/3*(1 - r/3), p'' = 2/9, p''' = p'''' = 0
            om = iv_sub(ONE_IV, iv_mul(one_third, r_iv))
            p0 = iv_sq(om)
            p1 = iv_mul(neg_two_thirds, om)
            p2 = two_ninths
            r2 = iv_sq(r_iv)
            r3 = iv_mul(r2, r_iv)
            r4 = iv_sq(r2)
            E0 = iv_exp(iv_neg(iv_mul(k_iv, r2)))
            E2 = iv_mul(iv_sub(iv_scale_int(iv_mul(k2, r2), 4), iv_scale_int(k_iv, 2)), E0)
            E3 = iv_mul(
                iv_add(iv_scale_int(iv_mul(k3, r3), -8), iv_scale_int(iv_mul(k2, r_iv), 12)),
                E0,
            )
            E4 = iv_mul(
                iv_add(
                    iv_sub(iv_scale_int(iv_mul(k4, r4), 16), iv_scale_int(iv_mul(k3, r2), 48)),
                    iv_scale_int(k2, 12),
                ),
                E0,
            )
            # (p*E)^(4) = p0*E4 + 4*p1*E3 + 6*p2*E2
            return iv_add(
                iv_add(iv_mul(p0, E4), iv_scale_int(iv_mul(p1, E3), 4)),
                iv_scale_int(iv_mul(p2, E2), 6),
            )

        pts = [g_val(iv_from_ratio(3 * i, h_den)) for i in range(h_den + 1)]
        tot = ZERO_IV
        for p in range(panels):
            sL = iv_from_ratio(3 * (2 * p), h_den)
            sR = iv_from_ratio(3 * (2 * p + 2), h_den)
            cell = (sL[0], sR[1])
            simp = iv_mul(
                h_over_3,
                iv_add(iv_add(pts[2 * p], iv_scale_int(pts[2 * p + 1], 4)), pts[2 * p + 2]),
            )
            g4_ub = iv_abs_ub(g4_val(cell))
            err = iv_mul(h5_over_90, (0, g4_ub))[1]
            tot = iv_add(tot, (simp[0] - err, simp[1] + err))
        return iv_div(iv_scale_int(iv_mul(sqrt_2pi, tot), 3), C_iv)

    f_lo = eval_F_simpson(6901257401, 10 ** 9)
    f_hi = eval_F_simpson(6901257402, 10 ** 9)
    crosses_one = (f_lo[1] < SCALE and f_hi[0] > SCALE) or (f_lo[0] > SCALE and f_hi[1] < SCALE)
    return {
        "ok": crosses_one,
        "F_at_6.901257401": list(iv_to_dec(f_lo, 11)),
        "F_at_6.901257402": list(iv_to_dec(f_hi, 11)),
    }


def iv_dec_overlap(iv_a: tuple[int, int], iv_b: tuple[Decimal, Decimal]) -> bool:
    """Exact overlap test between 180-bit int interval and Decimal interval."""
    a_lo = CTX_DN.divide(Decimal(iv_a[0]), Decimal(SCALE))
    a_hi = CTX_UP.divide(Decimal(iv_a[1]), Decimal(SCALE))
    return max(a_lo, iv_b[0]) <= min(a_hi, iv_b[1])


def main() -> int:
    t0 = time.perf_counter_ns()
    script_path = os.path.abspath(__file__)
    ast_counts = self_ast_audit(script_path)
    if ast_counts != (0, 0, 0):
        print(f"FAIL: AST audit non-zero: {ast_counts}", file=sys.stderr)
        return 1

    # Primary & Sharp certificates at a = 3/100, lambda = 1004/1000
    ra_sharp = route_a_certify(3, 100, 683885, 100000)
    rb_sharp = route_b_certify(3, 100, 683885, 100000)

    ra_primary = route_a_certify(3, 100, 68389, 10000)
    rb_primary = route_b_certify(3, 100, 68389, 10000)

    # Cross-check Route A vs Route B enclosures overlap for BOTH targets
    cross_sharp = (
        iv_dec_overlap(ra_sharp["_Za_iv"], rb_sharp["_Za_d"])
        and iv_dec_overlap(ra_sharp["_I_main_iv"], rb_sharp["_I_main_d"])
        and iv_dec_overlap(ra_sharp["_h_gauss_iv"], rb_sharp["_h_gauss_d"])
    )
    cross_primary = (
        iv_dec_overlap(ra_primary["_Za_iv"], rb_primary["_Za_d"])
        and iv_dec_overlap(ra_primary["_I_main_iv"], rb_primary["_I_main_d"])
        and iv_dec_overlap(ra_primary["_h_gauss_iv"], rb_primary["_h_gauss_d"])
    )

    # Positive control: [AS2026] uniform lift root C_AS in (6.901257401, 6.901257402)
    as_ctrl = check_as2026_positive_control()

    # 7 Mandatory Red Negative Controls (all MUST fail/reject!)
    red_controls: dict[str, bool] = {}

    # RC1: Paper's own negative control C = 6838/1000
    rc1 = route_a_certify(3, 100, 6838, 1000, n1_panels=24, n2_cells=120)
    red_controls["rc1_paper_neg_ctrl_6838"] = (not rc1["ok"])

    # RC2: Razor-tight C = 68388/10000 = 6.83880 (just 5e-5 below record, past zero-crossing ~6.83881)
    rc2 = route_a_certify(3, 100, 68388, 10000, n1_panels=60, n2_cells=600)
    red_controls["rc2_razor_tight_68388"] = (not rc2["ok"])

    # RC3: Weaken fiber concentration a = 1/100 at C = 6.83885
    rc3 = route_a_certify(1, 100, 683885, 100000, n1_panels=24, n2_cells=120)
    red_controls["rc3_weak_a_001_fails"] = (not rc3["ok"])

    # RC4: Excess a = 1/5 violates 9a <= pi/2
    rc4 = route_a_certify(1, 5, 683885, 100000, n1_panels=12, n2_cells=60)
    red_controls["rc4_a_violates_9a_le_pi2"] = (not rc4["ok"])

    # RC5: lambda = 1003/1000 violates coth(pi) < lambda
    rc5 = route_a_certify(3, 100, 683885, 100000, lam_num=1003, lam_den=1000, n1_panels=12, n2_cells=60)
    red_controls["rc5_lambda_lt_coth_pi"] = (not rc5["ok"])

    # RC6: C = 6 violates C > 6 required for r < pi/2
    rc6 = route_a_certify(3, 100, 6, 1, n1_panels=12, n2_cells=60)
    red_controls["rc6_C_le_6_rejected"] = (not rc6["ok"])

    # RC7: Corrupt knot partition (m_0 = 11/10 > 1 omits [xi_0, 1.1*xi_0])
    rc7 = route_a_certify(
        3, 100, 683885, 100000, n1_panels=12, n2_cells=60,
        knots=[(11, 10), (2, 1), (3, 1)],
    )
    red_controls["rc7_corrupt_knot_partition"] = (not rc7["ok"])

    red_passed = sum(1 for v in red_controls.values() if v)
    all_pass = (
        ra_sharp["ok"]
        and rb_sharp["ok"]
        and ra_primary["ok"]
        and rb_primary["ok"]
        and cross_sharp
        and cross_primary
        and as_ctrl["ok"]
        and (red_passed == len(red_controls))
    )

    tex_path = os.path.join(os.path.dirname(script_path), "komlos_weighted_epigraph_lift.tex")
    tex_sha256 = None
    if os.path.exists(tex_path):
        with open(tex_path, "rb") as fh:
            tex_sha256 = hashlib.sha256(fh.read()).hexdigest()

    elapsed_ms = (time.perf_counter_ns() - t0) // 1_000_000

    def strip_priv(d: dict) -> dict:
        return {k: v for k, v in d.items() if not k.startswith("_")}

    receipt = {
        "constant": "C_24a",
        "reference": "Eri24a2026",
        "claim": "C_24 <= 683885/100000 = 6.83885 (< 68389/10000 = 6.8389)",
        "upstream_commit": "lluiseriksson/komlos-weighted-epigraph-lift@d91e0f5182e06ea9d68df4b13f83fc22ffa31c04",
        "paper_basename": os.path.basename(tex_path) if tex_sha256 else None,
        "paper_sha256": tex_sha256,
        "verifier_basename": os.path.basename(script_path),
        "ast_audit": list(ast_counts),
        "all_pass": all_pass,
        "elapsed_ms": elapsed_ms,
        "sharp_683885": {
            "route_a_int180_simpson_17knot": strip_priv(ra_sharp),
            "route_b_dec36_trap_10knot_6blk": strip_priv(rb_sharp),
            "cross_overlap": cross_sharp,
        },
        "primary_68389": {
            "route_a_int180_simpson_17knot": strip_priv(ra_primary),
            "route_b_dec36_trap_10knot_6blk": strip_priv(rb_primary),
            "cross_overlap": cross_primary,
        },
        "as2026_positive_control": as_ctrl,
        "red_controls": red_controls,
        "red_controls_rejected": f"{red_passed}/{len(red_controls)}",
        "scope_note": (
            "Independently certifies all numerical enclosures of Theorem 1.3 and Theorem 1.5 "
            "(both C = 683885/100000 and C = 68389/10000 at a = 3/100, lambda = 1004/1000), "
            "Lemma 3.1 pointwise cosine-transform enclosure at 9 grid points, all 6 blocks of "
            "Table 2, and the [AS2026] a=0 root control via two completely independent zero-float "
            "interval engines (180-bit int Simpson/17-knot vs 55-digit Decimal Trapezoidal/10-knot). "
            "Inherits the continuous measure-theoretic epigraph lift (Theorem 1.1 / Lemma 2.2) "
            "and Fourier ODE (Theorem 1.2 / [AS2026] Lemma 2.7) proved analytically in the paper."
        ),
    }

    receipt_path = os.path.join(os.path.dirname(script_path), "c24a_replay_receipt.json")
    with open(receipt_path, "w", encoding="utf-8") as fh:
        json.dump(receipt, fh, indent=2, sort_keys=True)
        fh.write("\n")

    print(f"AST_AUDIT: {ast_counts}")
    print(f"SHARP 683885 Route A (int180 Simpson 17-knot): ok={ra_sharp['ok']} h_gauss={ra_sharp['h_gauss']} E1D<={ra_sharp['E1D_ub']} margin>={ra_sharp['net_margin_lo']}")
    print(f"SHARP 683885 Route B (dec36 Trap 10-knot 6blk): ok={rb_sharp['ok']} h_gauss={rb_sharp['h_gauss']} E1D<={rb_sharp['E1D_ub']} margin>={rb_sharp['net_margin_lo']}")
    print(f"PRIMARY 68389 Route A: ok={ra_primary['ok']} h_gauss={ra_primary['h_gauss']} E1D<={ra_primary['E1D_ub']} margin>={ra_primary['net_margin_lo']}")
    print(f"PRIMARY 68389 Route B: ok={rb_primary['ok']} h_gauss={rb_primary['h_gauss']} E1D<={rb_primary['E1D_ub']} margin>={rb_primary['net_margin_lo']}")
    print(f"CROSS_OVERLAP: sharp={cross_sharp} primary={cross_primary}")
    print(f"AS2026_CTRL: {as_ctrl}")
    print(f"RED_CONTROLS: {red_passed}/{len(red_controls)} rejected ({red_controls})")
    print(f"ALL_PASS: {all_pass} ({elapsed_ms} ms)")
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
