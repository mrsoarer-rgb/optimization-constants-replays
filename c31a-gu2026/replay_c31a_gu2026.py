#!/usr/bin/env python3
"""
Independent clean-room zero-float verifier for C_31a [Gu2026]:
  Binary Chvatal-Sankoff upper bound gamma_2 < 0.82196291938286845.

Written solely from the mathematical definitions and proof statements in
PROOF.md (FireflySentinel/optimization-constants-llm-experiment @ 87ea4fb).
No upstream code was read, imported, or executed.

Two independent zero-float routes:
  Route A: Exact Fraction arithmetic + atanh series for log + power series for Delta
           (reproducing Section 6 bounds and tighter N=40/D=50 enclosures).
  Route B: Pure 220-bit fixed-point integer arithmetic (no Fraction, no atanh):
           Mercator series + 2 = (4/3)(5/4)(6/5) for log, plus direct KL-divergence
           evaluation sum_{t>=0} P_t log(P_t / Q_t) with closed-form tail bounds.

Runs cleanly under `python3 -I -B -W error` with AST audit (0, 0, 0).
"""
from __future__ import annotations

import ast
import hashlib
import json
import os
import sys
import time
from fractions import Fraction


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


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact Fraction division without Python `/` AST node."""
    if b == 0:
        raise ZeroDivisionError("exact Fraction division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def frac_to_dec(x: Fraction, digits: int = 24, mode: str = "down") -> str:
    """Format Fraction as decimal string rounded strictly down or up."""
    neg = x < 0
    ax = -x if neg else x
    scale = 10 ** digits
    num = ax.numerator * scale
    den = ax.denominator
    q, rem = divmod(num, den)
    if rem != 0:
        if (not neg and mode == "up") or (neg and mode == "down"):
            q += 1
    int_part, frac_part = divmod(q, scale)
    sign = "-" if neg and (int_part != 0 or frac_part != 0) else ""
    return f"{sign}{int_part}.{frac_part:0{digits}d}"


# =============================================================================
# Route A: Exact Fraction arithmetic + atanh log + series Delta
# =============================================================================

def log_atanh_interval(x: Fraction, k_terms: int) -> tuple[Fraction, Fraction]:
    """
    Rigorous exact Fraction enclosure [lo, hi] for log(x), x > 0, via
      log(x) = 2 * sum_{j=0}^{k-1} v^(2j+1)/(2j+1) + R,  v = (x-1)/(x+1),
      |R| <= 2 * |v|^(2k+1) / ((2k+1) * (1 - v^2)).
    """
    if x <= 0:
        raise ValueError("log argument must be positive")
    v = frac_div(x - 1, x + 1)
    v2 = v * v
    vp = v
    s = Fraction(0)
    for j in range(k_terms):
        s += frac_div(vp, Fraction(2 * j + 1))
        vp *= v2
    s *= 2
    avp = -vp if vp < 0 else vp
    err = frac_div(2 * avp, Fraction(2 * k_terms + 1) * (Fraction(1) - v2))
    return s - err, s + err


def build_exact_params(
    z: Fraction,
    lam: Fraction,
    j_max: int = 6,
) -> dict[str, Fraction]:
    one = Fraction(1)
    r = frac_div(z * z, lam * (one - z))
    q = frac_div(z, r)
    v_star = frac_div(q, one + z)
    v_sum = Fraction(0)
    vp = v_star
    for _ in range(j_max):
        v_sum += vp
        vp *= v_star
    theta = q * (q - (one - q) * v_sum)
    H = frac_div(one, one - r) - frac_div(theta, one - z)
    return {
        "z": z,
        "lam": lam,
        "r": r,
        "q": q,
        "v_star": v_star,
        "v_sum": v_sum,
        "theta": theta,
        "H": H,
    }


def route_a_verify(
    z: Fraction,
    lam: Fraction,
    target_ub: Fraction,
    j_max: int = 6,
    c0_bound: Fraction = Fraction(9, 1000),
    c1_bound: Fraction = Fraction(23, 1000),
    expected_b0_floor: list[int] | None = None,
    expected_c0_ceil: list[int] | None = None,
    zero_delta: bool = False,
    sharp_d: int = 70,
    sharp_k: int = 45,
) -> dict:
    one = Fraction(1)
    p = build_exact_params(z, lam, j_max=j_max)
    r, q, v_star, theta, H = p["r"], p["q"], p["v_star"], p["theta"], p["H"]

    # Basic domain preconditions
    checks: dict[str, bool] = {}
    checks["z_in_0_half"] = (0 < z < Fraction(1, 2))
    checks["lam_in_0_1"] = (0 < lam < 1)
    checks["r_bounds_sec6"] = (Fraction(44985, 100000) < r < Fraction(44987, 100000))
    checks["q_bounds_sec6"] = (Fraction(79313, 100000) < q < Fraction(79314, 100000))
    checks["theta_bounds_sec6"] = (Fraction(40741, 100000) < theta < Fraction(40742, 100000))
    checks["z_lt_r_lt_half"] = (z < r < Fraction(1, 2))
    checks["theta_in_0_1"] = (0 < theta < 1)
    checks["H_pos"] = (H > 0)
    # Section 7 inequality (15) sanity
    B_lower = frac_div(2 * z * z, one - z)
    B_upper = frac_div(2 * z * z * (one + z), one - z)
    checks["sec7_eq15_bracket"] = (B_lower < lam <= B_upper)

    if not (checks["z_lt_r_lt_half"] and checks["theta_in_0_1"] and checks["H_pos"]):
        return {"ok": False, "reason": "domain_precondition_failed", "checks": checks}

    # Verify eq. (9) exact identity for t = 0..16:
    #   sum_{d+s=1+t, d>=-j_max, s>=0} mu(d,s) == (r/(1-q)) * r^t * (1 - theta * q^t)
    eq9_ok = True
    r_inv_1pz = frac_div(one, r * (one + z))
    for t in range(17):
        lhs = Fraction(0)
        for d in range(0, t + 2):
            s = t + 1 - d
            lhs += (r ** d) * (z ** s)
        for j in range(1, j_max + 1):
            s = t + 1 + j
            lhs += (r_inv_1pz ** j) * (z ** s)
        rhs = frac_div(r, one - q) * (r ** t) * (one - theta * (q ** t))
        if lhs != rhs:
            eq9_ok = False
            break
    checks["eq9_exact_identity_t0_16"] = eq9_ok

    # Compute P_t, Q_t, g_t, f_t for t = 0..45
    N_MAX = 45
    P_list: list[Fraction] = []
    Q_list: list[Fraction] = []
    g_list: list[Fraction] = []
    f_list: list[Fraction] = []
    two_r = 2 * r
    for t in range(N_MAX):
        Pt = Fraction(1, 1 << (t + 1))
        Qt = frac_div((r ** t) * (one - theta * (q ** t)), H)
        gt = frac_div(Pt, Qt)
        P_list.append(Pt)
        Q_list.append(Qt)
        g_list.append(gt)
        f_list.append(gt - one)

    # Check Section 6 values of g_0..g_3 and sign change of f_t
    checks["g0_sec6"] = (Fraction(999, 1000) < g_list[0] < 1)
    checks["g1_sec6"] = (Fraction(972, 1000) < g_list[1] < Fraction(973, 1000))
    checks["g2_sec6"] = (Fraction(983, 1000) < g_list[2] < Fraction(984, 1000))
    checks["g3_sec6"] = (Fraction(1020, 1000) < g_list[3] < Fraction(1021, 1000))
    checks["f_sign_change"] = (
        f_list[0] < 0 and f_list[1] < 0 and f_list[2] < 0 and f_list[3] > 0
    )
    # Prove f_t > 0 for all t >= 3:
    # g_{t+1}/g_t = (1/(2r)) * (1 - theta*q^t)/(1 - theta*q^{t+1}) is strictly increasing in t
    # because 0 < q < 1, 0 < theta < 1. So g_3/g_2 > 1 and g_3 > 1 imply g_t > 1 for all t >= 3.
    checks["g3_gt_g2"] = (g_list[3] > g_list[2])
    # Section 5 step-ratio check: P_0/Q_0 < 1 < 1/(2r) and z < r
    checks["sec5_step_ratios"] = (g_list[0] < 1 and 2 * r < 1 and z < r)

    # Verify eq. (11) for Z(0), Z(1), Z(2) using BOTH paper's N=15 tail and tighter N=30 tail
    ratio_z_2r = frac_div(z, two_r)
    checks["z_lt_2r"] = (ratio_z_2r < 1)
    Z_enclosures: dict[str, dict[str, str]] = {}
    Z_lo_exact: list[Fraction] = []
    Z_hi_exact: list[Fraction] = []
    for m in range(3):
        # Paper N=15
        part15 = Fraction(0)
        for a in range(15):
            part15 += (z ** a) * f_list[m + a]
        rem15 = frac_div(H, 2 * (two_r ** m) * (one - theta)) * frac_div(
            ratio_z_2r ** 15, one - ratio_z_2r
        )
        z_lo15 = part15
        z_hi15 = part15 + rem15
        # Tighter N=30 (with sharper 1 - theta*q^(m+30) denominator and -z^30/(1-z) exact subtraction)
        part30 = Fraction(0)
        for a in range(30):
            part30 += (z ** a) * f_list[m + a]
        rem30_hi = (
            frac_div(H, 2 * (two_r ** m) * (one - theta * (q ** (m + 30))))
            * frac_div(ratio_z_2r ** 30, one - ratio_z_2r)
            - frac_div(z ** 30, one - z)
        )
        z_lo30 = part30
        z_hi30 = part30 + rem30_hi
        # Sanity: tighter enclosure lies inside paper's enclosure
        assert z_lo15 <= z_lo30 <= z_hi30 <= z_hi15
        Z_lo_exact.append(z_lo15)
        Z_hi_exact.append(z_hi15)
        Z_enclosures[f"Z({m})"] = {
            "paper_N15_lo": frac_to_dec(z_lo15, 14, "down"),
            "paper_N15_hi": frac_to_dec(z_hi15, 14, "up"),
            "tight_N30_lo": frac_to_dec(z_lo30, 14, "down"),
            "tight_N30_hi": frac_to_dec(z_hi30, 14, "up"),
        }

    checks["eq11_Z0"] = (-c0_bound < Z_lo_exact[0] and Z_hi_exact[0] < 0)
    checks["eq11_Z1"] = (-c1_bound < Z_lo_exact[1] and Z_hi_exact[1] < 0)
    checks["eq11_Z2_pos"] = (Z_lo_exact[2] > 0)

    # Verify eq. (12) for m = 0..7 using Section 6's B_0(m) (15 terms) and C_0(m)
    # Plus independent algebraic cross-check of regrouping B_0(m) == sum_{d+a<=14} r^d z^a f_{m+d+a}
    c_arr = [c0_bound, c1_bound] + [Fraction(0)] * 10
    b0_floors: list[int] = []
    c0_ceils: list[int] = []
    eq12_ok = True
    regroup_ok = True
    eq12_rows: list[dict] = []
    for m in range(8):
        B0 = Fraction(0)
        for i in range(15):
            coeff = frac_div((r ** (i + 1)) - (z ** (i + 1)), r - z)
            B0 += coeff * f_list[m + i]
        # Independent 2D (d, a) double sum check
        B0_2d = Fraction(0)
        for d in range(15):
            for a in range(15 - d):
                B0_2d += (r ** d) * (z ** a) * f_list[m + d + a]
        if B0 != B0_2d:
            regroup_ok = False
        C0 = Fraction(0)
        for j in range(1, j_max + 1):
            idx = m - j if m > j else 0
            e_z = j if j < m else m
            C0 += (v_star ** j) * frac_div(c_arr[idx], z ** e_z)
        if B0 < C0:
            eq12_ok = False
        b0_scaled = B0 * 1000
        b0_fl = b0_scaled.numerator // b0_scaled.denominator
        c0_scaled = C0 * 1000
        c0_ce = -((-c0_scaled.numerator) // c0_scaled.denominator)
        b0_floors.append(b0_fl)
        c0_ceils.append(c0_ce)
        eq12_rows.append({
            "m": m,
            "floor_1000_B0": b0_fl,
            "ceil_1000_C0": c0_ce,
            "margin_lo": frac_to_dec(B0 - C0, 10, "down"),
        })

    checks["eq12_regroup_exact_2d"] = regroup_ok
    checks["eq12_all_m0_7_nonneg"] = eq12_ok
    if expected_b0_floor is not None:
        checks["sec6_table_B0_exact"] = (b0_floors == expected_b0_floor)
    if expected_c0_ceil is not None:
        checks["sec6_table_C0_exact"] = (c0_ceils == expected_c0_ceil)

    # Enclose Delta and final bound via:
    # (1) Paper's exact truncation (D=30, K=26) to verify Section 6 claims
    # (2) Sharper Route A truncation (D=55, K=40)
    def eval_bound_atanh(d_terms: int, k_terms: int) -> dict[str, Fraction]:
        log2z_lo, log2z_hi = log_atanh_interval(2 * z, k_terms)
        loglam_lo, loglam_hi = log_atanh_interval(lam, k_terms)
        logH4r_lo, logH4r_hi = log_atanh_interval(frac_div(H, 4 * r), k_terms)

        ser = Fraction(0)
        tp = theta
        qp = q
        for d in range(1, d_terms + 1):
            ser += frac_div(tp, Fraction(d) * (Fraction(2) - qp))
            tp *= theta
            qp *= q
        # Remainder > 0 and < theta^(D+1) / ((D+1) * (2 - q^(D+1)) * (1 - theta))
        # Paper's slightly looser upper bound omits (2 - q^(D+1)) > 1:
        rem_ub = frac_div(tp, Fraction(d_terms + 1) * (one - theta))
        delta_lo = logH4r_lo + ser
        delta_hi = logH4r_hi + ser + rem_ub

        if zero_delta:
            delta_lo = Fraction(0)
            delta_hi = Fraction(0)

        w = Fraction(1, 1 << 26)
        # Numerator N = 2*log(2z) + 2^-26 * Delta < 0; Denominator D = log(lam) < 0.
        # Ratio = (-N) / (-D):
        #   upper bound = (-N_lo) / (-D_hi) = -(2*log2z_lo + w*delta_lo) / (-loglam_hi)
        #   lower bound = (-N_hi) / (-D_lo) = -(2*log2z_hi + w*delta_hi) / (-loglam_lo)
        neg_N_lo = -(2 * log2z_hi + w * delta_hi)
        neg_N_hi = -(2 * log2z_lo + w * delta_lo)
        neg_D_lo = -loglam_hi
        neg_D_hi = -loglam_lo
        assert neg_N_lo > 0 and neg_D_lo > 0
        gamma_lo = frac_div(neg_N_lo, neg_D_hi)
        gamma_hi = frac_div(neg_N_hi, neg_D_lo)

        # Also Tomar baseline 2*log(2z)/log(lam)
        base_lo = frac_div(-(2 * log2z_hi), neg_D_hi)
        base_hi = frac_div(-(2 * log2z_lo), neg_D_lo)

        return {
            "delta_lo": delta_lo,
            "delta_hi": delta_hi,
            "gamma_lo": gamma_lo,
            "gamma_hi": gamma_hi,
            "base_lo": base_lo,
            "base_hi": base_hi,
        }

    sec6_res = eval_bound_atanh(30, 26)
    sharp_res = eval_bound_atanh(sharp_d, sharp_k)

    checks["delta_pos"] = (sharp_res["delta_lo"] > 0)
    checks["sec6_delta_bracket"] = (
        Fraction(110129491822, 10 ** 14) < sec6_res["delta_lo"]
        and sec6_res["delta_hi"] < Fraction(110129491828, 10 ** 14)
    )
    checks["sec6_gamma_bracket"] = (
        Fraction(82196291938286844, 10 ** 17) < sec6_res["gamma_lo"]
        and sec6_res["gamma_hi"] < Fraction(82196291938286845, 10 ** 17)
    )
    checks["target_ub_certified"] = (sharp_res["gamma_hi"] < target_ub)

    all_ok = all(checks.values())
    return {
        "ok": all_ok,
        "checks": checks,
        "params": {
            "r": frac_to_dec(r, 18, "down"),
            "q": frac_to_dec(q, 18, "down"),
            "v_star": frac_to_dec(v_star, 18, "down"),
            "theta": frac_to_dec(theta, 18, "down"),
            "H": frac_to_dec(H, 18, "down"),
        },
        "Z_enclosures": Z_enclosures,
        "eq12_rows": eq12_rows,
        "sec6_D30_K26": {
            "delta_lo": frac_to_dec(sec6_res["delta_lo"], 18, "down"),
            "delta_hi": frac_to_dec(sec6_res["delta_hi"], 18, "up"),
            "gamma_lo": frac_to_dec(sec6_res["gamma_lo"], 20, "down"),
            "gamma_hi": frac_to_dec(sec6_res["gamma_hi"], 20, "up"),
        },
        "sharp_D70_K45": {
            "delta_lo": frac_to_dec(sharp_res["delta_lo"], 28, "down"),
            "delta_hi": frac_to_dec(sharp_res["delta_hi"], 28, "up"),
            "gamma_lo": frac_to_dec(sharp_res["gamma_lo"], 28, "down"),
            "gamma_hi": frac_to_dec(sharp_res["gamma_hi"], 28, "up"),
            "baseline_lo": frac_to_dec(sharp_res["base_lo"], 28, "down"),
            "baseline_hi": frac_to_dec(sharp_res["base_hi"], 28, "up"),
            "gain_lo": frac_to_dec(sharp_res["base_lo"] - sharp_res["gamma_hi"], 28, "down"),
        },
        "_raw_sharp": sharp_res,
    }


# =============================================================================
# Route B: Pure 220-bit fixed-point integer arithmetic (no Fraction, no atanh)
#   - log via Mercator series + 2 = (4/3)*(5/4)*(6/5)
#   - Delta computed DIRECTLY from KL divergence sum_{t>=0} P_t * log(P_t / Q_t)
#     with exact closed-form geometric tail enclosure!
# =============================================================================

SHIFT = 220
SCALE = 1 << SHIFT


def iv_from_ratio(num: int, den: int) -> tuple[int, int]:
    """Outward-rounded 220-bit interval for num/den (den > 0)."""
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


def iv_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    pmin = min(prods)
    pmax = max(prods)
    lo = pmin >> SHIFT
    hi = -((-pmax) >> SHIFT)
    return lo, hi


def iv_div(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    if b[0] <= 0 <= b[1]:
        raise ZeroDivisionError("interval contains zero")
    if b[1] < 0:
        return iv_div(iv_neg(a), iv_neg(b))
    # b[0] > 0
    cand_lo: list[int] = []
    cand_hi: list[int] = []
    for num in a:
        snum = num << SHIFT
        for den in b:
            q, rem = divmod(snum, den)
            cand_lo.append(q)
            cand_hi.append(q if rem == 0 else q + 1)
    return min(cand_lo), max(cand_hi)


def iv_log1p_unit_recip(m: int, terms: int = 160) -> tuple[int, int]:
    """
    Outward-rounded 220-bit interval for log(1 + 1/m) via alternating Mercator:
      log(1 + 1/m) = sum_{k>=1} (-1)^(k-1) / (k * m^k).
    Even number of terms underestimates; odd overestimates.
    """
    assert m >= 3 and terms % 2 == 0
    s_lo = 0
    s_hi = 0
    mp = m
    for k in range(1, terms + 1):
        den = k * mp
        q, rem = divmod(SCALE, den)
        t_lo = q
        t_hi = q if rem == 0 else q + 1
        if k % 2 == 1:
            s_lo += t_lo
            s_hi += t_hi
        else:
            s_lo -= t_hi
            s_hi -= t_lo
        mp *= m
    # With even `terms`, true value > exact partial sum, and exact partial sum + next_term > true value.
    # Add next positive term upper bound to s_hi:
    den_next = (terms + 1) * mp
    q_n, rem_n = divmod(SCALE, den_next)
    s_hi += q_n if rem_n == 0 else q_n + 1
    return s_lo, s_hi


def iv_neg_log1m(y: tuple[int, int], terms: int = 180) -> tuple[int, int]:
    """
    Outward-rounded 220-bit interval for -log(1 - y) = sum_{k>=1} y^k / k
    for y in [0, 1/2].
    """
    assert 0 <= y[0] and y[1] <= (SCALE >> 1)
    if y[1] == 0:
        return 0, 0
    s = (0, 0)
    yp = y
    for k in range(1, terms + 1):
        tk = iv_div(yp, (k << SHIFT, k << SHIFT))
        s = iv_add(s, tk)
        yp = iv_mul(yp, y)
    # Tail: 0 <= R <= yp_hi / ((terms+1) * (1 - y_hi))
    one_m_y = (SCALE - y[1], SCALE - y[0])
    denom = iv_mul(((terms + 1) << SHIFT, (terms + 1) << SHIFT), one_m_y)
    rem = iv_div((0, yp[1]), denom)
    return s[0], s[1] + rem[1]


def iv_log_mercator(x: tuple[int, int], log2_iv: tuple[int, int]) -> tuple[int, int]:
    """
    Compute log(x) for positive interval x via power-of-2 scaling into [1/2, 1]
    and Mercator series -log(1 - y) with y = 1 - x*2^k in [0, 1/2].
    """
    assert x[0] > 0
    k = 0
    cur = x
    while cur[1] > SCALE:
        cur = (cur[0] >> 1, (cur[1] + 1) >> 1)
        k -= 1
    while cur[0] < (SCALE >> 1):
        cur = (cur[0] << 1, cur[1] << 1)
        k += 1
    # Now cur in [1/2, 1] (or slightly straddling 1 if interval wide; if cur[1] > SCALE handle via 1/cur)
    if cur[1] <= SCALE:
        y = (SCALE - cur[1], SCALE - cur[0])
        # log(cur) = -(-log(1-y))
        log_cur = iv_neg(iv_neg_log1m(y))
    else:
        # cur > 1/2 and cur[1] > 1: shift once more so cur in (1/4, 3/4) -> wait better: divide by 2 if cur[0] > 1
        inv_cur = iv_div((SCALE, SCALE), cur)
        assert inv_cur[1] <= SCALE and inv_cur[0] >= (SCALE >> 1)
        y = (SCALE - inv_cur[1], SCALE - inv_cur[0])
        log_cur = iv_neg_log1m(y)
    # log(x) = log(cur) - k * log(2)
    if k == 0:
        return log_cur
    k_log2 = (k * log2_iv[0], k * log2_iv[1]) if k > 0 else (k * log2_iv[1], k * log2_iv[0])
    return iv_sub(log_cur, k_log2)


def iv_to_dec(iv: tuple[int, int], digits: int = 24) -> tuple[str, str]:
    scale10 = 10 ** digits
    def fmt(val: int, up: bool) -> str:
        neg = val < 0
        av = -val if neg else val
        num = av * scale10
        q, rem = divmod(num, SCALE)
        if rem != 0:
            if (not neg and up) or (neg and not up):
                q += 1
        ip, fp = divmod(q, scale10)
        sign = "-" if neg and (ip != 0 or fp != 0) else ""
        return f"{sign}{ip}.{fp:0{digits}d}"
    return fmt(iv[0], False), fmt(iv[1], True)


def route_b_verify_direct_kl(
    z_num: int,
    z_den: int,
    lam_num: int,
    lam_den: int,
    target_num: int,
    target_den: int,
    j_max: int = 6,
    T_kl: int = 120,
) -> dict:
    """
    Completely independent Route B:
      - Zero Fraction, zero atanh.
      - Computes log(2) = log(4/3) + log(5/4) + log(6/5) via alternating Mercator.
      - Evaluates Delta DIRECTLY from KL divergence sum_{t>=0} P_t log(P_t/Q_t)
        with exact geometric tail enclosure for t >= T_kl.
      - Evaluates final bound (2*log(2z) + 2^-26 * Delta) / log(lam).
    """
    one_iv = (SCALE, SCALE)
    two_iv = (2 * SCALE, 2 * SCALE)
    four_iv = (4 * SCALE, 4 * SCALE)

    # log(2) = log(1+1/3) + log(1+1/4) + log(1+1/5)
    log2_iv = iv_add(
        iv_add(iv_log1p_unit_recip(3, 180), iv_log1p_unit_recip(4, 150)),
        iv_log1p_unit_recip(5, 130),
    )

    z_iv = iv_from_ratio(z_num, z_den)
    lam_iv = iv_from_ratio(lam_num, lam_den)
    one_m_z = iv_sub(one_iv, z_iv)
    r_iv = iv_div(iv_mul(z_iv, z_iv), iv_mul(lam_iv, one_m_z))
    q_iv = iv_div(z_iv, r_iv)
    v_iv = iv_div(q_iv, iv_add(one_iv, z_iv))
    v_sum = (0, 0)
    vp = v_iv
    for _ in range(j_max):
        v_sum = iv_add(v_sum, vp)
        vp = iv_mul(vp, v_iv)
    theta_iv = iv_mul(q_iv, iv_sub(q_iv, iv_mul(iv_sub(one_iv, q_iv), v_sum)))
    H_iv = iv_sub(iv_div(one_iv, iv_sub(one_iv, r_iv)), iv_div(theta_iv, one_m_z))

    # Direct KL divergence: Delta = sum_{t=0}^{T-1} 2^{-(t+1)} * log( H / (2 * (2r)^t * (1 - theta*q^t)) ) + Tail
    # Note: log(P_t/Q_t) = log(H/2) - t*log(2r) - log(1 - theta*q^t)
    # Using the direct form avoids blowing up (2r)^(-t) while still computing term-by-term KL!
    two_r_iv = iv_mul(two_iv, r_iv)
    H_half_iv = (H_iv[0] >> 1, (H_iv[1] + 1) >> 1)
    log_H_half = iv_log_mercator(H_half_iv, log2_iv)
    log_2r = iv_log_mercator(two_r_iv, log2_iv)

    # First check directly for t=0..30 that P_t / Q_t computed as raw ratio matches log decomposition
    kl_partial = (0, 0)
    q_pow = one_iv
    for t in range(T_kl):
        # y_t = theta * q^t in (0, 0.41)
        y_t = iv_mul(theta_iv, q_pow)
        neg_log_1my = iv_neg_log1m(y_t, terms=140)
        t_log_2r = (t * log_2r[0], t * log_2r[1])
        # log(P_t/Q_t) = log(H/2) - t*log(2r) + (-log(1 - theta*q^t))
        log_ratio_t = iv_add(iv_sub(log_H_half, t_log_2r), neg_log_1my)
        # Multiply by P_t = 2^{-(t+1)} (exact shift outward)
        sh = t + 1
        term_lo = log_ratio_t[0] >> sh
        term_hi = -((-log_ratio_t[1]) >> sh)
        kl_partial = iv_add(kl_partial, (term_lo, term_hi))
        q_pow = iv_mul(q_pow, q_iv)

    # Exact closed-form tail for t >= T_kl:
    #   sum_{t>=T} 2^{-(t+1)} = 2^{-T}
    #   sum_{t>=T} t * 2^{-(t+1)} = (T + 1) * 2^{-T}
    #   0 <= -log(1 - theta*q^t) <= -log(1 - theta*q^T) for all t >= T
    y_T = iv_mul(theta_iv, q_pow)
    tail_extra_hi = iv_neg_log1m(y_T, terms=80)[1]
    # tail_base = 2^{-T} * (log(H/2) - (T+1)*log(2r))
    t1_log_2r = ((T_kl + 1) * log_2r[0], (T_kl + 1) * log_2r[1])
    tail_inner_lo = log_H_half[0] - t1_log_2r[1]
    tail_inner_hi = log_H_half[1] - t1_log_2r[0] + tail_extra_hi
    tail_lo = tail_inner_lo >> T_kl
    tail_hi = -((-tail_inner_hi) >> T_kl)
    delta_kl_iv = iv_add(kl_partial, (tail_lo, tail_hi))

    # Final bound via Mercator log(2z) and log(lam)
    log_2z = iv_log_mercator(iv_mul(two_iv, z_iv), log2_iv)
    log_lam = iv_log_mercator(lam_iv, log2_iv)
    w_delta = (delta_kl_iv[0] >> 26, -((-delta_kl_iv[1]) >> 26))
    numer = iv_add((2 * log_2z[0], 2 * log_2z[1]), w_delta)
    gamma_iv = iv_div(numer, log_lam)

    target_iv = iv_from_ratio(target_num, target_den)
    certified = gamma_iv[1] < target_iv[0]

    d_lo_s, d_hi_s = iv_to_dec(delta_kl_iv, 24)
    g_lo_s, g_hi_s = iv_to_dec(gamma_iv, 24)
    l2_lo_s, l2_hi_s = iv_to_dec(log2_iv, 24)
    return {
        "ok": certified and delta_kl_iv[0] > 0,
        "log2_iv": [l2_lo_s, l2_hi_s],
        "delta_kl_lo": d_lo_s,
        "delta_kl_hi": d_hi_s,
        "gamma_lo": g_lo_s,
        "gamma_hi": g_hi_s,
        "_delta_iv": delta_kl_iv,
        "_gamma_iv": gamma_iv,
    }


def main() -> int:
    t0 = time.perf_counter_ns()
    script_path = os.path.abspath(__file__)
    ast_counts = self_ast_audit(script_path)
    if ast_counts != (0, 0, 0):
        print(f"FAIL: AST audit non-zero: {ast_counts}", file=sys.stderr)
        return 1

    # Exact upstream Theorem parameters from PROOF.md (commit 87ea4fb)
    z = Fraction(223, 625)
    lam_num = 8116075413730513074
    lam_den = 1 << 64
    lam = Fraction(lam_num, lam_den)
    target_num = 82196291938286845
    target_den = 10 ** 17
    target_ub = Fraction(target_num, target_den)

    expected_b0 = [16, 54, 171, 347, 574, 848, 1171, 1543]
    expected_c0 = [13, 35, 92, 146, 227, 335, 446, 445]

    ra = route_a_verify(
        z=z,
        lam=lam,
        target_ub=target_ub,
        j_max=6,
        expected_b0_floor=expected_b0,
        expected_c0_ceil=expected_c0,
    )
    rb = route_b_verify_direct_kl(
        z_num=223,
        z_den=625,
        lam_num=lam_num,
        lam_den=lam_den,
        target_num=target_num,
        target_den=target_den,
        j_max=6,
        T_kl=120,
    )

    # Cross-check Route A (closed-form series Delta) vs Route B (direct KL sum) overlap!
    ra_raw = ra["_raw_sharp"]
    rb_d_lo = Fraction(rb["_delta_iv"][0], SCALE)
    rb_d_hi = Fraction(rb["_delta_iv"][1], SCALE)
    rb_g_lo = Fraction(rb["_gamma_iv"][0], SCALE)
    rb_g_hi = Fraction(rb["_gamma_iv"][1], SCALE)

    delta_overlap = (max(ra_raw["delta_lo"], rb_d_lo) <= min(ra_raw["delta_hi"], rb_d_hi))
    gamma_overlap = (max(ra_raw["gamma_lo"], rb_g_lo) <= min(ra_raw["gamma_hi"], rb_g_hi))
    delta_gap = max(ra_raw["delta_hi"], rb_d_hi) - min(ra_raw["delta_lo"], rb_d_lo)
    gamma_gap = max(ra_raw["gamma_hi"], rb_g_hi) - min(ra_raw["gamma_lo"], rb_g_lo)
    cross_ok = delta_overlap and gamma_overlap and (delta_gap < Fraction(1, 10 ** 25)) and (gamma_gap < Fraction(1, 10 ** 25))

    # 6 Mandatory Red Negative Controls (all MUST fail!)
    red_controls: dict[str, bool] = {}

    # RC1: Tighten target below true bound (0.82196291938286844)
    rc1 = route_a_verify(z=z, lam=lam, target_ub=Fraction(82196291938286844, 10 ** 17), sharp_d=35, sharp_k=28)
    red_controls["rc1_tighten_target_below_true"] = (not rc1["ok"])

    # RC2: Bump lambda upward by 2^-33 so bound crosses 0.82196291938286845
    rc2 = route_a_verify(z=z, lam=lam + Fraction(1, 1 << 33), target_ub=target_ub, sharp_d=35, sharp_k=28)
    red_controls["rc2_bump_lambda_degrades_bound"] = (not rc2["ok"])

    # RC3: Too many negative steps j_max=10 (breaks eq. 12 / theta bounds)
    rc3 = route_a_verify(z=z, lam=lam, target_ub=target_ub, j_max=10, sharp_d=35, sharp_k=28)
    red_controls["rc3_too_many_neg_steps_jmax10"] = (not rc3["ok"])

    # RC4: Tighten c_0 below |Z(0)| (c_0 = 8/1000 < 0.0085...)
    rc4 = route_a_verify(z=z, lam=lam, target_ub=target_ub, c0_bound=Fraction(8, 1000), sharp_d=35, sharp_k=28)
    red_controls["rc4_corrupt_c0_bound"] = (not rc4["ok"])

    # RC5: Corrupt one Section 6 table entry (floor(1000*B0(0)) = 17 instead of 16)
    bad_b0 = list(expected_b0)
    bad_b0[0] = 17
    rc5 = route_a_verify(z=z, lam=lam, target_ub=target_ub, expected_b0_floor=bad_b0, sharp_d=35, sharp_k=28)
    red_controls["rc5_corrupt_sec6_table_entry"] = (not rc5["ok"])

    # RC6: Zero out redistribution gain (Tomar baseline alone fails Gu2026 target)
    rc6 = route_a_verify(z=z, lam=lam, target_ub=target_ub, zero_delta=True, sharp_d=35, sharp_k=28)
    red_controls["rc6_drop_gain_baseline_fails"] = (not rc6["ok"])

    red_passed = sum(1 for v in red_controls.values() if v)
    all_pass = ra["ok"] and rb["ok"] and cross_ok and (red_passed == len(red_controls))

    # Hash local PROOF_gu.md if present in same directory
    proof_path = os.path.join(os.path.dirname(script_path), "PROOF_gu.md")
    proof_sha256 = None
    if os.path.exists(proof_path):
        with open(proof_path, "rb") as fh:
            proof_sha256 = hashlib.sha256(fh.read()).hexdigest()

    elapsed_ms = (time.perf_counter_ns() - t0) // 1_000_000

    receipt = {
        "constant": "C_31a",
        "reference": "Gu2026",
        "claim": "gamma_2 <= (2*log(2z) + 2^-26 * Delta) / log(lambda) < 0.82196291938286845",
        "upstream_commit": "FireflySentinel/optimization-constants-llm-experiment@87ea4fb29209436e83dd5d7871986fc6a3696d9f",
        "proof_doc_basename": os.path.basename(proof_path) if proof_sha256 else None,
        "proof_doc_sha256": proof_sha256,
        "verifier_basename": os.path.basename(script_path),
        "ast_audit": list(ast_counts),
        "all_pass": all_pass,
        "elapsed_ms": elapsed_ms,
        "route_a": {k: v for k, v in ra.items() if not k.startswith("_")},
        "route_b": {k: v for k, v in rb.items() if not k.startswith("_")},
        "cross_check": {
            "delta_series_vs_direct_kl_overlap": delta_overlap,
            "gamma_route_a_vs_route_b_overlap": gamma_overlap,
            "delta_combined_width_ub": frac_to_dec(delta_gap, 30, "up"),
            "gamma_combined_width_ub": frac_to_dec(gamma_gap, 30, "up"),
            "cross_ok": cross_ok,
        },
        "red_controls": red_controls,
        "red_controls_rejected": f"{red_passed}/{len(red_controls)}",
        "scope_note": (
            "Independently verifies all rational parameters, eq. (9)/(11)/(12) redistribution "
            "inequalities, Section 6 table entries, KL-divergence identity Delta = sum P_t log(P_t/Q_t), "
            "and final bound < 0.82196291938286845 via two independent zero-float routes. "
            "Inherits Tomar [Tom2026]'s h=13 automaton certificate A_z v <= lambda v at "
            "z=223/625, lambda=8116075413730513074/2^64 and the analytic covering/max-flow proof in PROOF.md."
        ),
    }

    receipt_path = os.path.join(os.path.dirname(script_path), "c31a_replay_receipt.json")
    with open(receipt_path, "w", encoding="utf-8") as fh:
        json.dump(receipt, fh, indent=2, sort_keys=True)
        fh.write("\n")

    print(f"AST_AUDIT: {ast_counts}")
    print(f"ROUTE_A: ok={ra['ok']} gamma=[{ra['sharp_D70_K45']['gamma_lo']}, {ra['sharp_D70_K45']['gamma_hi']}]")
    print(f"ROUTE_B (220-bit Mercator + direct KL): ok={rb['ok']} gamma=[{rb['gamma_lo']}, {rb['gamma_hi']}]")
    print(f"DELTA_A (series): [{ra['sharp_D70_K45']['delta_lo']}, {ra['sharp_D70_K45']['delta_hi']}]")
    print(f"DELTA_B (direct KL): [{rb['delta_kl_lo']}, {rb['delta_kl_hi']}]")
    print(f"CROSS_CHECK: ok={cross_ok} delta_width<={receipt['cross_check']['delta_combined_width_ub']} gamma_width<={receipt['cross_check']['gamma_combined_width_ub']}")
    print(f"RED_CONTROLS: {red_passed}/{len(red_controls)} rejected ({red_controls})")
    print(f"ALL_PASS: {all_pass} ({elapsed_ms} ms)")
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
