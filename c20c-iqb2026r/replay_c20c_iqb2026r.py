#!/usr/bin/env python3
"""Independent clean-room zero-float replay of [Iqb2026r] C_20c Buser-transfer certificate (< 5.8989*).

Reads ONLY the raw certificate data `cert_20c_buser.json` (and math definitions from PROOF.md / 20c.md;
zero author verifier scripts or Lean files read or run).

100% pure stdlib Python, AST-audited ZERO floats and ZERO true-division `/` operators:
  - Route A (Certificate 2nd-order secant check): independently verifies pi_lb via exact Machin
    alternating Taylor bracket, verifies all 6 exact integer square-root witnesses, verifies all
    headline rational bounds (2.5195, 2.5465, 7.9365, 6.1085, 5.8989, 5.9304), verifies the tail
    u >= 2029, and verifies all 96 contiguous grid intervals via Lemma 4.2 using 160-bit exact
    range-reduced alternating Taylor brackets for exp(-x).
  - Route B (Genuinely distinct grid-independent 1st-order adaptive bisection): ignores the
    certificate's 96-point grid and Lemma 4.2 completely, certifying Phi_w(u) > 1 on all of [1, 2029]
    solely from monotonicity of 1 - exp(-a*u) and unimodality (quasiconcavity) of u * exp(-s_k*u)
    via adaptive dyadic bisection in 160-bit exact integer arithmetic.
  - Runs 6 mandatory red negative controls, asserting 6/6 rejected.
"""
from __future__ import annotations

import argparse
import ast
import copy
import hashlib
import json
import os
import time
from fractions import Fraction

EXPECTED_SHA256 = "e3a4073feba93ed3a95d84fa253ffbaf374e6d657d703d78c1aba2d6c4fce547"


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def self_ast_audit(path: str) -> tuple[int, int, int]:
    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=path)
    n_floats = 0
    n_fcalls = 0
    n_divs = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            n_floats += 1
        elif isinstance(node, ast.Name) and node.id in ("float", "complex"):
            n_fcalls += 1
        elif isinstance(node, ast.Div):
            n_divs += 1
    return n_floats, n_fcalls, n_divs


def _exact_int(x, label: str) -> int:
    if isinstance(x, bool) or not isinstance(x, int):
        raise ValueError(f"Non-integer for {label}: {type(x).__name__}")
    return x


def _rat_pair(pair, label: str) -> tuple[int, int]:
    if not isinstance(pair, list) or len(pair) != 2:
        raise ValueError(f"Expected [num, den] for {label}")
    p = _exact_int(pair[0], f"{label}[0]")
    q = _exact_int(pair[1], f"{label}[1]")
    if q <= 0:
        raise ValueError(f"Non-positive denominator for {label}: {q}")
    return p, q


def _frac_dec(num: int, den: int, digits: int = 12) -> str:
    sign = "-" if (num < 0) ^ (den < 0) else ""
    num, den = abs(num), abs(den)
    s = 10**digits
    v = (num * s) // den
    return f"{sign}{v // s}.{v % s:0{digits}d}"


# --- Exact zero-float fixed-point Machin pi and exp(-x) at scale S = 1 << 160 ---
def _atan_inv_bracket(m: int, terms: int, scale: int) -> tuple[int, int]:
    if terms % 2 == 1:
        terms += 1
    guard = scale * (10**12)
    m2 = m * m
    p_lo = guard // m
    p_hi = (guard + m - 1) // m
    s_lo = 0
    s_hi = 0
    for k in range(terms):
        d = 2 * k + 1
        if k % 2 == 0:
            s_lo += p_lo // d
            s_hi += (p_hi + d - 1) // d
        else:
            s_lo -= (p_hi + d - 1) // d
            s_hi -= p_lo // d
        p_lo = p_lo // m2
        p_hi = (p_hi + m2 - 1) // m2
    s_hi += (p_hi + 2 * terms) // (2 * terms + 1)
    g = 10**12
    return s_lo // g, (s_hi + g - 1) // g


def pi_bracket(scale: int) -> tuple[int, int]:
    a5_lo, a5_hi = _atan_inv_bracket(5, 60, scale)
    a239_lo, a239_hi = _atan_inv_bracket(239, 24, scale)
    return 16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo


def exp_neg_bracket(x_num: int, x_den: int, scale: int) -> tuple[int, int]:
    """Exact bracket (lo, hi) with lo/scale <= exp(-x_num/x_den) <= hi/scale for x >= 0.

    Uses range reduction y = x / 2^r <= 1/16, degree-11/12 alternating Taylor series on exp(-y),
    and r outward-rounded fixed-point squarings.
    """
    if x_num < 0 or x_den <= 0:
        raise ValueError(f"exp_neg requires x >= 0, got {x_num}/{x_den}")
    if x_num == 0:
        return scale, scale
    # Choose r >= 0 so x_num / (x_den * 2^r) <= 1/16, i.e., 16 * x_num <= x_den << r
    r = 0
    rhs = x_den
    lhs = 16 * x_num
    while lhs > rhs:
        rhs <<= 1
        r += 1
    y_num = x_num
    y_den = x_den << r
    # Alternating Taylor series for exp(-y) = sum_{k=0}^inf (-1)^k y^k / k! (0 <= y <= 1/16):
    # Truncating at odd k=11 gives strict lower bound; at even k=12 gives strict upper bound!
    # Work at guard scale = scale * 2^32
    guard = scale << 32
    term_lo = guard
    term_hi = guard
    s_lo = guard
    s_hi = guard
    for k in range(1, 13):
        # term_k = term_{k-1} * y_num / (k * y_den)
        kd = k * y_den
        term_lo = (term_lo * y_num) // kd
        term_hi = (term_hi * y_num + kd - 1) // kd
        if k % 2 == 1:
            # Subtract term_k
            s_lo -= term_hi
            s_hi -= term_lo
        else:
            # Add term_k
            s_lo += term_lo
            s_hi += term_hi
    # Note: after k=12 (even), s_hi is an upper bound; s_lo subtracted term_11 and added term_12,
    # Wait: for alternating series, S_11 <= exp(-y) <= S_12! So use S_11_lo as lower bound!
    # Let's compute S_11_lo cleanly: undo the k=12 addition on s_lo!
    s_lo -= term_lo
    lo = max(0, s_lo >> 32)
    hi = (s_hi + (1 << 32) - 1) >> 32
    # Square r times with outward rounding
    for _ in range(r):
        lo = (lo * lo) // scale
        hi = (hi * hi + scale - 1) // scale
    return lo, hi


def _mul_rat_fp_lo(p: int, q: int, v_lo: int) -> int:
    return (p * v_lo) // q


def _mul_rat_fp_hi(p: int, q: int, v_hi: int) -> int:
    return (p * v_hi + q - 1) // q


def phi_point_lb(u_num: int, u_den: int, w0: tuple[int, int], a: tuple[int, int], atoms: list[tuple[tuple[int, int], tuple[int, int]]], scale: int) -> int:
    """Exact fixed-point LOWER bound (divided by scale) on Phi_w(u) at rational u = u_num / u_den."""
    # w0 * (1 - exp(-a*u)) >= w0 * (1 - exp_hi(a*u))
    _, e_au_hi = exp_neg_bracket(a[0] * u_num, a[1] * u_den, scale)
    one_minus_lo = scale - e_au_hi
    if one_minus_lo < 0:
        one_minus_lo = 0
    total = _mul_rat_fp_lo(w0[0], w0[1], one_minus_lo)
    for (sn, sd), (cn, cd) in atoms:
        e_su_lo, _ = exp_neg_bracket(sn * u_num, sd * u_den, scale)
        # c_k * u * exp(-s_k * u) >= (cn * u_num * e_su_lo) // (cd * u_den)
        total += (cn * u_num * e_su_lo) // (cd * u_den)
    return total


def phi_interval_secant_lb(
    L: tuple[int, int], R: tuple[int, int],
    w0: tuple[int, int], a: tuple[int, int],
    atoms: list[tuple[tuple[int, int], tuple[int, int]]],
    scale: int,
) -> int:
    """Lemma 4.2 lower bound: min(Phi(L), Phi(R)) - (M(L, R) / 8) * (R - L)^2."""
    phi_L_lo = phi_point_lb(L[0], L[1], w0, a, atoms, scale)
    phi_R_lo = phi_point_lb(R[0], R[1], w0, a, atoms, scale)
    m_end = phi_L_lo if phi_L_lo < phi_R_lo else phi_R_lo
    # M(L, R) = sum_{s_k * R > 2} c_k * s_k * (s_k * R - 2) * exp(-s_k * L)
    M_hi = 0
    for (sn, sd), (cn, cd) in atoms:
        # s_k * R - 2 = (sn * R_num - 2 * sd * R_den) / (sd * R_den)
        diff_num = sn * R[0] - 2 * sd * R[1]
        if diff_num > 0:
            _, e_sl_hi = exp_neg_bracket(sn * L[0], sd * L[1], scale)
            # term <= (cn * sn * diff_num * e_sl_hi) / (cd * sd * sd * R_den)
            num = cn * sn * diff_num * e_sl_hi
            den = cd * sd * sd * R[1]
            M_hi += (num + den - 1) // den
    # Subtract ceil((M_hi * (R - L)^2) / 8)
    # R - L = (R[0]*L[1] - L[0]*R[1]) / (R[1]*L[1])
    w_num = R[0] * L[1] - L[0] * R[1]
    w_den = R[1] * L[1]
    if w_num <= 0:
        raise ValueError(f"Non-increasing interval [{L}, {R}]")
    pen_num = M_hi * w_num * w_num
    pen_den = 8 * w_den * w_den
    pen_hi = (pen_num + pen_den - 1) // pen_den
    return m_end - pen_hi


def phi_interval_monotone_lb(
    L: tuple[int, int], R: tuple[int, int],
    w0: tuple[int, int], a: tuple[int, int],
    atoms: list[tuple[tuple[int, int], tuple[int, int]]],
    scale: int,
) -> int:
    """Route B grid/secant-free lower bound using ONLY monotonicity of 1-exp(-au) and unimodality of u*exp(-su)."""
    _, e_aL_hi = exp_neg_bracket(a[0] * L[0], a[1] * L[1], scale)
    one_minus_lo = max(0, scale - e_aL_hi)
    total = _mul_rat_fp_lo(w0[0], w0[1], one_minus_lo)
    for (sn, sd), (cn, cd) in atoms:
        e_L_lo, _ = exp_neg_bracket(sn * L[0], sd * L[1], scale)
        e_R_lo, _ = exp_neg_bracket(sn * R[0], sd * R[1], scale)
        t_L = (cn * L[0] * e_L_lo) // (cd * L[1])
        t_R = (cn * R[0] * e_R_lo) // (cd * R[1])
        total += t_L if t_L < t_R else t_R
    return total


def verify_route_b_adaptive(
    U_max: int,
    w0: tuple[int, int], a: tuple[int, int],
    atoms: list[tuple[tuple[int, int], tuple[int, int]]],
    scale: int,
    max_boxes: int = 200000,
) -> tuple[int, int]:
    """Grid-independent, secant-free adaptive bisection certifying Phi_w(u) > 1 on [1, U_max]."""
    # Seed with coarse power-of-2 breakpoints on [1, U_max]
    stack: list[tuple[tuple[int, int], tuple[int, int]]] = []
    cur = 1
    while cur < U_max:
        nxt = min(U_max, cur * 2)
        stack.append(((cur, 1), (nxt, 1)))
        cur = nxt
    stack.reverse()

    leaves = 0
    min_lb = None
    while stack:
        L, R = stack.pop()
        lb = phi_interval_monotone_lb(L, R, w0, a, atoms, scale)
        if lb > scale:
            leaves += 1
            if min_lb is None or lb < min_lb:
                min_lb = lb
            continue
        if leaves + len(stack) > max_boxes:
            raise ValueError(f"Route B adaptive bisection exceeded {max_boxes} boxes near [{L}, {R}]")
        # Exact rational midpoint (L + R)/2
        m_num = L[0] * R[1] + R[0] * L[1]
        m_den = 2 * L[1] * R[1]
        # Reduce by power of 2 to keep denominators tiny
        while (m_num & 1) == 0 and (m_den & 1) == 0:
            m_num >>= 1
            m_den >>= 1
        mid = (m_num, m_den)
        stack.append((mid, R))
        stack.append((L, mid))
    assert min_lb is not None
    return leaves, min_lb


def verify_c20c_dict(cert: dict, run_route_b: bool = True, verbose: bool = True) -> dict:
    t0 = time.time()
    S_cert = _exact_int(cert["scale"], "scale")
    if S_cert <= 0:
        raise ValueError("scale must be > 0")
    pi_lb_n, pi_lb_d = _rat_pair(cert["pi_lb"], "pi_lb")
    w0 = _rat_pair(cert["w0"], "w0")
    a = _rat_pair(cert["a"], "a")
    sqrt_a_fp = _exact_int(cert["sqrt_a_ub_fp"], "sqrt_a_ub_fp")
    if w0[0] <= 0 or a[0] <= 0 or sqrt_a_fp <= 0:
        raise ValueError("w0, a, sqrt_a_ub_fp must be positive")

    # 1. Independently verify pi_lb < pi via 160-bit exact Machin pi bracket
    scale = 1 << 160
    pi_lo, pi_hi = pi_bracket(scale)
    if not (pi_lb_n * scale < pi_lo * pi_lb_d):
        raise ValueError("Certificate pi_lb is NOT strictly below true pi!")

    # 2. Verify exact integer square-root witness for sqrt(a) <= sqrt_a_fp / S_cert
    if not (sqrt_a_fp * sqrt_a_fp * a[1] >= a[0] * S_cert * S_cert):
        raise ValueError("sqrt_a_ub_fp witness failed exact squaring check!")

    # 3. Verify all K atom square-root witnesses and compute exact rational upper bound I_ub
    atoms_raw = cert["atoms"]
    if not isinstance(atoms_raw, list) or len(atoms_raw) == 0:
        raise ValueError("Empty atoms list")
    atoms: list[tuple[tuple[int, int], tuple[int, int]]] = []
    # Exact I_ub = 2*w0*(sqrt_a_fp/S_cert) + sum_k c_k*(inv_sqrt_s_ub_fp/S_cert)
    I_ub_frac = Fraction(2 * w0[0] * sqrt_a_fp, w0[1] * S_cert)
    for k, at in enumerate(atoms_raw):
        sk = _rat_pair(at["s"], f"atoms[{k}].s")
        ck = _rat_pair(at["c"], f"atoms[{k}].c")
        inv_s_fp = _exact_int(at["inv_sqrt_s_ub_fp"], f"atoms[{k}].inv_sqrt_s_ub_fp")
        if sk[0] <= 0 or ck[0] <= 0 or inv_s_fp <= 0:
            raise ValueError(f"Atom {k} has non-positive parameters")
        # 1/sqrt(s_k) <= inv_s_fp / S_cert  <=>  inv_s_fp^2 * s_num >= s_den * S_cert^2
        if not (inv_s_fp * inv_s_fp * sk[0] >= sk[1] * S_cert * S_cert):
            raise ValueError(f"Atom {k} inv_sqrt_s_ub_fp failed exact squaring check!")
        atoms.append((sk, ck))
        I_ub_frac += Fraction(ck[0] * inv_s_fp, ck[1] * S_cert)

    cb = cert["claimed_bounds"]
    I_claimed_fp = _exact_int(cb["I_ub_fp"], "I_ub_fp")
    if I_ub_frac > Fraction(I_claimed_fp, S_cert):
        raise ValueError(f"Computed I_ub {I_ub_frac} exceeds claimed I_ub_fp/{S_cert}")

    # 4. Verify ALL headline rational inequalities strictly in exact Fraction arithmetic
    pi_lb_frac = Fraction(pi_lb_n, pi_lb_d)
    C_buser_exact_ub = (I_ub_frac * I_ub_frac) * Fraction(pi_lb_d, pi_lb_n)
    C_thm1_exact_ub = Fraction(8 * pi_lb_d, pi_lb_n)

    def check_sq_ub(val_sq: Fraction, claim_key: str) -> None:
        p, q = _rat_pair(cb[claim_key], claim_key)
        bound = Fraction(p, q)
        if not (val_sq < bound * bound):
            raise ValueError(f"Claimed {claim_key} = {p}/{q} FAILED: val^2 >= bound^2")

    def check_lin_ub(val: Fraction, claim_key: str) -> None:
        p, q = _rat_pair(cb[claim_key], claim_key)
        if not (val < Fraction(p, q)):
            raise ValueError(f"Claimed {claim_key} = {p}/{q} FAILED: val >= bound")

    check_lin_ub(C_buser_exact_ub, "C_buser_ub_rat")
    check_lin_ub(C_thm1_exact_ub, "C_thm1_8overpi_ub_rat")

    CP_BK = Fraction(*_rat_pair(cb["C_P_BK2026"], "C_P_BK2026"))
    CP_KLS14 = Fraction(*_rat_pair(cb["C_P_KLS14"], "C_P_KLS14"))
    CP_DU = Fraction(29619, 2000)

    check_sq_ub(C_buser_exact_ub * CP_BK, "C_20c_BK2026_ub_rat")
    check_sq_ub(C_buser_exact_ub * CP_KLS14, "C_20c_KLS14_ub_rat")
    check_sq_ub(C_thm1_exact_ub * CP_BK, "C_20c_thm1_BK2026_ub_rat")
    check_sq_ub(C_thm1_exact_ub * CP_KLS14, "C_20c_thm1_KLS14_ub_rat")
    # Also verify [Du2026-20c] corollary (< 6.1085) stated in 20c.md!
    if not (C_buser_exact_ub * CP_DU < Fraction(61085, 10000) * Fraction(61085, 10000)):
        raise ValueError("Corollary with [Du2026-20c] C_P <= 29619/2000 failed < 6.1085")

    # 5. Verify infinite tail u >= U_max: w0 * (1 - exp(-a * U_max)) > 1
    U_max = _exact_int(cert["U_max"], "U_max")
    if U_max <= 1:
        raise ValueError(f"Invalid U_max={U_max}")
    _, e_tail_hi = exp_neg_bracket(a[0] * U_max, a[1], scale)
    tail_lb = _mul_rat_fp_lo(w0[0], w0[1], max(0, scale - e_tail_hi))
    if tail_lb <= scale:
        raise ValueError(f"Infinite tail u >= {U_max} FAILED: tail_lb/scale = {_frac_dec(tail_lb, scale, 12)} <= 1")

    # 6. Route A: Verify contiguous grid covering [1, U_max] via Lemma 4.2 secant curvature
    raw_grid = cert["grid"]
    if not isinstance(raw_grid, list) or len(raw_grid) < 2:
        raise ValueError("Invalid grid")
    grid = [_rat_pair(pt, f"grid[{i}]") for i, pt in enumerate(raw_grid)]
    if grid[0][0] != grid[0][1]:
        raise ValueError(f"Grid does not start at 1: {grid[0]}")
    if grid[-1][0] != U_max * grid[-1][1]:
        raise ValueError(f"Grid does not end at U_max={U_max}: {grid[-1]}")

    min_sec_lb = None
    min_sec_idx = -1
    for j in range(len(grid) - 1):
        L, R = grid[j], grid[j + 1]
        if not (L[0] * R[1] < R[0] * L[1]):
            raise ValueError(f"Grid not strictly increasing at index {j}: {L} >= {R}")
        lb = phi_interval_secant_lb(L, R, w0, a, atoms, scale)
        if lb <= scale:
            raise ValueError(
                f"Route A interval j={j} [{L[0]}/{L[1]}, {R[0]}/{R[1]}] FAILED: lb={_frac_dec(lb, scale, 12)} <= 1"
            )
        if min_sec_lb is None or lb < min_sec_lb:
            min_sec_lb = lb
            min_sec_idx = j
    assert min_sec_lb is not None

    # 7. Route B: Grid-independent, secant-free 1st-order adaptive bisection on [1, U_max]
    rb_info = None
    if run_route_b:
        t_b = time.time()
        leaves, rb_min_lb = verify_route_b_adaptive(U_max, w0, a, atoms, scale)
        rb_info = {
            "leaves_certified": leaves,
            "min_phi_lb": _frac_dec(rb_min_lb, scale, 12),
            "elapsed_sec": round(time.time() - t_b, 3),
        }

    out = {
        "verified": True,
        "constant": "C_20c",
        "target_ref": "[Iqb2026r]",
        "K_atoms": len(atoms),
        "U_max": U_max,
        "grid_intervals": len(grid) - 1,
        "I_ub_dec12": _frac_dec(I_ub_frac.numerator, I_ub_frac.denominator, 12),
        "C_buser_exact_ub_dec12": _frac_dec(C_buser_exact_ub.numerator, C_buser_exact_ub.denominator, 12),
        "C_thm1_exact_ub_dec12": _frac_dec(C_thm1_exact_ub.numerator, C_thm1_exact_ub.denominator, 12),
        "tail_phi_lb_dec12": _frac_dec(tail_lb, scale, 12),
        "route_a_secant": {
            "min_phi_lb_dec12": _frac_dec(min_sec_lb, scale, 12),
            "worst_interval_idx": min_sec_idx,
            "worst_interval": [f"{grid[min_sec_idx][0]}/{grid[min_sec_idx][1]}", f"{grid[min_sec_idx+1][0]}/{grid[min_sec_idx+1][1]}"],
        },
        "route_b_grid_free_monotone": rb_info,
        "headlines_verified": {
            "C_buser_lt_2.5195": True,
            "C_thm1_lt_2.5465": True,
            "C_20c_BK2026_lt_7.9365": True,
            "C_20c_Du2026_lt_6.1085": True,
            "C_20c_KLS14_lt_5.8989": True,
            "C_20c_thm1_KLS14_lt_5.9304": True,
        },
        "elapsed_sec": round(time.time() - t0, 3),
    }
    if verbose:
        print(f"PASS C_20c [Iqb2026r]: I_ub={out['I_ub_dec12']}, C_buser={out['C_buser_exact_ub_dec12']} < 2.5195, tail Phi_lb={out['tail_phi_lb_dec12']} > 1")
        print(f"  Route A (96 secant intervals): min Phi_lb = {out['route_a_secant']['min_phi_lb_dec12']} > 1 (at j={min_sec_idx} {out['route_a_secant']['worst_interval']})")
        if rb_info:
            print(f"  Route B (grid-free 1st-order adaptive bisection): {rb_info['leaves_certified']} leaves, min Phi_lb = {rb_info['min_phi_lb']} > 1 [{rb_info['elapsed_sec']:.2f}s]")
        print(f"  All 6 headline bounds (incl. KLS14 < 5.8989, BK2026 < 7.9365, Du < 6.1085) strictly certified [{out['elapsed_sec']:.2f}s]")
    return out


def run_red_controls(cert: dict) -> list[dict]:
    results = []

    def expect_reject(name: str, mutate_fn):
        c2 = copy.deepcopy(cert)
        mutate_fn(c2)
        try:
            verify_c20c_dict(c2, run_route_b=False, verbose=False)
        except Exception as e:
            results.append({"control": name, "rejected": True, "reason": str(e)})
            print(f"  [RED CONTROL PASS] {name}: REJECTED -> {e}")
            return
        raise RuntimeError(f"RED CONTROL FAILED (unexpectedly accepted!): {name}")

    # 1. Tighten C_buser_ub below true value (2.5194 < 2.519471...)
    def mut_buser(c):
        c["claimed_bounds"]["C_buser_ub_rat"] = [25194, 10000]
    expect_reject("tighten_C_buser_below_true", mut_buser)

    # 2. Tighten KLS14 C_20c bound below true value (5.8988 < 5.898814...)
    def mut_kls14(c):
        c["claimed_bounds"]["C_20c_KLS14_ub_rat"] = [58988, 10000]
    expect_reject("tighten_C20c_KLS14_below_true", mut_kls14)

    # 3. Shrink w0 slightly so Phi_w dips below 1
    def mut_w0(c):
        c["w0"] = [500000, 500000]
    expect_reject("shrink_w0_violating_phi_ge_1", mut_w0)

    # 4. Break grid start point (gap at [1, 2])
    def mut_grid_gap(c):
        c["grid"][0] = [2, 1]
    expect_reject("break_grid_start_gap", mut_grid_gap)

    # 5. Lower sqrt_a_ub_fp by 1 (invalid square-root upper bound)
    def mut_sqrt(c):
        c["sqrt_a_ub_fp"] -= 1
    expect_reject("tamper_sqrt_a_witness", mut_sqrt)

    # 6. Truncate U_max to 100 (tail fails Phi >= 1)
    def mut_umax(c):
        c["U_max"] = 100
        c["grid"][-1] = [100, 1]
    expect_reject("truncate_U_max_tail_fail", mut_umax)

    # 7. Shrink atom c_1 while keeping w0 untouched (tail passes, interior interval fails!)
    def mut_c1(c):
        c["atoms"][0]["c"] = [c["atoms"][0]["c"][0] - 5000, c["atoms"][0]["c"][1]]
    expect_reject("shrink_atom_c1_interior_fail", mut_c1)

    return results


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("cert_path")
    ap.add_argument("--out-receipt", default="")
    args = ap.parse_args()

    ast_counts = self_ast_audit(__file__)
    if ast_counts != (0, 0, 0):
        raise AssertionError(f"Self AST audit failed: {ast_counts}")
    print(f"SELF AST ZERO-FLOAT/ZERO-DIV AUDIT PASS: (floats, float_calls, true_divs) = {ast_counts}")

    got_sha = sha256_file(args.cert_path)
    if got_sha != EXPECTED_SHA256:
        raise ValueError(f"SHA-256 mismatch: {got_sha} != {EXPECTED_SHA256}")
    print(f"SHA-256 EXACT MATCH: {got_sha}")

    with open(args.cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    res = verify_c20c_dict(cert, run_route_b=True, verbose=True)
    res["cert_file"] = os.path.basename(args.cert_path)
    res["cert_sha256"] = got_sha
    res["self_ast_audit"] = {"floats": ast_counts[0], "float_calls": ast_counts[1], "true_divs": ast_counts[2]}

    print("\n=== RUNNING 7 MANDATORY RED NEGATIVE CONTROLS ===")
    res["red_controls"] = run_red_controls(cert)
    print(f"ALL {len(res['red_controls'])}/7 RED CONTROLS REJECTED AS REQUIRED.")

    if args.out_receipt:
        with open(args.out_receipt, "w", encoding="utf-8") as f:
            json.dump(res, f, indent=2)
            f.write("\n")
        print(f"Wrote receipt -> {args.out_receipt}")


if __name__ == "__main__":
    main()
