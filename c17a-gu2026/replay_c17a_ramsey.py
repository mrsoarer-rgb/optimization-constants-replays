#!/usr/bin/env python3
"""
Clean-room independent zero-float verifier for C_17a [Gu2026]:
    limsup_{k->inf} R(k,k)^{1/k} <= e^{615855045157931/500000000000000}
                                  = 3.42708515... < 3.4270852.

Implemented strictly from the mathematical specification in
diagonal_ramsey_bounds.tex (Section 3, Lemmas 3.6-3.10, Proposition 3.2,
Theorem 1.1) with zero author verifier code read or shared, zero floats,
and dual independent arbitrary-precision engines (Decimal 10^90 and
Binary 2^300) for transcendental soundness and exp(c_*) certification.
"""
from __future__ import annotations

import hashlib
import json
import os
import platform
import sys
import time
from fractions import Fraction

SCALE_15 = 10**15
UNIT_15 = Fraction(1, SCALE_15)

EXPECTED_TEX_SHA256 = (
    "02984c0340eb82e51304a22a96f681a17ec9e4b18b0a6330ead7213385d39793"
)

# ---------------------------------------------------------------------------
# Exact rational rounding to multiples of 10^{-15}
# ---------------------------------------------------------------------------


def floor_star(x: Fraction) -> Fraction:
    return Fraction((x.numerator * SCALE_15) // x.denominator, SCALE_15)


def ceil_star(x: Fraction) -> Fraction:
    return Fraction(-((-x.numerator * SCALE_15) // x.denominator), SCALE_15)


# ---------------------------------------------------------------------------
# Dual independent zero-float outward-rounded transcendental engines
#   Engine A: Decimal fixed-point scale 10^90
#   Engine B: Binary fixed-point scale 2^300
# ---------------------------------------------------------------------------


class OutwardFixedEngine:
    """Zero-float outward-rounded fixed-point interval engine at integer scale S."""

    def __init__(self, name: str, scale: int) -> None:
        self.name = name
        self.S = scale
        self._ln2 = self._compute_ln2()

    def _div_lo(self, a: int, b: int) -> int:
        # floor(a / b) for b > 0
        assert b > 0
        return a // b

    def _div_hi(self, a: int, b: int) -> int:
        # ceil(a / b) for b > 0
        assert b > 0
        return -((-a) // b)

    def _mul_pos_lo(self, a: int, b: int) -> int:
        assert a >= 0 and b >= 0
        return (a * b) // self.S

    def _mul_pos_hi(self, a: int, b: int) -> int:
        assert a >= 0 and b >= 0
        return -((-(a * b)) // self.S)

    def _ln_small_unit(self, num: int, den: int) -> tuple[int, int]:
        """Enclose ln(num/den) for 1/2 <= num/den <= 2 via artanh series
        in fixed-width outward-rounded integer interval arithmetic at working scale W.
        """
        assert num > 0 and den > 0
        assert 2 * num >= den and num <= 2 * den
        if num == den:
            return (0, 0)
        neg = num < den
        if neg:
            num, den = den, num
        # 1 < num/den <= 2, so 0 < x = (num-den)/(num+den) <= 1/3
        guard = 10**10
        W = self.S * guard
        a = num - den
        b = num + den
        x_lo = (a * W) // b
        x_hi = -((-(a * W)) // b)
        x2_lo = (x_lo * x_lo) // W
        x2_hi = -((-(x_hi * x_hi)) // W)

        p_lo = x_lo
        p_hi = x_hi
        lo_sum = 0
        hi_sum = 0
        # Stop once p_hi == 0 (or at k = 225); remainder <= (9/4) * p_hi / (k+2)
        k = 1
        while k <= 225 and p_hi > 0:
            lo_sum += (2 * p_lo) // k
            hi_sum += -((-(2 * p_hi)) // k)
            p_lo = (p_lo * x2_lo) // W
            p_hi = -((-(p_hi * x2_hi)) // W)
            k += 2
        if p_hi > 0:
            hi_sum += -((-(9 * p_hi)) // (4 * k))
        out_lo = lo_sum // guard
        out_hi = -((-hi_sum) // guard)
        if neg:
            return (-out_hi, -out_lo)
        return (out_lo, out_hi)

    def _compute_ln2(self) -> tuple[int, int]:
        # ln(2) = 2 * ln(4/3) + ln(9/8), both ratios in [1, 4/3] -> fast convergence
        l1_lo, l1_hi = self._ln_small_unit(4, 3)
        l2_lo, l2_hi = self._ln_small_unit(9, 8)
        return (2 * l1_lo + l2_lo, 2 * l1_hi + l2_hi)

    def ln_frac(self, q: Fraction) -> tuple[int, int]:
        """Enclose ln(q) in [lo/S, hi/S] for rational q > 0."""
        assert q > 0
        num, den = q.numerator, q.denominator
        k = 0
        while num > 2 * den:
            den *= 2
            k += 1
        while 2 * num < den:
            num *= 2
            k -= 1
        r_lo, r_hi = self._ln_small_unit(num, den)
        ln2_lo, ln2_hi = self._ln2
        if k >= 0:
            lo = r_lo + k * ln2_lo
            hi = r_hi + k * ln2_hi
        else:
            lo = r_lo + k * ln2_hi
            hi = r_hi + k * ln2_lo
        return (lo, hi)

    def exp_frac_pos(self, q: Fraction) -> tuple[int, int]:
        """Enclose exp(q) in [lo/S, hi/S] for rational q >= 0 via exact rational Taylor + remainder."""
        assert q >= 0
        # Range-reduce by halving: write q = r * 2^m with 0 <= r <= 1/2
        m = 0
        r = q
        while r > Fraction(1, 2):
            r /= 2
            m += 1
        # exp(r) = sum_{j=0}^{N-1} r^j / j! + R_N, 0 <= R_N <= 2 * r^N / N! (since r <= 1/2)
        # For N = 75, (1/2)^75 / 75! < 10^-131 < 2^-435
        N = 75
        p_num = 1
        p_den = 1
        lo = 0
        hi = 0
        for j in range(N):
            t_num = p_num * self.S
            lo += t_num // p_den
            hi += -((-t_num) // p_den)
            p_num *= r.numerator
            p_den *= r.denominator * (j + 1)
        # Remainder bound: <= 2 * p_num / p_den
        rem_num = 2 * p_num * self.S
        hi += -((-rem_num) // p_den)
        # Square m times with outward rounding
        for _ in range(m):
            lo = self._mul_pos_lo(lo, lo)
            hi = self._mul_pos_hi(hi, hi)
        return (lo, hi)

    def format_decimal(self, val: int, digits: int, round_up: bool) -> str:
        """Convert val / S (val >= 0) to fixed decimal string rounded in requested direction."""
        assert val >= 0
        p10 = 10**digits
        num = val * p10
        if round_up:
            scaled = -((-num) // self.S)
        else:
            scaled = num // self.S
        int_part = scaled // p10
        frac_part = scaled % p10
        return f"{int_part}.{frac_part:0{digits}d}"


# ---------------------------------------------------------------------------
# Clean-room implementation of Section 3.4-3.6 of diagonal_ramsey_bounds.tex
# ---------------------------------------------------------------------------


def make_L(tail_bias: Fraction = Fraction(0)):
    """Factory for the rational upper log L(t) of Lemma 3.6.
    `tail_bias` is 0 for the valid proof and nonzero only in red negative controls.
    """
    cache: dict[Fraction, Fraction] = {}

    def L_base(t: Fraction) -> Fraction:
        # 1/4 <= t <= 4; exact integer-scaled form of Lemma 3.6 (zero GCD overhead)
        assert Fraction(1, 4) <= t <= Fraction(4, 1)
        S = SCALE_15
        S2 = S * S
        num = t.numerator
        den = t.denominator
        u_int = -((-((num - den) * S)) // (num + den))
        u2_int = u_int * u_int
        v_int = u_int
        acc_int = 1
        for j in range(1, 80, 2):
            acc_int += -((-(2 * v_int)) // j)
            if j < 79:
                v_int = -((-(u2_int * v_int)) // S2)
        return Fraction(acc_int, S) + tail_bias

    # Precompute L(1/2) and L(2)
    L_half = L_base(Fraction(1, 2))
    L_two = L_base(Fraction(2, 1))
    cache[Fraction(1, 2)] = L_half
    cache[Fraction(2, 1)] = L_two

    def L(t: Fraction) -> Fraction:
        if t in cache:
            return cache[t]
        assert t > 0
        orig = t
        extra = Fraction(0)
        while t < Fraction(1, 4):
            t *= 2
            extra += L_half
        while t > Fraction(4, 1):
            t /= 2
            extra += L_two
        val = L_base(t) + extra
        cache[orig] = val
        return val

    return L, cache


def D_rat(L, p: Fraction, r: Fraction) -> Fraction:
    a = p + (1 - p) * r
    return a * L(a / p) + (1 - p) * (1 - r) * L(1 - r)


def ub_start(
    L, a: Fraction, b: Fraction, p: Fraction, s: Fraction
) -> tuple[Fraction, Fraction, Fraction, Fraction, Fraction]:
    """Lemma 3.7 + 5-step Newton r-choice."""
    assert 0 < p < 1 and 0 < s < 1 and a > 0 and b > 0
    L_inv_p = L(Fraction(1, 1) / p)
    Lam = L(Fraction(1, 1) / (1 - s))
    Ts = (1 - s) * (a - L_inv_p) / (1 - p)
    u = Fraction(1, 1)
    for _ in range(5):
        Z = L(1 + u / p)
        V = s + Lam * u
        den = Lam * Z + V / (p + u)
        assert den > 0
        u = floor_star(u - (Z * V - Ts) / den)
    assert u > 0
    r = floor_star(u / (1 + u))
    assert 0 < r < 1

    w = floor_star((a - L_inv_p) / (Lam + s * (1 - r) / r))
    C = ceil_star(D_rat(L, p, r) + w * (L(Fraction(1, 1) / s) - (1 - s) * (1 - r)))
    assert w > 0 and C > 0

    # Directly verify Lemma 3.7 / Eq. (3.6) scalar inequalities
    z = w * (1 - s) * (1 - r) / r
    assert L_inv_p + w * Lam + (s / (1 - s)) * z <= a
    assert D_rat(L, p, r) + w * L(Fraction(1, 1) / s) - r * z <= C
    return (w, a, b, C, r)


def ub_step(
    L,
    w: Fraction,
    A: Fraction,
    b: Fraction,
    C: Fraction,
    p: Fraction,
    x: Fraction,
    alpha: Fraction,
    theta: Fraction,
    delta_tamper: Fraction = Fraction(0),
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Lemma 3.8 + Pade r-choice + strict verification of Eq. (3.11)."""
    assert 0 < p < 1 and 0 < x < 1 and w > 0 and alpha >= 0 and theta >= 0
    L_inv_p = L(Fraction(1, 1) / p)
    h = (1 - x) / x
    L1 = L(Fraction(1, 1) / (1 - x))
    L2 = L(Fraction(1, 1) / x)
    z = h * (A - L_inv_p - w * L1)

    u = z / (1 - p)
    if u <= 0:
        r = Fraction(0, 1)
    else:
        v = p * (1680 * u + 40 * u * u * u)
        q_poly = 1680 - 840 * u + 180 * u * u - 20 * u * u * u + u * u * u * u
        assert v + q_poly > 0
        r = floor_star(v / (v + q_poly))
    assert 0 <= r < 1

    D_pr = D_rat(L, p, r)
    den = L2 - theta - r * h * (alpha - L1)
    if den <= 0:
        raise ValueError(f"Non-positive Delta denominator: {den}")
    delta = floor_star((C - D_pr - w * L2 + r * z) / den) + delta_tamper
    if delta <= 0:
        raise ValueError(f"Non-positive Delta: {delta}")

    w_new = w + delta
    A_new = A + delta * alpha
    C_new = C + delta * theta
    z_new = h * (A_new - L_inv_p - w_new * L1)

    # Eq. (3.11) both inequalities strictly checked
    lhs1 = C_new
    rhs1 = D_pr + w_new * L2 - r * z_new
    if not (lhs1 >= rhs1):
        raise ValueError(f"Eq (3.11a) violated: C'={lhs1} < rhs={rhs1}")
    lhs2 = r * z_new
    rhs2 = w_new * (1 - x) * (1 - r)
    if not (lhs2 <= rhs2):
        raise ValueError(f"Eq (3.11b) violated: rz'={lhs2} > rhs={rhs2}")

    # Direct verification of Eq. (3.6) with rounded-up A', C'
    A_up = ceil_star(A_new)
    C_up = ceil_star(C_new)
    assert L_inv_p + w_new * L1 + (x / (1 - x)) * z_new <= A_up
    assert D_pr + w_new * L2 - r * z_new <= C_up
    return (w_new, A_up, C_up, delta)


def run_H(
    L, a: Fraction, b: Fraction, s: Fraction, x_bar: Fraction, n: int
) -> tuple[Fraction, Fraction, Fraction]:
    """Run recursion H(J, s, x_bar, n) from Section 3.4."""
    assert 0 < s < x_bar < 1 and n >= 1
    alphas: list[Fraction] = []
    thetas: list[Fraction] = []
    ps: list[Fraction] = []
    mu_max = Fraction(0)
    for i in range(1, n + 1):
        xi = s + (x_bar - s) * Fraction(i, n)
        pi = 1 - xi
        w0, A, _, C, _ = ub_start(L, a, b, pi, s)
        w = w0
        for j in range(i - 1):
            assert ps[j] > pi
            w, A, C, _ = ub_step(L, w, A, b, C, pi, 1 - ps[j], alphas[j], thetas[j])
        ai = ceil_star(A / (1 + w))
        ti = ceil_star((b + C) / (1 + w))
        mui = 1 - w0 / (1 + w)
        assert 0 < mui < 1 and ai > 0 and ti > 0
        alphas.append(ai)
        thetas.append(ti)
        ps.append(pi)
        if mui > mu_max:
            mu_max = mui
    return (alphas[-1], thetas[-1], mu_max)


def run_offdiag(
    L,
    a_I: Fraction,
    b_I: Fraction,
    a_O: Fraction,
    b_O: Fraction,
    max_intervals: int = 26,
) -> dict:
    """Verify Proposition 3.2: From I to O and From O to I."""
    # --- From I to O ---
    x_bar = Fraction(345, 1000)
    s_IO = Fraction(195, 1000)
    alpha_IO, theta_IO, mu_IO = run_H(L, a_I, b_I, s_IO, x_bar, 48)
    L_inv_xbar = L(Fraction(1, 1) / x_bar)
    if not (alpha_IO <= b_O and theta_IO <= a_O and L_inv_xbar <= a_O):
        raise ValueError(
            f"From I to O failed: alpha={alpha_IO} <= {b_O}, "
            f"theta={theta_IO} <= {a_O}, L(1/xbar)={L_inv_xbar} <= {a_O}"
        )

    # --- From O to I ---
    # Cutoff at zeta >= 0.26: O(k,l) - I(k,l) = ((a_O+b_O-a_I-b_I) - ((a_O-b_O)-(a_I-b_I))*zeta)*(k+l)/2
    zeta_cut = Fraction(26, 100)
    c0 = (a_O + b_O) - (a_I + b_I)
    c1 = (a_O - b_O) - (a_I - b_I)
    assert c0 == Fraction(14102, 100000) and c1 == Fraction(55098, 100000)
    assert c0 - c1 * zeta_cut < 0 and c1 > 0

    y = Fraction(0, 1)
    mu_max = mu_IO
    intervals: list[tuple[Fraction, Fraction]] = []
    for step_idx in range(max_intervals):
        if y >= zeta_cut:
            break
        s1 = Fraction(348, 1000) + Fraction(1, 5) * y
        xb1 = Fraction(1, 2) + Fraction(37, 100) * y
        A1, B1, mu1 = run_H(L, a_O, b_O, s1, xb1, 24)

        s2 = Fraction(348, 1000) - Fraction(1, 5) * y
        xb2 = Fraction(1, 2) - Fraction(37, 100) * y
        A2, B2, mu2 = run_H(L, a_O, b_O, s2, xb2, 24)

        if mu1 > mu_max:
            mu_max = mu1
        if mu2 > mu_max:
            mu_max = mu2

        kappa = a_I - b_I + A2 - B2
        if kappa > 0:
            y_next = min(zeta_cut, floor_star((a_I + b_I - A2 - B2) / kappa))
        else:
            y_next = zeta_cut

        if not (y_next > y):
            raise ValueError(f"Interval {step_idx} failed to advance: y={y}, y_next={y_next}")

        # Eq. (3.12) checks
        if not (A1 - B1 >= a_I - b_I):
            raise ValueError(f"Eq (3.12a) failed at j={step_idx}")
        if not (A1 * (1 - y) + B1 * (1 + y) <= a_I * (1 - y) + b_I * (1 + y)):
            raise ValueError(f"Eq (3.12b) failed at j={step_idx}")
        if not (A2 + B2 + kappa * y <= a_I + b_I):
            raise ValueError(f"Eq (3.12c-left) failed at j={step_idx}")
        if not (A2 + B2 + kappa * y_next <= a_I + b_I):
            raise ValueError(f"Eq (3.12c-right) failed at j={step_idx}")

        intervals.append((y, y_next))
        y = y_next

    if y != zeta_cut:
        raise ValueError(f"From O to I did not reach {zeta_cut}: ended at {y} after {len(intervals)} steps")
    assert 0 < mu_max < 1
    return {
        "IO_alpha": f"{alpha_IO.numerator}/{alpha_IO.denominator}",
        "IO_theta": f"{theta_IO.numerator}/{theta_IO.denominator}",
        "IO_L_inv_xbar": f"{L_inv_xbar.numerator}/{L_inv_xbar.denominator}",
        "OI_interval_count": len(intervals),
        "OI_y_final": f"{y.numerator}/{y.denominator}",
        "mu_max": f"{mu_max.numerator}/{mu_max.denominator}",
        "mu_max_lt_1": bool(mu_max < 1),
    }


def run_diagonal(
    L,
    a_O: Fraction,
    b_O: Fraction,
    tamper_last_delta: Fraction = Fraction(0),
) -> dict:
    """Verify Section 3.6 diagonal recursion rows i = 174..250."""
    alphas: dict[int, Fraction] = {}
    thetas: dict[int, Fraction] = {}
    ps: dict[int, Fraction] = {}
    mu_max = Fraction(0)
    total_steps = 0
    last_state = None

    for i in range(174, 251):
        pi = 1 - Fraction(i, 500)
        si = Fraction(348, 1000) + Fraction(65, 100) * (pi - Fraction(1, 2))
        Si = [j for j in range(174, i) if Fraction(j, 500) >= si + Fraction(1, 1000)]

        w0, A, _, C, _ = ub_start(L, a_O, b_O, pi, si)
        w = w0
        for idx_j, j in enumerate(Si):
            assert ps[j] > pi
            dt = (
                tamper_last_delta
                if (i == 250 and idx_j == len(Si) - 1)
                else Fraction(0)
            )
            w, A, C, _ = ub_step(
                L, w, A, b_O, C, pi, 1 - ps[j], alphas[j], thetas[j], delta_tamper=dt
            )
            total_steps += 1

        ai = ceil_star(A / (1 + w))
        ti = ceil_star((b_O + C) / (1 + w))
        mui = 1 - w0 / (1 + w)
        assert 0 < mui < 1 and ai > 0 and ti > 0
        alphas[i] = ai
        thetas[i] = ti
        ps[i] = pi
        if mui > mu_max:
            mu_max = mui
        if i == 250:
            last_state = (w, A, b_O, C, ai, ti)

    assert last_state is not None
    w, A, b, C, a250, t250 = last_state
    c_star = a250 + t250
    return {
        "rows_count": 250 - 174 + 1,
        "total_weight_steps": total_steps,
        "w": f"{w.numerator}/{w.denominator}",
        "A": f"{A.numerator}/{A.denominator}",
        "b": f"{b.numerator}/{b.denominator}",
        "C": f"{C.numerator}/{C.denominator}",
        "alpha_250": f"{a250.numerator}/{a250.denominator}",
        "theta_250": f"{t250.numerator}/{t250.denominator}",
        "c_star": f"{c_star.numerator}/{c_star.denominator}",
        "c_star_frac": c_star,
        "mu_max": f"{mu_max.numerator}/{mu_max.denominator}",
    }


def verify_L_soundness_everywhere(
    cache: dict[Fraction, Fraction],
    eng_dec: OutwardFixedEngine,
    eng_bin: OutwardFixedEngine,
) -> dict:
    """Verify Lemma 3.6 tail bound algebraically AND check L(t) >= ln(t)
    on EVERY cached argument t using BOTH independent directed-log engines.
    """
    # Exact algebraic tail bound: 2 * (3/5)^81 / (81 * (1 - 9/25)) < 10^-15
    tail_lhs = Fraction(2, 1) * (Fraction(3, 5) ** 81)
    tail_rhs = Fraction(81, 1) * Fraction(16, 25) * UNIT_15
    assert tail_lhs < tail_rhs

    min_slack_dec = None
    min_slack_bin = None
    for t, L_val in cache.items():
        # Check L_val >= ln_hi(t) in Engine A (Decimal 10^90)
        _, hi_dec = eng_dec.ln_frac(t)
        # Compare L_val >= hi_dec / S_dec  <=> L_val.num * S_dec >= hi_dec * L_val.den
        lhs_d = L_val.numerator * eng_dec.S
        rhs_d = hi_dec * L_val.denominator
        if lhs_d < rhs_d:
            raise ValueError(f"Decimal engine caught L({t}) < ln({t})")
        slack_d = (lhs_d - rhs_d) // L_val.denominator
        if min_slack_dec is None or slack_d < min_slack_dec:
            min_slack_dec = slack_d

        # Check L_val >= ln_hi(t) in Engine B (Binary 2^300)
        _, hi_bin = eng_bin.ln_frac(t)
        lhs_b = L_val.numerator * eng_bin.S
        rhs_b = hi_bin * L_val.denominator
        if lhs_b < rhs_b:
            raise ValueError(f"Binary engine caught L({t}) < ln({t})")
        slack_b = (lhs_b - rhs_b) // L_val.denominator
        if min_slack_bin is None or slack_b < min_slack_bin:
            min_slack_bin = slack_b

    return {
        "cached_L_arguments_audited": len(cache),
        "tail_bound_exact_pass": True,
        "all_L_ge_ln_dec_pass": True,
        "all_L_ge_ln_bin_pass": True,
        "min_L_slack_dec_1e_90": str(min_slack_dec),
        "min_L_slack_bin_2e_300": str(min_slack_bin),
    }


def certify_target_upper_bound(
    L,
    c_star: Fraction,
    target_base: Fraction,
    eng_dec: OutwardFixedEngine,
    eng_bin: OutwardFixedEngine,
) -> dict:
    """Certify e^{c_*} < target_base via L(1/target_base) AND BOTH engines."""
    # Check via Lemma 3.6: c_* < -L(1/target_base) <= ln(target_base)
    neg_L_inv = -L(Fraction(1, 1) / target_base)
    pass_L = c_star < neg_L_inv

    # Engine A (Decimal 10^90)
    exp_lo_d, exp_hi_d = eng_dec.exp_frac_pos(c_star)
    pass_dec = exp_hi_d * target_base.denominator < target_base.numerator * eng_dec.S

    # Engine B (Binary 2^300)
    exp_lo_b, exp_hi_b = eng_bin.exp_frac_pos(c_star)
    pass_bin = exp_hi_b * target_base.denominator < target_base.numerator * eng_bin.S

    if not (pass_L and pass_dec and pass_bin):
        raise ValueError(
            f"Target base {target_base} failed: L={pass_L}, dec={pass_dec}, bin={pass_bin}"
        )

    return {
        "target": f"{target_base.numerator}/{target_base.denominator}",
        "pass_L_rational": pass_L,
        "pass_dec_1e90": pass_dec,
        "pass_bin_2e300": pass_bin,
        "exp_dec_60d_lo": eng_dec.format_decimal(exp_lo_d, 60, False),
        "exp_dec_60d_hi": eng_dec.format_decimal(exp_hi_d, 60, True),
        "exp_bin_60d_lo": eng_bin.format_decimal(exp_lo_b, 60, False),
        "exp_bin_60d_hi": eng_bin.format_decimal(exp_hi_b, 60, True),
    }


def main() -> None:
    t0 = time.monotonic()
    here = os.path.dirname(os.path.abspath(__file__))
    tex_path = os.path.join(here, "data", "diagonal_ramsey_bounds.tex")
    with open(tex_path, "rb") as f:
        tex_sha = hashlib.sha256(f.read()).hexdigest()
    assert tex_sha == EXPECTED_TEX_SHA256, f"TeX SHA mismatch: {tex_sha}"

    eng_dec = OutwardFixedEngine("decimal_1e90", 10**90)
    eng_bin = OutwardFixedEngine("binary_2e300", 1 << 300)

    # Exact rational inputs from Eq. (3.1)
    a_I = Fraction(72, 100)
    b_I = Fraction(525, 1000)
    a_O = Fraction(1066, 1000)
    b_O = Fraction(32002, 100000)

    L, cache = make_L()
    offdiag = run_offdiag(L, a_I, b_I, a_O, b_O, max_intervals=26)

    # Exact match assertions against Section 3.5 printed rationals
    assert offdiag["IO_alpha"] == "80000747792689/250000000000000"
    assert offdiag["IO_theta"] == "532974468739681/500000000000000"
    assert offdiag["OI_interval_count"] == 26
    assert offdiag["OI_y_final"] == "13/50"

    diag = run_diagonal(L, a_O, b_O)
    c_star = diag.pop("c_star_frac")

    # Exact match assertions against Section 3.6 printed rationals
    assert diag["w"] == "326559709331123/500000000000000"
    assert diag["A"] == "1268806313360277/1000000000000000"
    assert diag["b"] == "16001/50000"
    assert diag["C"] == "447337555103101/1000000000000000"
    assert diag["c_star"] == "615855045157931/500000000000000"

    # Certify both stated bounds: 3.4270852 (table row) and 3.4271 (Theorem 1.1)
    cert_table = certify_target_upper_bound(
        L, c_star, Fraction(34270852, 10**7), eng_dec, eng_bin
    )
    cert_thm = certify_target_upper_bound(
        L, c_star, Fraction(34271, 10**4), eng_dec, eng_bin
    )
    assert cert_table["exp_dec_60d_lo"] == cert_table["exp_bin_60d_lo"]
    assert cert_table["exp_dec_60d_hi"] == cert_table["exp_bin_60d_hi"]
    assert cert_table["exp_dec_60d_lo"].startswith("3.42708515")

    # Soundness audit of EVERY L(t) call across both independent log engines
    soundness = verify_L_soundness_everywhere(cache, eng_dec, eng_bin)

    # -----------------------------------------------------------------------
    # 5 surgical adversarial red negative controls (all MUST be refused)
    # -----------------------------------------------------------------------
    controls = {}

    # RC1: Overtight target base 3.4270851 < e^{c_*}
    try:
        certify_target_upper_bound(
            L, c_star, Fraction(34270851, 10**7), eng_dec, eng_bin
        )
        raise AssertionError("RC1 unexpectedly passed")
    except ValueError as e:
        controls["RC1_overtight_target_3p4270851"] = f"REFUSED: {e}"

    # RC2: Negative bias in L(t) (-10^-10) violates L(t) >= ln(t)
    L_bad, cache_bad = make_L(tail_bias=-Fraction(1, 10**10))
    _ = L_bad(Fraction(3, 2))
    try:
        verify_L_soundness_everywhere(cache_bad, eng_dec, eng_bin)
        raise AssertionError("RC2 unexpectedly passed")
    except ValueError as e:
        controls["RC2_unsound_biased_L"] = f"REFUSED: {e}"

    # RC3: Overtight off-diagonal b_O = 0.3199 breaks From I to O
    try:
        run_offdiag(L, a_I, b_I, a_O, Fraction(3199, 10000), max_intervals=26)
        raise AssertionError("RC3 unexpectedly passed")
    except ValueError as e:
        controls["RC3_overtight_offdiag_bO"] = f"REFUSED: {e}"

    # RC4: Overstepping floor on Delta (+10^-15) at final step breaks Eq. (3.11)
    try:
        run_diagonal(L, a_O, b_O, tamper_last_delta=UNIT_15)
        raise AssertionError("RC4 unexpectedly passed")
    except ValueError as e:
        controls["RC4_overstepped_delta_eq311"] = f"REFUSED: {e}"

    # RC5: Truncating From O to I at 25 intervals fails to cover [0, 0.26]
    try:
        run_offdiag(L, a_I, b_I, a_O, b_O, max_intervals=25)
        raise AssertionError("RC5 unexpectedly passed")
    except ValueError as e:
        controls["RC5_truncated_OI_25_intervals"] = f"REFUSED: {e}"

    assert len(controls) == 5

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    receipt = {
        "constant": "C_17a",
        "reference": "[Gu2026]",
        "spec_file": "diagonal_ramsey_bounds.tex",
        "spec_sha256": tex_sha,
        "status": "CERTIFIED_PASS",
        "offdiag": offdiag,
        "diagonal": diag,
        "exp_c_star_60d_lo": cert_table["exp_dec_60d_lo"],
        "exp_c_star_60d_hi": cert_table["exp_dec_60d_hi"],
        "dual_engine_60d_exact_match": True,
        "bound_3p4270852_certified": True,
        "bound_3p4271_certified": True,
        "L_soundness_audit": soundness,
        "negative_controls_refused": len(controls),
        "negative_controls": controls,
        "runtime_arch": platform.machine(),
        "runtime_os": platform.system(),
        "python_version": platform.python_version(),
        "elapsed_ms": elapsed_ms,
    }

    out_path = sys.argv[1] if len(sys.argv) > 1 else None
    if out_path:
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(receipt, f, indent=2, sort_keys=True)
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
