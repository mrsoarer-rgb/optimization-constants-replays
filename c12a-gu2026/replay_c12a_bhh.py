#!/usr/bin/env python3
"""
Clean-room independent zero-float verifier for C_12a [Gu2026]:
    0.66575 < C_12 < 0.83422
(conditioned on upstream baselines B_5 > 0.66562728 [KC2026] and
g_* = 0.8342236 [Du2026-12a], as explicitly stated in PROOF.md).

Implemented strictly from PROOF.md (Sections 1-8) with zero floats,
exact rational polynomial integration for D_0, D_+, D_-, and dual
independent arbitrary-precision outward-rounded integer interval engines
(Engine A: Decimal 10^60; Engine B: Binary 2^200) for pi, sqrt, and exp.
"""
from __future__ import annotations

import hashlib
import json
import os
import platform
import sys
import time
from fractions import Fraction

EXPECTED_PROOF_SHA256 = (
    "f349e5ecca8797024e9c86a01cf78c9de70784d86f182a7a4108e5ed58deab90"
)

# ---------------------------------------------------------------------------
# Pure-integer outward-rounded interval arithmetic (dual-scale)
# ---------------------------------------------------------------------------


def isqrt_floor(n: int) -> int:
    assert n >= 0
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_ceil(n: int) -> int:
    assert n >= 0
    r = isqrt_floor(n)
    return r if r * r == n else r + 1


class IvCtx:
    def __init__(self, name: str, scale: int) -> None:
        self.name = name
        self.S = scale
        self.ZERO = Iv(self, 0, 0)
        self.ONE = Iv(self, scale, scale)
        self.PI = self._compute_pi()

    def from_int(self, n: int) -> Iv:
        v = n * self.S
        return Iv(self, v, v)

    def frac(self, p: int, q: int) -> Iv:
        assert q > 0
        num = p * self.S
        return Iv(self, num // q, -((-num) // q))

    def from_Fraction(self, f: Fraction) -> Iv:
        return self.frac(f.numerator, f.denominator)

    def _atan_inv_int(self, m: int) -> Iv:
        """Enclose arctan(1/m) for integer m >= 5 via alternating Taylor series."""
        assert m >= 5
        guard = 10**8
        W = self.S * guard
        m2 = m * m
        # Exact rational powers? Better: alternating term T_k = 1 / ((2k+1) * m^{2k+1})
        # Use direct exact division of W by m^{2k+1}*(2k+1) — stops when quotient == 0!
        lo = 0
        hi = 0
        mpow = m
        k = 0
        while True:
            denom = (2 * k + 1) * mpow
            q_lo = W // denom
            q_hi = -((-W) // denom)
            if k % 2 == 0:
                lo += q_lo
                hi += q_hi
            else:
                lo -= q_hi
                hi -= q_lo
            if q_hi <= 1:
                # Next term has opposite sign and magnitude <= 1/m^2 < 1
                if k % 2 == 0:
                    lo -= 1
                else:
                    hi += 1
                break
            mpow *= m2
            k += 1
        return Iv(self, lo // guard, -((-hi) // guard))

    def _compute_pi(self) -> Iv:
        # Machin's identity: pi = 16*atan(1/5) - 4*atan(1/239)
        a = self._atan_inv_int(5).scale_int(16)
        b = self._atan_inv_int(239).scale_int(4)
        pi = a - b
        assert pi.gt_frac(314159, 10**5) and pi.lt_frac(314160, 10**5)
        return pi

    def exp_pos(self, x: Iv) -> Iv:
        """Enclose exp(x) for x >= 0 via halving + exact Taylor with remainder."""
        assert x.lo >= 0
        # Choose m so x.hi / 2^m <= 1/2
        m = 0
        u = x
        while u.hi * 2 > self.S:
            u = u.div_int(2)
            m += 1
        # exp(u) = sum_{j=0}^{N-1} u^j/j! + R_N, 0 <= R_N <= 2 * u^N / N! (for u <= 1/2)
        N = 70
        acc = self.ONE
        term = self.ONE
        for j in range(1, N):
            term = (term * u).div_int(j)
            acc = acc + term
        rem_hi = ((term * u).div_int(N)).scale_int(2).hi
        acc = Iv(self, acc.lo, acc.hi + rem_hi)
        for _ in range(m):
            acc = acc.sqr()
        return acc

    def exp_neg(self, x: Iv) -> Iv:
        """Enclose exp(-x) = 1 / exp(x) for x >= 0."""
        return self.ONE / self.exp_pos(x)

    def fmt_lo(self, iv: Iv, digits: int) -> str:
        return self._fmt(iv.lo, digits, round_up=False)

    def fmt_hi(self, iv: Iv, digits: int) -> str:
        return self._fmt(iv.hi, digits, round_up=True)

    def _fmt(self, val: int, digits: int, round_up: bool) -> str:
        if val < 0:
            return "-" + self._fmt(-val, digits, round_up=not round_up)
        p10 = 10**digits
        num = val * p10
        scaled = -((-num) // self.S) if round_up else (num // self.S)
        return f"{scaled // p10}.{scaled % p10:0{digits}d}"


class Iv:
    __slots__ = ("ctx", "lo", "hi")

    def __init__(self, ctx: IvCtx, lo: int, hi: int) -> None:
        assert lo <= hi
        self.ctx = ctx
        self.lo = lo
        self.hi = hi

    def __neg__(self) -> Iv:
        return Iv(self.ctx, -self.hi, -self.lo)

    def __add__(self, other: Iv) -> Iv:
        return Iv(self.ctx, self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: Iv) -> Iv:
        return Iv(self.ctx, self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other: Iv) -> Iv:
        S = self.ctx.S
        a, b, c, d = self.lo, self.hi, other.lo, other.hi
        p1, p2, p3, p4 = a * c, a * d, b * c, b * d
        return Iv(self.ctx, min(p1, p2, p3, p4) // S, -((-max(p1, p2, p3, p4)) // S))

    def scale_int(self, k: int) -> Iv:
        if k >= 0:
            return Iv(self.ctx, self.lo * k, self.hi * k)
        return Iv(self.ctx, self.hi * k, self.lo * k)

    def div_int(self, k: int) -> Iv:
        assert k != 0
        if k < 0:
            return (-self).div_int(-k)
        return Iv(self.ctx, self.lo // k, -((-self.hi) // k))

    def sqr(self) -> Iv:
        S = self.ctx.S
        a, b = self.lo, self.hi
        if a >= 0:
            return Iv(self.ctx, (a * a) // S, -((-(b * b)) // S))
        if b <= 0:
            return Iv(self.ctx, (b * b) // S, -((-(a * a)) // S))
        m = max(-a, b)
        return Iv(self.ctx, 0, -((-(m * m)) // S))

    def __truediv__(self, other: Iv) -> Iv:
        S = self.ctx.S
        c, d = other.lo, other.hi
        if c <= 0 <= d:
            raise ValueError("Interval division across zero")
        if d < 0:
            return (-self) / (-other)
        aS, bS = self.lo * S, self.hi * S
        lo = min(aS // c, aS // d, bS // c, bS // d)
        hi = max(-((-aS) // c), -((-aS) // d), -((-bS) // c), -((-bS) // d))
        return Iv(self.ctx, lo, hi)

    def sqrt(self) -> Iv:
        if self.lo < 0:
            raise ValueError("Interval sqrt on negative value")
        S = self.ctx.S
        return Iv(self.ctx, isqrt_floor(self.lo * S), isqrt_ceil(self.hi * S))

    def gt_frac(self, p: int, q: int) -> bool:
        return self.lo * q > p * self.ctx.S

    def ge_frac(self, p: int, q: int) -> bool:
        return self.lo * q >= p * self.ctx.S

    def lt_frac(self, p: int, q: int) -> bool:
        return self.hi * q < p * self.ctx.S

    def le_frac(self, p: int, q: int) -> bool:
        return self.hi * q <= p * self.ctx.S

    def gt(self, other: Iv) -> bool:
        return self.lo > other.hi

    def lt(self, other: Iv) -> bool:
        return self.hi < other.lo


# ---------------------------------------------------------------------------
# Exact rational bivariate polynomial arithmetic for Section 7.2 integrals
# ---------------------------------------------------------------------------

Poly1 = dict[int, Fraction]
Poly2 = dict[tuple[int, int], Fraction]


def p1_add(p: Poly1, q: Poly1) -> Poly1:
    out = dict(p)
    for k, v in q.items():
        nv = out.get(k, Fraction(0)) + v
        if nv:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def p1_mul(p: Poly1, q: Poly1) -> Poly1:
    out: Poly1 = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = k1 + k2
            out[k] = out.get(k, Fraction(0)) + v1 * v2
    return {k: v for k, v in out.items() if v}


def p1_pow(p: Poly1, e: int) -> Poly1:
    out: Poly1 = {0: Fraction(1)}
    for _ in range(e):
        out = p1_mul(out, p)
    return out


def p1_T_trunc(arg: Poly1, order: int) -> Poly1:
    """Exact polynomial composition T_order(arg) = sum_{i=0}^{order} (-arg)^i / i!."""
    out: Poly1 = {0: Fraction(1)}
    cur: Poly1 = {0: Fraction(1)}
    fact = 1
    neg_arg = {k: -v for k, v in arg.items()}
    for i in range(1, order + 1):
        fact *= i
        cur = p1_mul(cur, neg_arg)
        scaled = {k: v / fact for k, v in cur.items()}
        out = p1_add(out, scaled)
    return out


def p1_eval(p: Poly1, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for k, v in p.items():
        acc += v * (x**k)
    return acc


def p1_integrate(p: Poly1, lo: Fraction, hi: Fraction) -> Fraction:
    acc = Fraction(0)
    for k, v in p.items():
        acc += v * (hi ** (k + 1) - lo ** (k + 1)) / (k + 1)
    return acc


def p2_mul(p: Poly2, q: Poly2) -> Poly2:
    out: Poly2 = {}
    for (a1, b1), v1 in p.items():
        for (a2, b2), v2 in q.items():
            key = (a1 + a2, b1 + b2)
            out[key] = out.get(key, Fraction(0)) + v1 * v2
    return {k: v for k, v in out.items() if v}


def p2_pow(p: Poly2, e: int) -> Poly2:
    out: Poly2 = {(0, 0): Fraction(1)}
    for _ in range(e):
        out = p2_mul(out, p)
    return out


def p2_integrate(p: Poly2, a_lo: Fraction, a_hi: Fraction, b_lo: Fraction, b_hi: Fraction) -> Fraction:
    acc = Fraction(0)
    for (i, j), v in p.items():
        acc += (
            v
            * (a_hi ** (i + 1) - a_lo ** (i + 1))
            * (b_hi ** (j + 1) - b_lo ** (j + 1))
            / ((i + 1) * (j + 1))
        )
    return acc


def compute_exact_section72_polynomial_integrals() -> dict:
    """Compute exact rational values of D_0, D_+, D_- from Section 7.2."""
    W = Fraction(49, 20)
    r = Fraction(7, 5)
    h = Fraction(8, 5)

    # Verify T_3(0.63) > 0, T_7(1.75) > 0, T_9(2.45) > 0 and max arguments within range
    T3_x = p1_T_trunc({1: Fraction(1)}, 3)
    T7_x = p1_T_trunc({1: Fraction(1)}, 7)
    T9_x = p1_T_trunc({1: Fraction(1)}, 9)
    assert p1_eval(T3_x, Fraction(63, 100)) > 0
    assert p1_eval(T7_x, Fraction(175, 100)) > 0
    assert p1_eval(T9_x, Fraction(245, 100)) > 0

    # Max arguments used:
    # W/r = (49/20)/(7/5) = 7/4 = 1.75 <= 1.75 (for T_7)
    assert W / r <= Fraction(175, 100)
    # W * ((r-1)^2 + 0.03*(r-1)) = (49/20)*(0.16 + 0.012) = 0.4214 <= 0.63 (for T_3 in D_+)
    assert W * ((r - 1) ** 2 + Fraction(3, 100) * (r - 1)) <= Fraction(63, 100)
    # W = 2.45 <= 2.45 (for T_9 in D_+)
    assert W <= Fraction(245, 100)
    # W*(2-r)^2/r = (7/4)*0.36 = 0.63 <= 0.63 (for T_3 in D_-)
    assert W * (2 - r) ** 2 / r <= Fraction(63, 100)
    # Check 0 < W^2/(3r) - r < 0.03 and W^2 - 1 >= 5
    diff_wr = W * W / (3 * r) - r
    assert Fraction(0) < diff_wr < Fraction(3, 100)
    assert W * W - 1 >= 5

    # D_0 = 1 + int_0^1 ((W - b)^2 / r) * T_7(W b^2 / r) db
    wb2_r: Poly1 = {2: W / r}
    poly_D0 = p1_mul({0: W * W / r, 1: -2 * W / r, 2: Fraction(1) / r}, p1_T_trunc(wb2_r, 7))
    D0 = Fraction(1) + p1_integrate(poly_D0, Fraction(0), Fraction(1))

    # D_+ = 2 * [int_1^r (1/2 + aW/2 - a^3 W/30) T_3(W[(r-a)^2 + 0.03(r-a)]) da] * [int_0^1 T_9(W b^2) db]
    # W[(r-a)^2 + 0.03(r-a)] = W[ (r^2 + 0.03 r) + (-2r - 0.03) a + a^2 ]
    arg_Dp_a: Poly1 = {
        0: W * (r * r + Fraction(3, 100) * r),
        1: W * (-2 * r - Fraction(3, 100)),
        2: W,
    }
    pref_Dp_a: Poly1 = {0: Fraction(1, 2), 1: W / 2, 3: -W / 30}
    int_Dp_a = p1_integrate(p1_mul(pref_Dp_a, p1_T_trunc(arg_Dp_a, 3)), Fraction(1), r)
    int_Dp_b = p1_integrate(p1_T_trunc({2: W}, 9), Fraction(0), Fraction(1))
    Dp = 2 * int_Dp_a * int_Dp_b

    # D_- = int_r^2 int_0^1 ((W^2 - b^2 - a^2)^3 * (4 - 3a/h) / (3 W h^3)) * T_3(W(a-r)^2/r) * T_7(Wb^2/r) db da
    base_Dm: Poly2 = {(0, 0): W * W, (2, 0): Fraction(-1), (0, 2): Fraction(-1)}
    cube_Dm = p2_pow(base_Dm, 3)
    lin_a: Poly2 = {
        (0, 0): Fraction(4) / (3 * W * h**3),
        (1, 0): Fraction(-3) / (3 * W * h**4),
    }
    # T_3(W(a-r)^2/r) as Poly2 in (a, 0)
    arg_Dm_a: Poly1 = {0: W * r, 1: -2 * W, 2: W / r}
    t3_a_p1 = p1_T_trunc(arg_Dm_a, 3)
    t3_a_p2: Poly2 = {(k, 0): v for k, v in t3_a_p1.items()}
    t7_b_p1 = p1_T_trunc(wb2_r, 7)
    t7_b_p2: Poly2 = {(0, k): v for k, v in t7_b_p1.items()}
    poly_Dm = p2_mul(p2_mul(cube_Dm, lin_a), p2_mul(t3_a_p2, t7_b_p2))
    Dm = p2_integrate(poly_Dm, r, Fraction(2), Fraction(0), Fraction(1))

    assert D0 > Fraction(2962, 1000)
    assert Dp > Fraction(705, 1000)
    assert Dm > Fraction(314, 1000)
    return {"D0": D0, "Dp": Dp, "Dm": Dm}


# ---------------------------------------------------------------------------
# Full verification of Lower Bound (Sections 1-5) & Upper Bound (Sections 6-8)
# ---------------------------------------------------------------------------


def verify_lower_bound(
    ctx: IvCtx,
    B5_baseline: Fraction = Fraction(66562728, 10**8),
    lower_target: Fraction = Fraction(66575, 10**5),
    r0_frac: Fraction = Fraction(49, 100),
    r1_frac: Fraction = Fraction(317, 1000),
    b2_frac: Fraction = Fraction(3836, 1000),
    c2_frac: Fraction = Fraction(1705, 100),
    b3_frac: Fraction = Fraction(4055, 1000),
    c3_frac: Fraction = Fraction(1867, 100),
) -> dict:
    # Parameters with full double-precision uncertainty range from Section 1
    kappa = Iv(ctx, (53999 * ctx.S) // 10**5, -((-(54001 * ctx.S)) // 10**5))
    a_param = Iv(ctx, (7999 * ctx.S) // 10**5, -((-(8001 * ctx.S)) // 10**5))
    lam = ctx.ONE - kappa  # in (0.45999, 0.46001)
    pi = ctx.PI
    sqrt2 = ctx.from_int(2).sqrt()
    r0 = ctx.from_Fraction(r0_frac)
    r1 = ctx.from_Fraction(r1_frac)
    C0 = ctx.frac(33, 4)

    # Eq. (4) check across ENTIRE parameter box:
    # (4*kappa - 2 + lam/5)*r1 < a_param  and  (4*kappa - 2)*r0 < a_param
    lhs4_r1 = (kappa.scale_int(4) - ctx.from_int(2) + lam.div_int(5)) * r1
    lhs4_r0 = (kappa.scale_int(4) - ctx.from_int(2)) * r0
    if not (lhs4_r1.lt(a_param) and lhs4_r0.lt(a_param)):
        raise ValueError("Eq (4) uniform threshold inequality failed")

    # Section 3.2: |C| <= 2 + 8*sqrt(2) + 4*pi < 33*pi/4
    assert (ctx.from_int(2) + sqrt2.scale_int(8) + pi.scale_int(4)).lt(C0 * pi)

    # Eq. (12): u_0 < 21
    u0_ub = (
        ctx.from_int(4)
        + ((sqrt2.scale_int(2) * lam + kappa.scale_int(4)).scale_int(4)) / (lam * pi)
        + (ctx.ONE + kappa.sqr()) / lam.sqr()
        + kappa / lam
    )
    if not u0_ub.lt_frac(21, 1):
        raise ValueError("Eq (12) u_0 < 21 failed")

    # Exact shape constants K, M, N
    K = ctx.frac(8, 3) + ctx.from_int(64) / (pi.scale_int(9))
    M = ctx.from_int(32) / (pi.scale_int(9))
    N = ctx.from_int(128) / (pi.scale_int(45))

    P2s = ctx.ONE + M.scale_int(3)
    S2s = ctx.from_int(2) + M.scale_int(4) + N
    P3s = K
    S3s = K + M.scale_int(3)

    # Since 1 - 3*kappa < 0 and E_k P >= P_k^*, E_k S = S_k^*:
    assert (ctx.ONE - kappa.scale_int(3)).lt_frac(0, 1)
    E2h_ub = ((ctx.ONE - kappa.scale_int(3)) * P2s.div_int(2) + kappa * S2s) / pi
    E2g_lb = ((kappa + ctx.from_int(3)) * P2s.div_int(2) - S2s) / pi
    E3h_ub = ((ctx.ONE - kappa.scale_int(3)) * P3s.div_int(2) + kappa * S3s) / pi
    E3g_lb = ((kappa + ctx.from_int(3)) * P3s.div_int(2) - S3s) / pi

    assert E2h_ub.lt_frac(844, 1000) and E2g_lb.gt_frac(110, 1000)
    assert E3h_ub.lt_frac(945, 1000) and E3g_lb.gt_frac(127, 1000)

    # Eq. (10) + Eq. (13): E_k u_v = v^2 + 2*(2 + E_k h / lam)*v + (4 + 4*E_k h/lam + E_k h^2/lam^2 + kappa/lam)
    E2h2_ub = (ctx.ONE + kappa.sqr()).scale_int(6).div_int(8) - E2g_lb.sqr()
    E3h2_ub = (ctx.ONE + kappa.sqr()).scale_int(7).div_int(8) - E3g_lb.sqr()

    b2_req = ctx.from_int(2) + E2h_ub / lam
    c2_req = ctx.from_int(4) + (E2h_ub.scale_int(4)) / lam + E2h2_ub / lam.sqr() + kappa / lam
    b3_req = ctx.from_int(2) + E3h_ub / lam
    c3_req = ctx.from_int(4) + (E3h_ub.scale_int(4)) / lam + E3h2_ub / lam.sqr() + kappa / lam

    b2 = ctx.from_Fraction(b2_frac)
    c2 = ctx.from_Fraction(c2_frac)
    b3 = ctx.from_Fraction(b3_frac)
    c3 = ctx.from_Fraction(c3_frac)
    if not (b2_req.lt(b2) and c2_req.lt(c2) and b3_req.lt(b3) and c3_req.lt(c3)):
        raise ValueError("Eq (13) quadratic moment majorization (b_k, c_k) failed")

    # Eq. (14): E_G delta_G >= 1/5 - (52/(3*pi))*(2/5)*(1/5)^{5/2} > 0.16
    sqrt_fifth = ctx.frac(1, 5).sqrt()
    EdG_lb = ctx.frac(1, 5) - (ctx.from_int(104) * sqrt_fifth) / (pi.scale_int(15 * 25))
    assert EdG_lb.gt_frac(16, 100)

    # Section 5: Gamma(7/2), Gamma(9/2), incomplete gamma tails
    sqrt_pi = pi.sqrt()
    G72 = (sqrt_pi.scale_int(15)).div_int(8)
    G92 = (G72.scale_int(7)).div_int(2)
    assert G72.gt_frac(332, 100) and G92.gt_frac(116, 10)

    x1 = ctx.frac(128, 10)  # 12.8
    x2 = ctx.frac(66, 10)  # 6.6
    exp_x1 = ctx.exp_pos(x1)
    exp_x2 = ctx.exp_pos(x2)
    assert exp_x1.gt_frac(350000, 1) and exp_x2.gt_frac(730, 1)

    def F_lb(nu_num: int, nu_den: int, G_nu: Iv, x_iv: Iv, exp_x: Iv) -> Iv:
        # 1 - x^{nu-1} e^{-x} / ((1 - (nu-1)/x) * Gamma(nu))
        # Here nu = 7/2 -> nu-1 = 5/2; nu = 9/2 -> nu-1 = 7/2
        assert nu_den == 2
        m_half = nu_num - 2  # 5 or 7
        sx = x_iv.sqrt()
        x_pow = ctx.ONE
        for _ in range(m_half):
            x_pow = x_pow * sx
        nu_m1 = ctx.frac(m_half, 2)
        tail = x_pow / (exp_x * (ctx.ONE - nu_m1 / x_iv) * G_nu)
        return ctx.ONE - tail

    F72_x1 = F_lb(7, 2, G72, x1, exp_x1)
    F92_x1 = F_lb(9, 2, G92, x1, exp_x1)
    F72_x2 = F_lb(7, 2, G72, x2, exp_x2)
    F92_x2 = F_lb(9, 2, G92, x2, exp_x2)
    assert F72_x1.gt_frac(997, 1000) and F92_x1.gt_frac(997, 1000)
    assert F72_x2.gt_frac(92, 100) and F92_x2.gt_frac(81, 100)

    # Check threshold x = pi * r0^2 * c_k > 12.8 and d_k = c_k - b_k^2 > 0
    assert (pi * r0.sqr() * c2).gt(x1)
    assert (pi * r0.sqr() * c3).gt(x1)
    d2 = c2 - b2.sqr()
    d3 = c3 - b3.sqr()
    assert d2.gt_frac(0, 1) and d3.gt_frac(0, 1)

    def eval_Ik(ck: Iv, dk: Iv) -> Iv:
        c2p = ck.sqr()
        c3p = c2p * ck
        c4p = c3p * ck
        c5p = c4p * ck
        t1 = ctx.frac(11, 24) / c3p - (C0.scale_int(7).div_int(32)) / c4p
        t2 = (dk.div_int(2)) * (ctx.frac(11, 32) / c4p - (C0.scale_int(7).div_int(40)) / c5p)
        return (lam.scale_int(15).div_int(4)) * (t1 + t2)

    I2 = eval_Ik(c2, d2)
    I3 = eval_Ik(c3, d3)
    assert I2.gt_frac(12884, 10**8) and I3.gt_frac(10007, 10**8)

    # Second term: 0.16 * J_{r1}(sqrt(21))
    assert (pi * r1.sqr()).scale_int(21).gt(x2)
    s21 = ctx.from_int(21).sqrt()
    p21_72 = s21 * ctx.from_int(21 * 21 * 21)
    J_term = (
        (ctx.frac(16, 100) * lam.scale_int(15).div_int(4))
        / p21_72
        * (ctx.frac(92, 100) + ctx.frac(81, 100) * ctx.frac(7, 4) * (ctx.ONE - C0.div_int(21)))
    )
    assert J_term.gt_frac(1157, 10**8)

    added_lb = (ctx.frac(997, 1000).div_int(2)) * (I2 + I3) + J_term
    beta_lb = ctx.from_Fraction(B5_baseline) + added_lb
    if not beta_lb.gt_frac(lower_target.numerator, lower_target.denominator):
        raise ValueError(
            f"Lower bound target {lower_target} not met: beta_lb >= {ctx.fmt_lo(beta_lb, 12)}"
        )
    return {
        "I2_10d_lo": ctx.fmt_lo(I2, 10),
        "I3_10d_lo": ctx.fmt_lo(I3, 10),
        "J_term_10d_lo": ctx.fmt_lo(J_term, 10),
        "added_10d_lo": ctx.fmt_lo(added_lb, 10),
        "beta_lb_10d_lo": ctx.fmt_lo(beta_lb, 10),
    }


def verify_upper_bound(
    ctx: IvCtx,
    poly_ints: dict,
    g_star_frac: Fraction = Fraction(8342236, 10**7),
    upper_target: Fraction = Fraction(83422, 10**5),
    p_lo_claim: Fraction = Fraction(388, 10**5),
) -> dict:
    W_f = Fraction(49, 20)
    r_f = Fraction(7, 5)
    W = ctx.from_Fraction(W_f)
    r = ctx.from_Fraction(r_f)
    pi = ctx.PI

    # Section 6.2: 1/2 <= F_{a,b}(z) < 6.5 on a in [1,2], b in [-1,1], z in [-W,W]
    # Max of (a^2 + (W+1)^2)/(2a) is at a=1 or a=2:
    max_F_a1 = (1 + (W_f + 1) ** 2) / 2
    max_F_a2 = (4 + (W_f + 1) ** 2) / 4
    assert max(max_F_a1, max_F_a2) < Fraction(65, 10)

    # Section 7.2: e^{-V(r, 0)} > 0.000976
    V_r0_f = W_f * r_f + W_f**3 / (3 * r_f)
    exp_neg_Vr0 = ctx.exp_neg(ctx.from_Fraction(V_r0_f))
    assert exp_neg_Vr0.gt_frac(976, 10**6)

    D_sum_f = poly_ints["D0"] + poly_ints["Dp"] + poly_ints["Dm"]
    p_lb = exp_neg_Vr0 * ctx.from_Fraction(D_sum_f)
    if not p_lb.gt_frac(p_lo_claim.numerator, p_lo_claim.denominator):
        raise ValueError(
            f"p lower bound {p_lo_claim} failed: p_lb >= {ctx.fmt_lo(p_lb, 10)}"
        )

    # Section 7.3: p <= 3.9 * e^{-6.2525} < 0.0076
    Vt_large_f = W_f * W_f + Fraction(1, 4)
    assert Vt_large_f == Fraction(62525, 10000)
    pref_large_f = 1 + 2 * (W_f - 1)
    assert pref_large_f == Fraction(39, 10)
    p_ub = ctx.from_Fraction(pref_large_f) * ctx.exp_neg(ctx.from_Fraction(Vt_large_f))
    assert p_ub.lt_frac(76, 10**4)

    # Eq. (21): e^{-W}*(1/(W-1/2) + 2/(W-1/2)^2) + (6.5 - W)*0.0076 < 0.122
    exp_neg_W = ctx.exp_neg(W)
    Wm = ctx.from_Fraction(W_f - Fraction(1, 2))
    eq21_const = exp_neg_W * (ctx.ONE / Wm + ctx.from_int(2) / Wm.sqr()) + ctx.from_Fraction(
        (Fraction(65, 10) - W_f) * Fraction(76, 10**4)
    )
    assert eq21_const.lt_frac(122, 1000)
    assert Fraction(22) - Fraction(65, 10) < 16

    # Eq. (22): K_0 <= 2*e^{-W}*(1 + sqrt(pi)/(2*sqrt(W))) + e^{-2W}/W < 0.275
    K0_ub = (
        exp_neg_W.scale_int(2) * (ctx.ONE + pi.sqrt() / (W.sqrt().scale_int(2)))
        + exp_neg_W.sqr() / W
    )
    assert K0_ub.lt_frac(275, 1000)

    # Section 8.2: P(G_j) >= 1 - 3 * e^{-19.6} * sum_{i=0}^4 19.6^i / i! > 0.999
    lam_G_f = 8 * W_f
    assert lam_G_f == Fraction(196, 10)
    tail_sum_f = Fraction(0)
    fact = 1
    for i in range(5):
        if i > 0:
            fact *= i
        tail_sum_f += (lam_G_f**i) / fact
    PG_lb = ctx.ONE - ctx.from_Fraction(3 * tail_sum_f) * ctx.exp_neg(ctx.from_Fraction(lam_G_f))
    assert PG_lb.gt_frac(999, 1000)

    # Section 8.3: R(p) = p^2 * [0.999 - 0.55*(0.122 + 16*p)] is strictly increasing on [p_lo_claim, 0.0076]
    # R'(p) = p * [2*(0.999 - 0.55*0.122) - 3*0.55*16*p] = p * [1.8638 - 26.4*p]
    # Minimum on [0, 0.0076] is at p = 0.0076: 1.8638 - 26.4*0.0076 > 0
    assert Fraction(18638, 10000) - Fraction(264, 10) * Fraction(76, 10000) > 0

    R_at_p = (p_lo_claim**2) * (
        Fraction(999, 1000)
        - Fraction(55, 100) * (Fraction(122, 1000) + 16 * p_lo_claim)
    )
    saving_f = (2 * R_at_p) / (3 * W_f)
    if not (saving_f > Fraction(367, 10**8)):
        raise ValueError(f"Saving {saving_f} not > 0.00000367")
    beta_ub_f = g_star_frac - saving_f
    if not (beta_ub_f < upper_target):
        raise ValueError(f"Upper bound target {upper_target} violated: beta_ub = {beta_ub_f}")

    return {
        "p_lb_10d_lo": ctx.fmt_lo(p_lb, 10),
        "p_ub_10d_hi": ctx.fmt_hi(p_ub, 10),
        "K0_ub_10d_hi": ctx.fmt_hi(K0_ub, 10),
        "PG_lb_10d_lo": ctx.fmt_lo(PG_lb, 10),
        "saving_10d_lo": ctx.fmt_lo(ctx.from_Fraction(saving_f), 10),
        "beta_ub_10d_hi": ctx.fmt_hi(ctx.from_Fraction(beta_ub_f), 10),
    }


def main() -> None:
    t0 = time.monotonic()
    here = os.path.dirname(os.path.abspath(__file__))
    proof_path = os.path.join(here, "data", "PROOF.md")
    with open(proof_path, "rb") as f:
        proof_sha = hashlib.sha256(f.read()).hexdigest()
    assert proof_sha == EXPECTED_PROOF_SHA256, f"PROOF.md SHA mismatch: {proof_sha}"

    poly_ints = compute_exact_section72_polynomial_integrals()
    ctx_dec = IvCtx("decimal_1e60", 10**60)
    ctx_bin = IvCtx("binary_2e200", 1 << 200)

    lb_dec = verify_lower_bound(ctx_dec)
    lb_bin = verify_lower_bound(ctx_bin)
    ub_dec = verify_upper_bound(ctx_dec, poly_ints)
    ub_bin = verify_upper_bound(ctx_bin, poly_ints)

    assert lb_dec == lb_bin, f"Lower bound dual-engine mismatch: {lb_dec} != {lb_bin}"
    assert ub_dec == ub_bin, f"Upper bound dual-engine mismatch: {ub_dec} != {ub_bin}"

    # -----------------------------------------------------------------------
    # 6 surgical adversarial red negative controls (all MUST be refused)
    # -----------------------------------------------------------------------
    controls = {}

    # RC1: Overtight lower bound target 0.66576
    try:
        verify_lower_bound(ctx_dec, lower_target=Fraction(66576, 10**5))
        raise AssertionError("RC1 unexpectedly passed")
    except ValueError as e:
        controls["RC1_overtight_lower_0p66576"] = f"REFUSED: {e}"

    # RC2: Overtight upper bound target 0.834219
    try:
        verify_upper_bound(ctx_dec, poly_ints, upper_target=Fraction(834219, 10**6))
        raise AssertionError("RC2 unexpectedly passed")
    except ValueError as e:
        controls["RC2_overtight_upper_0p834219"] = f"REFUSED: {e}"

    # RC3: Corrupt r0 = 0.52 breaks Eq. (4) uniform threshold inequality
    try:
        verify_lower_bound(ctx_dec, r0_frac=Fraction(52, 100))
        raise AssertionError("RC3 unexpectedly passed")
    except ValueError as e:
        controls["RC3_invalid_r0_eq4"] = f"REFUSED: {e}"

    # RC4: Corrupt moment upper bound c2 = 16.5 breaks Eq. (13) majorization
    try:
        verify_lower_bound(ctx_dec, c2_frac=Fraction(165, 10))
        raise AssertionError("RC4 unexpectedly passed")
    except ValueError as e:
        controls["RC4_invalid_c2_eq13"] = f"REFUSED: {e}"

    # RC5: Inflated one-sided probability claim p_lo = 0.0040 fails Section 7.2
    try:
        verify_upper_bound(ctx_dec, poly_ints, p_lo_claim=Fraction(40, 10**4))
        raise AssertionError("RC5 unexpectedly passed")
    except ValueError as e:
        controls["RC5_inflated_p_lo_0p0040"] = f"REFUSED: {e}"

    # RC6: Binary engine refuses weakened upstream g_* = 0.8342240 for target 0.83422
    try:
        verify_upper_bound(ctx_bin, poly_ints, g_star_frac=Fraction(8342240, 10**7))
        raise AssertionError("RC6 unexpectedly passed")
    except ValueError as e:
        controls["RC6_bin_weakened_gstar"] = f"REFUSED: {e}"

    assert len(controls) == 6

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    receipt = {
        "constant": "C_12a",
        "reference": "[Gu2026]",
        "spec_file": "PROOF.md",
        "spec_sha256": proof_sha,
        "status": "CERTIFIED_PASS",
        "exact_poly_integrals": {
            "D0_frac": f"{poly_ints['D0'].numerator}/{poly_ints['D0'].denominator}",
            "Dp_frac": f"{poly_ints['Dp'].numerator}/{poly_ints['Dp'].denominator}",
            "Dm_frac": f"{poly_ints['Dm'].numerator}/{poly_ints['Dm'].denominator}",
            "D0_10d": ctx_dec.fmt_lo(ctx_dec.from_Fraction(poly_ints["D0"]), 10),
            "Dp_10d": ctx_dec.fmt_lo(ctx_dec.from_Fraction(poly_ints["Dp"]), 10),
            "Dm_10d": ctx_dec.fmt_lo(ctx_dec.from_Fraction(poly_ints["Dm"]), 10),
        },
        "lower_bound_result": lb_dec,
        "upper_bound_result": ub_dec,
        "dual_engine_exact_match": True,
        "lower_0p66575_certified_given_B5": True,
        "upper_0p83422_certified_given_gstar": True,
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
