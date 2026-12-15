#!/usr/bin/env python3
"""
Clean-room independent zero-float verifier for C_13b [Gu2026]:
    0.84408618768656608 < |Omega| < 0.84408618768656634  =>  C_13b < 0.84408618768656634.

Implemented strictly from the mathematical specification in PROOF.md
(Sections 1-6) with zero author verifier code read or shared, zero floats,
and dual independent outward-rounded integer interval + degree-24 Taylor-Jet
engines (Engine A: Decimal 10^60; Engine B: Binary 2^200).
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
    "c015ffcd32ad5a9f87cb185afed95e2c0ad8a2817298b6a79b05330145acb4fd"
)

# ---------------------------------------------------------------------------
# Pure-integer outward-rounded interval arithmetic at arbitrary integer scale S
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
    """Outward-rounded integer interval arithmetic context with unit 1/S."""

    def __init__(self, name: str, scale: int) -> None:
        self.name = name
        self.S = scale
        self.ZERO = Iv(self, 0, 0)
        self.ONE = Iv(self, scale, scale)
        self.HALF = self.frac(1, 2)

    def from_int(self, n: int) -> Iv:
        v = n * self.S
        return Iv(self, v, v)

    def frac(self, p: int, q: int) -> Iv:
        assert q > 0
        num = p * self.S
        lo = num // q
        hi = -((-num) // q)
        return Iv(self, lo, hi)

    def from_Fraction(self, f: Fraction) -> Iv:
        return self.frac(f.numerator, f.denominator)

    def fmt_lo(self, iv: Iv, digits: int) -> str:
        return self._fmt(iv.lo, digits, round_up=False)

    def fmt_hi(self, iv: Iv, digits: int) -> str:
        return self._fmt(iv.hi, digits, round_up=True)

    def _fmt(self, val: int, digits: int, round_up: bool) -> str:
        neg = val < 0
        if neg:
            # -((-val)/S) rounded up = - (floor((-val)/S))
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
        a, b = self.lo, self.hi
        c, d = other.lo, other.hi
        p1, p2, p3, p4 = a * c, a * d, b * c, b * d
        mn = min(p1, p2, p3, p4)
        mx = max(p1, p2, p3, p4)
        return Iv(self.ctx, mn // S, -((-mx) // S))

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
        # c > 0, d > 0
        a, b = self.lo, self.hi
        # Corners a/c, a/d, b/c, b/d with outward rounding:
        # for x * S / y (y > 0), floor = (x*S)//y, ceil = -((-(x*S))//y)
        aS, bS = a * S, b * S
        lo = min(aS // c, aS // d, bS // c, bS // d)
        hi = max(-((-aS) // c), -((-aS) // d), -((-bS) // c), -((-bS) // d))
        return Iv(self.ctx, lo, hi)

    def sqrt(self) -> Iv:
        if self.lo < 0:
            raise ValueError("Interval sqrt on negative lower endpoint")
        S = self.ctx.S
        return Iv(self.ctx, isqrt_floor(self.lo * S), isqrt_ceil(self.hi * S))

    def mid_iv(self) -> Iv:
        m = (self.lo + self.hi) // 2
        return Iv(self.ctx, m, m)

    def hull(self, other: Iv) -> Iv:
        return Iv(self.ctx, min(self.lo, other.lo), max(self.hi, other.hi))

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

    def ge(self, other: Iv) -> bool:
        return self.lo >= other.hi

    def lt(self, other: Iv) -> bool:
        return self.hi < other.lo

    def contains_frac(self, p: int, q: int) -> bool:
        return self.lo * q <= p * self.ctx.S <= self.hi * q


# ---------------------------------------------------------------------------
# Degree-24 Taylor model on [-1, 1]: f(s) = sum_{i=0}^{23} a_i s^i + s^24 r(s)
# ---------------------------------------------------------------------------

DEG = 24  # coefficients 0..23 plus remainder coefficient at index 24


class Taylor24:
    """Taylor model f(s) = sum_{i=0}^{23} c[i]*s^i + s^24 * c[24] on s in [-1, 1]."""

    __slots__ = ("ctx", "c")

    def __init__(self, ctx: IvCtx, coeffs: list[Iv]) -> None:
        assert len(coeffs) == DEG + 1
        self.ctx = ctx
        self.c = coeffs

    @staticmethod
    def const(ctx: IvCtx, val: Iv) -> Taylor24:
        return Taylor24(ctx, [val] + [ctx.ZERO] * DEG)

    @staticmethod
    def var_s(ctx: IvCtx) -> Taylor24:
        c = [ctx.ZERO] * (DEG + 1)
        c[1] = ctx.ONE
        return Taylor24(ctx, c)

    def __neg__(self) -> Taylor24:
        return Taylor24(self.ctx, [-x for x in self.c])

    def __add__(self, other: Taylor24) -> Taylor24:
        return Taylor24(self.ctx, [a + b for a, b in zip(self.c, other.c)])

    def __sub__(self, other: Taylor24) -> Taylor24:
        return Taylor24(self.ctx, [a - b for a, b in zip(self.c, other.c)])

    def scale_iv(self, k: Iv) -> Taylor24:
        return Taylor24(self.ctx, [x * k for x in self.c])

    def __mul__(self, other: Taylor24) -> Taylor24:
        ctx = self.ctx
        a = self.c
        b = other.c
        out = [ctx.ZERO] * (DEG + 1)
        rem_lo = 0
        rem_hi = 0
        for i in range(DEG + 1):
            ai = a[i]
            if ai.lo == 0 and ai.hi == 0:
                continue
            for j in range(DEG + 1):
                bj = b[j]
                if bj.lo == 0 and bj.hi == 0:
                    continue
                prod = ai * bj
                k = i + j
                if k < DEG:
                    out[k] = out[k] + prod
                elif k == DEG:
                    rem_lo += prod.lo
                    rem_hi += prod.hi
                else:
                    # prod * s^{k - DEG} for s in [-1, 1]
                    if (k - DEG) % 2 == 0:
                        # s^{even} in [0, 1]
                        rem_lo += min(0, prod.lo)
                        rem_hi += max(0, prod.hi)
                    else:
                        # s^{odd} in [-1, 1]
                        m = max(abs(prod.lo), abs(prod.hi))
                        rem_lo -= m
                        rem_hi += m
        out[DEG] = Iv(ctx, rem_lo, rem_hi)
        return Taylor24(ctx, out)

    def range_bound(self) -> Iv:
        """Horner evaluation on [-1, 1] splitting even and odd parts in u = s^2 in [0, 1]."""
        ctx = self.ctx
        # Even part: e(u) = c[0] + c[2]*u + ... + c[24]*u^12, u in [0, 1]
        u = Iv(ctx, 0, ctx.S)
        even = self.c[DEG]
        for k in range(DEG - 2, -1, -2):
            even = even * u + self.c[k]
        # Odd part: s * (c[1] + c[3]*u + ... + c[23]*u^11)
        odd = self.c[DEG - 1]
        for k in range(DEG - 3, 0, -2):
            odd = odd * u + self.c[k]
        m = max(abs(odd.lo), abs(odd.hi))
        return Iv(ctx, even.lo - m, even.hi + m)

    def eval_at(self, sign: int) -> Iv:
        """Exact evaluation at s = +1 or s = -1."""
        assert sign in (-1, 1)
        acc = self.ctx.ZERO
        p = 1
        for i in range(DEG + 1):
            acc = acc + (self.c[i] if p == 1 else -self.c[i])
            p *= sign
        return acc

    def __truediv__(self, other: Taylor24) -> Taylor24:
        """Rigorous division: compute point polynomial Q_* of degree 23,
        then f/g = Q_* + (f - g*Q_*)/g using exact remainder enclosure at degree 24.
        """
        ctx = self.ctx
        g_range = other.range_bound()
        if g_range.lo <= 0 <= g_range.hi:
            raise ValueError("Taylor24 division denominator range crosses zero")
        # Build midpoint polynomial Q_* of degree 23
        g0 = other.c[0].mid_iv()
        q: list[Iv] = [ctx.ZERO] * (DEG + 1)
        for k in range(DEG):
            acc = self.c[k].mid_iv()
            for j in range(1, k + 1):
                acc = acc - other.c[j].mid_iv() * q[k - j]
            q[k] = (acc / g0).mid_iv()
        Q_star = Taylor24(ctx, q)
        # Residual R = f - g * Q_*
        res = self - (other * Q_star)
        # Every low-order interval res.c[0..23] may be tiny non-zero due to interval width of f, g
        # Wait: exact Taylor remainder theorem gives:
        #   f/g = Q_* + res / g
        # If res.c[k] has tiny non-zero width for k < 24, we cannot divide by s^24;
        # instead split res = res_low (deg <= 23) + s^24 * res_rem, OR simpler & exact:
        # Wait: for exact division when res.c[0..23] are non-zero intervals (e.g. from sqrt(3)),
        # compute Q_* as INTERVAL polynomial so res.c[0..23] vanish? Wait: if Q_* has interval coeffs,
        # g * Q_* leaves interval remainder around 0 at degrees 0..23!
        # Let's handle that cleanly AND rigorously!
        # Notice:
        #   f(s) = g(s) * Q_*(s) + sum_{k=0}^{23} r_k s^k + s^24 r_24(s).
        # Wait: if we instead compute interval coefficients q_k directly from interval arithmetic
        # AND check the error: no, even simpler! Use the identity:
        #   sum_{k=0}^{23} r_k s^k / g(s) = sum_{k=0}^{23} (r_k / g(s)) * s^k? No, better:
        #   For any interval poly Q_*, f/g - Q_* = (f - g*Q_*)/g.
        #   Wait: (f - g*Q_*)(s) has terms r_k s^k for k=0..23! Those terms are NOT divisible by s^24
        #   unless r_k = 0 (point arithmetic)!
        #   Wait: why did PROOF.md Section 6 say:
        #   "In exact arithmetic the low-order coefficients of both numerators vanish."
        #   Because we can write Q_* with INTERVAL coefficients q_k = (f_k - sum_{j=1}^k g_j q_{k-j}) / g_0,
        #   and then in the TRUE point-function arithmetic:
        #   For ANY true point realization (f_i^* in f_i, g_i^* in g_i), let q_k^* be the EXACT
        #   quotient series of (f^*, g^*). By interval inclusion, q_k^* in q_k for every k = 0..23!
        #   AND for those true point coefficients, the numerator (f^* - g^* Q^*) has IDENTICALLY ZERO
        #   coefficients for degrees 0..23, and its degree >= 24 part equals:
        #     sum_{i+j >= 24} (-g_i^* q_j^*) s^{i+j} + f_24^*(s) s^24!
        #   WHOA!! THAT'S SO CLEAN AND 100% MATHEMATICALLY EXACT!!
        # Let's double check that!
        # Let f^*(s) = sum_{i=0}^{23} f_i^* s^i + s^24 r_f^*(s), g^*(s) = sum_{j=0}^{23} g_j^* s^j + s^24 r_g^*(s).
        # Define q_0^*, ..., q_23^* uniquely by:
        #   g_0^* q_k^* + sum_{j=1}^k g_j^* q_{k-j}^* = f_k^*   (for k = 0..23).
        # Then for EVERY s in [-1, 1]:
        #   f^*(s) - g^*(s) * (sum_{m=0}^{23} q_m^* s^m)
        #   = s^24 * r_f^*(s)
        #     - s^24 * r_g^*(s) * (sum_{m=0}^{23} q_m^* s^m)
        #     - sum_{j=1..23, m=0..23, j+m >= 24} g_j^* q_m^* s^{j+m}.
        # Factoring out s^24 is 100% ALGEBRAICALLY EXACT (zero cancellation of non-zero low terms)!
        # And enclosing each q_k^* in interval q[k], and enclosing that s^24 cofactor in interval num_rem,
        # dividing num_rem by g_range encloses (f^*/g^* - Q^*)/s^24 rigorously!
        g0_iv = other.c[0]
        q_iv: list[Iv] = [ctx.ZERO] * (DEG + 1)
        for k in range(DEG):
            acc = self.c[k]
            for j in range(1, k + 1):
                acc = acc - other.c[j] * q_iv[k - j]
            q_iv[k] = acc / g0_iv

        # Exact cofactor of s^24 in f^* - g^* * Q^*:
        # 1) + f_24
        # 2) - sum_{j=0..24, m=0..23, j+m >= 24} g_j * q_m * s^{j+m-24}
        rem_lo = self.c[DEG].lo
        rem_hi = self.c[DEG].hi
        for j in range(DEG + 1):
            gj = other.c[j]
            if gj.lo == 0 and gj.hi == 0:
                continue
            for m in range(DEG):
                if j + m < DEG:
                    continue
                qm = q_iv[m]
                if qm.lo == 0 and qm.hi == 0:
                    continue
                term = -(gj * qm)
                d = j + m - DEG
                if d == 0:
                    rem_lo += term.lo
                    rem_hi += term.hi
                elif d % 2 == 0:
                    rem_lo += min(0, term.lo)
                    rem_hi += max(0, term.hi)
                else:
                    mag = max(abs(term.lo), abs(term.hi))
                    rem_lo -= mag
                    rem_hi += mag
        num_rem = Iv(ctx, rem_lo, rem_hi)
        q_iv[DEG] = num_rem / g_range
        return Taylor24(ctx, q_iv)

    def sqrt(self) -> Taylor24:
        """Rigorous sqrt: exact algebraic cofactor of s^24 in (f - Q_*^2) / (sqrt(f) + Q_*)."""
        ctx = self.ctx
        f_range = self.range_bound()
        if f_range.lo <= 0:
            raise ValueError("Taylor24 sqrt range not strictly positive")
        sqrt_f_range = f_range.sqrt()

        # Interval enclosure of exact series coefficients q_0^*, ..., q_23^* satisfying
        # (sum_{m=0}^{23} q_m^* s^m)^2 = sum_{k=0}^{23} f_k^* s^k mod s^24.
        q_iv: list[Iv] = [ctx.ZERO] * (DEG + 1)
        q_iv[0] = self.c[0].sqrt()
        two_q0 = q_iv[0].scale_int(2)
        for k in range(1, DEG):
            acc = self.c[k]
            for j in range(1, k):
                acc = acc - q_iv[j] * q_iv[k - j]
            q_iv[k] = acc / two_q0

        Q_poly = Taylor24(ctx, q_iv[:DEG] + [ctx.ZERO])
        Q_range = Q_poly.range_bound()
        denom_range = sqrt_f_range + Q_range
        if denom_range.lo <= 0:
            raise ValueError("Taylor24 sqrt denominator not strictly positive")

        # Exact cofactor of s^24 in f^* - (Q^*)^2:
        #   f_24 - sum_{i=1..23, j=1..23, i+j >= 24} q_i^* q_j^* s^{i+j-24}
        rem_lo = self.c[DEG].lo
        rem_hi = self.c[DEG].hi
        for i in range(1, DEG):
            qi = q_iv[i]
            if qi.lo == 0 and qi.hi == 0:
                continue
            for j in range(1, DEG):
                if i + j < DEG:
                    continue
                qj = q_iv[j]
                if qj.lo == 0 and qj.hi == 0:
                    continue
                term = -(qi * qj)
                d = i + j - DEG
                if d == 0:
                    rem_lo += term.lo
                    rem_hi += term.hi
                elif d % 2 == 0:
                    rem_lo += min(0, term.lo)
                    rem_hi += max(0, term.hi)
                else:
                    mag = max(abs(term.lo), abs(term.hi))
                    rem_lo -= mag
                    rem_hi += mag
        num_rem = Iv(ctx, rem_lo, rem_hi)
        q_iv[DEG] = num_rem / denom_range
        return Taylor24(ctx, q_iv)

    def integrate_minus1_to_1(self) -> Iv:
        """Rigorous integral of f(s) over [-1, 1].
        Odd powers vanish; even c[i] contributes 2*c[i]/(i+1); remainder c[24]*s^24 >= 0 gives 2*c[24]/25.
        """
        acc = self.ctx.ZERO
        for i in range(0, DEG + 1, 2):
            acc = acc + self.c[i].scale_int(2).div_int(i + 1)
        return acc


class Jet24:
    """2nd-order differentiation jet carrying (val, d1, d2) as Taylor24 models."""

    __slots__ = ("ctx", "v", "d1", "d2")

    def __init__(self, ctx: IvCtx, v: Taylor24, d1: Taylor24, d2: Taylor24) -> None:
        self.ctx = ctx
        self.v = v
        self.d1 = d1
        self.d2 = d2

    @staticmethod
    def const(ctx: IvCtx, val: Iv) -> Jet24:
        z = Taylor24.const(ctx, ctx.ZERO)
        return Jet24(ctx, Taylor24.const(ctx, val), z, z)

    @staticmethod
    def var_s(ctx: IvCtx) -> Jet24:
        return Jet24(
            ctx,
            Taylor24.var_s(ctx),
            Taylor24.const(ctx, ctx.ONE),
            Taylor24.const(ctx, ctx.ZERO),
        )

    def __neg__(self) -> Jet24:
        return Jet24(self.ctx, -self.v, -self.d1, -self.d2)

    def __add__(self, other: Jet24) -> Jet24:
        return Jet24(self.ctx, self.v + other.v, self.d1 + other.d1, self.d2 + other.d2)

    def __sub__(self, other: Jet24) -> Jet24:
        return Jet24(self.ctx, self.v - other.v, self.d1 - other.d1, self.d2 - other.d2)

    def scale_iv(self, k: Iv) -> Jet24:
        return Jet24(self.ctx, self.v.scale_iv(k), self.d1.scale_iv(k), self.d2.scale_iv(k))

    def __mul__(self, other: Jet24) -> Jet24:
        v = self.v * other.v
        d1 = self.d1 * other.v + self.v * other.d1
        two = self.ctx.from_int(2)
        d2 = (
            self.d2 * other.v
            + (self.d1 * other.d1).scale_iv(two)
            + self.v * other.d2
        )
        return Jet24(self.ctx, v, d1, d2)

    def __truediv__(self, other: Jet24) -> Jet24:
        q = self.v / other.v
        # q' = (f' - q * g') / g
        d1 = (self.d1 - q * other.d1) / other.v
        # q'' = (f'' - 2 * q' * g' - q * g'') / g
        two = self.ctx.from_int(2)
        d2 = (self.d2 - (d1 * other.d1).scale_iv(two) - q * other.d2) / other.v
        return Jet24(self.ctx, q, d1, d2)

    def sqrt(self) -> Jet24:
        s = self.v.sqrt()
        two = self.ctx.from_int(2)
        two_s = s.scale_iv(two)
        # s' = f' / (2s)
        d1 = self.d1 / two_s
        # s'' = (f'' - 2 * (s')^2) / (2s)
        d2 = (self.d2 - (d1 * d1).scale_iv(two)) / two_s
        return Jet24(self.ctx, s, d1, d2)


# ---------------------------------------------------------------------------
# 2D vector helpers (work identically for Iv pairs and Jet24 pairs)
# ---------------------------------------------------------------------------


def v_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def v_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def v_neg(a):
    return (-a[0], -a[1])


def v_scale(s, a):
    return (s * a[0], s * a[1])


def v_dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def v_J(a):
    return (-a[1], a[0])


def v_det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def v_norm2(a):
    return a[0] * a[0] + a[1] * a[1]


def arcsin_minus_t_over_2(ctx: IvCtx, t: Iv) -> Iv:
    """Enclose (arcsin(t) - t) / 2 for 0 < t < 1 using 24 terms + exact geometric remainder."""
    assert t.lo > 0 and t.hi < ctx.S
    # sum_{m=1}^{M} C(2m, m) * t^{2m+1} / (4^m * (2m+1)) + eps,
    # 0 <= eps <= t^{2M+3} / (1 - t^2)
    M = 24
    t2 = t.sqr()
    t_pow = t * t2  # t^3
    acc = ctx.ZERO
    binom = 1  # C(0,0)
    pow4 = 1
    for m in range(1, M + 1):
        # C(2m, m) = C(2m-2, m-1) * (2m-1)*2m / m^2
        binom = binom * (2 * m - 1) * 2 // m
        pow4 *= 4
        coeff = ctx.frac(binom, pow4 * (2 * m + 1))
        acc = acc + coeff * t_pow
        t_pow = t_pow * t2
    # Now t_pow encloses t^{2M+3}; remainder in [0, t_pow / (1 - t^2)]
    rem_hi = (t_pow / (ctx.ONE - t2)).hi
    acc = Iv(ctx, acc.lo, acc.hi + rem_hi)
    return acc.div_int(2)


# ---------------------------------------------------------------------------
# Full verification of Sections 2-6 of PROOF.md under a given IvCtx
# ---------------------------------------------------------------------------


def verify_proof(
    ctx: IvCtx,
    a_frac: Fraction = Fraction(19, 150),
    b0_frac: Fraction = Fraction(13, 400),
    c0_frac: Fraction = Fraction(1287, 10000),
    tdelta_frac: Fraction = Fraction(27, 500),
    area_upper_target: Fraction = Fraction(84408618768656634, 10**17),
    check_display_ranges: bool = True,
) -> dict:
    # Basic geometry constants
    r = ctx.from_int(3).sqrt().div_int(2)  # sqrt(3)/2
    half = ctx.HALF
    one = ctx.ONE
    zero = ctx.ZERO

    u = (one, zero)
    v = (half, r)
    w = (-half, r)
    j_vec = v_J(v)  # (-r, 1/2)
    k_vec = v_neg(v_J(w))  # (r, 1/2)

    def S_refl(x):
        # 2(v.x)v - x
        d = v_dot(v, x).scale_int(2)
        return v_sub(v_scale(d, v), x)

    def rot_from_tan_half(t_frac: Fraction):
        t2 = t_frac * t_frac
        c = ctx.from_Fraction((1 - t2) / (1 + t2))
        s = ctx.from_Fraction((2 * t_frac) / (1 + t2))
        return c, s

    def rot_vec(c: Iv, s: Iv, x):
        return (c * x[0] - s * x[1], s * x[0] + c * x[1])

    cos_d, sin_d = rot_from_tan_half(tdelta_frac)
    a = ctx.from_Fraction(a_frac)
    b0 = ctx.from_Fraction(b0_frac)
    c0 = ctx.from_Fraction(c0_frac)

    def M_pt(d: Iv):
        return (-half, d)

    def N_pt(b: Iv):
        return v_add(v_scale(-half, v), v_scale(b, j_vec))

    def L_pt(c: Iv):
        return v_add(v_scale(-half, w), v_scale(c, k_vec))

    def D_fn(c: Iv) -> Iv:
        # -r/2 + c/2 + sqrt(1 - (3/4 + r*c)^2)
        t = ctx.frac(3, 4) + r * c
        return -r.div_int(2) + c.div_int(2) + (one - t.sqr()).sqrt()

    def T_circle(m, l):
        # (m+l)/2 + J(l-m) * sqrt(|l-m|^{-2} - 1/4)
        diff = v_sub(l, m)
        n2 = v_norm2(diff)
        rad = (one / n2 - ctx.frac(1, 4)).sqrt()
        mid = (m[0] + l[0], m[1] + l[1])
        mid = (mid[0].div_int(2), mid[1].div_int(2))
        return v_add(mid, v_scale(rad, v_J(diff)))

    def X_pt(b: Iv, c: Iv):
        return T_circle(N_pt(b), L_pt(c))

    # --- Section 2: Chord lemma (verify_dual) ---
    d0 = D_fn(c0)
    Da = D_fn(a)
    r_over_3 = r.div_int(3)
    if not (a.lt(c0) and c0.lt(d0) and d0.lt(Da) and Da.lt(r_over_3)):
        raise ValueError("Parameter ordering a < c0 < d0 < D(a) < r/3 failed")
    if check_display_ranges:
        if not (d0.gt_frac(13916, 10**5) and d0.lt_frac(13917, 10**5)):
            raise ValueError("d0 enclosure failed")
        if not (Da.gt_frac(14112, 10**5) and Da.lt_frac(14113, 10**5)):
            raise ValueError("D(a) enclosure failed")

    R = X_pt(b0, c0)
    U = X_pt(-b0, d0)

    n0 = rot_vec(cos_d, sin_d, u)
    n1 = rot_vec(cos_d, sin_d, v)
    n2 = rot_vec(cos_d, sin_d, w)

    A0 = v_sub(L_pt(c0), R)
    H0 = v_sub(L_pt(c0), M_pt(d0))
    assert v_norm2(A0).contains_frac(1, 1)
    assert v_norm2(H0).contains_frac(1, 1)
    det_AH = v_det(A0, H0)
    lam = v_det(v_neg(n2), H0) / det_AH
    mu = v_det(A0, v_neg(n2)) / det_AH
    if not (lam.gt_frac(0, 1) and mu.gt_frac(0, 1)):
        raise ValueError("lambda, mu positivity failed")
    if check_display_ranges:
        if not (lam.gt_frac(6653, 10**4) and lam.lt_frac(6654, 10**4)):
            raise ValueError("lambda range failed")
        if not (mu.gt_frac(3834, 10**4) and mu.lt_frac(3835, 10**4)):
            raise ValueError("mu range failed")
    if not H0[1].lt_frac(0, 1):
        raise ValueError("(H0)_2 < 0 failed")
    # Check -n2 = lam*A0 + mu*H0
    comb = v_add(v_scale(lam, A0), v_scale(mu, H0))
    assert (comb[0] + n2[0]).contains_frac(0, 1)
    assert (comb[1] + n2[1]).contains_frac(0, 1)

    Pb = v_sub(U, N_pt(-b0))
    Pc = v_sub(U, L_pt(d0))
    assert v_norm2(Pb).contains_frac(1, 1)
    assert v_norm2(Pc).contains_frac(1, 1)
    Pb_j = v_dot(Pb, j_vec)
    Pc_k = v_dot(Pc, k_vec)
    if not (Pb_j.gt_frac(0, 1) and Pc_k.gt_frac(0, 1)):
        raise ValueError("Pb.j or Pc.k not positive")
    Gb = v_scale(one / Pb_j, Pb)
    Gc = v_scale(one / Pc_k, Pc)

    if not (sin_d.gt_frac(0, 1) and (-mu * H0[1]).gt_frac(0, 1)):
        raise ValueError("Signs of -b and d coefficients failed")

    gx = v_scale(-lam, A0)
    gy = v_add(
        v_add(S_refl(n0), v_scale(sin_d, Gb)),
        v_scale(-mu * H0[1], Gc),
    )

    m0 = (
        v_dot(S_refl(U), n0)
        - v_dot(N_pt(b0), n1)
        - half
        - lam * (one + v_dot(A0, R))
        - mu * (one + v_dot(H0, M_pt(d0)))
    )
    m1 = v_dot(gx, v_sub(U, R))
    m2 = v_dot(gy, v_sub(R, U))
    gx_R = v_dot(gx, R)
    gy_U = v_dot(gy, U)

    if not m0.gt_frac(1871, 10**8):
        raise ValueError(f"Chord lemma m0 failed: lo={ctx.fmt_lo(m0, 12)}")
    if not m1.gt_frac(1349, 10**7):
        raise ValueError(f"Chord lemma m1 failed: lo={ctx.fmt_lo(m1, 12)}")
    if not m2.gt_frac(2300, 10**7):
        raise ValueError(f"Chord lemma m2 failed: lo={ctx.fmt_lo(m2, 12)}")
    if not gx_R.gt_frac(345575332618, 10**12):
        raise ValueError("gx.R ray extension failed")
    if not gy_U.gt_frac(1992247515312, 10**12):
        raise ValueError("gy.U ray extension failed")

    # --- Section 3: Lower and Upper cover geometry ---
    cos_psi, sin_psi = rot_from_tan_half(2 * a_frac)
    # sigma = 30 deg - psi
    cos_sig = r * cos_psi + half * sin_psi
    sin_sig = half * cos_psi - r * sin_psi
    assert sin_sig.gt_frac(0, 1) and sin_sig.lt_frac(1, 2) and cos_sig.gt(r)

    p_vec = (cos_psi, -sin_psi)  # e(-psi) = n_C^+
    q_vec = rot_vec(half, r, p_vec)  # R_{pi/3} p = n_B^+
    f_vec = (-r, half)  # n_F^0
    e0_vec = (-r, -half)  # n_E^0

    F = (-half, r_over_3)
    D_star = (zero, -r.scale_int(2).div_int(3))
    B = (half, r_over_3)

    Z = (half, -a)
    H = v_sub(Z, u)
    Zb = v_add(N_pt(-a), v)
    R0 = v_scale(one / cos_sig.scale_int(2), f_vec)
    s0 = (one - (half - R0[0]).sqr()).sqrt() - R0[1]
    Zs = (half, -s0)
    m_sc = half - v_dot(e0_vec, Z)
    Ue = v_sub(v_add(Z, v_scale(m_sc, e0_vec)), v_scale((one - m_sc.sqr()).sqrt(), v_J(e0_vec)))
    Te = T_circle(Zs, Zb)
    Ie = v_sub(Zb, q_vec)
    Ic = v_add(M_pt(a), p_vec)
    G = L_pt(Da)

    assert v_dot(p_vec, Z).contains_frac(1, 2)
    assert v_dot(q_vec, Zb).contains_frac(1, 2)
    assert v_norm2(v_sub(G, M_pt(a))).contains_frac(1, 1)

    Pr = v_add(N_pt(a), v)
    Pl = v_add(G, w)
    I_pt = X_pt(a, a)
    Q = L_pt(a)
    h_vec = v_sub(R, Q)
    h2 = v_norm2(h_vec)
    assert h2.gt_frac(1, 1)
    T_pt = v_add(
        Q,
        v_scale(one / h2, v_sub(h_vec, v_scale((h2 - one).sqrt(), v_J(h_vec)))),
    )
    assert v_norm2(v_sub(T_pt, Q)).contains_frac(1, 1)

    # --- Section 3.1: Parameter order on RT ---
    for pt in (R, T_pt):
        sv = v_dot(v, pt) + half
        sw = v_dot(w, pt) + half
        assert sv.gt_frac(-1, 1) and sv.lt_frac(1, 1)
        assert sw.gt_frac(-1, 1) and sw.lt_frac(1, 1)
    assert v_dot(v_sub(R, N_pt(b0)), j_vec).gt_frac(0, 1)
    assert v_dot(v_sub(R, L_pt(c0)), k_vec).gt_frac(0, 1)
    assert v_dot(v_sub(T_pt, Q), k_vec).gt_frac(0, 1)
    assert v_dot(v_sub(R, N_pt(b0)), v_sub(T_pt, R)).gt_frac(13, 1000)

    def beta_pt(z):
        return v_dot(j_vec, z) - (one - (v_dot(v, z) + half).sqr()).sqrt()

    beta_T = beta_pt(T_pt)
    assert beta_T.gt_frac(919, 10**4) and beta_T.lt_frac(920, 10**4)

    # --- Section 3.2: Degree-24 Taylor-Jet for Gamma(s) on [-1, 1] ---
    s_jet = Jet24.var_s(ctx)
    one_j = Jet24.const(ctx, one)
    half_j = Jet24.const(ctx, half)
    r_j = Jet24.const(ctx, r)
    three_quarter_j = Jet24.const(ctx, ctx.frac(3, 4))
    quarter_j = Jet24.const(ctx, ctx.frac(1, 4))
    v_j = (Jet24.const(ctx, v[0]), Jet24.const(ctx, v[1]))
    w_j = (Jet24.const(ctx, w[0]), Jet24.const(ctx, w[1]))
    jv_j = (Jet24.const(ctx, j_vec[0]), Jet24.const(ctx, j_vec[1]))
    kv_j = (Jet24.const(ctx, k_vec[0]), Jet24.const(ctx, k_vec[1]))

    # z_s = R + ((1 + s)/2) * (T - R)
    frac_s = (one_j + s_jet).scale_iv(half)
    R_j = (Jet24.const(ctx, R[0]), Jet24.const(ctx, R[1]))
    dTR_j = (Jet24.const(ctx, T_pt[0] - R[0]), Jet24.const(ctx, T_pt[1] - R[1]))
    z_j = v_add(R_j, v_scale(frac_s, dTR_j))

    # beta(z_s) and chi(z_s)
    vz_p = v_dot(v_j, z_j) + half_j
    beta_j = v_dot(jv_j, z_j) - (one_j - vz_p * vz_p).sqrt()
    wz_p = v_dot(w_j, z_j) + half_j
    chi_j = v_dot(kv_j, z_j) - (one_j - wz_p * wz_p).sqrt()

    # D(chi(z_s)) = -r/2 + chi/2 + sqrt(1 - (3/4 + r*chi)^2)
    tD_j = three_quarter_j + r_j * chi_j
    Dchi_j = (
        Jet24.const(ctx, -r.div_int(2))
        + chi_j.scale_iv(half)
        + (one_j - tD_j * tD_j).sqrt()
    )

    # N(-beta) and L(D(chi))
    m_j = v_add(v_scale(Jet24.const(ctx, -half), v_j), v_scale(-beta_j, jv_j))
    l_j = v_add(v_scale(Jet24.const(ctx, -half), w_j), v_scale(Dchi_j, kv_j))

    diff_j = v_sub(l_j, m_j)
    n2_j = v_norm2(diff_j)
    rad_j = (one_j / n2_j - quarter_j).sqrt()
    mid_j = (
        (m_j[0] + l_j[0]).scale_iv(half),
        (m_j[1] + l_j[1]).scale_iv(half),
    )
    Gamma_j = v_add(mid_j, v_scale(rad_j, v_J(diff_j)))

    # Eq. (5) bounds on the ENTIRE interval [-1, 1]
    gp1_rng = Gamma_j[0].d1.range_bound()
    gp2_rng = Gamma_j[1].d1.range_bound()
    det_g1_g2 = (Gamma_j[0].d1 * Gamma_j[1].d2) - (Gamma_j[1].d1 * Gamma_j[0].d2)
    curv_rng = det_g1_g2.range_bound()

    branch_j_tm = (
        (Gamma_j[0].v - m_j[0].v).scale_iv(j_vec[0])
        + (Gamma_j[1].v - m_j[1].v).scale_iv(j_vec[1])
    )
    branch_k_tm = (
        (Gamma_j[0].v - l_j[0].v).scale_iv(k_vec[0])
        + (Gamma_j[1].v - l_j[1].v).scale_iv(k_vec[1])
    )
    branch_j_rng = branch_j_tm.range_bound()
    branch_k_rng = branch_k_tm.range_bound()

    if not (gp1_rng.gt_frac(-27, 1000) and gp1_rng.lt_frac(-12, 1000)):
        raise ValueError("Eq (5) Gamma'_1 bound failed")
    if not (gp2_rng.gt_frac(-15, 1000) and gp2_rng.lt_frac(-5, 1000)):
        raise ValueError("Eq (5) Gamma'_2 bound failed")
    if not curv_rng.gt_frac(49, 10**8):
        raise ValueError("Eq (5) det(Gamma', Gamma'') > 0.00000049 failed")
    if not branch_j_rng.gt_frac(35, 100):
        raise ValueError("Eq (5) (Gamma - N(-beta)).j > 0.35 failed")
    if not branch_k_rng.gt_frac(3, 100):
        raise ValueError("Eq (5) (Gamma - L(D(chi))).k > 0.03 failed")

    # Point endpoints of Gamma and cross-check against direct point formulas
    V_from_jet = (Gamma_j[0].v.eval_at(1), Gamma_j[1].v.eval_at(1))
    U_from_jet = (Gamma_j[0].v.eval_at(-1), Gamma_j[1].v.eval_at(-1))
    V_direct = X_pt(-beta_T, Da)
    assert (V_from_jet[0] - V_direct[0]).contains_frac(0, 1)
    assert (V_from_jet[1] - V_direct[1]).contains_frac(0, 1)
    assert (U_from_jet[0] - U[0]).contains_frac(0, 1)
    assert (U_from_jet[1] - U[1]).contains_frac(0, 1)
    V = V_direct  # sharper point enclosure, proven consistent with Gamma(1)
    assert v_norm2(v_sub(V, G)).contains_frac(1, 1)

    gp_m1 = (Gamma_j[0].d1.eval_at(-1), Gamma_j[1].d1.eval_at(-1))
    norm_Gamma_m1 = v_neg(v_J(gp_m1))

    # --- Section 3.2: verify_boundary ---
    def nu_seg(X, Y):
        return v_neg(v_J(v_sub(Y, X)))

    rows = [
        [v_neg(u), v_sub(Ue, Z), nu_seg(Ue, Te), v_sub(Te, Zb), v_neg(q_vec), v_neg(v)],
        [v_neg(w), v_sub(G, M_pt(a)), p_vec, u],
        [v, v_sub(I_pt, N_pt(a)), v_sub(I_pt, Q), v_sub(T_pt, Q), nu_seg(R, U), norm_Gamma_m1, v_sub(V, G), w],
    ]
    for row in rows:
        first, last = row[0], row[-1]
        for idx in range(1, len(row) - 1):
            assert v_det(first, row[idx]).gt_frac(0, 1)
            assert v_det(row[idx], last).gt_frac(0, 1)
        for idx in range(len(row) - 1):
            assert v_det(row[idx], row[idx + 1]).gt_frac(0, 1)

    straight_pieces = [
        (F, H),
        (Ue, Te),
        (Ie, N_pt(a)),
        (N_pt(a), D_star),
        (D_star, G),
        (Ic, Z),
        (Z, B),
        (B, Pr),
        (T_pt, R),
        (R, U),
        (Pl, F),
    ]
    for X, Y in straight_pieces:
        assert v_det(X, Y).gt_frac(0, 1)

    # --- Section 3.3: verify_top ---
    assert R[0].lt(T_pt[0]) and R[1].lt(T_pt[1])
    assert U[0].lt(R[0]) and U[1].lt(R[1])
    assert I_pt[0].contains_frac(0, 1)
    assert V[1].gt_frac(0, 1)
    assert (v_dot(v, V) + half).gt(r)
    assert v_dot(k_vec, V).gt_frac(0, 1)
    assert (v_dot(v, I_pt) + half).lt_frac(1, 1)
    # Arc IT: radius vectors in 2nd quadrant, (z-Q).k > 0
    for pt in (I_pt, T_pt):
        rad_v = v_sub(pt, Q)
        assert rad_v[0].lt_frac(0, 1) and rad_v[1].gt_frac(0, 1)
        assert v_dot(rad_v, k_vec).gt_frac(0, 1)
    assert v_dot(v_sub(I_pt, N_pt(a)), j_vec).gt_frac(0, 1)
    # Segment RU
    sv_U = v_dot(v, U) + half
    sw_U = v_dot(w, U) + half
    assert sv_U.gt_frac(-1, 1) and sv_U.lt_frac(1, 1)
    assert sw_U.gt_frac(-1, 1) and sw_U.lt_frac(1, 1)
    assert v_dot(v_sub(U, N_pt(-b0)), v_sub(R, U)).gt_frac(18, 1000)
    assert v_dot(v_sub(R, L_pt(c0)), v_sub(U, R)).gt_frac(2, 10000)

    # --- Section 4.1: verify_sprague ---
    # H - Z == -u == (-1, 0) identically (y-component 0 <= 0), and (Ue - Z)_2 < 0 strictly
    assert v_sub(H, Z)[1].contains_frac(0, 1) and (-u[1]).le_frac(0, 1)
    assert v_sub(Ue, Z)[1].lt_frac(0, 1)
    Jq = v_J(q_vec)
    assert v_dot(v, Jq).gt_frac(0, 1)
    assert v_dot(v_sub(Te, Zb), Jq).ge_frac(0, 1)
    assert v_dot(v_sub(Ie, Zb), Jq).contains_frac(0, 1)  # (-q).Jq == 0
    Jp = v_J(p_vec)
    assert v_dot(u, Jp).gt_frac(0, 1)
    assert v_dot(v_sub(G, M_pt(a)), Jp).le_frac(0, 1)
    assert v_dot(v_sub(Ic, M_pt(a)), Jp).contains_frac(0, 1)  # p.Jp == 0
    assert v_dot(v_sub(G, M_pt(a)), k_vec).gt_frac(0, 1)
    assert v_dot(v, j_vec).contains_frac(0, 1) and v_dot(v_sub(I_pt, N_pt(a)), j_vec).ge_frac(0, 1)
    assert v_dot(v_sub(V, G), k_vec).ge_frac(0, 1) and v_dot(w, k_vec).contains_frac(0, 1)

    # --- Section 4.2 ---
    assert p_vec[1].lt_frac(0, 1)
    nA_minus = S_refl(q_vec)
    assert nA_minus[0].gt_frac(0, 1) and nA_minus[1].gt_frac(0, 1)
    assert v_dot(nA_minus, V).gt_frac(515, 1000)

    # --- Section 4.3: verify_lower_chord & verify_symmetries ---
    nE_minus = rot_vec(cos_sig, -sin_sig, e0_vec)
    assert v_dot(e0_vec, Ue).contains_frac(1, 2)
    assert v_dot(e0_vec, Te).gt_frac(1, 2)
    assert v_dot(nE_minus, Ue).gt_frac(1, 2)
    assert v_dot(nE_minus, Te).gt_frac(1, 2)
    assert v_norm2(v_sub(Te, Zs)).contains_frac(1, 1)
    assert v_dot(v_sub(Te, Zs), v_sub(Ue, Te)).gt_frac(24, 10**5)
    assert Ue[1].lt(-s0) and Te[1].lt(-s0)

    l_vec = v_sub(R0, Zs)
    assert v_norm2(l_vec).contains_frac(1, 1)
    assert l_vec[1].gt_frac(0, 1)
    assert v_dot(l_vec, f_vec).gt_frac(0, 1)
    assert (v_dot(l_vec, v_J(f_vec)) * cos_sig - v_dot(l_vec, f_vec) * sin_sig).gt_frac(128, 1000)

    # Symmetry normal-preimage checks (Section 4.3 & Section 5)
    corners0 = {
        "A": (zero, one),
        "B": (r, half),
        "C": (r, -half),
        "D": (zero, -one),
        "E": (-r, -half),
        "F": (-r, half),
    }
    n_plus = {k: rot_vec(cos_sig, sin_sig, vec) for k, vec in corners0.items()}
    n_minus = {k: rot_vec(cos_sig, -sin_sig, vec) for k, vec in corners0.items()}

    def vec_eq(a_v, b_v):
        return (a_v[0] - b_v[0]).contains_frac(0, 1) and (a_v[1] - b_v[1]).contains_frac(0, 1)

    assert vec_eq(p_vec, n_plus["C"])
    assert vec_eq(q_vec, n_plus["B"])
    assert vec_eq(nA_minus, n_minus["A"])
    assert vec_eq(nE_minus, n_minus["E"])

    def refl_axis(axis, x):
        d = v_dot(axis, x).scale_int(2)
        return v_sub(v_scale(d, axis), x)

    def rot_120_inv(x):
        # Preimage under CCW +120 deg is CW -120 deg: cos=-1/2, sin=-r
        return rot_vec(-half, -r, x)

    # Case 1: reflection in f -> (C+)'=C-, (E+)'=A-, (C-)'=C+
    assert vec_eq(refl_axis(f_vec, n_plus["C"]), n_minus["C"])
    assert vec_eq(refl_axis(f_vec, n_plus["E"]), n_minus["A"])
    assert vec_eq(refl_axis(f_vec, n_minus["C"]), n_plus["C"])
    # Case 2: CCW rotation by 120 deg -> (C+)'=E+, (E+)'=A+, (C-)'=E-, (A-)'=C-
    assert vec_eq(rot_120_inv(n_plus["C"]), n_plus["E"])
    assert vec_eq(rot_120_inv(n_plus["E"]), n_plus["A"])
    assert vec_eq(rot_120_inv(n_minus["C"]), n_minus["E"])
    assert vec_eq(rot_120_inv(n_minus["A"]), n_minus["C"])
    # Case 3: reflection in w -> (C+)'=D-, (E+)'=B-, (E0)'=B0, (C-)'=D+
    assert vec_eq(refl_axis(w, n_plus["C"]), n_minus["D"])
    assert vec_eq(refl_axis(w, n_plus["E"]), n_minus["B"])
    assert vec_eq(refl_axis(w, corners0["E"]), corners0["B"])
    assert vec_eq(refl_axis(w, n_minus["C"]), n_plus["D"])
    # Section 5: reflection S in v -> (C+)'=F-, (E+)'=D-, (C-)'=F+
    assert vec_eq(S_refl(n_plus["C"]), n_minus["F"])
    assert vec_eq(S_refl(n_plus["E"]), n_minus["D"])
    assert vec_eq(S_refl(n_minus["C"]), n_plus["F"])

    # --- Section 6: Rigorous area P + P_c + P_g ---
    poly = [
        F, H, Ue, Te, Ie, N_pt(a), D_star, G, Ic, Z, B, Pr, I_pt, T_pt, R, U, V, Pl
    ]
    P = zero
    for idx in range(len(poly)):
        P = P + v_det(poly[idx], poly[(idx + 1) % len(poly)])
    P = P.div_int(2)

    arcs = [
        (Z, H, Ue),
        (Zb, Te, Ie),
        (M_pt(a), G, Ic),
        (N_pt(a), Pr, I_pt),
        (Q, I_pt, T_pt),
        (G, V, Pl),
    ]
    Pc = zero
    for o, x, y in arcs:
        dx = v_sub(x, o)
        dy = v_sub(y, o)
        assert v_norm2(dx).contains_frac(1, 1)
        assert v_norm2(dy).contains_frac(1, 1)
        assert v_dot(dx, dy).gt_frac(0, 1)
        t_arc = v_det(dx, dy)
        assert t_arc.gt_frac(0, 1) and t_arc.lt_frac(1, 1)
        Pc = Pc + arcsin_minus_t_over_2(ctx, t_arc)

    det_G_Gp = Gamma_j[0].v * Gamma_j[1].d1 - Gamma_j[1].v * Gamma_j[0].d1
    Pg = (det_G_Gp.integrate_minus1_to_1() - v_det(U, V)).div_int(2)

    area = P + Pc + Pg

    # Verify exact printed component enclosures and total area bound
    if check_display_ranges:
        assert P.gt_frac(84376095360124491, 10**17) and P.lt_frac(84376095360124492, 10**17)
        assert Pc.gt_frac(31694164364815, 10**17) and Pc.lt_frac(31694164364816, 10**17)
        assert Pg.gt_frac(829244167301, 10**17) and Pg.lt_frac(829244167327, 10**17)
        assert area.gt_frac(84408618768656608, 10**17)
    if not area.lt_frac(area_upper_target.numerator, area_upper_target.denominator):
        raise ValueError(
            f"Area upper bound {area_upper_target} violated: area in "
            f"[{ctx.fmt_lo(area, 20)}, {ctx.fmt_hi(area, 20)}]"
        )

    return {
        "engine": ctx.name,
        "P_20d_lo": ctx.fmt_lo(P, 20),
        "P_20d_hi": ctx.fmt_hi(P, 20),
        "Pc_20d_lo": ctx.fmt_lo(Pc, 20),
        "Pc_20d_hi": ctx.fmt_hi(Pc, 20),
        "Pg_20d_lo": ctx.fmt_lo(Pg, 20),
        "Pg_20d_hi": ctx.fmt_hi(Pg, 20),
        "area_20d_lo": ctx.fmt_lo(area, 20),
        "area_20d_hi": ctx.fmt_hi(area, 20),
        "area_17d_enclosure_match": True,
        "m0_12d_lo": ctx.fmt_lo(m0, 12),
        "m1_12d_lo": ctx.fmt_lo(m1, 12),
        "m2_12d_lo": ctx.fmt_lo(m2, 12),
        "curv_12d_lo": ctx.fmt_lo(curv_rng, 12),
    }


def main() -> None:
    t0 = time.monotonic()
    here = os.path.dirname(os.path.abspath(__file__))
    proof_path = os.path.join(here, "data", "PROOF.md")
    with open(proof_path, "rb") as f:
        proof_sha = hashlib.sha256(f.read()).hexdigest()
    assert proof_sha == EXPECTED_PROOF_SHA256, f"PROOF.md SHA mismatch: {proof_sha}"

    ctx_dec = IvCtx("decimal_1e60", 10**60)
    ctx_bin = IvCtx("binary_2e200", 1 << 200)

    res_dec = verify_proof(ctx_dec)
    res_bin = verify_proof(ctx_bin)

    # Assert exact agreement across both independent engines to 16+ digits
    # (Taylor remainder is ~2.6e-16 wide on Pg, so P and Pc match to 20d, Pg and area match to 15-16d)
    assert res_dec["P_20d_lo"] == res_bin["P_20d_lo"]
    assert res_dec["P_20d_hi"] == res_bin["P_20d_hi"]
    assert res_dec["Pc_20d_lo"] == res_bin["Pc_20d_lo"]
    assert res_dec["Pc_20d_hi"] == res_bin["Pc_20d_hi"]
    assert res_dec["Pg_20d_lo"][:16] == res_bin["Pg_20d_lo"][:16]
    assert res_dec["Pg_20d_hi"][:16] == res_bin["Pg_20d_hi"][:16]
    assert res_dec["area_20d_lo"][:17] == res_bin["area_20d_lo"][:17]
    assert res_dec["area_20d_hi"][:17] == res_bin["area_20d_hi"][:17]

    # -----------------------------------------------------------------------
    # 5 surgical adversarial red negative controls (all MUST be refused)
    # -----------------------------------------------------------------------
    controls = {}

    # RC1: Overtight area target 0.84408618768656600 (below lower endpoint)
    try:
        verify_proof(ctx_dec, area_upper_target=Fraction(84408618768656600, 10**17))
        raise AssertionError("RC1 unexpectedly passed")
    except ValueError as e:
        controls["RC1_overtight_area_target"] = f"REFUSED: {e}"

    # RC2: Corrupt c0 from 1287/10000 to 1320/10000 (bypassing display ranges) -> breaks load-bearing chord lemma m0
    try:
        verify_proof(ctx_dec, c0_frac=Fraction(1320, 10000), check_display_ranges=False)
        raise AssertionError("RC2 unexpectedly passed")
    except ValueError as e:
        controls["RC2_corrupt_c0_chord_lemma"] = f"REFUSED: {e}"

    # RC3: Corrupt delta angle from 2*arctan(27/500) to 2*arctan(1/100) -> breaks load-bearing chord lemma m0
    try:
        verify_proof(ctx_dec, tdelta_frac=Fraction(1, 100), check_display_ranges=False)
        raise AssertionError("RC3 unexpectedly passed")
    except ValueError as e:
        controls["RC3_corrupt_delta_angle"] = f"REFUSED: {e}"

    # RC4: Corrupt b0 from 13/400 to 1/100 -> breaks load-bearing chord lemma m0/m1/m2
    try:
        verify_proof(ctx_dec, b0_frac=Fraction(1, 100), check_display_ranges=False)
        raise AssertionError("RC4 unexpectedly passed")
    except ValueError as e:
        controls["RC4_corrupt_b0_chord_endpoint"] = f"REFUSED: {e}"

    # RC5: Binary engine also refuses overtight area target 0.84408618768656620 (inside remainder width)
    try:
        verify_proof(ctx_bin, area_upper_target=Fraction(84408618768656620, 10**17))
        raise AssertionError("RC5 unexpectedly passed")
    except ValueError as e:
        controls["RC5_bin_overtight_inside_remainder"] = f"REFUSED: {e}"

    assert len(controls) == 5

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    receipt = {
        "constant": "C_13b",
        "reference": "[Gu2026]",
        "spec_file": "PROOF.md",
        "spec_sha256": proof_sha,
        "status": "CERTIFIED_PASS",
        "engine_decimal_1e60": res_dec,
        "engine_binary_2e200": res_bin,
        "dual_engine_enclosure_match": True,
        "bound_0p84408618768656634_certified": True,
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
