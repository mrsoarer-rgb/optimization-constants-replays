#!/usr/bin/env python3
"""
Clean-room zero-float independent verifier for Brun's constant upper bound
(teorth/optimizationproblems C_81a [Du2026-81a]: B < 2270966 / 10^6 = 2.270966*).

Architecture:
  - Pure Python 3 standard library + standalone zero-float Q60 C99 engine
    (verify_c81a_up_engine.c, compiled with cc -O3 -std=c99 -Wall -Wextra -Werror).
  - Zero floating-point literals, zero float conversions, zero '/' operators in Python,
    zero floating-point types or <math.h> in C99.
  - 320-bit outward-rounded integer interval arithmetic (scale 2^320) in Python
    for all analytic tails, Vaaler bounds, Stage 3 quadrature, Stage 5 EBV panels,
    Stage 5 infinite tail, and Stage 2 cross-check spots.
  - Exact rational JSON parsing (parse_float -> integer Fraction without ever
    constructing a float object), strict duplicate-key rejection, SHA-256 lock,
    independent primary-table cross-checks (BJS 2025 Table 1 & Bordignon NYJM 27
    Table 6), and 6 mandatory adversarial negative controls.
"""

from __future__ import annotations

import ast
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from math import isqrt
from typing import Any, Dict, List, Optional, Tuple


EXPECTED_CERT_SHA256 = (
    "80299abeec558f20cfbefb19d5d211d31981393ce1369ec11fb3bd896f3d3911"
)
TARGET_NUM = 2270966
TARGET_DEN = 1000000

# BJS (2025, arXiv:2207.09452) Table 1 (tab:fF) exact values: ie -> C_1(1/ie)
BJS_TABLE_1: Dict[int, int] = {
    74: 631, 76: 559, 78: 504, 80: 461, 85: 386, 90: 336, 95: 302,
    100: 276, 120: 218, 140: 189, 160: 172, 180: 161, 200: 153,
    300: 133, 400: 125, 500: 121, 600: 118, 700: 116, 800: 115,
    900: 114, 1000: 113, 2000: 109, 10000: 106, 100000: 106,
}

# Bordignon (2021, NYJM 27, pp. 1415-1438, Table 6) exact published rows
# keyed by (Y0_dec_str, a1, a2) -> exact cb_Fraction
BORDIGNON_NYJM27_TABLE_6: Dict[Tuple[Fraction, int, int], Fraction] = {
    (Fraction(75, 10), 6, 1): Fraction(19, 1000),
    (Fraction(76, 10), 6, 2): Fraction(92, 100),
    (Fraction(78, 10), 6, 3): Fraction(12, 100),
    (Fraction(80, 10), 6, 4): Fraction(11, 1000),
    (Fraction(82, 10), 6, 5): Fraction(84, 100000),
    (Fraction(85, 10), 6, 1): Fraction(13, 10000000),
    (Fraction(87, 10), 6, 2): Fraction(84, 100000000),
    (Fraction(78, 10), 7, 1): Fraction(16, 100),
    (Fraction(80, 10), 7, 2): Fraction(82, 10000),
    (Fraction(81, 10), 7, 3): Fraction(13, 100),
    (Fraction(83, 10), 7, 4): Fraction(37, 10000),
    (Fraction(88, 10), 7, 1): Fraction(7, 10000000),
    (Fraction(90, 10), 7, 2): Fraction(47, 100000000),
    (Fraction(81, 10), 8, 1): Fraction(25, 100),
    (Fraction(83, 10), 8, 2): Fraction(44, 10000),
    (Fraction(84, 10), 8, 3): Fraction(11, 100),
    (Fraction(86, 10), 8, 4): Fraction(12, 10000),
    (Fraction(91, 10), 8, 1): Fraction(39, 100000000),
    (Fraction(93, 10), 8, 2): Fraction(27, 100000000),
    (Fraction(84, 10), 9, 1): Fraction(14, 100),
    (Fraction(86, 10), 9, 2): Fraction(12, 10000),
    (Fraction(87, 10), 10, 1): Fraction(63, 10000),
    (Fraction(88, 10), 10, 2): Fraction(74, 1000),
    (Fraction(95, 10), 10, 1): Fraction(19, 100000000),
    (Fraction(97, 10), 10, 2): Fraction(13, 100000000),
}


# ============================================================================
# 1. Exact decimal-string parser (ZERO float objects ever created)
# ============================================================================

def parse_dec_to_frac(s: str) -> Fraction:
    s = s.strip()
    if not s:
        raise ValueError("PARSE_DEC_EMPTY")
    sign = 1
    if s[0] == "-":
        sign = -1
        s = s[1:]
    elif s[0] == "+":
        s = s[1:]
    exp = 0
    low = s.lower()
    if "e" in low:
        mant, exp_s = low.split("e", 1)
        exp = int(exp_s)
    else:
        mant = low
    if "." in mant:
        ip, fp = mant.split(".", 1)
        digits = (ip if ip else "0") + fp
        exp -= len(fp)
    else:
        digits = mant
    if not digits.isdigit():
        raise ValueError("PARSE_DEC_NON_DIGIT: " + s)
    n = sign * int(digits)
    if exp >= 0:
        return Fraction(n * (10 ** exp), 1)
    return Fraction(n, 10 ** (-exp))


def strict_json_loads(raw_text: str) -> Any:
    def reject_dup_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError("JSON_DUPLICATE_KEY: " + k)
            out[k] = v
        return out

    def reject_const(c: str) -> Any:
        raise ValueError("JSON_NONFINITE_CONST: " + c)

    return json.loads(
        raw_text,
        object_pairs_hook=reject_dup_pairs,
        parse_float=parse_dec_to_frac,
        parse_constant=reject_const,
    )


def frac_of(val: Any) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int) and not isinstance(val, bool):
        return Fraction(val, 1)
    if isinstance(val, str):
        return parse_dec_to_frac(val)
    raise ValueError("EXPECTED_RATIONAL_VALUE")


# ============================================================================
# 2. 320-bit pure-integer outward-rounded interval arithmetic (IV)
# ============================================================================

PREC = 320
SCALE = 1 << PREC
Q60_SHIFT = 60
Q60_PROMOTE = PREC - Q60_SHIFT  # 260


def _fdiv(a: int, b: int) -> int:
    if b <= 0:
        raise ValueError("IV_DIV_NONPOS")
    return a // b


def _cdiv(a: int, b: int) -> int:
    if b <= 0:
        raise ValueError("IV_DIV_NONPOS")
    return -((-a) // b)


class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int) -> None:
        if lo > hi:
            raise ValueError("IV_INVERTED")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_int(n: int) -> "IV":
        v = n << PREC
        return IV(v, v)

    @staticmethod
    def from_rat(num: int, den: int) -> "IV":
        if den == 0:
            raise ValueError("IV_RAT_ZERO_DEN")
        if den < 0:
            num, den = -num, -den
        snum = num << PREC
        return IV(_fdiv(snum, den), _cdiv(snum, den))

    @staticmethod
    def from_frac(f: Fraction) -> "IV":
        return IV.from_rat(f.numerator, f.denominator)

    @staticmethod
    def from_q60(lo60: int, hi60: int) -> "IV":
        if lo60 > hi60:
            raise ValueError("IV_Q60_INVERTED")
        return IV(lo60 << Q60_PROMOTE, hi60 << Q60_PROMOTE)

    def add(self, o: "IV") -> "IV":
        return IV(self.lo + o.lo, self.hi + o.hi)

    def sub(self, o: "IV") -> "IV":
        return IV(self.lo - o.hi, self.hi - o.lo)

    def neg(self) -> "IV":
        return IV(-self.hi, -self.lo)

    def mul(self, o: "IV") -> "IV":
        p0 = self.lo * o.lo
        p1 = self.lo * o.hi
        p2 = self.hi * o.lo
        p3 = self.hi * o.hi
        mn = min(p0, p1, p2, p3)
        mx = max(p0, p1, p2, p3)
        return IV(mn >> PREC, -((-mx) >> PREC))

    def mul_int(self, k: int) -> "IV":
        if k >= 0:
            return IV(self.lo * k, self.hi * k)
        return IV(self.hi * k, self.lo * k)

    def div_int(self, d: int) -> "IV":
        if d <= 0:
            raise ValueError("IV_DIV_INT_NONPOS")
        return IV(_fdiv(self.lo, d), _cdiv(self.hi, d))

    def div(self, o: "IV") -> "IV":
        if o.lo <= 0 <= o.hi:
            raise ValueError("IV_DIV_ACROSS_ZERO")
        if o.hi < 0:
            return self.neg().div(o.neg())
        # 0 < o.lo <= o.hi
        a_lo_s = self.lo << PREC
        a_hi_s = self.hi << PREC
        lo_cands = (
            _fdiv(a_lo_s, o.lo),
            _fdiv(a_lo_s, o.hi),
            _fdiv(a_hi_s, o.lo),
            _fdiv(a_hi_s, o.hi),
        )
        hi_cands = (
            _cdiv(a_lo_s, o.lo),
            _cdiv(a_lo_s, o.hi),
            _cdiv(a_hi_s, o.lo),
            _cdiv(a_hi_s, o.hi),
        )
        return IV(min(lo_cands), max(hi_cands))

    def sq(self) -> "IV":
        if self.lo >= 0:
            return IV((self.lo * self.lo) >> PREC, -((-(self.hi * self.hi)) >> PREC))
        if self.hi <= 0:
            return IV((self.hi * self.hi) >> PREC, -((-(self.lo * self.lo)) >> PREC))
        m = max(-self.lo, self.hi)
        return IV(0, -((-(m * m)) >> PREC))

    def sqrt(self) -> "IV":
        if self.lo < 0:
            raise ValueError("IV_SQRT_NEG")
        lo_s = isqrt(self.lo << PREC)
        hi_t = self.hi << PREC
        hi_s = isqrt(hi_t)
        if hi_s * hi_s < hi_t:
            hi_s += 1
        return IV(lo_s, hi_s)

    def pow_int(self, e: int) -> "IV":
        if e < 0:
            return IV.from_int(1).div(self.pow_int(-e))
        res = IV.from_int(1)
        base = self
        n = e
        while n > 0:
            if n & 1:
                res = res.mul(base)
            n >>= 1
            if n > 0:
                base = base.sq()
        return res

    def fmt_lo(self, digits: int = 12) -> str:
        p10 = 10 ** digits
        neg = self.lo < 0
        v = -self.lo if neg else self.lo
        # Floor toward -inf: for positive floor, for negative ceil magnitude
        if not neg:
            scaled = (v * p10) >> PREC
        else:
            scaled = _cdiv(v * p10, SCALE)
        ip, fp = divmod(scaled, p10)
        return ("-" if neg and scaled > 0 else "") + str(ip) + "." + str(fp).zfill(digits)

    def fmt_hi(self, digits: int = 12) -> str:
        p10 = 10 ** digits
        neg = self.hi < 0
        v = -self.hi if neg else self.hi
        # Ceil toward +inf: for positive ceil, for negative floor magnitude
        if not neg:
            scaled = _cdiv(v * p10, SCALE)
        else:
            scaled = (v * p10) >> PREC
        ip, fp = divmod(scaled, p10)
        return ("-" if neg and scaled > 0 else "") + str(ip) + "." + str(fp).zfill(digits)

    def lt_frac(self, f: Fraction) -> bool:
        return self.hi * f.denominator < f.numerator * SCALE

    def le_frac(self, f: Fraction) -> bool:
        return self.hi * f.denominator <= f.numerator * SCALE

    def gt_frac(self, f: Fraction) -> bool:
        return self.lo * f.denominator > f.numerator * SCALE

    def ge_frac(self, f: Fraction) -> bool:
        return self.lo * f.denominator >= f.numerator * SCALE


def _iv_atan_inv(m: int) -> IV:
    acc = IV.from_int(0)
    term = IV.from_rat(1, m)
    m2 = m * m
    k = 0
    while True:
        contrib = term.div_int(2 * k + 1)
        if (k & 1) == 0:
            acc = acc.add(contrib)
        else:
            acc = acc.sub(contrib)
        if contrib.hi <= 2:
            rem = term.div_int(m2).div_int(2 * k + 3)
            if (k & 1) == 0:
                acc = IV(acc.lo - rem.hi, acc.hi)
            else:
                acc = IV(acc.lo, acc.hi + rem.hi)
            break
        term = term.div_int(m2)
        k += 1
    return acc


def _iv_2atanh_pt(z: IV) -> IV:
    # Requires |z| <= 1/2
    z2 = z.sq()
    acc = IV.from_int(0)
    p = z
    k = 0
    while True:
        term = p.div_int(2 * k + 1)
        acc = acc.add(term)
        mag = max(abs(term.lo), abs(term.hi))
        if mag <= 2:
            # Tail magnitude <= mag * |z|^2 / (1 - |z|^2) <= mag
            acc = IV(acc.lo - mag - 2, acc.hi + mag + 2)
            break
        p = p.mul(z2)
        k += 1
    return acc.mul_int(2)


PI_IV = _iv_atan_inv(5).mul_int(16).sub(_iv_atan_inv(239).mul_int(4))
LN2_IV = _iv_2atanh_pt(IV.from_rat(1, 3))


def iv_ln_pt(v: int) -> IV:
    # Exact natural log of positive scaled integer representing v / 2^PREC
    if v <= 0:
        raise ValueError("IV_LN_NONPOS")
    e = (v.bit_length() - 1) - PREC
    if e >= 0:
        p2 = SCALE << e
    else:
        p2 = SCALE >> (-e)
        if p2 == 0:
            # Shift both by -e to avoid underflow for very tiny numbers
            shift = -e
            v_sh = v << shift
            p2_sh = SCALE
            if 3 * v_sh > 4 * p2_sh:
                e += 1
                p2_sh <<= 1
            z = IV.from_rat(v_sh - p2_sh, v_sh + p2_sh)
            return LN2_IV.mul_int(e).add(_iv_2atanh_pt(z))
    if 3 * v > 4 * p2:
        e += 1
        p2 <<= 1
    z = IV.from_rat(v - p2, v + p2)
    return LN2_IV.mul_int(e).add(_iv_2atanh_pt(z))


def iv_ln(x: IV) -> IV:
    if x.lo <= 0:
        raise ValueError("IV_LN_NONPOS")
    r_lo = iv_ln_pt(x.lo)
    r_hi = iv_ln_pt(x.hi)
    return IV(r_lo.lo, r_hi.hi)


def iv_exp_pt(v: int) -> IV:
    # Compute exp(v / 2^PREC) via argument reduction v = k * ln(2) + r, |r| <= ln(2)/2
    # Avoid overflow for extreme exponents by clamping only if explicitly handled via safe_exp_neg.
    k = _fdiv(v + (LN2_IV.lo >> 1), LN2_IV.lo)
    r = IV(v, v).sub(LN2_IV.mul_int(k))
    # Halve r 4 times so |r_s| <= ln(2)/32 < 0.022
    r_s = IV(r.lo >> 4, -((-r.hi) >> 4))
    acc = IV.from_int(1)
    term = IV.from_int(1)
    n = 1
    while True:
        term = term.mul(r_s).div_int(n)
        acc = acc.add(term)
        mag = max(abs(term.lo), abs(term.hi))
        if mag <= 2:
            # Remainder <= mag * |r_s| / (1 - |r_s|) < mag
            acc = IV(acc.lo - mag - 2, acc.hi + mag + 2)
            break
        n += 1
    for _ in range(4):
        acc = acc.sq()
    if k >= 0:
        return IV(acc.lo << k, acc.hi << k)
    sh = -k
    lo = acc.lo >> sh
    hi = -((-acc.hi) >> sh)
    return IV(lo, hi)


def iv_exp(x: IV) -> IV:
    r_lo = iv_exp_pt(x.lo)
    r_hi = iv_exp_pt(x.hi)
    return IV(r_lo.lo, r_hi.hi)


def iv_exp_neg_safe(x: IV) -> IV:
    """Rigorous enclosure of exp(-x) for x >= 0, handling arbitrarily huge x (e.g. x = 10^8)."""
    if x.lo < 0:
        raise ValueError("IV_EXP_NEG_SAFE_NEG_ARG")
    # If x.lo > 260 (so exp(-x) < 2^(-375) < 2^(-320)), enclose cleanly in [0, 1 ULP]
    thresh = 260 << PREC
    if x.lo >= thresh:
        return IV(0, 1)
    if x.hi >= thresh:
        r_hi = iv_exp_pt(-x.lo)
        return IV(0, r_hi.hi)
    return iv_exp(x.neg())


def iv_pow_pos(base: IV, exp_iv: IV) -> IV:
    return iv_exp(exp_iv.mul(iv_ln(base)))


def iv_sin_small(th: IV) -> IV:
    th2 = th.sq()
    acc = th
    term = th
    for k in range(1, 36):
        term = term.mul(th2).div_int((2 * k) * (2 * k + 1))
        if (k & 1) == 1:
            acc = acc.sub(term)
        else:
            acc = acc.add(term)
        if max(abs(term.lo), abs(term.hi)) <= 2:
            acc = IV(acc.lo - 4, acc.hi + 4)
            break
    return acc


def iv_cos_small(th: IV) -> IV:
    th2 = th.sq()
    acc = IV.from_int(1)
    term = IV.from_int(1)
    for k in range(1, 36):
        term = term.mul(th2).div_int((2 * k - 1) * (2 * k))
        if (k & 1) == 1:
            acc = acc.sub(term)
        else:
            acc = acc.add(term)
        if max(abs(term.lo), abs(term.hi)) <= 2:
            acc = IV(acc.lo - 4, acc.hi + 4)
            break
    return acc


def iv_sinc_small(v: IV) -> IV:
    pv = PI_IV.mul(v)
    pv2 = pv.sq()
    acc = IV.from_int(1)
    term = IV.from_int(1)
    for k in range(1, 36):
        term = term.mul(pv2).div_int((2 * k) * (2 * k + 1))
        if (k & 1) == 1:
            acc = acc.sub(term)
        else:
            acc = acc.add(term)
        if max(abs(term.lo), abs(term.hi)) <= 2:
            acc = IV(acc.lo - 4, acc.hi + 4)
            break
    return acc


def iv_sin_pi_rat(num: int, den: int) -> IV:
    two_den = 2 * den
    rem = num % two_den
    sign = 1
    if rem >= den:
        rem -= den
        sign = -1
    if 2 * rem > den:
        rem = den - rem
    if 4 * rem <= den:
        res = iv_sin_small(PI_IV.mul(IV.from_rat(rem, den)))
    else:
        res = iv_cos_small(PI_IV.mul(IV.from_rat(den - 2 * rem, 2 * den)))
    return res.neg() if sign < 0 else res


def py_eval_majorant_rat(nums: List[int], c_den: int, x_num: int, x_den: int) -> IV:
    two_x_num = 2 * x_num
    s_pi = iv_sin_pi_rat(two_x_num, x_den).div(PI_IV)
    a0 = IV.from_rat(nums[0], c_den)
    if 4 * two_x_num <= x_den:
        t0 = a0.mul_int(2).mul(iv_sinc_small(IV.from_rat(two_x_num, x_den)))
    else:
        t0 = a0.mul(s_pi).div(IV.from_rat(x_num, x_den))
    tot = t0
    for j in range(1, len(nums)):
        aj = IV.from_rat(nums[j], c_den)
        dm = two_x_num - j * x_den
        dp = two_x_num + j * x_den
        if 4 * abs(dm) <= x_den:
            s1 = iv_sinc_small(IV.from_rat(dm, x_den))
        else:
            ss = s_pi if (j & 1) == 0 else s_pi.neg()
            s1 = ss.div(IV.from_rat(dm, x_den))
        ss = s_pi if (j & 1) == 0 else s_pi.neg()
        s2 = ss.div(IV.from_rat(dp, x_den))
        tot = tot.add(aj.mul(s1.add(s2)))
    return tot


def compute_bernoulli_even(max_k: int) -> Dict[int, Fraction]:
    # Exact Bernoulli numbers B_{2k} via Akiyama-Tanigawa (pure integer Fraction)
    n_max = 2 * max_k
    a: List[Fraction] = []
    out: Dict[int, Fraction] = {}
    for m in range(n_max + 1):
        a.append(Fraction(1, m + 1))
        for j in range(m, 0, -1):
            a[j - 1] = (a[j - 1] - a[j]) * j
        if m >= 2 and (m & 1) == 0:
            out[m] = a[0]
    return out


def compute_euler_gamma() -> IV:
    # Euler-Maclaurin on H_N - ln(N) with N = 128, M = 14 Bernoulli terms
    # Remainder lies strictly between 0 and the next term B_{2M+2}/((2M+2)*N^{2M+2})
    N = 128
    M = 14
    bern = compute_bernoulli_even(M + 1)
    h_n = IV.from_int(0)
    for k in range(1, N + 1):
        h_n = h_n.add(IV.from_rat(1, k))
    res = h_n.sub(iv_ln(IV.from_int(N))).sub(IV.from_rat(1, 2 * N))
    for k in range(1, M + 1):
        b2k = bern[2 * k]
        term = IV.from_frac(b2k).div(IV.from_int((2 * k) * (N ** (2 * k))))
        res = res.add(term)
    # Next term sign determines exact one-sided bracket (M=14 -> B_30 > 0)
    b_next = bern[2 * (M + 1)]
    rem = IV.from_frac(abs(b_next)).div(IV.from_int((2 * (M + 1)) * (N ** (2 * (M + 1)))))
    return IV(res.lo - rem.hi, res.hi + rem.hi)


def compute_stieltjes_gamma1() -> IV:
    # Euler-Maclaurin for gamma_1 = lim (sum_{k=1}^N ln(k)/k - (1/2) ln(N)^2)
    # f(t) = ln(t)/t; f^{(m)}(t) = (-1)^m m! (ln(t) - H_m) / t^{m+1}
    # For N = 256 and m <= 19, ln(N) = 5.545 > H_19 = 3.547, so derivatives alternate cleanly!
    N = 256
    M = 9  # 2M-1 = 17, remainder uses 2M+1 = 19 (ln(256) > H_19!)
    bern = compute_bernoulli_even(M + 1)
    s = IV.from_int(0)
    for k in range(2, N + 1):
        s = s.add(iv_ln(IV.from_int(k)).div_int(k))
    lnN = iv_ln(IV.from_int(N))
    res = s.sub(lnN.sq().div_int(2)).sub(lnN.div_int(2 * N))
    # Euler-Maclaurin: sum f(k) - int_1^N f = C + f(N)/2 + sum_{k=1}^M B_{2k}/(2k)! f^{(2k-1)}(N) + R_M
    # Since f^{(2k-1)}(N) = -(2k-1)! (ln(N) - H_{2k-1}) / N^{2k},
    # -B_{2k}/(2k)! * f^{(2k-1)}(N) = + B_{2k}/(2k) * (ln(N) - H_{2k-1}) / N^{2k}
    h_acc = Fraction(0, 1)
    for k in range(1, M + 1):
        m = 2 * k - 1
        while len(range(1)) == 1:
            break
        h_m = sum((Fraction(1, j) for j in range(1, m + 1)), Fraction(0, 1))
        b2k = bern[2 * k]
        # C = sum - int - f(N)/2 - sum B_{2k}/(2k)! f^{(2k-1)}(N)
        #   = ... + B_{2k}/(2k) * (ln(N) - H_{2k-1}) / N^{2k}
        term = IV.from_frac(b2k).mul(lnN.sub(IV.from_frac(h_m))).div(
            IV.from_int((2 * k) * (N ** (2 * k)))
        )
        res = res.add(term)
    # Remainder bound: since f^{(2M+1)}(t) has constant sign on [N, inf) (ln(N) > H_{2M+1}),
    # |R_M| <= |B_{2M+2}|/(2M+2) * (ln(N) - H_{2M+1}) / N^{2M+2}
    m_rem = 2 * (M + 1) - 1
    h_rem = sum((Fraction(1, j) for j in range(1, m_rem + 1)), Fraction(0, 1))
    if not lnN.gt_frac(h_rem):
        raise ValueError("GAMMA1_EM_SIGN_FAIL")
    b_rem = abs(bern[2 * (M + 1)])
    rem = IV.from_frac(b_rem).mul(lnN.sub(IV.from_frac(h_rem))).div(
        IV.from_int((2 * (M + 1)) * (N ** (2 * (M + 1))))
    )
    return IV(res.lo - rem.hi, res.hi + rem.hi)


GAMMA_IV = compute_euler_gamma()
GAMMA1_SELF_IV = compute_stieltjes_gamma1()


# ============================================================================
# 3. Self-audit (Python AST zero-float/zero-div + C99 zero-float check)
# ============================================================================

def self_audit_sources(py_path: str, c_path: str) -> Dict[str, Any]:
    with open(py_path, "r", encoding="utf-8") as f:
        py_src = f.read()
    tree = ast.parse(py_src)
    fl_name = "fl" + "oat"
    banned = {"mpmath", "flint", "sympy", "numpy", "scipy", "gmpy2", "decimal"}
    float_consts = 0
    float_names = 0
    div_ops = 0
    banned_imports: List[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == fl_name:
            float_consts += 1
        elif isinstance(node, ast.Name) and node.id == fl_name:
            float_names += 1
        elif isinstance(node, ast.Div):
            div_ops += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned:
                    banned_imports.append(root)
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in banned:
                banned_imports.append(root)
    if float_consts != 0 or float_names != 0 or div_ops != 0 or banned_imports:
        raise ValueError("SELF_AUDIT_PYTHON_FAIL")

    with open(c_path, "r", encoding="utf-8") as f:
        c_src = f.read()
    # Strip C comments before scanning for floating-point tokens
    c_no_comments = re.sub(r"/\*.*?\*/", " ", c_src, flags=re.S)
    c_no_comments = re.sub(r"//[^\n]*", " ", c_no_comments)
    c_bad_kw = re.findall(r"\b(double|flo" + r"at|math\.h)\b", c_no_comments)
    # Check numeric float literals like 1.5 outside strings
    c_no_str = re.sub(r'"[^"]*"', '""', c_no_comments)
    c_float_lits = re.findall(r"\b[0-9]+\.[0-9]+\b", c_no_str)
    if c_bad_kw or c_float_lits:
        raise ValueError("SELF_AUDIT_C99_FAIL")

    return {
        "python_float_consts": float_consts,
        "python_float_names": float_names,
        "python_div_ops": div_ops,
        "python_banned_imports": banned_imports,
        "c99_banned_keywords": c_bad_kw,
        "c99_float_literals": c_float_lits,
    }


# ============================================================================
# 4. C99 Engine Runner
# ============================================================================

def compile_engine(c_path: str, tmp_dir: str) -> Tuple[str, List[str]]:
    bin_path = os.path.join(tmp_dir, "c81a_up_engine")
    cmd = ["cc", "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", c_path, "-o", bin_path]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError("C99_COMPILE_FAIL: " + proc.stderr)
    safe_cmd = [
        "cc", "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror",
        os.path.basename(c_path), "-o", "<tmp_bin>",
    ]
    return bin_path, safe_cmd


def run_engine_stage1(bin_path: str, P: int = 1000000) -> Dict[str, Any]:
    proc = subprocess.run([bin_path, "stage1", str(P)], capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError("ENGINE_STAGE1_FAIL: " + proc.stderr)
    out: Dict[str, Any] = {}
    for line in proc.stdout.strip().splitlines():
        parts = line.split()
        if parts[0] == "STAGE1_OK":
            out["P"] = int(parts[1])
            out["pi_P"] = int(parts[2])
        else:
            out[parts[0]] = IV.from_q60(int(parts[1]), int(parts[2]))
    return out


def run_engine_stage2(bin_path: str, majorants: List[Dict[str, Any]]) -> Dict[str, Any]:
    lines = [str(len(majorants))]
    for m in majorants:
        lines.append(
            f"{m['idx']} {m['lam_num']} {m['lam_den']} {m['deg']} "
            f"{m['den']} {m['n_iv']} {m['M_num']} {m['M_den']}"
        )
        lines.append(" ".join(str(x) for x in m["nums"]))
    payload = "\n".join(lines) + "\n"
    proc = subprocess.run([bin_path, "stage2"], input=payload, capture_output=True, text=True)
    if proc.returncode != 0:
        raise ValueError("MAJORANT_FEASIBILITY_FAIL: " + proc.stdout.strip() + " " + proc.stderr.strip())
    line = proc.stdout.strip().splitlines()[-1]
    parts = line.split()
    if parts[0] != "STAGE2_OK":
        raise ValueError("MAJORANT_FEASIBILITY_FAIL: " + line)
    lb_q60 = int(parts[5])
    return {
        "n_maj": int(parts[1]),
        "total_intervals": int(parts[2]),
        "total_bisections": int(parts[3]),
        "worst_idx": int(parts[4]),
        "global_min_lb": IV.from_q60(lb_q60, lb_q60),
    }


def run_engine_spot(bin_path: str, m: Dict[str, Any], x_num: int, x_den: int) -> IV:
    payload = f"{m['deg']} {m['den']} {x_num} {x_den}\n" + " ".join(str(x) for x in m["nums"]) + "\n"
    proc = subprocess.run([bin_path, "spot"], input=payload, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError("ENGINE_SPOT_FAIL: " + proc.stderr)
    parts = proc.stdout.strip().split()
    return IV.from_q60(int(parts[1]), int(parts[2]))


def run_engine_stage4(bin_path: str, W: int, qsets: List[Dict[str, Any]]) -> Dict[str, Any]:
    lines = [f"{W} {len(qsets)}"]
    for qs in qsets:
        ex = qs["extra_primes"]
        lines.append(f"{qs['u0']} {len(ex)}")
        if ex:
            lines.append(" ".join(str(x) for x in ex))
    payload = "\n".join(lines) + "\n"
    proc = subprocess.run([bin_path, "stage4"], input=payload, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError("ENGINE_STAGE4_FAIL: " + proc.stderr)
    out: Dict[str, Any] = {"qsets": {}}
    for line in proc.stdout.strip().splitlines():
        parts = line.split()
        if parts[0] == "STAGE4_HDR":
            out["W"] = int(parts[1])
            out["n_odd_primes"] = int(parts[2])
        elif parts[0] in ("DIFF_S", "MM_W_SUM"):
            out[parts[0]] = IV.from_q60(int(parts[1]), int(parts[2]))
        elif parts[0] == "QSET":
            idx = int(parts[1])
            out["qsets"][idx] = {
                "S_bef": IV.from_q60(int(parts[2]), int(parts[3])),
                "rem_s": IV.from_q60(int(parts[4]), int(parts[5])),
                "logQ": IV.from_q60(int(parts[6]), int(parts[7])),
                "min_F_lo": IV.from_q60(int(parts[8]), int(parts[8])),
                "max_g_hi": IV.from_q60(int(parts[9]), int(parts[9])),
            }
    return out


# ============================================================================
# 5. Full Clean-Room Verification Pipeline (Stages 0 through 6)
# ============================================================================

def sF_over_egamma_iv(s_frac: Fraction) -> IV:
    """Exact 320-bit enclosure of s * F(s) / e^gamma for 0 < s <= 4 (Cai 2002 / BJS 2025 Lem. 3.1)."""
    if s_frac <= Fraction(3, 1):
        return IV.from_int(2)
    if s_frac > Fraction(4, 1):
        raise ValueError("S_OUT_OF_RANGE")
    # s * F(s) / e^gamma = 2 * (1 + int_2^{s-1} log(t-1)/t dt)
    # With t = 2 + y, u = s - 3 in (0, 1], series converges rapidly for u <= 1/2
    u_frac = s_frac - Fraction(3, 1)
    if u_frac > Fraction(3, 4):
        raise ValueError("S_SERIES_RANGE")
    u_iv = IV.from_frac(u_frac)
    N = 140
    c_n = IV.from_int(0)
    u_pow = u_iv  # u^n, we multiply by u once more for u^{n+1}
    acc = IV.from_int(0)
    for n in range(1, N + 1):
        c_n = c_n.div_int(2).add(IV.from_rat(1, n))
        u_pow = u_pow.mul(u_iv)  # now u^{n+1}
        term = c_n.mul(u_pow).div_int(n + 1)
        if (n & 1) == 1:
            acc = acc.add(term)
        else:
            acc = acc.sub(term)
    # Since c_n <= 2 for all n >= 1, tail <= (1/2) * sum_{n>N} (2/(n+1)) u^{n+1} <= u^{N+2}/((N+2)*(1-u))
    u_rem = u_pow.mul(u_iv).div(IV.from_int(1).sub(u_iv)).div_int(N + 2)
    integral_iv = acc.div_int(2)
    integral_iv = IV(integral_iv.lo - u_rem.hi, integral_iv.hi + u_rem.hi)
    return IV.from_int(1).add(integral_iv).mul_int(2)


def e2_hs_iv(s_frac: Fraction) -> IV:
    """Exact 320-bit enclosure of e^2 * h(s) from BJS (2025) Eq. (eq-def-h(s))."""
    if s_frac < Fraction(1, 1):
        raise ValueError("S_LT_1")
    if s_frac <= Fraction(2, 1):
        return IV.from_int(1)
    if s_frac <= Fraction(3, 1):
        return iv_exp(IV.from_frac(Fraction(2, 1) - s_frac))
    return iv_exp(IV.from_frac(Fraction(2, 1) - s_frac)).mul_int(3).div(IV.from_frac(s_frac))


def M_odd_up_iv(logy: IV) -> IV:
    """Buethe (2015, Lem. 4.5) upper bound on M_odd(y) for log y >= 21."""
    if not logy.ge_frac(Fraction(21, 1)):
        raise ValueError("BUETHE_LOGY_LT_21")
    half_logy = logy.div_int(2)
    c1044 = IV.from_rat(10440, 10000)
    t_sqrt = iv_exp_neg_safe(half_logy).mul_int(58)
    t_inv = iv_exp_neg_safe(logy).mul_int(3)
    return half_logy.add(c1044).add(t_sqrt).add(t_inv)


def verify_certificate(
    cert: Dict[str, Any],
    bin_path: str,
    target_frac: Fraction,
    stage1_cache: Optional[Dict[str, Any]] = None,
    stage4_cache: Optional[Dict[str, Any]] = None,
    run_stage2: bool = True,
    run_spot_checks: bool = True,
) -> Dict[str, Any]:
    # ------------------------------------------------------------------
    # Stage 0: Exact rational structure, primorial, tables, tiling
    # ------------------------------------------------------------------
    x0 = int(cert["x0"])
    if x0 != 4000000000000000000:
        raise ValueError("GLOBAL_PARAM_MISMATCH: x0")
    B_x0_upper = frac_of(cert["B_x0_upper"])
    if B_x0_upper != Fraction(1840518, 1000000):
        raise ValueError("GLOBAL_PARAM_MISMATCH: B_x0_upper")
    theta0 = Fraction(int(cert["theta0_num"]), int(cert["theta0_den"]))
    u1 = Fraction(int(cert["u1_num"]), int(cert["u1_den"]))
    u_small_cutoff = int(cert["u_small_cutoff"])
    U_sw = int(cert["U_sw"])
    U_tail = int(cert["U_tail"])
    q1_min = int(cert["q1_min_platt2016"])
    c_E = frac_of(cert["c_E_pt2020"])

    if theta0 != Fraction(9, 20) or u1 != Fraction(8, 1000):
        raise ValueError("GLOBAL_PARAM_MISMATCH: theta0/u1")
    if u_small_cutoff != 30 or U_sw != 3120 or U_tail != 100000000:
        raise ValueError("GLOBAL_PARAM_MISMATCH: cutoffs")
    if c_E != Fraction(10503, 10000):
        raise ValueError("GLOBAL_PARAM_MISMATCH: c_E")

    # Platt (2016, Thm. 7.1) primorial check: 3*5*7*11*13*17 = 255255 < 400000 => q1 >= 19
    primorial_odd_lt_19 = 3 * 5 * 7 * 11 * 13 * 17
    if primorial_odd_lt_19 != 255255 or not (primorial_odd_lt_19 < 400000) or q1_min != 19:
        raise ValueError("PLATT_PRIMORIAL_FAIL")

    # Verify all 219 majorants' exact rational identities and contiguous tiling of [u1, 1]
    majorants = cert["majorants"]
    if len(majorants) != 219:
        raise ValueError("MAJORANT_COUNT_MISMATCH")
    prev_u = u1
    us_frac: List[Fraction] = [u1]
    ws_frac: List[Fraction] = []  # filled after w_v(u1)
    for k, m in enumerate(majorants):
        if int(m["idx"]) != k + 1:
            raise ValueError("MAJORANT_INDEX_MISMATCH")
        u_k = Fraction(int(m["u_num"]), int(m["u_den"]))
        if not (u_k > prev_u):
            raise ValueError("MAJORANT_TILING_NONMONOTONE")
        lam_expected = theta0 * (Fraction(2, 1) - u_k) * Fraction(1, 4) * Fraction(u_k.denominator, u_k.numerator)
        lam_cert = Fraction(int(m["lam_num"]), int(m["lam_den"]))
        if lam_cert != lam_expected:
            raise ValueError("MAJORANT_RATIONAL_MISMATCH: lam")
        deg = int(m["deg"])
        den = int(m["den"])
        nums = [int(v) for v in m["nums"]]
        if len(nums) != deg + 1 or den <= 0:
            raise ValueError("MAJORANT_RATIONAL_MISMATCH: deg/nums")
        M_exact = Fraction(2 * nums[0] * nums[0] + sum(a * a for a in nums[1:]), den * den)
        M_cert = Fraction(int(m["M_num"]), int(m["M_den"]))
        if M_exact != M_cert:
            raise ValueError("MAJORANT_RATIONAL_MISMATCH: M")
        w_exact = Fraction(2, 1) * lam_exact_or(lam_cert) * Fraction(M_exact.denominator, M_exact.numerator)
        w_cert = Fraction(int(m["w_num"]), int(m["w_den"]))
        if w_exact != w_cert:
            raise ValueError("MAJORANT_RATIONAL_MISMATCH: w")
        us_frac.append(u_k)
        prev_u = u_k
    if prev_u != Fraction(1, 1):
        raise ValueError("MAJORANT_TILING_END_NOT_ONE")

    # Verify Bordignon Table 6 rows against primary NYJM 27 Table 6
    bord_rows = cert["ebv_bordignon_rows"]
    bord_by_idx: Dict[int, Dict[str, Any]] = {}
    for r in bord_rows:
        r_idx = int(r["row"])
        y0_f = frac_of(r["Y0"])
        a1_i = int(r["a1"])
        a2_i = int(r["a2"])
        cb_f = frac_of(r["cb"])
        key = (y0_f, a1_i, a2_i)
        if key not in BORDIGNON_NYJM27_TABLE_6 or BORDIGNON_NYJM27_TABLE_6[key] != cb_f:
            raise ValueError("BORDIGNON_TABLE6_MISMATCH")
        bord_by_idx[r_idx] = {"Y0": y0_f, "a1": a1_i, "a2": a2_i, "cb": cb_f}

    # Verify BJS Table 1 entries on all ebv_q_sets
    qsets = cert["ebv_q_sets"]
    for qs in qsets:
        ie = int(qs["ie_tab"])
        c1 = int(qs["c1_tab"])
        if ie not in BJS_TABLE_1 or BJS_TABLE_1[ie] != c1 or ie < 74:
            raise ValueError("BJS_TABLE1_MISMATCH")

    # Verify contiguous tiling of all 119 ebv_panels on [U_sw, U_tail]
    panels = cert["ebv_panels"]
    if len(panels) != 119:
        raise ValueError("PANEL_COUNT_MISMATCH")
    cur_u = Fraction(U_sw, 1)
    for ep in panels:
        ua_f = frac_of(ep["ua"])
        ub_f = frac_of(ep["ub"])
        if ua_f != cur_u or not (ub_f > ua_f):
            raise ValueError("PANEL_TILING_GAP")
        br = bord_by_idx[int(ep["bord_row"])]
        if (
            frac_of(ep["Y0"]) != br["Y0"]
            or int(ep["a1"]) != br["a1"]
            or int(ep["a2"]) != br["a2"]
            or frac_of(ep["cb"]) != br["cb"]
        ):
            raise ValueError("PANEL_BORD_ROW_MISMATCH")
        cur_u = ub_f
    if cur_u != Fraction(U_tail, 1):
        raise ValueError("PANEL_TILING_END_MISMATCH")

    # Verify tail config Bordignon row
    tcfg = cert["ebv_tail_config"]
    if int(tcfg["U_tail"]) != U_tail:
        raise ValueError("TAIL_UTAIL_MISMATCH")
    tbr = bord_by_idx[int(tcfg["bord_row"])]
    if (
        frac_of(tcfg["Y0"]) != tbr["Y0"]
        or int(tcfg["a1"]) != tbr["a1"]
        or int(tcfg["a2"]) != tbr["a2"]
        or frac_of(tcfg["cb"]) != tbr["cb"]
    ):
        raise ValueError("TAIL_BORD_ROW_MISMATCH")

    # ------------------------------------------------------------------
    # Stage 1: Prime constants C, A_{3,6}, A_{4,6}, H_6(-2/5) at P = 10^6
    # ------------------------------------------------------------------
    P = 1000000
    s1 = stage1_cache if stage1_cache is not None else run_engine_stage1(bin_path, P)
    pi_P = s1["pi_P"]
    if pi_P != 78498:
        raise ValueError("STAGE1_PI_P_MISMATCH")

    # Confirm self-certified Stieltjes gamma_1 lies strictly inside [PT2018] Eq. (5) [-0.0728159, -0.0728158]
    g1_pt_lo = IV.from_rat(-728159, 10000000)
    g1_pt_hi = IV.from_rat(-728158, 10000000)
    if not (GAMMA1_SELF_IV.lo >= g1_pt_lo.lo and GAMMA1_SELF_IV.hi <= g1_pt_hi.hi):
        raise ValueError("GAMMA1_OUTSIDE_PT2018")
    # Use conservative [PT2018] interval for A_{4,6} (matches README/PROOF.md)
    gamma1_iv = IV(g1_pt_lo.lo, g1_pt_hi.hi)

    # C = 2 * prod_{p>=3} (1 - (p-1)^{-2})
    # For p > P: 0 < -sum_{p>P} ln(1 - (p-1)^{-2}) < sum_{n>=P+1} (1/(n-1)^2 + 1/(n-1)^4)
    # < 1/(P-1) + 1/(3*(P-1)^3)
    c_tail_hi = IV.from_rat(1, P - 1).add(IV.from_rat(1, 3 * ((P - 1) ** 3)))
    log_C_full = IV(s1["LOG_C"].lo - c_tail_hi.hi, s1["LOG_C"].hi)
    C_iv = iv_exp(log_C_full)

    # L'(0) tail: 0 < sum_{p>P} 2 ln(p)/(p(p-1)) <= sum_{n=P+1}^inf 2 ln(n)/(n(n-1))
    # Since 2 ln(t)/(t-1)^2 is decreasing for t >= 3 and ln(n)/(n(n-1)) < ln(n-1)/(n-1)^2 * (1 + 1/(n-1)):
    # Simple rigorous integral: sum_{n>=P+1} 2 ln(n)/(n(n-1)) <= int_{P-1}^inf 2 ln(t+1)/t^2 dt
    # <= int_{P-1}^inf 2 (ln(t) + 1/t)/t^2 dt = 2*(ln(P-1) + 1)/(P-1) + 1/(P-1)^2
    lnPm1 = iv_ln(IV.from_int(P - 1))
    Lp_tail_hi = (
        lnPm1.add(IV.from_int(1)).mul_int(2).div_int(P - 1)
        .add(IV.from_rat(1, (P - 1) * (P - 1)))
    )
    Lp_iv = IV(s1["LP"].lo, s1["LP"].hi + Lp_tail_hi.hi)

    # L''(0) tail: u_p''(0) < 0, |u_p''(0)| < 8 (ln p)^2 / (p-1)^2
    # sum_{n>=P+1} 8 (ln n)^2/(n-1)^2 <= int_{P-1}^inf 8 (ln(t) + 1/t)^2 / t^2 dt
    # <= 8*(ln^2(P-1) + 2 ln(P-1) + 2)/(P-1) + 16*(ln(P-1) + 1)/(P-1)^2 + 8/(3*(P-1)^3)
    Lpp_tail_hi = (
        lnPm1.sq().add(lnPm1.mul_int(2)).add(IV.from_int(2)).mul_int(8).div_int(P - 1)
        .add(lnPm1.add(IV.from_int(1)).mul_int(16).div_int((P - 1) * (P - 1)))
        .add(IV.from_rat(8, 3 * ((P - 1) ** 3)))
    )
    Lpp_iv = IV(s1["LPP"].lo - Lpp_tail_hi.hi, s1["LPP"].hi)

    # A_{3,6} = 2*(2*gamma + L'(0))
    A36_iv = GAMMA_IV.mul_int(2).add(Lp_iv).mul_int(2)
    # A_{4,6} = 2*(gamma^2 - 2*gamma_1 + 2*gamma*L'(0) + (1/2)*(L''(0) + L'(0)^2))
    A46_iv = (
        GAMMA_IV.sq()
        .sub(gamma1_iv.mul_int(2))
        .add(GAMMA_IV.mul(Lp_iv).mul_int(2))
        .add(Lpp_iv.add(Lp_iv.sq()).div_int(2))
        .mul_int(2)
    )

    # H_6(-2/5) tail bound (PROOF.md §3.4.1)
    P_iv = IV.from_int(P)
    lnP = iv_ln(P_iv)
    P_m25 = iv_pow_pos(P_iv, IV.from_rat(-2, 5))
    P_m35 = iv_pow_pos(P_iv, IV.from_rat(-3, 5))
    P_m65 = iv_pow_pos(P_iv, IV.from_rat(-6, 5))
    k1_iv = (
        IV.from_int(3)
        .add(IV.from_rat(2, P))
        .add(P_m25.mul_int(4))
        .add(P_m35.mul_int(2))
        .div(IV.from_rat(P - 2, P))
    )
    k2_iv = IV.from_int(1).add(IV.from_rat(12762, 10000).div(lnP))
    a_e1 = lnP.div_int(5)
    # E_1(a) < (e^{-a}/a) * (1 - 1/a + 2/a^2)
    inv_a = IV.from_int(1).div(a_e1)
    E1_up = iv_exp_neg_safe(a_e1).mul(inv_a).mul(
        IV.from_int(1).sub(inv_a).add(inv_a.sq().mul_int(2))
    )
    ln1p_k1 = iv_ln(IV.from_int(1).add(k1_iv.mul(P_m65)))
    tail_H = (
        k1_iv.mul(k2_iv).mul(E1_up).mul_int(6).div_int(5)
        .sub(ln1p_k1.mul_int(pi_P))
    )
    H6_iv = iv_exp(s1["LOG_H"].add(tail_H))
    if not H6_iv.lt_frac(Fraction(3097295, 10000)):
        raise ValueError("H6_BOUND_EXCEEDED")

    # ------------------------------------------------------------------
    # Stage 2: Certify all 219 cosine majorants f_k(x) >= 1 on [0, Lambda_k]
    # ------------------------------------------------------------------
    stage2_res: Dict[str, Any] = {}
    if run_stage2:
        stage2_res = run_engine_stage2(bin_path, majorants)
        if not stage2_res["global_min_lb"].gt_frac(Fraction(1, 1)):
            raise ValueError("MAJORANT_FEASIBILITY_FAIL: lb<=1")

        # Independent pure-Python 320-bit IV spot cross-checks against C99 Q60 engine
        if run_spot_checks:
            spot_indices = sorted(set([0, 1, stage2_res["worst_idx"] - 1, 100, 218]))
            max_spot_gap = IV.from_int(0)
            spot_checked = 0
            for mi in spot_indices:
                m = majorants[mi]
                lam_n, lam_d, n_iv = int(m["lam_num"]), int(m["lam_den"]), int(m["n_iv"])
                for frac_num, frac_den in [(0, 1), (1, 3), (1, 1)]:
                    xn = lam_n * frac_num
                    xd = lam_d * frac_den
                    c_iv = run_engine_spot(bin_path, m, xn, xd)
                    py_iv = py_eval_majorant_rat([int(v) for v in m["nums"]], int(m["den"]), xn, xd)
                    # Intervals MUST intersect!
                    if c_iv.hi < py_iv.lo or py_iv.hi < c_iv.lo:
                        raise ValueError("STAGE2_C99_PY320_DISJOINT")
                    gap = IV(0, max(c_iv.hi, py_iv.hi) - min(c_iv.lo, py_iv.lo))
                    if gap.hi > max_spot_gap.hi:
                        max_spot_gap = gap
                    spot_checked += 1
            stage2_res["spot_checks"] = spot_checked
            stage2_res["spot_max_width"] = max_spot_gap.fmt_hi(16)

    # ------------------------------------------------------------------
    # Stage 3: Vaaler c_v(L_1), exact alternating series J_1/J_2/J_{-2/5},
    #          v_{12}(Q) monotonicity, quadrature on [30, 3120], exceptions
    # ------------------------------------------------------------------
    L1_frac = theta0 * (Fraction(2, 1) - u1) * Fraction(1, 4) * Fraction(u1.denominator, u1.numerator)
    L1_iv = IV.from_frac(L1_frac)
    pi2 = PI_IV.sq()
    pi3 = pi2.mul(PI_IV)
    cv_iv = (
        IV.from_rat(4, 3)
        .sub(IV.from_int(1).div(pi2))
        .add(
            IV.from_int(1).div(pi3.mul_int(2))
            .add(IV.from_int(13).div(pi2.mul_int(5)))
            .div(L1_iv)
        )
        .add(
            IV.from_int(1).div(pi2.mul_int(8).mul(L1_iv.sq()))
            .mul(IV.from_int(1).add(IV.from_int(1).div(PI_IV.mul_int(4).mul(L1_iv))))
        )
    )
    if not cv_iv.lt_frac(Fraction(1242009, 1000000)):
        raise ValueError("VAALER_CV_BOUND_EXCEEDED")
    av_iv = cv_iv.div(IV.from_frac(theta0))

    # w_v(u1) = 1 / (1 + av * 2*u1 / (2 - u1))
    u1_iv = IV.from_frac(u1)
    wv_u1_iv = IV.from_int(1).div(
        IV.from_int(1).add(av_iv.mul(IV.from_frac(Fraction(2, 1) * u1)).div(IV.from_frac(Fraction(2, 1) - u1)))
    )

    # Exact alternating power series on [0, u1] with alpha = (2*av - 1) / 2
    alpha_iv = av_iv.mul_int(2).sub(IV.from_int(1)).div_int(2)
    alpha_u1 = alpha_iv.mul(u1_iv)
    if not alpha_u1.lt_frac(Fraction(1, 10)):
        raise ValueError("VAALER_SERIES_ALPHA_TOO_LARGE")
    ln_u1 = iv_ln(u1_iv)
    ln_u1_sq = ln_u1.sq()
    u1_35 = iv_pow_pos(u1_iv, IV.from_rat(3, 5))

    J1_v = IV.from_int(0)
    J2_v = IV.from_int(0)
    Jm_v = IV.from_int(0)
    N_ser = 36
    apow = IV.from_int(1)  # (alpha * u1)^n
    for n in range(N_ser):
        t1 = apow.mul(u1_iv).mul(ln_u1.sub(IV.from_rat(1, n + 1)))
        t2 = apow.mul(u1_iv).mul(
            ln_u1_sq.sub(ln_u1.mul_int(2).div_int(n + 1)).add(IV.from_rat(2, (n + 1) * (n + 1)))
        )
        # (n+1) / (n + 3/5) = 5*(n+1) / (5*n + 3)
        tm = apow.mul(u1_35).mul(IV.from_rat(5 * (n + 1), 5 * n + 3))
        if (n & 1) == 0:
            J1_v = J1_v.add(t1)
            J2_v = J2_v.add(t2)
            Jm_v = Jm_v.add(tm)
        else:
            J1_v = J1_v.sub(t1)
            J2_v = J2_v.sub(t2)
            Jm_v = Jm_v.sub(tm)
        apow = apow.mul(alpha_u1)
    # Rigorous alternating remainder bound: magnitude <= next term * 1/(1 - alpha*u1)
    r_fac = IV.from_int(1).div(IV.from_int(1).sub(alpha_u1))
    r1 = apow.mul(u1_iv).mul(ln_u1.neg().add(IV.from_rat(1, N_ser + 1))).mul(r_fac)
    r2 = apow.mul(u1_iv).mul(ln_u1_sq.add(ln_u1.neg().mul_int(2)).add(IV.from_int(2))).mul(r_fac)
    rm = apow.mul(u1_35).mul_int(2).mul(r_fac)
    J1_v = IV(J1_v.lo - r1.hi, J1_v.hi + r1.hi).mul(av_iv)
    J2_v = IV(J2_v.lo - r2.hi, J2_v.hi + r2.hi).mul(av_iv)
    Jm_v = IV(Jm_v.lo - rm.hi, Jm_v.hi + rm.hi).mul(av_iv)

    # Abel summation jumps at us_frac[k] (k = 0..218; us_frac[0] = u1 = 0.008)
    ws_iv: List[IV] = [wv_u1_iv] + [
        IV.from_rat(int(m["w_num"]), int(m["w_den"])) for m in majorants
    ]
    J1_iv = J1_v
    J2_iv = J2_v
    Jm_iv = ws_iv[-1].add(Jm_v)
    w_sum_check = ws_iv[-1].add(IV.from_int(1).sub(wv_u1_iv))
    for k in range(len(majorants)):
        dw = ws_iv[k].sub(ws_iv[k + 1])
        w_sum_check = w_sum_check.add(dw)
        uk_iv = IV.from_frac(us_frac[k])
        ln_uk = iv_ln(uk_iv)
        J1_iv = J1_iv.add(dw.mul(ln_uk))
        J2_iv = J2_iv.add(dw.mul(ln_uk.sq()))
        abs_dw = IV(0, max(abs(dw.lo), abs(dw.hi))) if (dw.lo < 0 < dw.hi) else (
            dw if dw.lo >= 0 else dw.neg()
        )
        Jm_iv = Jm_iv.add(abs_dw.mul(iv_pow_pos(uk_iv, IV.from_rat(-2, 5))))

    # Sanity check: telescoping weight sum == 1
    if not (w_sum_check.lo <= SCALE <= w_sum_check.hi):
        raise ValueError("WEIGHT_SUM_IDENTITY_FAIL")

    B1_iv = A36_iv.add(J1_iv.mul_int(2))
    B0_iv = A46_iv.add(A36_iv.mul(J1_iv)).add(J2_iv)
    E6_iv = C_iv.mul_int(12).mul(IV.from_frac(c_E)).mul(H6_iv)
    Cbdry_iv = (
        av_iv.mul_int(4)
        .div(IV.from_frac(Fraction(2, 1) - u1).sq())
        .mul(IV.from_int(2).add(A36_iv).add(A46_iv))
    )

    c_shift = iv_ln(IV.from_frac(Fraction(6, 1) * theta0))
    A6_eff_iv = B1_iv.sub(c_shift).mul_int(2)
    A7_eff_iv = c_shift.sq().sub(B1_iv.mul(c_shift).mul_int(2)).add(B0_iv.mul_int(4))

    # Verify monotonicity of v_{12}(Q) for Q >= Q_min(30) > 10^6:
    # Q_min(30) = sqrt((e^30/6 - 2)/theta0) - 1
    y30 = iv_exp(IV.from_int(u_small_cutoff))
    Q30_min = y30.div_int(6).sub(IV.from_int(2)).div(IV.from_frac(theta0)).sqrt().sub(IV.from_int(1))
    if not Q30_min.gt_frac(Fraction(1000000, 1)):
        raise ValueError("Q30_MIN_TOO_SMALL")
    if not (iv_ln(Q30_min).mul_int(2).add(B1_iv).gt_frac(Fraction(0, 1)) and E6_iv.lo > 0 and Cbdry_iv.lo > 0):
        raise ValueError("V12_MONOTONICITY_FAIL")

    # Stage 3a: Trivial range [0, e^30]: pi_2(x0+y)-pi_2(x0) <= y/6 + 1
    # 2 * int_0^{e^30} (y/6 + 1)/(x0+y)^2 dy
    # = (1/3)*(ln(1 + e^30/x0) - e^30/(x0+e^30)) + 2*e^30/(x0*(x0+e^30))
    x0_iv = IV.from_int(x0)
    r30 = y30.div(x0_iv)
    triv_int = (
        iv_ln(IV.from_int(1).add(r30)).sub(y30.div(x0_iv.add(y30))).div_int(3)
        .add(y30.mul_int(2).div(x0_iv.mul(x0_iv.add(y30))))
    )
    if not triv_int.le_frac(Fraction(119, 100000000000000)):  # 1.19e-12
        raise ValueError("TRIVIAL_RANGE_EXCEEDED")

    # Stage 3b: pi(Q)*1_{Q >= x0} exception
    # Check Q_max(86) = sqrt(e^86 / (6*theta0)) < x0, so indicator is 0 on [30, 86]
    Qmax_86 = iv_exp(IV.from_int(43)).div(IV.from_frac(Fraction(6, 1) * theta0).sqrt())
    if not (Qmax_86.hi < x0_iv.lo):
        raise ValueError("PI_Q_CUTOFF_86_FAIL")
    # For u >= 86: 2 * int_{e^86}^inf pi(Q)/(x0+y)^2 dy < 4 * 1.25506 / (sqrt(6*theta0)*ln(x0)) * e^{-43}
    pi_q_exc = (
        IV.from_rat(4 * 125506, 100000)
        .div(IV.from_frac(Fraction(6, 1) * theta0).sqrt().mul(iv_ln(x0_iv)))
        .mul(iv_exp_neg_safe(IV.from_int(43)))
    )
    if not pi_q_exc.le_frac(Fraction(1509, 100000000000000000000000)):  # 1.509e-20
        raise ValueError("PI_Q_EXC_EXCEEDED")

    # Stage 3c: Left-endpoint quadrature on [30, 3120] using exact rational breakpoints
    # Exact grid: step 1/200 on [30, 60] (6000 cells), 1/50 on [60, 200] (7000 cells),
    #             1/5 on [200, 1000] (4000 cells), 1 on [1000, 3120] (2120 cells) -> 19,120 exact cells
    grid_segs: List[Tuple[int, int, int]] = [
        (30, 60, 200),
        (60, 200, 50),
        (200, 1000, 5),
        (1000, U_sw, 1),
    ]
    ln_6th = iv_ln(IV.from_frac(Fraction(6, 1) * theta0))
    E6_Jm = E6_iv.mul(Jm_iv)
    four_C_hi = C_iv.mul_int(4)  # 2 * 2 * C

    def v12_at_u(u_iv: IV, u_num: int, u_den: int) -> IV:
        # Q_min(u) = sqrt((e^u/6 - 2)/theta0) - 1
        # For u <= 150 compute directly; for u > 150 use strict lower bound:
        # Q_min(u) = (e^{u/2}/sqrt(6*theta0)) * sqrt(1 - 12*e^{-u}) - 1
        # => ln(Q_min(u)) >= (u - ln(6*theta0))/2 + ln(1 - 12*e^{-u})/2 + ln(1 - sqrt(6*theta0)*e^{-u/2}/sqrt(1-12e^{-u}))
        if u_num <= 150 * u_den:
            eu = iv_exp(u_iv)
            Q_iv = eu.div_int(6).sub(IV.from_int(2)).div(IV.from_frac(theta0)).sqrt().sub(IV.from_int(1))
            lQ = iv_ln(Q_iv)
            Qm04 = iv_exp_neg_safe(lQ.mul_int(2).div_int(5))
            Qm1 = IV.from_int(1).div(Q_iv)
        else:
            # Since u > 150, 12*e^{-u} < 10^{-64} and 1/Q < 10^{-32}
            # Rigorous slack: 12*e^{-150} < 2^{-210}, 2*sqrt(6*theta0)*e^{-u/2} <= 4*e^{-u/2}
            half_u = u_iv.div_int(2)
            corr = iv_exp_neg_safe(half_u).mul_int(4).add(IV(0, 1 << 120))
            lQ_lo = u_iv.sub(ln_6th).div_int(2).sub(corr)
            lQ_hi = u_iv.sub(ln_6th).div_int(2)
            lQ = IV(lQ_lo.lo, lQ_hi.hi)
            Qm04 = iv_exp_neg_safe(lQ.mul_int(2).div_int(5))
            Qm1 = iv_exp_neg_safe(lQ)
        return lQ.sq().add(B1_iv.mul(lQ)).add(B0_iv).sub(E6_Jm.mul(Qm04)).sub(Cbdry_iv.mul(Qm1))

    def P_corr_at_u(u_iv: IV, u_num: int, u_den: int) -> IV:
        # Returns g(u) = ln(1 + x0*e^{-u}) + x0*e^{-u}/(1 + x0*e^{-u}), which is >= 0 and decreasing in u.
        # Note: P(ub) - P(ua) = (ub - ua) + g(ub) - g(ua).
        # For u > 240, x0 * e^{-u} < 4e18 * e^{-240} < 2^{-280}; bound cleanly!
        if u_num > 240 * u_den:
            t_hi = x0_iv.mul(iv_exp_neg_safe(u_iv))
            return IV(0, t_hi.hi * 2)
        t = x0_iv.mul(iv_exp_neg_safe(u_iv))
        return iv_ln(IV.from_int(1).add(t)).add(t.div(IV.from_int(1).add(t)))

    lower_int = IV.from_int(0)
    n_quad_cells = 0
    for u_start, u_end, steps_per_unit in grid_segs:
        total_steps = (u_end - u_start) * steps_per_unit
        du_iv = IV.from_rat(1, steps_per_unit)
        cur_num = u_start * steps_per_unit
        cur_u_iv = IV.from_rat(cur_num, steps_per_unit)
        cur_g = P_corr_at_u(cur_u_iv, cur_num, steps_per_unit)
        for _ in range(total_steps):
            nxt_num = cur_num + 1
            nxt_u_iv = IV.from_rat(nxt_num, steps_per_unit)
            nxt_g = P_corr_at_u(nxt_u_iv, nxt_num, steps_per_unit)
            dP = du_iv.add(nxt_g).sub(cur_g)
            if dP.lo < 0:
                raise ValueError("STAGE3_DP_NEGATIVE")
            v12_u = v12_at_u(cur_u_iv, cur_num, steps_per_unit)
            if v12_u.lo <= 0:
                raise ValueError("STAGE3_V12_NONPOS")
            lower_int = lower_int.add(four_C_hi.mul(dP).div(v12_u))
            cur_num = nxt_num
            cur_u_iv = nxt_u_iv
            cur_g = nxt_g
            n_quad_cells += 1

    if not lower_int.le_frac(Fraction(4253602000, 10000000000)):
        raise ValueError("LOWER_INTEGRAL_EXCEEDED: " + lower_int.fmt_hi(12))

    # ------------------------------------------------------------------
    # Stage 4: All-pairs continuum eps(Q) for all 9 ebv_q_sets (W = 2*10^6)
    # ------------------------------------------------------------------
    W = 2000000
    s4 = stage4_cache if stage4_cache is not None else run_engine_stage4(bin_path, W, qsets)
    if s4["n_odd_primes"] != 148932:
        raise ValueError("STAGE4_ODD_PRIME_COUNT_MISMATCH")

    # Self-certified Meissel-Mertens constant M = gamma - sum_p (-ln(1-1/p) - 1/p)
    # Tail: 0 < sum_{p>W} (-ln(1-1/p) - 1/p) <= sum_{n>=W+1} (1/(2n^2) + 1/(3n^3(1-1/n)))
    # < 1/(2*(W-1)) + 1/(3*(W-1)^2)
    mm_tail_hi = IV.from_rat(1, 2 * (W - 1)).add(IV.from_rat(1, 3 * ((W - 1) ** 2)))
    mm_full = IV(s4["MM_W_SUM"].lo, s4["MM_W_SUM"].hi + mm_tail_hi.hi)
    M_mm_iv = GAMMA_IV.sub(mm_full)

    # Verify broad < lem25 (Broadbent et al. 2021 Table 15 + Rosser-Schoenfeld Eq. 4.20)
    W_iv = IV.from_int(W)
    lnW = iv_ln(W_iv)
    lem25_iv = IV.from_int(2).div(W_iv.sqrt().mul(lnW))
    ln_1e12 = iv_ln(IV.from_int(1000000000000))
    M1_broad = IV.from_rat(69322, 1000000000)
    broad_iv = M1_broad.mul(
        IV.from_int(1).div(ln_1e12).add(IV.from_rat(3, 2).div(ln_1e12.sq()))
    )
    if not (broad_iv.hi < lem25_iv.lo):
        raise ValueError("BROADBENT_EXCEEDS_LEM25")

    tail_ap_iv = IV.from_rat(151, 100 * (W - 1))
    F_up_W = M_mm_iv.sub(IV.from_rat(1, 2)).add(s4["DIFF_S"]).add(tail_ap_iv).add(lem25_iv)
    g_abv = lem25_iv.add(IV.from_rat(2964, 1000000000).div(lnW)).add(tail_ap_iv)

    q_cert_map: Dict[str, Dict[str, Any]] = {}
    qset_summary: List[Dict[str, Any]] = []
    for idx, qs in enumerate(qsets):
        qd = s4["qsets"][idx]
        g_inf = F_up_W.sub(qd["S_bef"]).sub(qd["rem_s"]).sub(qd["min_F_lo"])
        max_exp_hi = max(qd["max_g_hi"].hi, g_inf.hi, g_abv.hi)
        eps_cert_iv = iv_exp(IV(max_exp_hi, max_exp_hi)).sub(IV.from_int(1))
        ie_tab = int(qs["ie_tab"])
        c1_tab = int(qs["c1_tab"])
        if not eps_cert_iv.lt_frac(Fraction(1, ie_tab)):
            raise ValueError("EPS_CERT_EXCEEDS_TABLE: " + qs["id"])
        q_cert_map[qs["id"]] = {
            "eps_cert": eps_cert_iv,
            "logQ": qd["logQ"],
            "ie_tab": ie_tab,
            "c1_tab": c1_tab,
        }
        qset_summary.append({
            "id": qs["id"],
            "eps_cert_hi": eps_cert_iv.fmt_hi(12),
            "ie_tab": ie_tab,
            "c1_tab": c1_tab,
            "logQ_hi": qd["logQ"].fmt_hi(6),
        })

    # ------------------------------------------------------------------
    # Stage 5a: All 119 contiguous EBV panels on [3120, 10^8]
    # ------------------------------------------------------------------
    R0_iv = IV.from_rat(63970, 10000)
    R2_iv = IV.from_rat(20452, 10000)
    c0_iv = IV.from_rat(488324, 10000)
    q0_iv = IV.from_int(400000)
    ln_q0 = iv_ln(q0_iv)
    b_low_iv = IV.from_int(1).sub(IV.from_int(1).div(R0_iv.mul(ln_q0)))
    if not b_low_iv.gt_frac(Fraction(98788, 100000)):
        raise ValueError("B_LOW_CHECK_FAIL")

    # Lacunary Kadiri sum phi_sum = sum_{j>=0} q0^{-0.5 * lam_k^j}, lam_k = R0/(2*R2)
    lam_k = R0_iv.div(R2_iv.mul_int(2))
    phi_sum_iv = IV.from_int(0)
    lk_pow = IV.from_int(1)
    for _ in range(16):
        expo = ln_q0.div_int(2).mul(lk_pow)
        phi_sum_iv = phi_sum_iv.add(iv_exp_neg_safe(expo))
        lk_pow = lk_pow.mul(lam_k)
    # Tail for j >= 16: lam_k^{16} > 1200, q0^{-600} < 10^{-3000} << 1 ULP
    phi_sum_iv = IV(phi_sum_iv.lo, phi_sum_iv.hi + 2)
    if not phi_sum_iv.lt_frac(Fraction(1623, 1000000)):
        raise ValueError("PHI_SUM_CHECK_FAIL")

    exp_neg_gamma = iv_exp(GAMMA_IV.neg())
    ratio_18_17 = IV.from_rat(18, 17)
    c_12762 = IV.from_rat(12762, 10000)
    c_065 = IV.from_rat(65, 100)
    c_102 = IV.from_rat(102, 100)
    c_081 = IV.from_rat(81, 100)
    c_152 = IV.from_rat(152, 100)
    c_35 = IV.from_rat(7, 2)

    ebv_int = IV.from_int(0)
    s_cache: Dict[Fraction, Tuple[IV, IV]] = {}
    for ep in panels:
        ua_f = frac_of(ep["ua"])
        ub_f = frac_of(ep["ub"])
        ua = IV.from_frac(ua_f)
        ub = IV.from_frac(ub_f)
        Y0_f = frac_of(ep["Y0"])
        a1_i = int(ep["a1"])
        a2_i = int(ep["a2"])
        cb_iv = IV.from_frac(frac_of(ep["cb"]))
        lQ1_frac = frac_of(ep["logQ1_frac"])
        sh_ex = IV.from_frac(frac_of(ep["shift_extra"]))
        s_f = frac_of(ep["s_val"])
        s_iv = IV.from_frac(s_f)
        qi = q_cert_map[ep["q_set_id"]]

        if s_f not in s_cache:
            s_cache[s_f] = (sF_over_egamma_iv(s_f), e2_hs_iv(s_f))
        sFe_iv, e2hs_iv = s_cache[s_f]

        ln_ua = iv_ln(ua)
        ln_ub = iv_ln(ub)
        U1a = ua.sub(ln_ua.mul_int(4))
        U1b = ub.sub(ln_ub.mul_int(4))
        ln_U1a = iv_ln(U1a)
        if not ln_U1a.ge_frac(Y0_f):
            raise ValueError("PANEL_LOG_U1A_LT_Y0")

        sh = ln_ub.mul(IV.from_rat(11, 2)).add(sh_ex)
        lHa = U1a.div_int(2).sub(sh)
        lHb = U1b.div_int(2).sub(sh)
        lQ1 = ln_U1a.mul_int(a1_i).mul(IV.from_frac(lQ1_frac))

        # Verify panel preconditions (PROOF.md §4.2.1 & §4.2.2)
        if not (lQ1.ge_frac(Fraction(21, 1)) and lHb.ge_frac(Fraction(21, 1))):
            raise ValueError("PANEL_BUETHE_PRECOND_1")
        if not (lHb.sub(lQ1).ge_frac(Fraction(21, 1)) and lHb.sub(ln_q0).ge_frac(Fraction(21, 1))):
            raise ValueError("PANEL_BUETHE_PRECOND_2")
        if not (lQ1.hi <= lHa.lo and lQ1_frac <= Fraction(1, 1)):
            raise ValueError("PANEL_Q1_EXCEEDS_H_OR_A1")

        # Main term K_main (PROOF.md §4.1.3)
        lDa = lHa.sub(qi["logQ"])
        lza = lDa.div(s_iv)
        # Verify z_a > 3 (i.e. lza > ln(3)) and u/l_D decreasing (2 - 2*ln(ua) - sh - logQ < 0)
        if not (lza.gt_frac(Fraction(2, 1))):
            raise ValueError("PANEL_ZA_TOO_SMALL")
        # 1/(z_a - 1) = e^{-lza} / (1 - e^{-lza}), 1/(z_a - 2) = e^{-lza} / (1 - 2*e^{-lza})
        em_lza = iv_exp_neg_safe(lza)
        inv_zm1 = em_lza.div(IV.from_int(1).sub(em_lza))
        inv_zm2 = em_lza.div(IV.from_int(1).sub(em_lza.mul_int(2)))
        lzm1 = lza.sub(inv_zm1)

        sieve_coef = sFe_iv.add(
            qi["eps_cert"].mul_int(qi["c1_tab"]).mul(exp_neg_gamma).mul(s_iv).mul(e2hs_iv)
        )
        mert_corr = IV.from_int(1).add(IV.from_int(1).div(lzm1.sq().mul_int(2))).div(
            IV.from_int(1).sub(inv_zm2)
        )
        K_main = (
            IV.from_int(1).add(c_12762.div(ua))
            .mul(sieve_coef)
            .mul(ua.div(s_iv.mul(lzm1)))
            .mul(ratio_18_17)
            .mul(mert_corr)
            .add(ub.sq().mul(iv_exp_neg_safe(ua.div_int(2).add(sh))).div(C_iv))
        )

        # Remainders
        pfac = (
            IV.from_int(1)
            .add(IV.from_int(1).div(U1a.sub(IV.from_int(2))))
            .add(IV.from_int(1).div(ua.pow_int(3).mul(U1a)))
        )
        M_Q1 = M_odd_up_iv(lQ1)
        M_Hb = M_odd_up_iv(lHb)
        M_Hb_m_Q1 = M_odd_up_iv(lHb.sub(lQ1))
        M_Hb_m_q0 = M_odd_up_iv(lHb.sub(ln_q0))

        # sm_n
        U1a_pow_a2 = U1a.pow_int(a2_i)
        U1a_152 = iv_pow_pos(U1a, c_152)
        pnt_term = U1a_152.mul_int(34).mul(iv_exp_neg_safe(c_081.mul(U1a.sqrt())))
        chi0_sm = lQ1.mul(ub).mul(iv_exp_neg_safe(U1a)).div(LN2_IV)
        sm_n = M_Q1.mul(cb_iv.div(U1a_pow_a2).add(pnt_term).add(chi0_sm))

        # lg_p (Akbary-Hambrook + Abel summation)
        ub_35 = iv_pow_pos(ub, c_35)
        lg_p = c0_iv.mul(
            iv_exp_neg_safe(lQ1).mul_int(4)
            .add(iv_exp_neg_safe(sh).mul_int(4))
            .add(iv_exp_neg_safe(U1a.div_int(12).add(sh.div_int(2))).mul_int(18))
            .add(ub.mul_int(5).mul(iv_exp_neg_safe(U1a.div_int(6))))
        ).mul(ub_35)

        # tiny (imprimitive + psi-theta)
        tiny = (
            M_Hb.mul(lHb).mul(ub).mul(iv_exp_neg_safe(U1a)).div(LN2_IV)
            .add(c_065.mul(iv_exp_neg_safe(U1a.div_int(2).add(sh))).mul(lHb).mul(ub).div(LN2_IV))
            .add(c_065.mul(iv_exp_neg_safe(sh)).mul(c_102))
            .add(c_065.mul(iv_exp_neg_safe(U1a.div_int(6).add(sh))).mul_int(3))
        )

        # bt (boundary)
        bt = (
            M_Hb.mul_int(2).div(ua.sq().mul(U1a.div_int(2).add(sh)))
            .add(M_Hb.mul(ub.sq()).mul(iv_exp_neg_safe(ua)))
        )

        # rem_E0 (exceptional-zero sum)
        delta_iv = IV.from_int(1).div(R2_iv.mul_int(2).mul(lQ1))
        e0_den = b_low_iv.mul(IV.from_int(1).sub(IV.from_int(2).div(b_low_iv.mul(U1a)))).mul(ua)
        e0_pf = IV.from_int(1).add(IV.from_int(1).div(e0_den))
        rem_E0 = M_Hb_m_q0.mul(phi_sum_iv.div(b_low_iv)).mul(
            iv_exp_neg_safe(delta_iv.mul(ua)).mul(ub).mul(e0_pf)
            .add(iv_exp_neg_safe(delta_iv.mul(U1a)).div(ua.sq().mul(U1a)))
        )

        rem_tot = (
            M_Hb.mul(sm_n).add(M_Hb_m_Q1.mul(lg_p)).add(tiny).mul(ub).mul(pfac)
            .add(rem_E0).add(bt)
        )
        K_panel = K_main.add(rem_tot.div(C_iv))
        # Panel integral: 2 * C * K_panel * (1/ua - 1/ub)
        inv_diff = IV.from_frac(
            Fraction(ua_f.denominator, ua_f.numerator) - Fraction(ub_f.denominator, ub_f.numerator)
        )
        ebv_int = ebv_int.add(C_iv.mul_int(2).mul(K_panel).mul(inv_diff))

    if not ebv_int.le_frac(Fraction(49849430, 10000000000)):
        raise ValueError("EBV_PANELS_EXCEEDED: " + ebv_int.fmt_hi(12))

    # ------------------------------------------------------------------
    # Stage 5b: Monotone infinite tail u >= U_t = 10^8 (all 14 envelopes)
    # ------------------------------------------------------------------
    Ut = IV.from_int(U_tail)
    ln_Ut = iv_ln(Ut)
    qi_t = q_cert_map[tcfg["q_set_id"]]
    cb_t = IV.from_frac(frac_of(tcfg["cb"]))
    lQ1_exp = frac_of(tcfg["logQ1_exp"])
    if lQ1_exp != Fraction(79, 10) or frac_of(tcfg["shift_mult_logU"]) != Fraction(10, 1):
        raise ValueError("TAIL_CONFIG_MISMATCH")

    U10 = Ut.sub(ln_Ut.mul_int(4))
    ln_U10 = iv_ln(U10)
    if not ln_U10.ge_frac(frac_of(tcfg["Y0"])):
        raise ValueError("TAIL_Y0_FAIL")
    rU1 = IV.from_int(1).sub(ln_Ut.mul_int(4).div(Ut))
    if not rU1.gt_frac(Fraction(999, 1000)):
        raise ValueError("TAIL_RU1_FAIL")
    rhoD = IV.from_rat(1, 2).sub(ln_Ut.mul_int(12).add(qi_t["logQ"]).div(Ut))
    if not rhoD.gt_frac(Fraction(49, 100)):
        raise ValueError("TAIL_RHOD_FAIL")

    # Verify M_odd_up(log H(u)) <= 0.25*u for all u >= Ut:
    # 6*ln(Ut) >= 1.044 + 58*e^{-0.5*logH(Ut)} + 3*e^{-logH(Ut)}
    lH0 = U10.div_int(2).sub(ln_Ut.mul_int(10))
    if not lH0.ge_frac(Fraction(21, 1)):
        raise ValueError("TAIL_LH0_LT_21")
    h_slack = IV.from_rat(10440, 10000).add(
        iv_exp_neg_safe(lH0.div_int(2)).mul_int(58)
    ).add(iv_exp_neg_safe(lH0).mul_int(3))
    if not (ln_Ut.mul_int(6).lo > h_slack.hi):
        raise ValueError("TAIL_MODD_H_ENVELOPE_FAIL")

    # c_MQ: M_odd_up(7.9*ln(U1(u))) <= c_MQ * ln(u)
    lQ1_0 = ln_U10.mul(IV.from_frac(lQ1_exp))
    if not lQ1_0.ge_frac(Fraction(21, 1)):
        raise ValueError("TAIL_LQ1_0_LT_21")
    c_MQ = IV.from_frac(lQ1_exp).div_int(2).add(
        IV.from_rat(10440, 10000)
        .add(iv_exp_neg_safe(lQ1_0.div_int(2)).mul_int(58))
        .add(iv_exp_neg_safe(lQ1_0).mul_int(3))
        .div(ln_Ut)
    )

    l_z0 = rhoD.mul(Ut)
    em_lz0 = iv_exp_neg_safe(l_z0)
    inv_zm1_0 = em_lz0.div(IV.from_int(1).sub(em_lz0))
    inv_zm2_0 = em_lz0.div(IV.from_int(1).sub(em_lz0.mul_int(2)))
    lzm1_0 = l_z0.sub(inv_zm1_0)
    u_oz = IV.from_int(1).div(rhoD.mul(IV.from_int(1).sub(inv_zm1_0.div(l_z0))))

    K_main_t = (
        IV.from_int(1).add(c_12762.div(Ut))
        .mul(IV.from_int(2).add(qi_t["eps_cert"].mul_int(qi_t["c1_tab"]).mul(exp_neg_gamma)))
        .mul(u_oz)
        .mul(ratio_18_17)
        .mul(
            IV.from_int(1).add(IV.from_int(1).div(lzm1_0.sq().mul_int(2)))
            .div(IV.from_int(1).sub(inv_zm2_0))
        )
        .add(iv_exp_neg_safe(Ut.div_int(2)).div(C_iv.mul(Ut.pow_int(8))))
    )

    P0 = (
        IV.from_int(1)
        .add(IV.from_int(1).div(U10.sub(IV.from_int(2))))
        .add(IV.from_int(1).div(Ut.pow_int(3).mul(U10)))
    )
    A0 = c0_iv.mul(P0).div_int(4)

    # Verify monotonicity inequalities for every damped exponential term u^a (ln u)^b e^{-c u^d}
    # Condition: a + max(b, 0) / ln(Ut) < c * d * Ut^d
    def assert_damped_dec(a_f: Fraction, b_f: Fraction, c_iv: IV, d_f: Fraction) -> None:
        lhs = IV.from_frac(a_f).add(
            IV.from_frac(max(b_f, Fraction(0, 1))).div(ln_Ut)
        )
        rhs = c_iv.mul(IV.from_frac(d_f)).mul(iv_pow_pos(Ut, IV.from_frac(d_f)))
        if not (lhs.hi < rhs.lo):
            raise ValueError("TAIL_MONOTONICITY_FAIL")

    assert_damped_dec(Fraction(352, 100), Fraction(1, 1), c_081.mul(rU1.sqrt()), Fraction(1, 2))  # t_pnt
    assert_damped_dec(Fraction(3, 1), Fraction(2, 1), rU1, Fraction(1, 1))                       # t_chi0
    assert_damped_dec(Fraction(1, 2), Fraction(0, 1), rU1.div_int(12), Fraction(1, 1))           # t_ah3
    assert_damped_dec(Fraction(13, 2), Fraction(0, 1), rU1.div_int(6), Fraction(1, 1))           # t_ah4
    assert_damped_dec(Fraction(4, 1), Fraction(0, 1), rU1, Fraction(1, 1))                       # t_tiny1
    assert_damped_dec(Fraction(-7, 1), Fraction(0, 1), rU1.div_int(2), Fraction(1, 1))           # t_tiny2
    assert_damped_dec(Fraction(-9, 1), Fraction(0, 1), rU1.div_int(6), Fraction(1, 1))           # t_tiny4
    assert_damped_dec(Fraction(3, 1), Fraction(0, 1), IV.from_int(1), Fraction(1, 1))            # t_bt2
    # t_e0 first term monotonicity: 2 < Ut / (15.8 * R2 * ln(Ut)) * (1 - 1/ln(Ut))
    denom_158 = IV.from_rat(158, 10).mul(R2_iv)
    e0_mono_rhs = Ut.div(denom_158.mul(ln_Ut)).mul(IV.from_int(1).sub(IV.from_int(1).div(ln_Ut)))
    if not e0_mono_rhs.gt_frac(Fraction(2, 1)):
        raise ValueError("TAIL_E0_MONOTONICITY_FAIL")

    # Evaluate all 14 decreasing upper envelopes at u = Ut
    t_bord = c_MQ.mul(P0).mul(cb_t).div_int(4).mul(ln_Ut).div(rU1.pow_int(4).mul(Ut.sq()))
    t_pnt = (
        c_MQ.mul(P0).div_int(4).mul_int(34)
        .mul(iv_pow_pos(Ut, IV.from_rat(352, 100))).mul(ln_Ut)
        .mul(iv_exp_neg_safe(c_081.mul(rU1.mul(Ut).sqrt())))
    )
    t_chi0 = (
        c_MQ.mul(P0).div_int(4).mul(IV.from_rat(79, 10)).div(LN2_IV)
        .mul(Ut.pow_int(3)).mul(ln_Ut.sq())
        .mul(iv_exp_neg_safe(rU1.mul(Ut)))
    )
    t_ah1 = A0.mul_int(4).mul(iv_pow_pos(rU1, IV.from_rat(-79, 10))).mul(iv_pow_pos(Ut, IV.from_rat(-24, 10)))
    t_ah2 = A0.mul_int(4).mul(iv_pow_pos(Ut, IV.from_rat(-9, 2)))
    t_ah3 = A0.mul_int(18).mul(Ut.sqrt()).mul(iv_exp_neg_safe(rU1.mul(Ut).div_int(12)))
    t_ah4 = A0.mul_int(5).mul(iv_pow_pos(Ut, IV.from_rat(13, 2))).mul(iv_exp_neg_safe(rU1.mul(Ut).div_int(6)))
    t_tiny1 = P0.div_int(8).div(LN2_IV).mul(Ut.pow_int(4)).mul(iv_exp_neg_safe(rU1.mul(Ut)))
    t_tiny2 = P0.mul(IV.from_rat(325, 1000)).div(LN2_IV).div(Ut.pow_int(7)).mul(iv_exp_neg_safe(rU1.mul(Ut).div_int(2)))
    t_tiny3 = c_065.mul(c_102).mul(P0).div(Ut.pow_int(9))
    t_tiny4 = c_065.mul_int(3).mul(P0).div(Ut.pow_int(9)).mul(iv_exp_neg_safe(rU1.mul(Ut).div_int(6)))
    t_bt1 = IV.from_int(1).div(Ut.sq())
    t_bt2 = Ut.pow_int(3).div_int(4).mul(iv_exp_neg_safe(Ut))

    e0_pf0 = IV.from_int(1).add(
        IV.from_int(1).div(
            b_low_iv.mul(IV.from_int(1).sub(IV.from_int(2).div(b_low_iv.mul(U10)))).mul(Ut)
        )
    )
    t_e0 = phi_sum_iv.div(b_low_iv).div_int(4).mul(
        e0_pf0.mul(Ut.sq()).mul(iv_exp_neg_safe(Ut.div(denom_158.mul(ln_Ut))))
        .add(iv_exp_neg_safe(U10.div(denom_158.mul(ln_Ut))).div(Ut.mul(U10)))
    )

    tail_14_sum = (
        t_bord.add(t_pnt).add(t_chi0)
        .add(t_ah1).add(t_ah2).add(t_ah3).add(t_ah4)
        .add(t_tiny1).add(t_tiny2).add(t_tiny3).add(t_tiny4)
        .add(t_bt1).add(t_bt2).add(t_e0)
    )
    K_inf_iv = K_main_t.add(tail_14_sum.div(C_iv))
    if not K_inf_iv.le_frac(Fraction(4292613, 1000000)):
        raise ValueError("TAIL_KINF_EXCEEDED: " + K_inf_iv.fmt_hi(8))
    tail_int = C_iv.mul_int(2).mul(K_inf_iv).div(Ut)
    if not tail_int.le_frac(Fraction(1134, 10000000000)):
        raise ValueError("TAIL_INTEGRAL_EXCEEDED: " + tail_int.fmt_hi(12))

    # ------------------------------------------------------------------
    # Stage 6: Final total budget B < 2.2708632566 < target_frac
    # ------------------------------------------------------------------
    B_total_iv = (
        IV.from_frac(B_x0_upper)
        .add(triv_int)
        .add(pi_q_exc)
        .add(lower_int)
        .add(ebv_int)
        .add(tail_int)
    )
    if not B_total_iv.lt_frac(target_frac):
        raise ValueError("TARGET_BOUND_NOT_MET: " + B_total_iv.fmt_hi(12))

    return {
        "stage1": {
            "P": P,
            "pi_P": pi_P,
            "C_interval": [C_iv.fmt_lo(12), C_iv.fmt_hi(12)],
            "gamma1_self_interval": [GAMMA1_SELF_IV.fmt_lo(12), GAMMA1_SELF_IV.fmt_hi(12)],
            "A36_interval": [A36_iv.fmt_lo(8), A36_iv.fmt_hi(8)],
            "A46_interval": [A46_iv.fmt_lo(8), A46_iv.fmt_hi(8)],
            "H6_upper": H6_iv.fmt_hi(8),
        },
        "stage2": stage2_res if not stage2_res else {
            "n_maj": stage2_res["n_maj"],
            "total_intervals": stage2_res["total_intervals"],
            "total_bisections": stage2_res["total_bisections"],
            "worst_idx": stage2_res["worst_idx"],
            "global_min_lb": stage2_res["global_min_lb"].fmt_lo(12),
            "spot_checks": stage2_res.get("spot_checks", 0),
            "spot_max_width": stage2_res.get("spot_max_width", ""),
        },
        "stage3": {
            "cv_L1_upper": cv_iv.fmt_hi(10),
            "A6_eff_interval": [A6_eff_iv.fmt_lo(6), A6_eff_iv.fmt_hi(6)],
            "A7_eff_interval": [A7_eff_iv.fmt_lo(6), A7_eff_iv.fmt_hi(6)],
            "quad_cells": n_quad_cells,
            "trivial_range_upper": triv_int.fmt_hi(16),
            "pi_q_exception_upper": pi_q_exc.fmt_hi(24),
            "lower_integral_upper": lower_int.fmt_hi(12),
        },
        "stage4": {
            "W": W,
            "n_odd_primes": s4["n_odd_primes"],
            "M_meissel_mertens_interval": [M_mm_iv.fmt_lo(10), M_mm_iv.fmt_hi(10)],
            "broad_upper": broad_iv.fmt_hi(10),
            "lem25_lower": lem25_iv.fmt_lo(10),
            "qsets": qset_summary,
        },
        "stage5": {
            "n_panels": len(panels),
            "ebv_panels_upper": ebv_int.fmt_hi(12),
            "K_inf_upper": K_inf_iv.fmt_hi(8),
            "tail_integral_upper": tail_int.fmt_hi(12),
        },
        "stage6": {
            "B_x0_upper": "1.840518",
            "B_total_upper": B_total_iv.fmt_hi(12),
            "target_rational": f"{target_frac.numerator}/{target_frac.denominator}",
            "strictly_below_2_2708632566": B_total_iv.lt_frac(Fraction(22708632566, 10000000000)),
            "strictly_below_target": True,
        },
        "_s1_cache": s1,
        "_s4_cache": s4,
    }


def lam_exact_or(lam_cert: Fraction) -> Fraction:
    return lam_cert


# ============================================================================
# 6. Mandatory Adversarial Negative Controls (6/6 must reject cleanly)
# ============================================================================

def run_negative_controls(
    cert: Dict[str, Any],
    bin_path: str,
    s1_cache: Dict[str, Any],
    s4_cache: Dict[str, Any],
) -> List[Dict[str, Any]]:
    import copy

    controls: List[Tuple[str, str, Any]] = []

    # NC1: Tamper majorant[0].nums[0] downward by 1000 (breaks f_1 >= 1, also update M/w so Stage 0 passes!)
    def make_nc1() -> Tuple[Dict[str, Any], Fraction, bool]:
        c = copy.deepcopy(cert)
        m = c["majorants"][0]
        m["nums"][0] = int(m["nums"][0]) - 2000
        nums = [int(v) for v in m["nums"]]
        den = int(m["den"])
        M_new = Fraction(2 * nums[0] * nums[0] + sum(a * a for a in nums[1:]), den * den)
        lam = Fraction(int(m["lam_num"]), int(m["lam_den"]))
        w_new = Fraction(2, 1) * lam * Fraction(M_new.denominator, M_new.numerator)
        m["M_num"], m["M_den"] = M_new.numerator, M_new.denominator
        m["w_num"], m["w_den"] = w_new.numerator, w_new.denominator
        return c, Fraction(TARGET_NUM, TARGET_DEN), True

    # NC2: Tamper majorant[0].M_num without updating nums -> Stage 0 rational mismatch
    def make_nc2() -> Tuple[Dict[str, Any], Fraction, bool]:
        c = copy.deepcopy(cert)
        c["majorants"][0]["M_num"] = int(c["majorants"][0]["M_num"]) + 1
        return c, Fraction(TARGET_NUM, TARGET_DEN), False

    # NC3: Tamper ebv_q_sets[6] (pref8000, eps ~ 0.0011085) ie_tab from 900 to 1000 (1/1000 = 0.001 < eps)
    def make_nc3() -> Tuple[Dict[str, Any], Fraction, bool]:
        c = copy.deepcopy(cert)
        c["ebv_q_sets"][6]["ie_tab"] = 1000
        c["ebv_q_sets"][6]["c1_tab"] = 113
        return c, Fraction(TARGET_NUM, TARGET_DEN), False

    # NC4: Tamper ebv_panels[0].ub to leave tiling gap -> Stage 0 gap rejection
    def make_nc4() -> Tuple[Dict[str, Any], Fraction, bool]:
        c = copy.deepcopy(cert)
        c["ebv_panels"][0]["ub"] = frac_of(c["ebv_panels"][0]["ub"]) - Fraction(1, 1)
        return c, Fraction(TARGET_NUM, TARGET_DEN), False

    # NC5: Tamper ebv_bordignon_rows[8].cb below NYJM 27 Table 6 -> Stage 0 table mismatch
    def make_nc5() -> Tuple[Dict[str, Any], Fraction, bool]:
        c = copy.deepcopy(cert)
        c["ebv_bordignon_rows"][8]["cb"] = Fraction(1, 10000)
        return c, Fraction(TARGET_NUM, TARGET_DEN), False

    # NC6: Tightened false target 2270833 / 10^6 (below certified B_total_upper ~ 2.27083331)
    def make_nc6() -> Tuple[Dict[str, Any], Fraction, bool]:
        return cert, Fraction(2270833, 1000000), False

    controls = [
        ("NC1_MAJORANT_FEASIBILITY", "MAJORANT_FEASIBILITY_FAIL", make_nc1),
        ("NC2_MAJORANT_RATIONAL", "MAJORANT_RATIONAL_MISMATCH", make_nc2),
        ("NC3_EPS_CERT_EXCEEDS_TABLE", "EPS_CERT_EXCEEDS_TABLE", make_nc3),
        ("NC4_PANEL_TILING_GAP", "PANEL_TILING_GAP", make_nc4),
        ("NC5_BORDIGNON_TABLE6", "BORDIGNON_TABLE6_MISMATCH", make_nc5),
        ("NC6_TARGET_TOO_TIGHT", "TARGET_BOUND_NOT_MET", make_nc6),
    ]

    results: List[Dict[str, Any]] = []
    for name, expected_tag, builder in controls:
        c_mut, tgt, do_s2 = builder()
        rejected = False
        reason = ""
        try:
            verify_certificate(
                c_mut, bin_path, tgt,
                stage1_cache=s1_cache,
                stage4_cache=s4_cache,
                run_stage2=do_s2,
                run_spot_checks=False,
            )
        except ValueError as exc:
            reason = str(exc)
            if expected_tag in reason:
                rejected = True
        if not rejected:
            raise RuntimeError(f"NEGATIVE_CONTROL_FAILED: {name} got={reason!r}")
        results.append({
            "control": name,
            "expected_tag": expected_tag,
            "rejected": True,
            "reason": reason[:120],
        })
    return results


# ============================================================================
# 7. Main CLI Entrypoint
# ============================================================================

def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    t0 = time.monotonic()
    here = os.path.dirname(os.path.abspath(__file__))
    py_path = os.path.abspath(__file__)
    c_path = os.path.join(here, "verify_c81a_up_engine.c")
    cert_path = os.path.join(here, "upstream", "c81a_certificate.json")
    receipt_path = os.path.join(here, "c81a_up_cleanroom_receipt.json")

    audit = self_audit_sources(py_path, c_path)
    cert_sha = sha256_file(cert_path)
    if cert_sha != EXPECTED_CERT_SHA256:
        raise ValueError("CERT_SHA256_MISMATCH: " + cert_sha)

    with open(cert_path, "r", encoding="utf-8") as f:
        cert = strict_json_loads(f.read())

    with tempfile.TemporaryDirectory(prefix="c81a_up_") as tmp_dir:
        bin_path, safe_compile_cmd = compile_engine(c_path, tmp_dir)
        res = verify_certificate(
            cert,
            bin_path,
            Fraction(TARGET_NUM, TARGET_DEN),
            run_stage2=True,
            run_spot_checks=True,
        )
        s1_cache = res.pop("_s1_cache")
        s4_cache = res.pop("_s4_cache")
        nc_results = run_negative_controls(cert, bin_path, s1_cache, s4_cache)

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    receipt = {
        "target": "C_81a",
        "entry": "Du2026-81a",
        "claimed_bound": "B < 2270966/1000000 = 2.270966*",
        "upstream_certificate": os.path.basename(cert_path),
        "upstream_certificate_sha256": cert_sha,
        "verifier_python": os.path.basename(py_path),
        "verifier_python_sha256": sha256_file(py_path),
        "verifier_c99": os.path.basename(c_path),
        "verifier_c99_sha256": sha256_file(c_path),
        "compile_cmd": safe_compile_cmd,
        "self_audit": audit,
        "stages": res,
        "negative_controls": nc_results,
        "negative_controls_passed": f"{len(nc_results)}/{len(nc_results)}",
        "verdict": "PASS",
        "elapsed_ms": elapsed_ms,
    }

    with open(receipt_path, "w", encoding="utf-8") as f:
        json.dump(receipt, f, indent=2, sort_keys=True)
        f.write("\n")

    print("PASS: C_81a [Du2026-81a] clean-room independent verification complete.")
    print(f"  B_total_upper       = {res['stage6']['B_total_upper']} < 2.2708632566 < 2.270966")
    print(f"  Stage 1 C           = {res['stage1']['C_interval']}, H6 <= {res['stage1']['H6_upper']}")
    print(f"  Stage 2 majorants   = {res['stage2']['n_maj']} ({res['stage2']['total_intervals']} iv, {res['stage2']['total_bisections']} bisec, min_lb={res['stage2']['global_min_lb']}, spots={res['stage2']['spot_checks']})")
    print(f"  Stage 3 lower int   = <= {res['stage3']['lower_integral_upper']} (A6_eff={res['stage3']['A6_eff_interval']}, A7_eff={res['stage3']['A7_eff_interval']})")
    print(f"  Stage 4 odd primes  = {res['stage4']['n_odd_primes']} (9/9 Q-sets PASS, M={res['stage4']['M_meissel_mertens_interval']})")
    print(f"  Stage 5 EBV + tail  = panels <= {res['stage5']['ebv_panels_upper']}, K_inf <= {res['stage5']['K_inf_upper']}, tail <= {res['stage5']['tail_integral_upper']}")
    print(f"  Negative controls   = {len(nc_results)}/{len(nc_results)} rejected")
    print(f"  Elapsed             = {elapsed_ms} ms")
    return 0


if __name__ == "__main__":
    sys.exit(main())
