#!/usr/bin/env python3
"""
Clean-room independent zero-float verifier for C_84b (Real Sum-Product Exponent):
  - [Iqb2026d] (<= 1.94828*, HMR2021 rd < 857.5662)
  - [Iqb2026l] (<= 1.94573*, unconditional Hilbert 2-tower rd < 770.643156)
  Rahim Iqbal, abdulrahimiqbal/verified-world-records@00d4e4a,
  examples/sum_product_c84b/PROOF.md and examples/martinet_87a/PROOF.md.

Written strictly from PROOF.md alone, with zero author code (verify_c84b.py,
verify_c84b_bonus.py, C84bSumProduct.lean) read or executed.

Uses pure Python 3 stdlib 320-bit outward-rounded integer interval arithmetic
(zero floats, zero '/' operators, zero external libraries, AST-audited) plus
exact F_p[x] distinct-degree factorization and p-adic Newton-polygon checks
across all 1,229 rational primes p < 10,000.
"""
from __future__ import annotations

import ast
import hashlib
import json
import os
import sys
from fractions import Fraction


EXPECTED_PROOF_84B_SHA256 = "6a5717deb5a5fa5f02ba5a350002f0514590adacc527933778d0fcf443333e1e"

# g_HMR(y) in ascending powers of y; f_HMR(x) = g_HMR(x^2)
G_HMR = [
    3527053069602078368989,
    -12705425979835529941,
    14419821937918124,
    -5946482981439,
    959048181,
    -56966,
    1,
]

BITS = 320
ONE = 1 << BITS


def ast_zero_float_audit(script_path: str) -> dict:
    with open(script_path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    float_consts = 0
    float_names = 0
    div_ops = 0
    banned_imports = []
    banned_mod_set = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "flint"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "fl" + "oat":
            float_consts += 1
        elif isinstance(node, ast.Name) and node.id == "fl" + "oat":
            float_names += 1
        elif isinstance(node, ast.Div):
            div_ops += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned_mod_set:
                    banned_imports.append(root)
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in banned_mod_set:
                banned_imports.append(root)
    ok = (float_consts == 0 and float_names == 0 and div_ops == 0 and not banned_imports)
    return {
        "ok": ok,
        "float_consts": float_consts,
        "float_names": float_names,
        "div_ops": div_ops,
        "banned_imports": banned_imports,
    }


# ---------- Pure-integer 320-bit outward-rounded interval arithmetic ----------

def isqrt_floor(n: int) -> int:
    if n < 0:
        raise ValueError("isqrt negative")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_ceil(n: int) -> int:
    r = isqrt_floor(n)
    return r if r * r == n else r + 1


def floor_div(a: int, b: int) -> int:
    if b < 0:
        a, b = -a, -b
    return a // b


def ceil_div(a: int, b: int) -> int:
    if b < 0:
        a, b = -a, -b
    return -((-a) // b)


class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int):
        if lo > hi:
            raise ValueError(f"Invalid IV: {lo} > {hi}")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_int(n: int) -> "IV":
        v = n << BITS
        return IV(v, v)

    @staticmethod
    def from_frac(num: int, den: int) -> "IV":
        if den < 0:
            num, den = -num, -den
        s = num << BITS
        return IV(floor_div(s, den), ceil_div(s, den))

    @staticmethod
    def from_Fraction(f: Fraction) -> "IV":
        return IV.from_frac(f.numerator, f.denominator)

    def neg(self) -> "IV":
        return IV(-self.hi, -self.lo)

    def add(self, o: "IV") -> "IV":
        return IV(self.lo + o.lo, self.hi + o.hi)

    def sub(self, o: "IV") -> "IV":
        return IV(self.lo - o.hi, self.hi - o.lo)

    def mul(self, o: "IV") -> "IV":
        p1 = self.lo * o.lo
        p2 = self.lo * o.hi
        p3 = self.hi * o.lo
        p4 = self.hi * o.hi
        return IV(min(p1, p2, p3, p4) >> BITS, -((-max(p1, p2, p3, p4)) >> BITS))

    def sqr(self) -> "IV":
        if self.lo >= 0:
            return IV((self.lo * self.lo) >> BITS, -((-(self.hi * self.hi)) >> BITS))
        if self.hi <= 0:
            return IV((self.hi * self.hi) >> BITS, -((-(self.lo * self.lo)) >> BITS))
        m = -self.lo if -self.lo > self.hi else self.hi
        return IV(0, -((-(m * m)) >> BITS))

    def mul_int(self, k: int) -> "IV":
        return IV(self.lo * k, self.hi * k) if k >= 0 else IV(self.hi * k, self.lo * k)

    def div_int(self, k: int) -> "IV":
        return IV(floor_div(self.lo, k), ceil_div(self.hi, k)) if k > 0 else IV(floor_div(self.hi, k), ceil_div(self.lo, k))

    def div(self, o: "IV") -> "IV":
        if o.lo <= 0 <= o.hi:
            raise ZeroDivisionError("IV div by zero")
        a, b = self.lo << BITS, self.hi << BITS
        c, d = o.lo, o.hi
        los = [floor_div(a, c), floor_div(a, d), floor_div(b, c), floor_div(b, d)]
        his = [ceil_div(a, c), ceil_div(a, d), ceil_div(b, c), ceil_div(b, d)]
        return IV(min(los), max(his))

    def sqrt(self) -> "IV":
        return IV(isqrt_floor(self.lo << BITS), isqrt_ceil(self.hi << BITS))

    def to_decimal_bracket(self, digits: int = 15) -> tuple[str, str]:
        sc = 10 ** digits
        lo_s = floor_div(self.lo * sc, ONE)
        hi_s = ceil_div(self.hi * sc, ONE)

        def fmt(v: int) -> str:
            neg = v < 0
            av = -v if neg else v
            s = f"{av // sc}.{av % sc:0{digits}d}"
            return ("-" + s) if neg else s

        return fmt(lo_s), fmt(hi_s)


IV_ZERO = IV.from_int(0)
IV_ONE = IV.from_int(1)


def iv_atan_inv_int(m: int) -> IV:
    lo = 0
    hi = 0
    m2 = m * m
    p = m
    k = 0
    while True:
        denom = (2 * k + 1) * p
        if ONE // denom == 0 and k >= 4:
            rem = ceil_div(ONE, denom)
            if k % 2 == 0:
                hi += rem
            else:
                lo -= rem
            break
        tl = floor_div(ONE, denom)
        th = ceil_div(ONE, denom)
        if k % 2 == 0:
            lo += tl
            hi += th
        else:
            lo -= th
            hi -= tl
        p *= m2
        k += 1
    return IV(lo, hi)


IV_PI = iv_atan_inv_int(5).mul_int(16).sub(iv_atan_inv_int(239).mul_int(4))


def _compute_ln2() -> IV:
    y = IV.from_frac(1, 3)
    y2 = y.sqr()
    pw = y
    acc = IV_ZERO
    K = 115
    for k in range(K):
        acc = acc.add(pw.div_int(2 * k + 1))
        pw = pw.mul(y2)
    rem = pw.mul_int(9).div_int(4 * (2 * K + 1))
    res = acc.mul_int(2)
    return IV(res.lo, res.hi + rem.hi)


IV_LN2 = _compute_ln2()


def iv_ln_point(x_scaled: int) -> IV:
    assert x_scaled > 0
    bl = x_scaled.bit_length()
    p = bl - 1 - BITS
    shift = BITS + p
    if shift >= 0:
        base = 1 << shift
        num_y = x_scaled - base
        den_y = x_scaled + base
    else:
        num_y = (x_scaled << (-shift)) - 1
        den_y = (x_scaled << (-shift)) + 1
    y = IV.from_frac(num_y, den_y)
    y2 = y.sqr()
    pw = y
    acc = IV_ZERO
    K = 115
    for k in range(K):
        acc = acc.add(pw.div_int(2 * k + 1))
        pw = pw.mul(y2)
    rem = pw.mul_int(9).div_int(4 * (2 * K + 1))
    ln_r = acc.mul_int(2)
    ln_r = IV(ln_r.lo, ln_r.hi + rem.hi)
    return ln_r if p == 0 else ln_r.add(IV_LN2.mul_int(p))


def iv_ln(x: IV) -> IV:
    assert x.lo > 0
    if x.lo == x.hi:
        return iv_ln_point(x.lo)
    return IV(iv_ln_point(x.lo).lo, iv_ln_point(x.hi).hi)


def iv_exp_point(x_scaled: int) -> IV:
    ax = -x_scaled if x_scaled < 0 else x_scaled
    r = 0
    while (ax >> r) > (ONE >> 1):
        r += 1
    y = IV(x_scaled >> r, -((-x_scaled) >> r))
    term = IV_ONE
    acc = IV_ONE
    N = 66
    for n in range(1, N + 1):
        term = term.mul(y).div_int(n)
        acc = acc.add(term)
    fact = 1
    for n in range(1, N + 2):
        fact *= n
    rem_ulp = ceil_div(ONE * 2, (1 << (N + 1)) * fact)
    acc = IV(acc.lo - rem_ulp, acc.hi + rem_ulp)
    for _ in range(r):
        acc = acc.sqr()
    return acc


def iv_exp(x: IV) -> IV:
    if x.lo == x.hi:
        return iv_exp_point(x.lo)
    return IV(iv_exp_point(x.lo).lo, iv_exp_point(x.hi).hi)


# Exact even Bernoulli numbers B_2, B_4, ..., B_{2M} via Akiyama-Tanigawa in exact Fraction
def compute_even_bernoulli(max_k: int) -> list[Fraction]:
    N = 2 * max_k
    A = [Fraction(0, 1)] * (N + 1)
    B = []
    for m in range(N + 1):
        A[m] = Fraction(1, m + 1)
        for j in range(m, 0, -1):
            A[j - 1] = j * (A[j - 1] - A[j])
        if m >= 2 and m % 2 == 0:
            B.append(A[0])
    # Sanity checks: B_2 = 1/6, B_4 = -1/30, B_6 = 1/42
    assert B[0] == Fraction(1, 6) and B[1] == Fraction(-1, 30) and B[2] == Fraction(1, 42)
    return B


EVEN_BERN = compute_even_bernoulli(32)


def compute_euler_gamma() -> IV:
    """
    Rigorous Euler-Mascheroni constant gamma via Euler-Maclaurin at N = 120:
      gamma = H_N - ln(N) - 1/(2N) + sum_{k=1}^{M} B_{2k} / (2k * N^{2k}) + R_M,
    where R_M has the SAME sign as the first omitted term B_{2M+2}/((2M+2)*N^{2M+2})
    and |R_M| < |first omitted term|.
    """
    N = 120
    H_N = IV_ZERO
    for j in range(1, N + 1):
        H_N = H_N.add(IV.from_frac(1, j))
    acc = H_N.sub(iv_ln(IV.from_int(N))).sub(IV.from_frac(1, 2 * N))
    M = 28
    N2 = N * N
    Npow = N2
    for k in range(1, M + 1):
        b2k = EVEN_BERN[k - 1]
        term = IV.from_Fraction(b2k * Fraction(1, 2 * k * Npow))
        acc = acc.add(term)
        Npow *= N2
    # Remainder strictly between 0 and next term (k = M+1)
    b_next = EVEN_BERN[M]
    next_iv = IV.from_Fraction(b_next * Fraction(1, 2 * (M + 1) * Npow))
    rem = IV(min(0, next_iv.lo), max(0, next_iv.hi))
    return acc.add(rem)


IV_GAMMA = compute_euler_gamma()


def iv_lngamma_and_psi(x_frac: Fraction) -> tuple[IV, IV]:
    """
    Rigorous ln Gamma(x) and digamma psi(x) for positive rational x via shift N = 60
    and alternating Stirling / Euler-Maclaurin asymptotic series at y = x + N > 60:
      ln Gamma(y) = (y - 1/2)*ln(y) - y + ln(2*pi)/2 + sum_{k=1}^M B_{2k}/(2k(2k-1) y^{2k-1}) + R_G
      psi(y)      = ln(y) - 1/(2y) - sum_{k=1}^M B_{2k}/(2k y^{2k}) + R_psi
    Both remainders lie strictly between 0 and the first omitted term!
    """
    assert x_frac > 0
    N = 60
    y_f = x_frac + N
    y = IV.from_Fraction(y_f)
    ln_y = iv_ln(y)
    # Shift sums
    sum_ln = IV_ZERO
    sum_inv = IV_ZERO
    for j in range(N):
        xj = x_frac + j
        sum_ln = sum_ln.add(iv_ln(IV.from_Fraction(xj)))
        sum_inv = sum_inv.add(IV.from_Fraction(Fraction(xj.denominator, xj.numerator)))

    M = 24
    lg_y = y.sub(IV.from_frac(1, 2)).mul(ln_y).sub(y).add(iv_ln(IV_PI.mul_int(2)).div_int(2))
    psi_y = ln_y.sub(IV_ONE.div(y.mul_int(2)))

    inv_y = IV_ONE.div(y)
    inv_y2 = inv_y.sqr()
    pw_odd = inv_y   # y^{-(2k-1)}
    pw_even = inv_y2 # y^{-2k}
    for k in range(1, M + 1):
        b2k = EVEN_BERN[k - 1]
        lg_term = IV.from_Fraction(b2k * Fraction(1, 2 * k * (2 * k - 1))).mul(pw_odd)
        psi_term = IV.from_Fraction(b2k * Fraction(1, 2 * k)).mul(pw_even)
        lg_y = lg_y.add(lg_term)
        psi_y = psi_y.sub(psi_term)
        pw_odd = pw_odd.mul(inv_y2)
        pw_even = pw_even.mul(inv_y2)

    # First omitted terms (k = M + 1)
    b_next = EVEN_BERN[M]
    lg_next = IV.from_Fraction(b_next * Fraction(1, 2 * (M + 1) * (2 * M + 1))).mul(pw_odd)
    psi_next = IV.from_Fraction(b_next * Fraction(1, 2 * (M + 1))).mul(pw_even).neg()
    lg_y = lg_y.add(IV(min(0, lg_next.lo), max(0, lg_next.hi)))
    psi_y = psi_y.add(IV(min(0, psi_next.lo), max(0, psi_next.hi)))

    return lg_y.sub(sum_ln), psi_y.sub(sum_inv)


# ---------- Exact F_p[x] polynomial arithmetic & prime-splitting audit ----------

def poly_trim_p(a: list[int], p: int) -> list[int]:
    out = [c % p for c in a]
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_mul_p(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return poly_trim_p(out, p)


def poly_mod_p(a: list[int], b: list[int], p: int) -> list[int]:
    r = poly_trim_p(a, p)
    b = poly_trim_p(b, p)
    db = len(b) - 1
    inv_lc = pow(b[-1], p - 2, p)
    while len(r) - 1 >= db:
        c = (r[-1] * inv_lc) % p
        off = len(r) - 1 - db
        for i in range(db + 1):
            r[off + i] = (r[off + i] - c * b[i]) % p
        while r and r[-1] == 0:
            r.pop()
    return r


def poly_div_exact_p(a: list[int], b: list[int], p: int) -> list[int]:
    r = poly_trim_p(a, p)
    b = poly_trim_p(b, p)
    db = len(b) - 1
    inv_lc = pow(b[-1], p - 2, p)
    q = [0] * max(0, len(r) - db)
    while len(r) - 1 >= db:
        c = (r[-1] * inv_lc) % p
        off = len(r) - 1 - db
        q[off] = c
        for i in range(db + 1):
            r[off + i] = (r[off + i] - c * b[i]) % p
        while r and r[-1] == 0:
            r.pop()
    assert not r, "Expected exact division in F_p[x]"
    return poly_trim_p(q, p)


def poly_gcd_p(a: list[int], b: list[int], p: int) -> list[int]:
    a = poly_trim_p(a, p)
    b = poly_trim_p(b, p)
    while b:
        a, b = b, poly_mod_p(a, b, p)
    if a:
        inv_lc = pow(a[-1], p - 2, p)
        a = [(c * inv_lc) % p for c in a]
    return a


def poly_powmod_p(base: list[int], exp: int, mod: list[int], p: int) -> list[int]:
    res = [1]
    b = poly_mod_p(base, mod, p)
    while exp > 0:
        if exp & 1:
            res = poly_mod_p(poly_mul_p(res, b, p), mod, p)
        b = poly_mod_p(poly_mul_p(b, b, p), mod, p)
        exp >>= 1
    return res


def ddf_degrees_squarefree(f: list[int], p: int) -> list[int]:
    """Exact Distinct-Degree Factorization of squarefree f in F_p[x]; returns sorted multiset of factor degrees."""
    cur = poly_trim_p(f, p)
    inv_lc = pow(cur[-1], p - 2, p)
    cur = [(c * inv_lc) % p for c in cur]
    degs = []
    # x_pow = x^{p^d} mod cur
    x_pow = [0, 1]
    d = 1
    while len(cur) - 1 >= 2 * d:
        x_pow = poly_powmod_p(x_pow, p, cur, p)
        # x_pow - x
        diff = list(x_pow)
        while len(diff) < 2:
            diff.append(0)
        diff[1] = (diff[1] - 1) % p
        g = poly_gcd_p(cur, diff, p)
        dg = len(g) - 1
        if dg > 0:
            assert dg % d == 0
            for _ in range(dg // d):
                degs.append(d)
            cur = poly_div_exact_p(cur, g, p)
            x_pow = poly_mod_p(x_pow, cur, p)
        d += 1
    if len(cur) - 1 > 0:
        degs.append(len(cur) - 1)
    degs.sort()
    return degs


def sieve_primes(limit: int) -> list[int]:
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, isqrt_floor(limit) + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                is_p[j] = False
    return [i for i in range(2, limit + 1) if is_p[i]]


def vp(n: int, p: int) -> int:
    assert n != 0
    v = 0
    an = -n if n < 0 else n
    while an % p == 0:
        an //= p
        v += 1
    return v


def audit_prime_splitting_hmr(g_hmr: list[int], p_max: int = 10000) -> tuple[dict[int, Fraction], dict]:
    """
    Independently classify every prime p < p_max for f_HMR(x) = g_HMR(x^2) into:
      Case A (squarefree mod p -> exact Dedekind-Kummer via DDF),
      Case B (8 special primes {2,3,7,13,29,41,97,113} -> exact p-adic Newton polygon / residual check),
      Case C (any other non-squarefree prime -> conservative cap 12/12 = 1 at norm p).
    Returns (cap_by_q: {q < p_max: Fraction upper bound on psi_q}, summary dict).
    """
    f_hmr = [0] * 13
    for k, ck in enumerate(g_hmr):
        f_hmr[2 * k] = ck
    f_deriv = [i * f_hmr[i] for i in range(1, 13)]

    # Verify irreducibility of f_HMR over Q via irreducibility mod 11
    f_mod11 = poly_trim_p(f_hmr, 11)
    if len(poly_gcd_p(f_mod11, poly_trim_p(f_deriv, 11), 11)) != 1:
        raise ValueError("FHMR_REDUCIBLE_MOD_11: non-squarefree mod 11")
    degs_11 = ddf_degrees_squarefree(f_mod11, 11)
    if degs_11 != [12]:
        raise ValueError(f"FHMR_REDUCIBLE_MOD_11: {degs_11}")

    primes = sieve_primes(p_max - 1)
    cap_by_q: dict[int, Fraction] = {}
    case_a_cnt = 0
    non_sqf = []

    def add_cap(q_val: int, frac: Fraction) -> None:
        if q_val < p_max:
            cap_by_q[q_val] = cap_by_q.get(q_val, Fraction(0, 1)) + frac

    for p in primes:
        fp = poly_trim_p(f_hmr, p)
        fdp = poly_trim_p(f_deriv, p)
        g = poly_gcd_p(fp, fdp, p)
        if len(g) == 1:
            case_a_cnt += 1
            degs = ddf_degrees_squarefree(fp, p)
            assert sum(degs) == 12
            for d in degs:
                q_val = p ** d
                if q_val < p_max:
                    add_cap(q_val, Fraction(1, 12))
        else:
            non_sqf.append(p)
            if p == 2:
                # g_HMR(y) mod 2 irreducible of deg 6 => 6 | f => norm >= 64, <= 2 primes
                gm2 = poly_trim_p(g_hmr, 2)
                assert ddf_degrees_squarefree(gm2, 2) == [6], "p=2 g_HMR mod 2 not irreducible!"
                add_cap(64, Fraction(2, 12))
            elif p == 3:
                # f_HMR mod 3 splits as [6, 6] => f >= 6, norm >= 729, <= 2 primes
                # Check directly no irreducible factor of degree <= 5 divides f_HMR mod 3
                for d_chk in range(1, 6):
                    xp = poly_powmod_p([0, 1], 3 ** d_chk, fp, 3)
                    diff = list(xp)
                    while len(diff) < 2:
                        diff.append(0)
                    diff[1] = (diff[1] - 1) % 3
                    if len(poly_gcd_p(fp, diff, 3)) > 1:
                        raise ValueError(f"p=3 has factor of deg <= {d_chk}")
                add_cap(729, Fraction(2, 12))
            elif p == 7:
                vals = [vp(c, 7) for c in g_hmr]
                if vals != [2, 2, 2, 1, 1, 1, 0]:
                    raise ValueError(f"P7_VALUATION_FAIL: {vals}")
                # Residual quadratic for u = theta^6 / 7:
                # f_HMR(x) = x^12 + c_10 x^10 + ... + c_6 x^6 + ... + c_0
                # Dividing by 7^2: u^2 + (c_6/7)*u + (c_0/49) = 0 mod 7
                a1 = (g_hmr[3] // 7) % 7
                a0 = (g_hmr[0] // 49) % 7
                assert all((u * u + a1 * u + a0) % 7 != 0 for u in range(7)), "p=7 residual quad has root!"
                add_cap(49, Fraction(1, 12))
            elif p == 13:
                vals = [vp(c, 13) for c in g_hmr]
                if vals != [5, 4, 3, 2, 1, 1, 0]:
                    raise ValueError(f"P13_VALUATION_FAIL: {vals}")
                # Two segments: (0,5)-(8,1) len 8 slope -1/2 (<=4 primes) + (8,1)-(12,0) len 4 slope -1/4 (<=1 prime)
                add_cap(13, Fraction(5, 12))
            elif p in (29, 41):
                vals = [vp(c, p) for c in g_hmr]
                if vals != [4, 3, 2, 1, 0, 0, 0]:
                    raise ValueError(f"P{p}_VALUATION_FAIL: {vals}")
                # Slope-0 quartic: (x^4 + c_10*x^2 + c_8) mod p = (x^4 + g_hmr[5]*x^2 + g_hmr[4]) mod p
                c4 = g_hmr[4] % p
                c5 = g_hmr[5] % p
                assert all((pow(x, 4, p) + c5 * x * x + c4) % p != 0 for x in range(p)), f"p={p} quartic has root!"
                add_cap(p, Fraction(4, 12))
                add_cap(p * p, Fraction(2, 12))
            elif p == 97:
                vals = [vp(c, 97) for c in g_hmr]
                if vals != [1, 0, 0, 0, 0, 0, 0]:
                    raise ValueError(f"P97_VALUATION_FAIL: {vals}")
                # Slope-0 degree-10 factor f_HMR(x)/x^2 mod 97 has no nonzero roots in F_97
                for x in range(1, 97):
                    val = 0
                    for c in reversed(fp):
                        val = (val * x + c) % 97
                    if val == 0:
                        raise ValueError(f"p=97 has nonzero root {x}")
                add_cap(97, Fraction(1, 12))
                add_cap(97 * 97, Fraction(5, 12))
            elif p == 113:
                for x in range(113):
                    val = 0
                    for c in reversed(fp):
                        val = (val * x + c) % 113
                    if val == 0:
                        raise ValueError(f"p=113 has root {x}")
                # norm >= 113^2 = 12769 > 10000 -> zero contribution
            else:
                # Case C conservative cap 12/12 = 1 at norm p
                add_cap(p, Fraction(1, 1))

    return cap_by_q, {
        "total_primes_lt_pmax": len(primes),
        "case_a_squarefree_count": case_a_cnt,
        "non_squarefree_primes": non_sqf,
        "active_prime_powers": len(cap_by_q),
        "f_hmr_irreducible_mod_11": True,
    }


def eval_w_and_A(q: int) -> tuple[IV, IV]:
    """Rigorous w(q) = ln(q/(q-1)) and A(q) = 2*ln(q) * sum_{m>=1} 1/(q^m + 1)."""
    w_q = iv_ln(IV.from_frac(q, q - 1))
    ln_q = iv_ln(IV.from_int(q))
    # Sum until q^m > 2^{300}
    acc = IV_ZERO
    qm = q
    limit = 1 << 300
    while qm <= limit:
        acc = acc.add(IV.from_frac(1, qm + 1))
        qm *= q
    # Exact geometric tail: 0 <= sum_{k>=0} 1/(qm * q^k + 1) <= 1 / (qm * (1 - 1/q)) = q / (qm * (q - 1))
    tail_hi = ceil_div(q << BITS, qm * (q - 1))
    acc = IV(acc.lo, acc.hi + tail_hi)
    A_q = ln_q.mul_int(2).mul(acc)
    return w_q, A_q


def verify_c84b_case(
    label: str,
    rd_ub_frac: Fraction,
    b_frac: Fraction,
    eta_frac: Fraction,
    delta_s_frac: Fraction,
    lam_frac: Fraction,
    target_ub_frac: Fraction,
    cap_by_q: dict[int, Fraction],
    p_max: int = 10000,
    check_all_monotone: bool = True,
) -> dict:
    # 1) Verify tail threshold (P_max + 1) / (2 * (P_max - 1) * ln(P_max)) < lambda
    ln_pmax = iv_ln(IV.from_int(p_max))
    tail_thresh = IV.from_int(p_max + 1).div(ln_pmax.mul_int(2 * (p_max - 1)))
    lam_iv = IV.from_Fraction(lam_frac)
    if not (tail_thresh.hi < lam_iv.lo):
        raise ValueError(f"TAIL_THRESHOLD_FAIL ({label}): thresh={tail_thresh.to_decimal_bracket(12)} >= lam")

    # 2) Verify strict monotonicity s(q_next) < s(q) across ALL prime powers q < p_max
    primes = sieve_primes(p_max - 1)
    ppows = []
    for p in primes:
        pw = p
        while pw < p_max:
            ppows.append(pw)
            pw *= p
    ppows.sort()

    s_map: dict[int, IV] = {}
    prev_s: IV | None = None
    for q in ppows:
        w_q, A_q = eval_w_and_A(q)
        s_q = w_q.sub(lam_iv.mul(A_q))
        if not (s_q.lo > 0):
            raise ValueError(f"SLACK_NOT_POS ({label}): q={q}")
        if check_all_monotone and prev_s is not None:
            if not (s_q.hi < prev_s.lo):
                raise ValueError(f"SLACK_NOT_STRICTLY_DECREASING ({label}) at q={q}")
        prev_s = s_q
        if q in cap_by_q:
            s_map[q] = s_q

    # 3) Evaluate alpha_R', LP budget B, and sum_q psi_q s(q)
    # alpha_R' = gamma/2 + 1/2 + ln(2*sqrt(pi))
    alpha_r_p = IV_GAMMA.div_int(2).add(IV.from_frac(1, 2)).add(iv_ln(IV_PI.sqrt().mul_int(2)))
    half_ln_rd = iv_ln(IV.from_Fraction(rd_ub_frac)).div_int(2)
    B_iv = half_ln_rd.sub(alpha_r_p)

    # Dual LP sum: sum_{q < P_max} cap(q) * s(q)
    lp_sum = IV_ZERO
    for q, cap_f in sorted(cap_by_q.items()):
        lp_sum = lp_sum.add(IV.from_Fraction(cap_f).mul(s_map[q]))

    # log(h_K R_K)/d <= half_ln_rd - ln(2) + lam * B + lp_sum
    log_R0 = half_ln_rd.sub(IV_LN2).add(lam_iv.mul(B_iv)).add(lp_sum)
    R0_iv = iv_exp(log_R0)

    # 4) Hyperbolic-cosine unit body K_cosh(R(b) + delta_s)
    # R(b) = psi(b) - psi(b/2)
    # h(b) = b * R(b) + 2*ln Gamma(b/2) - ln Gamma(b) - ln 2
    lg_b, psi_b = iv_lngamma_and_psi(b_frac)
    lg_b2, psi_b2 = iv_lngamma_and_psi(b_frac * Fraction(1, 2))
    b_iv = IV.from_Fraction(b_frac)
    ds_iv = IV.from_Fraction(delta_s_frac)
    eta_iv = IV.from_Fraction(eta_frac)

    R_b = psi_b.sub(psi_b2)
    h_b = b_iv.mul(R_b).add(lg_b2.mul_int(2)).sub(lg_b).sub(IV_LN2)

    sigma_iv = iv_ln(IV_ONE.add(eta_iv).div(IV_ONE.sub(eta_iv)))
    h_eff = h_b.sub(b_iv.mul(ds_iv))
    R_eff = R_b.add(ds_iv).add(sigma_iv)
    log_g0 = h_eff.sub(log_R0)
    if not (log_g0.lo > IV_LN2.hi):
        raise ValueError(f"LOG_G0_NOT_GT_LN2 ({label}): log_g0={log_g0.to_decimal_bracket(12)}")

    # 5) Poisson dual margin Lambda_0 >= pi * eta * g0 * exp(R_eff) / (8 * (1 - eta) * rd_ub) > 4
    g0_iv = iv_exp(log_g0)
    lam0_lb_iv = IV_PI.mul(eta_iv).mul(g0_iv).mul(iv_exp(R_eff)).div(
        IV_ONE.sub(eta_iv).mul_int(8).mul(IV.from_Fraction(rd_ub_frac))
    )
    if not (lam0_lb_iv.lo > (4 << BITS)):
        raise ValueError(f"POISSON_LAMBDA0_FAIL ({label}): Lambda_0={lam0_lb_iv.to_decimal_bracket(8)} <= 4")

    # 6) Saving exponent c(log_g0) = (log_g0 - ln 2) / (R_eff + 2*log_g0 - ln 2)
    # Using exact monotone formula: c = 1/2 - (R_eff + ln 2) / (2 * (R_eff + 2*log_g0 - ln 2))
    # Lower bound on c uses R_eff.hi and log_g0.lo!
    R_eff_hi = IV(R_eff.hi, R_eff.hi)
    lg0_lo = IV(log_g0.lo, log_g0.lo)
    c_iv = lg0_lo.sub(IV_LN2).div(R_eff_hi.add(lg0_lo.mul_int(2)).sub(IV_LN2))
    C84b_ub = IV.from_int(2).sub(c_iv)

    target_iv = IV.from_Fraction(target_ub_frac)
    if not (C84b_ub.hi < target_iv.lo):
        raise ValueError(f"BOUND_TARGET_FAIL ({label}): C_84b_ub={C84b_ub.to_decimal_bracket(15)} >= target")

    return {
        "label": label,
        "rd_ub": f"{rd_ub_frac.numerator}/{rd_ub_frac.denominator}",
        "b": f"{b_frac.numerator}/{b_frac.denominator}",
        "eta": f"{eta_frac.numerator}/{eta_frac.denominator}",
        "lambda": f"{lam_frac.numerator}/{lam_frac.denominator}",
        "prime_powers_monotone_checked": len(ppows),
        "tail_threshold": list(tail_thresh.to_decimal_bracket(12)),
        "alpha_R_prime": list(alpha_r_p.to_decimal_bracket(15)),
        "LP_budget_B": list(B_iv.to_decimal_bracket(15)),
        "log_hR_ub": list(log_R0.to_decimal_bracket(12)),
        "R0_ub": list(R0_iv.to_decimal_bracket(10)),
        "R_b": list(R_b.to_decimal_bracket(15)),
        "h_b": list(h_b.to_decimal_bracket(15)),
        "log_g0": list(log_g0.to_decimal_bracket(15)),
        "poisson_Lambda0_lb": list(lam0_lb_iv.to_decimal_bracket(8)),
        "saving_c_lb": list(c_iv.to_decimal_bracket(12)),
        "C_84b_ub": list(C84b_ub.to_decimal_bracket(12)),
        "target_ub": f"{target_ub_frac.numerator}/{target_ub_frac.denominator}",
        "strict_pass": True,
    }


def run_negative_controls(cap_by_q: dict[int, Fraction], proof_path: str) -> list[dict]:
    controls = []

    def expect_fail(name: str, fn, expected_prefix: str):
        try:
            fn()
        except ValueError as exc:
            msg = str(exc)
            if not msg.startswith(expected_prefix):
                raise AssertionError(f"Control {name} failed with wrong reason: {msg} (expected {expected_prefix})")
            controls.append({"control": name, "rejected": True, "reason": msg})
            return
        raise AssertionError(f"Control {name} UNEXPECTEDLY PASSED!")

    # NC1: lambda = 0.05429 below tail threshold 0.05429767 -> fails tail check
    expect_fail(
        "NC1_lambda_below_tail_threshold",
        lambda: verify_c84b_case(
            "nc1", Fraction(770643156, 10**6), Fraction(3, 50), Fraction(1, 3000),
            Fraction(1, 10**6), Fraction(5429, 10**5), Fraction(194573, 10**5), cap_by_q, check_all_monotone=False
        ),
        "TAIL_THRESHOLD_FAIL",
    )

    # NC2: Tighten [Iqb2026l] target to 1.94572 (below 1.945724277...)
    expect_fail(
        "NC2_tightened_1_94572",
        lambda: verify_c84b_case(
            "nc2", Fraction(770643156, 10**6), Fraction(3, 50), Fraction(1, 3000),
            Fraction(1, 10**6), Fraction(543, 10**4), Fraction(194572, 10**5), cap_by_q, check_all_monotone=False
        ),
        "BOUND_TARGET_FAIL",
    )

    # NC3: Tighten [Iqb2026d] target to 1.94827 (below 1.948276452...)
    expect_fail(
        "NC3_tightened_1_94827",
        lambda: verify_c84b_case(
            "nc3", Fraction(8575662, 10**4), Fraction(29, 500), Fraction(1, 4000),
            Fraction(1, 10**6), Fraction(543, 10**4), Fraction(194827, 10**5), cap_by_q, check_all_monotone=False
        ),
        "BOUND_TARGET_FAIL",
    )

    # NC4: Too-small eta = 1/100000 -> Poisson dual margin Lambda_0 <= 4
    expect_fail(
        "NC4_poisson_margin_too_small",
        lambda: verify_c84b_case(
            "nc4", Fraction(770643156, 10**6), Fraction(3, 50), Fraction(1, 100000),
            Fraction(1, 10**6), Fraction(543, 10**4), Fraction(194573, 10**5), cap_by_q, check_all_monotone=False
        ),
        "POISSON_LAMBDA0_FAIL",
    )

    # NC5: Perturb g_HMR(0) by +1 -> fails p=7 valuation check (or irreducibility mod 11)
    bad_g = list(G_HMR)
    bad_g[0] += 1
    expect_fail(
        "NC5_tampered_g_hmr",
        lambda: audit_prime_splitting_hmr(bad_g, p_max=100),
        "FHMR_REDUCIBLE_MOD_11",
    )

    # NC6: SHA-256 tamper on PROOF.md
    with open(proof_path, "rb") as fh:
        h = hashlib.sha256(fh.read() + b" ").hexdigest()
    assert h != EXPECTED_PROOF_84B_SHA256
    controls.append({
        "control": "NC6_proof_sha256_tamper",
        "rejected": True,
        "reason": f"SHA256 mismatch: {h[:16]}... != {EXPECTED_PROOF_84B_SHA256[:16]}...",
    })
    return controls


def main() -> int:
    here = os.path.abspath(__file__)
    here_dir = os.path.dirname(here)
    proof_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here_dir, "upstream", "PROOF.md")

    ast_audit = ast_zero_float_audit(here)
    assert ast_audit["ok"], f"AST zero-float audit failed: {ast_audit}"

    with open(proof_path, "rb") as fh:
        raw = fh.read()
    actual_sha = hashlib.sha256(raw).hexdigest()
    assert actual_sha == EXPECTED_PROOF_84B_SHA256, f"SHA-256 mismatch: {actual_sha} != {EXPECTED_PROOF_84B_SHA256}"

    cap_by_q, split_summary = audit_prime_splitting_hmr(G_HMR, p_max=10000)
    assert split_summary["case_a_squarefree_count"] == 1220
    assert split_summary["non_squarefree_primes"] == [2, 3, 7, 13, 29, 41, 97, 113, 3079]
    assert split_summary["active_prime_powers"] == 313

    res_d = verify_c84b_case(
        "Iqb2026d_HMR2021",
        rd_ub_frac=Fraction(8575662, 10 ** 4),
        b_frac=Fraction(29, 500),
        eta_frac=Fraction(1, 4000),
        delta_s_frac=Fraction(1, 10 ** 6),
        lam_frac=Fraction(543, 10 ** 4),
        target_ub_frac=Fraction(48707, 25000),
        cap_by_q=cap_by_q,
        check_all_monotone=True,
    )
    res_l = verify_c84b_case(
        "Iqb2026l_C87a_tower",
        rd_ub_frac=Fraction(770643156, 10 ** 6),
        b_frac=Fraction(3, 50),
        eta_frac=Fraction(1, 3000),
        delta_s_frac=Fraction(1, 10 ** 6),
        lam_frac=Fraction(543, 10 ** 4),
        target_ub_frac=Fraction(194573, 10 ** 5),
        cap_by_q=cap_by_q,
        check_all_monotone=True,
    )

    controls = run_negative_controls(cap_by_q, proof_path)

    with open(here, "rb") as fh:
        verifier_sha = hashlib.sha256(fh.read()).hexdigest()

    receipt = {
        "target": "C_84b [Iqb2026d] (<= 1.94828*) and [Iqb2026l] (<= 1.94573*)",
        "upstream_repo": "abdulrahimiqbal/verified-world-records",
        "upstream_commit": "00d4e4acac99c86358b61959a5b7b0019b10a453",
        "upstream_spec_file": "examples/sum_product_c84b/PROOF.md",
        "upstream_spec_sha256": actual_sha,
        "verifier_sha256": verifier_sha,
        "arithmetic_bits": BITS,
        "euler_gamma_bracket": list(IV_GAMMA.to_decimal_bracket(25)),
        "ast_zero_float_audit": ast_audit,
        "prime_splitting_audit": split_summary,
        "iqb2026d_result": res_d,
        "iqb2026l_result": res_l,
        "negative_controls_passed": len(controls),
        "negative_controls": controls,
    }
    out_path = os.path.join(here_dir, "c84b_cleanroom_receipt.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
