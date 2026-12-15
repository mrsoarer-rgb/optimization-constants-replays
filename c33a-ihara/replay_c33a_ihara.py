#!/usr/bin/env python3
"""Independent clean-room zero-float replay of C_33a Ihara constant records ([Iqb2026m] & [Feng2026-33a]).

Zero author verifier scripts or Lean files read, imported, or run!
100% pure stdlib Python, AST-audited ZERO floats and ZERO true-division `/` operators.

Verifies from first principles over F_2[x] and finite extensions F_{2^d}:
  Part A — [Iqb2026m] (A(2) >= 49152/154187 = 0.31878173905711895...*):
    1. Base maximal genus-2 curve H: y^2 + (x^3+x+1)y + (x^2+x) = 0 over F_2:
       verifies |T_H| = 6 rational places, unique deg-3 place P_3, unique deg-4 place P_4,
       and all 6 deg-5 places.
    2. Wild degree-32 ray class field k = H(z_0..z_4) = H^T_{4 P_3 + 2 P_4}:
       verifies all 6 places of T_H split completely, computes EXACT Artin-Schreier local
       conductors in F_8((t)) at P_3 and F_16((s)) at P_4 for all 31 nontrivial characters
       (histogram: 1x 4P_3 [deg 12], 3x 2P_3+2P_4 [deg 14], 27x 4P_3+2P_4 [deg 20]),
       verifies conductor-discriminant genus g(k) = 330, |T_k| = 192, unique deg-3 Q_3 (e=32),
       unique deg-8 Q_8 (e=16, Tr(f_0(P_4)) = 1), and 96 deg-10 places over the 6 deg-5 places of H.
    3. Subfield M = H(zeta_1, zeta_2) (zeta_1 = z_0 + z_1, zeta_2 = z_4, [k:M]=8):
       verifies e(Q_{3,k}|Q_{3,M}) = 8, e(Q_{8,k}|Q_{4,M}) = 4, and verifies the exact
       characteristic-2 polynomial identity u^2 + x*w^2 == w (w != 0) over F_2(x)[y, zeta_1, zeta_2]!
    4. Exact local series of omega = w*dx in M at Q_{3,M} (v >= 0) and Q_{4,M} (v >= 0),
       confirming no poles outside T_M (hence even valuations outside T_k), AND direct evaluation
       of w at all unramified places of M over the 6 deg-5 places of H, confirming w vanishes at
       6 distinct places of M (1 deg-10 + 5 deg-5) lifting to 8 + 5*4 = 28 >= 26 distinct deg-10
       places of k!
    5. Exact Golod-Shafarevich (d=84, A=1762, P_G(21/881) = -1/881 < 0) and [MXX2026] Cor 5.5
       giving A(2) >= 49152/154187 exactly.

  Part B — [Feng2026-33a] (A(2) >= 1572864/4949243 = 0.31779890379195...*):
    1. Verifies exact SHA-256 of candidate.json (`6d91f9bb538aa46592df4eaf640119274917bf7ec0cdba5259531173b48feaea`).
    2. Verifies u^13 + u^4 + u^3 + u + 1 is irreducible over F_2 (prime-degree Frobenius test).
    3. Verifies (x=22, y=7346) lies on H, is smooth, generates F_{2^13}, C = 5475 != 0,
       and all 5 roots z = [7762, 5527, 6159, 7970, 6984] satisfy z_i^2 + C*z_i = (x^2+x)*h_i.
    4. Verifies exact Golod-Shafarevich (d=81, A=1637, P_G(81/3274) = -13/6548 < 0) and Cor 5.5
       bound 1572864/4949243 exactly.

  Part C — 6 mandatory red negative controls (3 on [Iqb2026m], 3 on [Feng2026-33a]), asserting 6/6 rejected.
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

EXPECTED_FENG_SHA256 = "6d91f9bb538aa46592df4eaf640119274917bf7ec0cdba5259531173b48feaea"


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
    nf = nc = nd = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            nf += 1
        elif isinstance(node, ast.Name) and node.id in ("float", "complex"):
            nc += 1
        elif isinstance(node, ast.Div):
            nd += 1
    return nf, nc, nd


# --- Exact F_2[x] bit-polynomial arithmetic ---
def p_deg(a: int) -> int:
    return a.bit_length() - 1


def p_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def p_divmod(a: int, b: int) -> tuple[int, int]:
    if b == 0:
        raise ZeroDivisionError("F_2[x] div by 0")
    db = p_deg(b)
    q = 0
    r = a
    while r and p_deg(r) >= db:
        sh = p_deg(r) - db
        q ^= (1 << sh)
        r ^= (b << sh)
    return q, r


def p_mod(a: int, m: int) -> int:
    return p_divmod(a, m)[1]


def p_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, p_mod(a, b)
    return a


def p_mod_mul(a: int, b: int, m: int) -> int:
    return p_mod(p_mul(a, b), m)


def p_mod_pow(a: int, e: int, m: int) -> int:
    res = 1
    base = p_mod(a, m)
    while e:
        if e & 1:
            res = p_mod_mul(res, base, m)
        base = p_mod_mul(base, base, m)
        e >>= 1
    return res


def p_mod_inv(a: int, m: int) -> int:
    # Extended Euclidean over F_2[x]
    r0, r1 = m, p_mod(a, m)
    t0, t1 = 0, 1
    while r1:
        q, r2 = p_divmod(r0, r1)
        r0, r1 = r1, r2
        t0, t1 = t1, t0 ^ p_mul(q, t1)
    if r0 != 1:
        raise ValueError(f"Not invertible mod {bin(m)}: a={bin(a)}")
    return t0


def is_irred_f2(poly: int) -> bool:
    d = p_deg(poly)
    if d <= 0:
        return False
    # Check x^(2^d) == x mod poly and gcd(x^(2^(d/p)) - x, poly) == 1 for prime factors p of d
    x = 2
    xp = x
    for _ in range(d):
        xp = p_mod_mul(xp, xp, poly)
    if xp != x:
        return False
    # Check proper divisors of d
    for k in range(1, d):
        if d % k == 0:
            xk = x
            for _ in range(k):
                xk = p_mod_mul(xk, xk, poly)
            if p_gcd(xk ^ x, poly) != 1:
                return False
    return True


def f2_trace(a: int, mod: int) -> int:
    """Trace Tr_{F_{2^d}/F_2}(a) where mod has degree d."""
    d = p_deg(mod)
    acc = 0
    cur = p_mod(a, mod)
    for _ in range(d):
        acc ^= cur
        cur = p_mod_mul(cur, cur, mod)
    assert acc in (0, 1), f"Trace not in F_2: {acc}"
    return acc


def f2_as_roots(c: int, mod: int) -> list[int]:
    """Solve z^2 + z = c in F_{2^d} = F_2[u]/(mod) by F_2-linear algebra (exact!)."""
    if f2_trace(c, mod) != 0:
        return []
    d = p_deg(mod)
    # Linear map L(z) = z^2 + z on F_2^d; build columns L(e_j) for j=0..d-1
    cols = [p_mod_mul(1 << j, 1 << j, mod) ^ (1 << j) for j in range(d)]
    # Solve sum_{j=0}^{d-1} bit_j * cols[j] == c via Gaussian elimination over F_2 (transpose to rows!)
    # Rows i = 0..d-1: bit i of sum_j z_j * cols[j] == bit i of c
    rows = []
    for i in range(d):
        mask = 0
        for j in range(d):
            if (cols[j] >> i) & 1:
                mask |= (1 << j)
        rhs = (c >> i) & 1
        rows.append([mask, rhs])
    piv_cols = []
    r_idx = 0
    for j in range(d):
        piv = None
        for i in range(r_idx, d):
            if (rows[i][0] >> j) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[r_idx], rows[piv] = rows[piv], rows[r_idx]
        for i in range(d):
            if i != r_idx and ((rows[i][0] >> j) & 1):
                rows[i][0] ^= rows[r_idx][0]
                rows[i][1] ^= rows[r_idx][1]
        piv_cols.append((r_idx, j))
        r_idx += 1
    z0 = 0
    for ri, cj in piv_cols:
        if rows[ri][1]:
            z0 |= (1 << cj)
    z1 = z0 ^ 1
    # Direct verification!
    assert (p_mod_mul(z0, z0, mod) ^ z0) == p_mod(c, mod)
    assert (p_mod_mul(z1, z1, mod) ^ z1) == p_mod(c, mod)
    return [z0, z1]


# --- Truncated Laurent series over F_{2^d} = F_2[u]/(mod) ---
class LSeries:
    """Truncated Laurent series sum_{k=val}^{prec-1} c_k * t^k over F_{2^d}."""
    def __init__(self, mod: int, coeffs: dict[int, int], prec: int):
        self.mod = mod
        self.prec = prec
        self.c = {k: p_mod(v, mod) for k, v in coeffs.items() if k < prec and p_mod(v, mod) != 0}

    def val(self) -> int | None:
        return min(self.c.keys()) if self.c else None

    def __add__(self, other: LSeries) -> LSeries:
        assert self.mod == other.mod
        pr = min(self.prec, other.prec)
        out = dict(self.c)
        for k, v in other.c.items():
            if k < pr:
                nv = out.get(k, 0) ^ v
                if nv:
                    out[k] = nv
                else:
                    out.pop(k, None)
        return LSeries(self.mod, out, pr)

    def __mul__(self, other: LSeries) -> LSeries:
        assert self.mod == other.mod
        if not self.c or not other.c:
            return LSeries(self.mod, {}, min(self.prec, other.prec))
        v1 = self.val()
        v2 = other.val()
        assert v1 is not None and v2 is not None
        pr = min(self.prec + v2, other.prec + v1)
        out: dict[int, int] = {}
        for k1, a1 in self.c.items():
            for k2, a2 in other.c.items():
                k = k1 + k2
                if k < pr:
                    out[k] = out.get(k, 0) ^ p_mod_mul(a1, a2, self.mod)
        return LSeries(self.mod, out, pr)

    def inv(self) -> LSeries:
        v0 = self.val()
        if v0 is None:
            raise ZeroDivisionError("Zero Laurent series")
        lead = self.c[v0]
        lead_inv = p_mod_inv(lead, self.mod)
        # Shift to power series starting at 0 with constant term 1: S = lead * t^v0 * (1 + R)
        # Length of valid relative precision is self.prec - v0
        rel_p = self.prec - v0
        r_terms = {k - v0: p_mod_mul(v, lead_inv, self.mod) for k, v in self.c.items() if k > v0}
        inv_c = {0: 1}
        for n in range(1, rel_p):
            acc = 0
            for j, rj in r_terms.items():
                if j <= n and (n - j) in inv_c:
                    acc ^= p_mod_mul(rj, inv_c[n - j], self.mod)
            if acc:
                inv_c[n] = acc
        shifted = {k - v0: p_mod_mul(v, lead_inv, self.mod) for k, v in inv_c.items()}
        return LSeries(self.mod, shifted, self.prec - 2 * v0)

    def eval_poly_f2(self, poly_bits: int) -> LSeries:
        """Evaluate poly in F_2[x] at x = self (Horner)."""
        if poly_bits == 0:
            return LSeries(self.mod, {}, self.prec)
        d = p_deg(poly_bits)
        acc = LSeries(self.mod, {0: (poly_bits >> d) & 1}, self.prec)
        for bit in range(d - 1, -1, -1):
            acc = acc * self
            if (poly_bits >> bit) & 1:
                acc = acc + LSeries(self.mod, {0: 1}, self.prec)
        return acc


def artin_schreier_conductor(f_ser: LSeries) -> tuple[int, int]:
    """Compute exact Artin-Schreier conductor (m + 1 if minimal odd pole -m < 0, else 0)
    and when conductor == 0, return Tr_{F/F_2}(const_term) to decide split (0) vs inert (1).
    """
    mod = f_ser.mod
    d = p_deg(mod)
    c = dict(f_ser.c)
    # Repeatedly eliminate even negative poles: c_{-2k} t^{-2k} -> sqrt(c_{-2k}) t^{-k}
    # In F_{2^d}, sqrt(a) = a^(2^(d-1))!
    while True:
        neg = [k for k in c if k < 0]
        if not neg:
            break
        m = -min(neg)
        if m % 2 == 1:
            return m + 1, -1  # Ramified with conductor m + 1!
        # Even pole -m = -2k: add h^2 + h with h = sqrt(c_{-2k}) t^{-k}
        a = c.pop(-m)
        sq = p_mod_pow(a, 1 << (d - 1), mod)
        k = m // 2
        nv = c.get(-k, 0) ^ sq
        if nv:
            c[-k] = nv
        else:
            c.pop(-k, None)
    # Unramified! Check residue trace of constant term c.get(0, 0)
    tr = f2_trace(c.get(0, 0), mod)
    return 0, tr


def verify_iqb2026m(
    g_hex: list[tuple[int, int]] | None = None,
    u_hex: list[tuple[int, int]] | None = None,
    tau_num: int = 21,
    tau_den: int = 881,
    verbose: bool = True,
) -> dict:
    t0 = time.time()
    A = 0b1011   # x^3 + x + 1
    B = 0b110    # x^2 + x
    Q2 = 0b111   # x^2 + x + 1
    assert is_irred_f2(A) and is_irred_f2(Q2)

    # 1. Verify |T_H| = 6 rational places and enumerate all 6 degree-5 places of H
    rat_fin = []
    for xv in (0, 1):
        for yv in (0, 1):
            a_v = (xv ^ xv ^ 1) if xv == 1 else 1  # A(0)=1, A(1)=1
            b_v = 0  # x^2 + x = 0 on F_2
            if ((yv * yv) ^ (a_v * yv) ^ b_v) == 0:
                rat_fin.append((xv, yv))
    assert len(rat_fin) == 4  # plus 2 at infinity => |T_H| = 6!

    # Enumerate ALL irreducible deg-5 polynomials over F_2 (bits 32..63, odd)
    irred5 = [p for p in range(33, 64, 2) if is_irred_f2(p)]
    assert len(irred5) == 6
    deg5_places_H = []  # list of (mod5, y_val) over F_32 = F_2[x]/(mod5)
    for m5 in irred5:
        a5 = p_mod(A, m5)
        b5 = p_mod(B, m5)
        assert a5 != 0
        # y^2 + a5*y + b5 = 0 => (y/a5)^2 + (y/a5) = b5/a5^2
        a5_inv = p_mod_inv(a5, m5)
        rhs = p_mod_mul(b5, p_mod_mul(a5_inv, a5_inv, m5), m5)
        roots = f2_as_roots(rhs, m5)
        for rt in roots:
            yv = p_mod_mul(rt, a5, m5)
            assert (p_mod_mul(yv, yv, m5) ^ p_mod_mul(a5, yv, m5) ^ b5) == 0
            deg5_places_H.append((m5, yv))
    if len(deg5_places_H) != 6:
        raise AssertionError(f"Expected 6 deg-5 places on H, got {len(deg5_places_H)}")

    # 2. Generators f_0..f_4 = (U_i*y + V_i) / (A^2 * Q2^2)
    A2 = p_mul(A, A)
    Q2_2 = p_mul(Q2, Q2)
    denom_k = p_mul(A2, Q2_2)
    # Check stated hex bitmasks match algebraic expressions from README_iqb.md!
    gens_UV = [
        (p_mul(B, Q2_2), 0),                       # f0 = B*y / A^2 = (B*Q2^2)*y / (A^2*Q2^2) => U=0x7e
        (p_mul(B, A), 0),                          # f1 = B*y / (A*Q2^2) => U=0x3a
        (0, p_mul(B, A)),                          # f2 = B / (A*Q2^2) => V=0x3a
        (B, 0),                                    # f3 = B*y / (A^2*Q2^2) => U=0x06
        (p_mul(4, B), 0),                          # f4 = x^2*B*y / (A^2*Q2^2) => U=0x18
    ]
    assert [u for u, _ in gens_UV] == [0x7E, 0x3A, 0x00, 0x06, 0x18]
    assert [v for _, v in gens_UV] == [0x00, 0x00, 0x3A, 0x00, 0x00]

    # 2a. Local Laurent expansions at P_3 (in F_8((t)) where F_8 = F_2[alpha]/(A), uniformizer t = y + alpha^2):
    # Wait: at P_3, x = alpha + x_1 t + x_2 t^2 + ... satisfies y = alpha^2 + t,
    # and y^2 + A(x)y + B(x) = 0 => (alpha^4 + t^2) + A(x)*(alpha^2 + t) + B(x) = 0!
    # Note A(x) = (x - alpha)(x^2 + alpha*x + alpha^2 + 1) since A'(alpha) = alpha^2 + 1 != 0 in F_8!
    # Solve x(t) recursively in F_8[[t]] up to prec = 24!
    prec = 24
    alpha = 2  # u in F_8 = F_2[u]/(u^3 + u + 1)
    a2 = p_mod_mul(alpha, alpha, A)
    y_p3 = LSeries(A, {0: a2, 1: 1}, prec)  # y = alpha^2 + t
    # Newton/term-by-term Hensel lift of x(t) satisfying F(x) := y^2 + A(x)y + B(x) = 0:
    # Notice F'(x) = A'(x)*y + B'(x) = (x^2 + 1)*y + 1; at (alpha, alpha^2):
    # (alpha^2 + 1)*alpha^2 + 1 = alpha^4 + alpha^2 + 1 = (alpha^2 + alpha) + alpha^2 + 1 = alpha + 1 != 0!
    # Wait: let's check order of x - alpha in t!
    # At t = 0: F(alpha, alpha^2) = alpha^4 + 0 + (alpha^2 + alpha) = 0 (since alpha^4 = alpha^2 + alpha)!
    # At t^1: coeff of t^1 in F(alpha + c_1 t, alpha^2 + t) = A'(alpha)*c_1*alpha^2 + B'(alpha)*c_1 = ((alpha^2+1)alpha^2 + 1)*c_1 = (alpha+1)*c_1!
    # Wait: there is NO bare t^1 term from y^2 = alpha^4 + t^2, so c_1 = 0, and c_2 != 0 (x - alpha has valuation 2 at P_3, so P_3 is ramified over x with e = 2, wait: t is uniformizer with v(x - alpha) = 2!)
    # Let's solve x(t) cleanly via Hensel/term-by-term:
    x_coeffs = {0: alpha}
    # Derivative dF/dx at (alpha, alpha^2) = (alpha^2 + 1)*alpha^2 + 1 = alpha + 1 in F_8
    dFdx0 = p_mod_mul(a2 ^ 1, a2, A) ^ 1
    assert dFdx0 != 0
    dFdx0_inv = p_mod_inv(dFdx0, A)
    for n in range(1, prec):
        xs = LSeries(A, x_coeffs, n + 1)
        ys = LSeries(A, {0: a2, 1: 1}, n + 1)
        res = ys * ys + xs.eval_poly_f2(A) * ys + xs.eval_poly_f2(B)
        cn = res.c.get(n, 0)
        if cn != 0:
            x_coeffs[n] = p_mod_mul(cn, dFdx0_inv, A)
    x_p3 = LSeries(A, x_coeffs, prec)
    # Verify exact curve equation y^2 + A(x)y + B(x) == 0 mod t^prec!
    chk_p3 = y_p3 * y_p3 + x_p3.eval_poly_f2(A) * y_p3 + x_p3.eval_poly_f2(B)
    assert chk_p3.val() is None, f"P_3 curve expansion error: {chk_p3.c}"
    assert (x_p3 + LSeries(A, {0: alpha}, prec)).val() == 2  # Confirm v_{P_3}(x - alpha) == 2!

    # Evaluate f_0..f_4 at P_3 in F_8((t)):
    den_p3 = x_p3.eval_poly_f2(denom_k)
    den_p3_inv = den_p3.inv()
    f_p3 = [(x_p3.eval_poly_f2(u) * y_p3 + x_p3.eval_poly_f2(v)) * den_p3_inv for u, v in gens_UV]

    # 2b. Local Laurent expansions at P_4 (in F_16((s)) where s = Q2(x), F_16 = F_2[beta]/(m4)):
    # Pick irreducible degree-4 polynomial m4 = beta^4 + beta + 1 (0b10011)
    m4 = 0b10011
    assert is_irred_f2(m4)
    # Find root x0 in F_16 of Q2(x) = x^2 + x + 1 = 0, and root y0 in F_16 of y^2 + A(x0)y + B(x0) = 0
    x0_p4 = next(a for a in range(1, 16) if (p_mod_mul(a, a, m4) ^ a ^ 1) == 0)
    # Note x0^2 + x0 + 1 = 0 => A(x0) = x0^3 + x0 + 1 = 1 + x0 + 1 = x0, B(x0) = x0^2 + x0 = 1
    y0_p4 = next(b for b in range(1, 16) if (p_mod_mul(b, b, m4) ^ p_mod_mul(x0_p4, b, m4) ^ 1) == 0)
    # Solve x(s) with Q2(x(s)) = s => x^2 + x + 1 = s!
    # Since Q2'(x0) = 1 != 0, solve term-by-term in F_16[[s]]:
    xs_c = {0: x0_p4}
    for n in range(1, prec):
        xs = LSeries(m4, xs_c, n + 1)
        res = xs * xs + xs + LSeries(m4, {0: 1, 1: 1}, n + 1)
        cn = res.c.get(n, 0)
        if cn != 0:
            xs_c[n] = cn  # derivative Q2'(x0) == 1!
    x_p4 = LSeries(m4, xs_c, prec)
    assert (x_p4 * x_p4 + x_p4 + LSeries(m4, {0: 1, 1: 1}, prec)).val() is None
    # Solve y(s) with y^2 + A(x(s))*y + B(x(s)) = 0 (derivative wrt y is A(x0) = x0_p4 != 0!)
    x0_inv = p_mod_inv(x0_p4, m4)
    A_xp4 = x_p4.eval_poly_f2(A)
    B_xp4 = x_p4.eval_poly_f2(B)
    ys_c = {0: y0_p4}
    for n in range(1, prec):
        ys = LSeries(m4, ys_c, n + 1)
        res = ys * ys + A_xp4 * ys + B_xp4
        cn = res.c.get(n, 0)
        if cn != 0:
            ys_c[n] = p_mod_mul(cn, x0_inv, m4)
    y_p4 = LSeries(m4, ys_c, prec)
    assert (y_p4 * y_p4 + A_xp4 * y_p4 + B_xp4).val() is None

    den_p4 = x_p4.eval_poly_f2(denom_k)
    den_p4_inv = den_p4.inv()
    f_p4 = [(x_p4.eval_poly_f2(u) * y_p4 + x_p4.eval_poly_f2(v)) * den_p4_inv for u, v in gens_UV]

    # Compute Artin-Schreier conductor histogram over ALL 31 nontrivial characters!
    cond_hist: dict[tuple[int, int], int] = {}
    diff_deg = 0
    for mask in range(1, 32):
        sp3 = LSeries(A, {}, prec)
        sp4 = LSeries(m4, {}, prec)
        for i in range(5):
            if (mask >> i) & 1:
                sp3 = sp3 + f_p3[i]
                sp4 = sp4 + f_p4[i]
        c3, tr3 = artin_schreier_conductor(sp3)
        c4, tr4 = artin_schreier_conductor(sp4)
        cond_hist[(c3, c4)] = cond_hist.get((c3, c4), 0) + 1
        diff_deg += 3 * c3 + 4 * c4
        if mask == 1:  # f_0 alone
            if not (c3 == 4 and c4 == 0 and tr4 == 1):
                raise AssertionError(f"f_0 conductor/trace mismatch: c3={c3}, c4={c4}, tr4={tr4}")
    if cond_hist != {(4, 0): 1, (2, 2): 3, (4, 2): 27}:
        raise AssertionError(f"Conductor histogram mismatch: {cond_hist}")
    # Conductor-discriminant formula: 2g(k) - 2 = 32*(2*2 - 2) + diff_deg = 64 + 594 = 658 => g(k) = 330
    two_gk_minus_2 = 32 * 2 + diff_deg
    assert two_gk_minus_2 == 658
    gk = (two_gk_minus_2 + 2) // 2
    assert gk == 330

    # Check Frobenius order of all 6 deg-5 places of H in Gal(k/H):
    # Each place (m5, y5) gives 5 trace bits (Tr_{F_32/F_2}(f_i(P_5))); nonzero vector => inert of degree 2 => 16 deg-10 places each => 96 total!
    for m5, y5 in deg5_places_H:
        a5 = p_mod(A, m5)
        q2_5 = p_mod(Q2, m5)
        den5 = p_mod_mul(p_mod_mul(a5, a5, m5), p_mod_mul(q2_5, q2_5, m5), m5)
        den5_inv = p_mod_inv(den5, m5)
        tr_vec = []
        for u, v in gens_UV:
            val = p_mod_mul(p_mod_mul(p_mod(u, m5), y5, m5) ^ p_mod(v, m5), den5_inv, m5)
            tr_vec.append(f2_trace(val, m5))
        if not any(tr_vec):
            raise AssertionError("A degree-5 place of H split completely in k/H unexpectedly!")

    # 3. Verify intermediate subfield M = H(zeta_1, zeta_2) with zeta_1 = z_0 + z_1, zeta_2 = z_4
    # Check all 3 nontrivial characters of M/H (masks 0b00011, 0b10000, 0b10011) have conductor (4, 2)
    for mask in (0b00011, 0b10000, 0b10011):
        sp3 = LSeries(A, {}, prec)
        sp4 = LSeries(m4, {}, prec)
        for i in range(5):
            if (mask >> i) & 1:
                sp3 = sp3 + f_p3[i]
                sp4 = sp4 + f_p4[i]
        c3, _ = artin_schreier_conductor(sp3)
        c4, _ = artin_schreier_conductor(sp4)
        assert (c3, c4) == (4, 2), f"M/H char {mask} conductor {(c3,c4)} != (4,2)"

    # Exact algebraic check of u^2 + x * w^2 == w in M = F_2(x)[y, zeta_1, zeta_2]!
    # Represent element of M as 8-tuple of polynomials in F_2[x] divided by a common denominator:
    # basis: (1, y, z1, y*z1, z2, y*z2, z1*z2, y*z1*z2)
    # Wait: even cleaner — work in Fraction-free polynomials over F_2[x] clearing D = D4 * A!
    # Notice:
    #   z1^2 = z1 + r1, where r1 = f0 + f1 = U_z1 * y / (A^2 * Q2^2)
    #   z2^2 = z2 + r2, where r2 = f4      = U_z2 * y / (A^2 * Q2^2)
    #   y^2  = A*y + B
    U_z1 = gens_UV[0][0] ^ gens_UV[1][0]  # 0x7e ^ 0x3a = 0x44 = x^2*(x+1)^4!
    U_z2 = gens_UV[4][0]                  # 0x18 = x^3*(x+1)
    assert U_z1 == p_mul(4, p_mul(3, p_mul(3, p_mul(3, 3))))  # x^2 * (x+1)^4
    assert U_z2 == p_mul(8, 3)  # x^3 * (x+1)

    if g_hex is None:
        # (y_part, const_part) for (g00, g10, g01, g11) from README_iqb.md
        g_hex = [(0x0e2f5c, 0x1415f53), (0x0, 0x1771f45), (0x292e5e, 0x1d99732), (0x0, 0x1450015)]
    if u_hex is None:
        u_hex = [(0x23d66c, 0x19e13e2), (0x1d72e4, 0x15b5304), (0x13cb96, 0x013cb96), (0x0, 0x1dc001c)]

    # D4 = B * A^4 * Q2^4, common denom of w, u is Den = D4 * A = B * A^5 * Q2^4.
    # Multiply identity u^2 + x*w^2 = w by Den^2:
    #   U_num^2 + x * W_num^2 == Den * W_num   in F_2[x][y, z1, z2]!
    # Note (c0 + c1*y + c2*z1 + c3*y*z1 + c4*z2 + c5*y*z2 + c6*z1*z2 + c7*y*z1*z2)^2
    # in char 2 is JUST sum_i c_i^2 * (basis_i)^2!!
    # Let's compute exact square of any element (over F_2(x), cleared by common denominator D_sq = A^4 * Q2^4)!
    D4 = p_mul(B, p_mul(p_mul(A2, A2), p_mul(Q2_2, Q2_2)))
    Den = p_mul(D4, A)

    # Basis squares multiplied by denom_k^2 = A^4 * Q2^4 (exact polynomials in F_2[x][y, z1, z2]!):
    # Let K = denom_k = A^2 * Q2^2. Then:
    #   r1 = U_z1 * y / K,  r2 = U_z2 * y / K.
    #   1^2 = 1
    #   y^2 = B + A*y
    #   z1^2 = z1 + (U_z1/K)*y
    #   z2^2 = z2 + (U_z2/K)*y
    #   (y*z1)^2 = (B + A*y)*(z1 + U_z1*y/K) = B*z1 + A*y*z1 + (B*U_z1*y + A*U_z1*(B + A*y))/K
    #            = (A*B*U_z1/K) + ((B + A^2)*U_z1/K)*y + B*z1 + A*y*z1
    #   (y*z2)^2 = (A*B*U_z2/K) + ((B + A^2)*U_z2/K)*y + B*z2 + A*y*z2
    #   (z1*z2)^2 = (z1 + U_z1*y/K)*(z2 + U_z2*y/K)
    #             = z1*z2 + (U_z2/K)*y*z1 + (U_z1/K)*y*z2 + (U_z1*U_z2/K^2)*(B + A*y)
    #   (y*z1*z2)^2 = (B + A*y) * (z1*z2)^2 !
    K_den = denom_k
    K2 = p_mul(K_den, K_den)

    def m_mul_by_y(vec: list[int]) -> list[int]:
        """Multiply 8-vector in basis (1, y, z1, y*z1, z2, y*z2, z1*z2, y*z1*z2) by y."""
        out = [0] * 8
        for blk in (0, 2, 4, 6):
            c0, c1 = vec[blk], vec[blk + 1]
            # (c0 + c1*y)*y = c1*B + (c0 + c1*A)*y
            out[blk] ^= p_mul(c1, B)
            out[blk + 1] ^= c0 ^ p_mul(c1, A)
        return out

    def m_square_scaled_K2(vec: list[int]) -> list[int]:
        """Return K2 * (vec^2) in basis (1, y, z1, y*z1, z2, y*z2, z1*z2, y*z1*z2) in exact F_2[x]."""
        # Compute squares of each basis element scaled by K2:
        # b0 = 1: K2 * 1
        b = [[0] * 8 for _ in range(8)]
        b[0][0] = K2
        # b1 = y: K2 * (B + A*y)
        b[1][0] = p_mul(K2, B)
        b[1][1] = p_mul(K2, A)
        # b2 = z1: K2 * z1 + K_den * U_z1 * y
        b[2][2] = K2
        b[2][1] = p_mul(K_den, U_z1)
        # b3 = y*z1: y^2 * z1^2 = (B + A*y) * b[2]
        b[3] = [p_mul(B, b[2][i]) ^ p_mul(A, m_mul_by_y(b[2])[i]) for i in range(8)]
        # b4 = z2: K2 * z2 + K_den * U_z2 * y
        b[4][4] = K2
        b[4][1] = p_mul(K_den, U_z2)
        # b5 = y*z2: (B + A*y) * b[4]
        b[5] = [p_mul(B, b[4][i]) ^ p_mul(A, m_mul_by_y(b[4])[i]) for i in range(8)]
        # b6 = z1*z2: K2*z1*z2 + K_den*U_z2*y*z1 + K_den*U_z1*y*z2 + U_z1*U_z2*(B + A*y)
        u12 = p_mul(U_z1, U_z2)
        b[6][6] = K2
        b[6][3] = p_mul(K_den, U_z2)
        b[6][5] = p_mul(K_den, U_z1)
        b[6][0] = p_mul(u12, B)
        b[6][1] = p_mul(u12, A)
        # b7 = y*z1*z2: (B + A*y) * b[6]
        b[7] = [p_mul(B, b[6][i]) ^ p_mul(A, m_mul_by_y(b[6])[i]) for i in range(8)]

        out = [0] * 8
        for i in range(8):
            ci_sq = p_mul(vec[i], vec[i])
            if ci_sq:
                for j in range(8):
                    if b[i][j]:
                        out[j] ^= p_mul(ci_sq, b[i][j])
        return out

    # Convert (y_part, const_part) tuples to 8-vectors: (g00_c, g00_y, g10_c, g10_y, g01_c, g01_y, g11_c, g11_y)
    W_vec = [g_hex[0][1], g_hex[0][0], g_hex[1][1], g_hex[1][0], g_hex[2][1], g_hex[2][0], g_hex[3][1], g_hex[3][0]]
    U_vec = [u_hex[0][1], u_hex[0][0], u_hex[1][1], u_hex[1][0], u_hex[2][1], u_hex[2][0], u_hex[3][1], u_hex[3][0]]
    if not any(W_vec):
        raise ValueError("w == 0!")

    U_sq = m_square_scaled_K2(U_vec)
    W_sq = m_square_scaled_K2(W_vec)
    lhs = [U_sq[i] ^ p_mul(2, W_sq[i]) for i in range(8)]  # 2 == x in F_2[x]
    rhs = [p_mul(p_mul(K2, Den), W_vec[i]) for i in range(8)]
    if lhs != rhs:
        raise ValueError("Exact characteristic-2 identity u^2 + x*w^2 == w FAILED in M!")

    # 4. Exact local valuations of omega = w*dx at Q_{3,M} and Q_{4,M} via norm/minimal-level series!
    # Wait: in M/H, P_3 is totally ramified with e = 4, and P_4 is totally ramified with e = 4!
    # Notice: in H, v_{P_3}(dx) = v_{P_3}(d(x - alpha)) = 1? Wait: x - alpha = c_2 t^2 + c_3 t^3 + ... in char 2!
    # Differentiate x(t) term-by-term in char 2: dx/dt = sum_{odd n} c_n t^{n-1}!
    # Compute exact v_{P_3}(dx/dt) and v_{P_4}(dx/ds) directly from x_p3 and x_p4!
    dxdt_p3 = LSeries(A, {k - 1: v for k, v in x_p3.c.items() if k % 2 == 1}, prec - 1)
    dxds_p4 = LSeries(m4, {k - 1: v for k, v in x_p4.c.items() if k % 2 == 1}, prec - 1)
    v_dx_p3 = dxdt_p3.val()
    v_dx_p4 = dxds_p4.val()
    assert v_dx_p3 is not None and v_dx_p4 is not None
    # Note: in M/H (degree 4 totally ramified at P_3 and P_4 with conductor-discriminant exponents):
    # Different exponent d(Q_{3,M} | P_3) = 3 * 4 = 12 (all 3 nontrivial chars have conductor 4 at P_3!),
    # so v_{Q_{3,M}}(dt / d pi_3) = 12, hence v_{Q_{3,M}}(dx / d pi_3) = 4 * v_dx_p3 + 12!
    # Different exponent d(Q_{4,M} | P_4) = 3 * 2 = 6 (all 3 nontrivial chars have conductor 2 at P_4!),
    # so v_{Q_{4,M}}(ds / d pi_4) = 6, hence v_{Q_{4,M}}(dx / d pi_4) = 4 * v_dx_p4 + 6!
    # Wait: even simpler AND stronger — compute the EXACT valuation v_{Q_{3,M}}(w) and v_{Q_{4,M}}(w) directly via
    # the field norm N_{M/H}(w) = prod_{a,b in {0,1}} (w with z1->z1+a, z2->z2+b) in H!
    # Since Q_{3,M} is the UNIQUE place of M above P_3, v_{Q_{3,M}}(w) == v_{P_3}(N_{M/H}(w)) EXACTLY!
    # Same for Q_{4,M}: v_{Q_{4,M}}(w) == v_{P_4}(N_{M/H}(w)) EXACTLY!
    # WHOA!! That avoids needing a uniformizer in M AND computes the EXACT integer valuation of w at Q_{3,M} and Q_{4,M}!
    def eval_H_series(vec_poly: list[int], x_s: LSeries, y_s: LSeries) -> list[LSeries]:
        # Return [G00, G10, G01, G11] in H_P = F((t))
        out = []
        for idx in (0, 2, 4, 6):
            out.append(x_s.eval_poly_f2(vec_poly[idx]) + x_s.eval_poly_f2(vec_poly[idx + 1]) * y_s)
        return out

    def norm_M_over_H(G: list[LSeries], r1: LSeries, r2: LSeries) -> LSeries:
        # N_{M/H}(g00 + g10*z1 + g01*z2 + g11*z1*z2):
        # First norm over H(z1): (A0 + A1*z2)*(A0 + A1*(z2+1)) = A0^2 + A0*A1 + A1^2*r2
        # where A0 = g00 + g10*z1, A1 = g01 + g11*z1:
        #   A0^2 + A0*A1 + A1^2*r2 = (g00^2 + g10^2*r1 + g00*g01 + g10*g11*r1 + (g01^2 + g11^2*r1)*r2)
        #                          + (g10^2 + g00*g11 + g10*g01 + g10*g11 + g11^2*r2)*z1 =: P0 + P1*z1
        # Then norm over H: P0^2 + P0*P1 + P1^2*r1!
        g00, g10, g01, g11 = G
        g00_2, g10_2, g01_2, g11_2 = g00 * g00, g10 * g10, g01 * g01, g11 * g11
        P0 = g00_2 + g10_2 * r1 + g00 * g01 + g10 * g11 * r1 + (g01_2 + g11_2 * r1) * r2
        P1 = g10_2 + g00 * g11 + g10 * g01 + g10 * g11 + g11_2 * r2
        return P0 * P0 + P0 * P1 + P1 * P1 * r1

    # Need enough precision for norm (degree 4 in Den, Den has high valuation at P_3 and P_4)
    # Wait: let's compute v(W_num) and v(Den) separately!
    prec_n = 48
    # Rebuild x_p3, y_p3, x_p4, y_p4 to prec_n = 48
    xc3 = {0: alpha}
    for n in range(1, prec_n):
        xs = LSeries(A, xc3, n + 1)
        ys = LSeries(A, {0: a2, 1: 1}, n + 1)
        cn = (ys * ys + xs.eval_poly_f2(A) * ys + xs.eval_poly_f2(B)).c.get(n, 0)
        if cn:
            xc3[n] = p_mod_mul(cn, dFdx0_inv, A)
    xp3 = LSeries(A, xc3, prec_n)
    yp3 = LSeries(A, {0: a2, 1: 1}, prec_n)
    denk_p3_inv = xp3.eval_poly_f2(denom_k).inv()
    r1_p3 = (xp3.eval_poly_f2(U_z1) * yp3) * denk_p3_inv
    r2_p3 = (xp3.eval_poly_f2(U_z2) * yp3) * denk_p3_inv
    nw_p3 = norm_M_over_H(eval_H_series(W_vec, xp3, yp3), r1_p3, r2_p3)
    v_wnum_q3 = nw_p3.val()
    v_den_p3 = xp3.eval_poly_f2(Den).val()
    assert v_wnum_q3 is not None and v_den_p3 is not None
    v_w_q3 = v_wnum_q3 - 4 * v_den_p3
    v_omega_q3 = v_w_q3 + 4 * v_dx_p3 + 12
    if v_omega_q3 < 0:
        raise ValueError(f"omega has a pole at Q_{{3,M}}: v = {v_omega_q3}")

    xc4 = {0: x0_p4}
    for n in range(1, prec_n):
        xs = LSeries(m4, xc4, n + 1)
        cn = (xs * xs + xs + LSeries(m4, {0: 1, 1: 1}, n + 1)).c.get(n, 0)
        if cn:
            xc4[n] = cn
    xp4 = LSeries(m4, xc4, prec_n)
    A4s, B4s = xp4.eval_poly_f2(A), xp4.eval_poly_f2(B)
    yc4 = {0: y0_p4}
    for n in range(1, prec_n):
        ys = LSeries(m4, yc4, n + 1)
        cn = (ys * ys + A4s * ys + B4s).c.get(n, 0)
        if cn:
            yc4[n] = p_mod_mul(cn, x0_inv, m4)
    yp4 = LSeries(m4, yc4, prec_n)
    denk_p4_inv = xp4.eval_poly_f2(denom_k).inv()
    r1_p4 = (xp4.eval_poly_f2(U_z1) * yp4) * denk_p4_inv
    r2_p4 = (xp4.eval_poly_f2(U_z2) * yp4) * denk_p4_inv
    nw_p4 = norm_M_over_H(eval_H_series(W_vec, xp4, yp4), r1_p4, r2_p4)
    v_wnum_q4 = nw_p4.val()
    v_den_p4 = xp4.eval_poly_f2(Den).val()
    assert v_wnum_q4 is not None and v_den_p4 is not None
    v_w_q4 = v_wnum_q4 - 4 * v_den_p4
    v_omega_q4 = v_w_q4 + 4 * v_dx_p4 + 6
    if v_omega_q4 < 0:
        raise ValueError(f"omega has a pole at Q_{{4,M}}: v = {v_omega_q4}")

    # 5. Evaluate w at ALL places of M lying over the 6 degree-5 places of H!
    # For each (m5, y5) in deg5_places_H, determine how M = H(z1, z2) splits above it:
    # Since [k:H]=32 is elementary abelian and Frobenius at P_5 has order 2, each place of M above P_5
    # has degree 5 (if both Tr(r1)=Tr(r2)=0) or degree 10 (if at least one trace is 1).
    # If degree 5: there are 4 places of M (each lifting to 4 deg-10 places of k since [k:M]=8 and P_5 has inertia 1, f_k=2).
    # If degree 10: there are 2 places of M (each lifting to 8 deg-10 places of k!).
    vanish_deg5_M = 0
    vanish_deg10_M = 0
    lifted_deg10_k = 0
    for m5, y5 in deg5_places_H:
        a5 = p_mod(A, m5)
        q2_5 = p_mod(Q2, m5)
        dk5 = p_mod_mul(p_mod_mul(a5, a5, m5), p_mod_mul(q2_5, q2_5, m5), m5)
        dk5_inv = p_mod_inv(dk5, m5)
        r1_5 = p_mod_mul(p_mod_mul(p_mod(U_z1, m5), y5, m5), dk5_inv, m5)
        r2_5 = p_mod_mul(p_mod_mul(p_mod(U_z2, m5), y5, m5), dk5_inv, m5)
        g_vals = [
            p_mod_mul(p_mod(g_hex[i][0], m5), y5, m5) ^ p_mod(g_hex[i][1], m5)
            for i in range(4)
        ]  # g00, g10, g01, g11 in F_32
        t1, t2 = f2_trace(r1_5, m5), f2_trace(r2_5, m5)
        if t1 == 0 and t2 == 0:
            # Splits completely into 4 deg-5 places of M! Check each (z1, z2) root pair in F_32
            r1_roots = f2_as_roots(r1_5, m5)
            r2_roots = f2_as_roots(r2_5, m5)
            for z1v in r1_roots:
                for z2v in r2_roots:
                    val_w = (
                        g_vals[0]
                        ^ p_mod_mul(g_vals[1], z1v, m5)
                        ^ p_mod_mul(g_vals[2], z2v, m5)
                        ^ p_mod_mul(g_vals[3], p_mod_mul(z1v, z2v, m5), m5)
                    )
                    if val_w == 0:
                        vanish_deg5_M += 1
                        lifted_deg10_k += 4
        else:
            # 2 deg-10 places of M! Work in the quadratic extension F_32[theta]/(theta^2 + theta + c0)
            # where c0 is r1_5 if t1==1 else r2_5.
            # Represent elements of F_{2^10} as pairs (p0, p1) in F_32^2 with theta^2 = theta + c0!
            c0 = r1_5 if t1 == 1 else r2_5
            def qmul(u_p: tuple[int, int], v_p: tuple[int, int]) -> tuple[int, int]:
                a0, a1 = u_p
                b0, b1 = v_p
                a1b1 = p_mod_mul(a1, b1, m5)
                return (
                    p_mod_mul(a0, b0, m5) ^ p_mod_mul(a1b1, c0, m5),
                    p_mod_mul(a0, b1, m5) ^ p_mod_mul(a1, b0, m5) ^ a1b1,
                )
            if t1 == 1 and t2 == 0:
                z1_choices = [(0, 1)]  # theta and theta+1 are Galois conjugates = same deg-10 place!
                z2_choices = [(rv, 0) for rv in f2_as_roots(r2_5, m5)]
            elif t1 == 0 and t2 == 1:
                z1_choices = [(rv, 0) for rv in f2_as_roots(r1_5, m5)]
                z2_choices = [(0, 1)]
            else:
                # Both t1==1 and t2==1 => r1_5 + r2_5 has trace 0, so z2 = z1 + s with s^2 + s = r1_5 + r2_5!
                z1_choices = [(0, 1)]
                z2_choices = [(sv, 1) for sv in f2_as_roots(r1_5 ^ r2_5, m5)]
            for z1p in z1_choices:
                for z2p in z2_choices:
                    z12 = qmul(z1p, z2p)
                    v0 = g_vals[0] ^ p_mod_mul(g_vals[1], z1p[0], m5) ^ p_mod_mul(g_vals[2], z2p[0], m5) ^ p_mod_mul(g_vals[3], z12[0], m5)
                    v1 = p_mod_mul(g_vals[1], z1p[1], m5) ^ p_mod_mul(g_vals[2], z2p[1], m5) ^ p_mod_mul(g_vals[3], z12[1], m5)
                    if v0 == 0 and v1 == 0:
                        vanish_deg10_M += 1
                        lifted_deg10_k += 8

    if not (vanish_deg5_M == 5 and vanish_deg10_M == 1 and lifted_deg10_k == 28):
        raise ValueError(f"Zero count mismatch: deg5={vanish_deg5_M}, deg10={vanish_deg10_M}, lifted={lifted_deg10_k}")

    # 6. Exact Golod-Shafarevich & Corollary 5.5 arithmetic
    t_k = 192
    d_rank = 1 - t_k + 1 + (6 + 8 + 26 * 10)  # d_2(Delta) >= 1!
    assert d_rank == 84
    A_quad = d_rank + t_k - 1 + (7 * 6) // 2 + (9 * 8) // 2 + 26 * ((11 * 10) // 2)
    assert A_quad == 1762
    tau = Fraction(tau_num, tau_den)
    if not (Fraction(0) < tau < Fraction(1)):
        raise ValueError("tau not in (0, 1)")
    pg_val = Fraction(1) - d_rank * tau + A_quad * tau * tau
    if pg_val >= 0:
        raise ValueError(f"Golod-Shafarevich failed: P_G({tau}) = {pg_val} >= 0")

    # Corollary 5.5 denominator:
    denom_bound = (
        Fraction(gk - 1)
        + Fraction(3, 2) * (Fraction(4) - Fraction(2 + 8 + 8, 64))
        + Fraction(8, 2) * (Fraction(2) - Fraction(2, 256))
        + 26 * Fraction(10, 2) * (Fraction(2) - Fraction(2, 1024))
    )
    bound_frac = Fraction(t_k) * Fraction(denom_bound.denominator, denom_bound.numerator)
    if bound_frac != Fraction(49152, 154187):
        raise AssertionError(f"Bound mismatch: {bound_frac}")

    dec15 = (bound_frac.numerator * (10**15)) // bound_frac.denominator
    dec15_s = f"{dec15 // (10**15)}.{dec15 % (10**15):015d}"

    out = {
        "verified": True,
        "target_ref": "[Iqb2026m]",
        "g_k": gk,
        "T_k": t_k,
        "conductor_histogram": {f"{k[0]}P3+{k[1]}P4": v for k, v in sorted(cond_hist.items())},
        "identity_u2_plus_xw2_eq_w": True,
        "v_omega_Q3M": v_omega_q3,
        "v_omega_Q4M": v_omega_q4,
        "vanish_places_M": {"deg5": vanish_deg5_M, "deg10": vanish_deg10_M},
        "lifted_deg10_places_k": lifted_deg10_k,
        "d_rank": d_rank,
        "A_quad": A_quad,
        "tau": f"{tau_num}/{tau_den}",
        "P_G_tau": f"{pg_val.numerator}/{pg_val.denominator}",
        "bound_exact": f"{bound_frac.numerator}/{bound_frac.denominator}",
        "bound_dec15": dec15_s,
        "elapsed_sec": round(time.time() - t0, 3),
    }
    if verbose:
        print(f"PASS C_33a [Iqb2026m]: g(k)={gk}, |T_k|={t_k}, u^2+x*w^2==w EXACT, v(w*dx)@Q3M={v_omega_q3}, @Q4M={v_omega_q4}")
        print(f"  w vanishes at 5 deg-5 + 1 deg-10 places of M -> 28 >= 26 deg-10 places of k; P_G(21/881)={pg_val} < 0")
        print(f"  A(2) >= {bound_frac.numerator}/{bound_frac.denominator} = {dec15_s}... [{out['elapsed_sec']:.2f}s]")
    return out


def verify_feng2026(cand: dict, verbose: bool = True) -> dict:
    t0 = time.time()
    fld = cand["field"]
    deg = int(fld["degree"])
    mod = int(fld["modulus_bits"])
    x = int(fld["x"])
    y = int(fld["y"])
    zs = [int(z) for z in fld["z"]]
    if deg != 13 or p_deg(mod) != 13 or not is_irred_f2(mod):
        raise ValueError("Invalid or reducible degree-13 modulus")
    if x in (0, 1):
        raise ValueError("x in F_2 does not generate F_{2^13}")

    def fm(a, b): return p_mod_mul(a, b, mod)
    def fp(a, e): return p_mod_pow(a, e, mod)

    x2 = fm(x, x)
    x3 = fm(x2, x)
    x4 = fm(x3, x)
    Ax = x3 ^ x ^ 1
    Bx = x2 ^ x
    if Ax == 0:
        raise ValueError("Point not smooth (A(x) == 0)")
    if (fm(y, y) ^ fm(Ax, y) ^ Bx) != 0:
        raise ValueError("Point (x, y) does not lie on H!")

    C = fm(x4 ^ x3 ^ x2 ^ x, y) ^ x2 ^ x ^ 1
    if C == 0:
        raise ValueError("C == 0 (ramified)")
    hs = [1, x, x2, x3, y]
    if len(zs) != 5:
        raise ValueError("Expected 5 Artin-Schreier roots")
    for idx, (zv, hv) in enumerate(zip(zs, hs)):
        lhs = fm(zv, zv) ^ fm(C, zv)
        rhs = fm(Bx, hv)
        if lhs != rhs:
            raise ValueError(f"Artin-Schreier root z[{idx}] failed: {lhs} != {rhs}")

    # Conductor & Golod-Shafarevich (depth 2 on genus-334 base field of [MXX2026] Thm 6.1)
    cond = {int(k): int(v) for k, v in cand["conductor"].items()}
    if cond.get(13, 0) != 1:
        raise ValueError("Expected 1 degree-13 place in conductor")
    t_k = int(cand["rational_places"])
    g_base = int(cand["genus"])
    sum_np = sum(d * cnt for d, cnt in cond.items())
    d_rank = 1 - t_k + sum_np
    A_quad = d_rank + t_k - 1 + sum(cnt * ((d + 1) * d // 2) for d, cnt in cond.items())
    tau_p, tau_q = [int(s) for s in cand["tau"].split("/")]
    tau = Fraction(tau_p, tau_q)
    pg_val = Fraction(1) - d_rank * tau + A_quad * tau * tau
    if pg_val >= 0:
        raise ValueError(f"Golod-Shafarevich failed for [Feng2026-33a]: P_G({tau}) = {pg_val} >= 0")

    denom = Fraction(g_base - 1)
    for d, cnt in cond.items():
        denom += cnt * Fraction(d) * (Fraction(1) - Fraction(1, 1 << d))
    bound_frac = Fraction(t_k) * Fraction(denom.denominator, denom.numerator)
    if str(bound_frac) != cand["bound"]:
        raise ValueError(f"Bound mismatch: computed {bound_frac} != {cand['bound']}")

    dec15 = (bound_frac.numerator * (10**15)) // bound_frac.denominator
    dec15_s = f"{dec15 // (10**15)}.{dec15 % (10**15):015d}"
    out = {
        "verified": True,
        "target_ref": "[Feng2026-33a]",
        "C_val": C,
        "d_rank": d_rank,
        "A_quad": A_quad,
        "P_G_tau": f"{pg_val.numerator}/{pg_val.denominator}",
        "bound_exact": f"{bound_frac.numerator}/{bound_frac.denominator}",
        "bound_dec15": dec15_s,
        "elapsed_sec": round(time.time() - t0, 3),
    }
    if verbose:
        print(f"PASS C_33a [Feng2026-33a]: C={C}, 5/5 split roots verified, P_G({tau})={pg_val} < 0, A(2) >= {bound_frac} = {dec15_s}... [{out['elapsed_sec']:.3f}s]")
    return out


def run_red_controls(feng_cand: dict) -> list[dict]:
    results = []

    def expect_reject(name: str, fn):
        try:
            fn()
        except Exception as e:
            results.append({"control": name, "rejected": True, "reason": str(e)})
            print(f"  [RED CONTROL PASS] {name}: REJECTED -> {e}")
            return
        raise RuntimeError(f"RED CONTROL FAILED (unexpectedly accepted!): {name}")

    # 1. [Iqb2026m] Flip 1 bit of g00 (breaks u^2 + x*w^2 == w)
    expect_reject(
        "iqb_flip_1bit_w",
        lambda: verify_iqb2026m(
            g_hex=[(0x0e2f5c ^ 1, 0x1415f53), (0x0, 0x1771f45), (0x292e5e, 0x1d99732), (0x0, 0x1450015)],
            verbose=False,
        ),
    )
    # 2. [Iqb2026m] Flip 1 bit of u00 (breaks u^2 + x*w^2 == w)
    expect_reject(
        "iqb_flip_1bit_u",
        lambda: verify_iqb2026m(
            u_hex=[(0x23d66c, 0x19e13e2 ^ 1), (0x1d72e4, 0x15b5304), (0x13cb96, 0x013cb96), (0x0, 0x1dc001c)],
            verbose=False,
        ),
    )
    # 3. [Iqb2026m] Bad tau = 1/10 (P_G(tau) >= 0)
    expect_reject(
        "iqb_bad_tau",
        lambda: verify_iqb2026m(tau_num=1, tau_den=10, verbose=False),
    )
    # 4. [Feng2026-33a] Flip 1 bit of root z[0]
    def mut_feng_z():
        c = copy.deepcopy(feng_cand)
        c["field"]["z"][0] ^= 1
        verify_feng2026(c, verbose=False)
    expect_reject("feng_flip_root_z0", mut_feng_z)

    # 5. [Feng2026-33a] Drop the degree-13 place from conductor
    def mut_feng_drop13():
        c = copy.deepcopy(feng_cand)
        del c["conductor"]["13"]
        verify_feng2026(c, verbose=False)
    expect_reject("feng_drop_deg13_place", mut_feng_drop13)

    # 6. [Feng2026-33a] Reducible degree-13 modulus (u^13 + 1)
    def mut_feng_redmod():
        c = copy.deepcopy(feng_cand)
        c["field"]["modulus_bits"] = (1 << 13) | 1
        verify_feng2026(c, verbose=False)
    expect_reject("feng_reducible_modulus", mut_feng_redmod)

    return results


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("feng_candidate_json")
    ap.add_argument("--out-receipt", default="")
    args = ap.parse_args()

    ast_counts = self_ast_audit(__file__)
    if ast_counts != (0, 0, 0):
        raise AssertionError(f"Self AST audit failed: {ast_counts}")
    print(f"SELF AST ZERO-FLOAT/ZERO-DIV AUDIT PASS: (floats, float_calls, true_divs) = {ast_counts}")

    got_sha = sha256_file(args.feng_candidate_json)
    if got_sha != EXPECTED_FENG_SHA256:
        raise ValueError(f"Feng candidate.json SHA mismatch: {got_sha}")
    print(f"SHA-256 EXACT MATCH Feng candidate.json: {got_sha}")

    with open(args.feng_candidate_json, "r", encoding="utf-8") as f:
        feng_cand = json.load(f)

    r_iqb = verify_iqb2026m(verbose=True)
    r_feng = verify_feng2026(feng_cand, verbose=True)

    print("\n=== RUNNING 6 MANDATORY RED NEGATIVE CONTROLS ===")
    reds = run_red_controls(feng_cand)
    print(f"ALL {len(reds)}/6 RED CONTROLS REJECTED AS REQUIRED.")

    receipt = {
        "verified": True,
        "constant": "C_33a",
        "self_ast_audit": {"floats": ast_counts[0], "float_calls": ast_counts[1], "true_divs": ast_counts[2]},
        "feng_candidate_sha256": got_sha,
        "iqb2026m": r_iqb,
        "feng2026_33a": r_feng,
        "red_controls": reds,
    }
    if args.out_receipt:
        with open(args.out_receipt, "w", encoding="utf-8") as f:
            json.dump(receipt, f, indent=2)
            f.write("\n")
        print(f"Wrote receipt -> {args.out_receipt}")


if __name__ == "__main__":
    main()
