#!/usr/bin/env python3
"""
Independent clean-room zero-float verifier for C_22a [Gu2026]:
  Tight knot constant upper bound C_{22a} < 8.568893.

Written solely from the mathematical definitions, integer coefficients (g, y),
and proof statements in PROOF.md (FireflySentinel/optimization-constants-llm-experiment
@ a94acafd7bdd3b01971a4a340e88b0e388a61f01). No upstream code (certificate.py or
pressure_data.py) was read, imported, or executed.

Verification architecture (100% zero-float, zero math/numpy/flint imports):
  1. Part 1 (Pure Python exact integer Bernstein subdivision):
     - Reconstructs exact integer polynomials G (deg 14), p (deg 20,7), B (deg 20,7),
       U (deg 46,7), X (deg 60,8), K (deg 120,16), verifies exact divisibility
       (1-u) | K with zero remainder, and builds E = (1+u)*K/(1-u) (deg 120,16).
     - Certifies G > 0, p > 0, E > 0 on [0,1]^2 by exact integer De Casteljau bisection.
     - Certifies simultaneous (B, U) subdivision: B > 0 or U > 0 or U < 0 everywhere.
     - Certifies U(u, 0) > 0 on [0, 1/2], exact 33+ followed by 14- Bernstein signs
       on [1/2, 1] (unique simple root), and B(u, 0) > 0 on [1/2, 1].
  2. Part 2A (Exact Volume V, pure 200-bit int, two independent pi formulas):
     - Derives exact rational V = V_pi2 * pi^2 + V_pi1 * pi directly from g and
       moments J_0 = pi/4, J_1 = 1/3, J_i = (i-1)/(i+2) * J_{i-2}.
     - Encloses V via both Machin pi and Gauss-Euler pi, certifying V < V_+ = 2618868429967/10^12.
  3. Part 2B (Zero-float C99 __int128 SHIFT=60 exact-quadrature engine c22a_gu_quad.c):
     - Compiled with `cc -O3 -std=c99 -Wall -Wextra -Werror`, zero float/double, zero <math.h>.
     - Uses exact division-free cancellation W(u)(3 E P^2 - E^2 P^6) = u^6(1+u)^2 lam *
       (3(1-u) K P^2 - (1+u)(K P^2)^2 P^2) and self-checks all N_u + N_w quadrature moments.
     - Route A: (n, m) = (144, 88), Z = 10^14, (Nu, Nw) = (1132, 556) -> H_lb_A > H_- = 471316243586/10^12.
     - Route B: Independent (n, m) = (96, 56), Z = 10^10, prime nodes (Nu, Nw) = (853, 373)
       -> H_lb_B independently satisfies 12 * V_ub^4 < (8568893/10^6)^4 * H_lb_B^3.
  4. Part 3: Exact integer cross-multiplication + 6 mandatory red negative controls.

Runs cleanly under `python3 -I -B -W error` with AST audit (0, 0, 0).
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


def self_ast_audit(path: str) -> tuple[int, int, int, list[str]]:
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=os.path.basename(path))
    float_consts = 0
    float_names = 0
    true_divs = 0
    banned_imports: list[str] = []
    banned_set = {"math", "cmath", "numpy", "scipy", "mpmath", "flint", "sympy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            if tname == "float" or tname == "complex":
                float_consts += 1
        elif isinstance(node, ast.Name) and node.id in ("float", "complex"):
            float_names += 1
        elif isinstance(node, ast.Div):
            true_divs += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_set:
                    banned_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_set:
                banned_imports.append(node.module)
    return float_consts, float_names, true_divs, banned_imports


def c_source_audit(path: str) -> dict[str, int]:
    """Verify C99 engine contains zero float/double/math.h tokens outside comments."""
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    # Strip /* ... */ and // ... comments
    src_nc = re.sub(r"/\*.*?\*/", "", src, flags=re.S)
    src_nc = re.sub(r"//.*", "", src_nc)
    return {
        "float_kw": len(re.findall(r"\bfloat\b", src_nc)),
        "double_kw": len(re.findall(r"\bdouble\b", src_nc)),
        "math_h": len(re.findall(r"math\.h", src_nc)),
    }


def pure_gcd(a: int, b: int) -> int:
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b:
        a, b = b, a % b
    return a


def pure_lcm(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return (a // pure_gcd(a, b)) * b


def build_comb_table(n: int) -> list[list[int]]:
    tab = [[0] * (n + 1) for _ in range(n + 1)]
    for i in range(n + 1):
        tab[i][0] = 1
        tab[i][i] = 1
        for j in range(1, i):
            tab[i][j] = tab[i - 1][j - 1] + tab[i - 1][j]
    return tab


COMB = build_comb_table(122)


def parse_proof_coeffs(proof_path: str) -> tuple[list[int], list[list[int]]]:
    with open(proof_path, "r", encoding="utf-8") as fh:
        txt = fh.read()
    m = re.search(r"~~~text\n(.*?)\n~~~", txt, re.S)
    if not m:
        raise ValueError("Coefficient block not found in PROOF_gu22a.md")
    lines = [ln.strip() for ln in m.group(1).strip().splitlines() if ln.strip()]
    g = [int(x) for x in lines[0].split()]
    y = [[int(x) for x in ln.split()] for ln in lines[1:]]
    assert len(g) == 15 and len(y) == 17 and all(len(row) == 8 for row in y)
    return g, y


# =============================================================================
# Part 1: Exact integer polynomial algebra & Bernstein subdivision
# =============================================================================

def p_add(A: dict[tuple[int, int], int], B: dict[tuple[int, int], int], sA: int = 1, sB: int = 1) -> dict[tuple[int, int], int]:
    out: dict[tuple[int, int], int] = {}
    for k, v in A.items():
        nv = v * sA
        if nv:
            out[k] = nv
    for k, v in B.items():
        nv = out.get(k, 0) + v * sB
        if nv:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def p_mul(A: dict[tuple[int, int], int], B: dict[tuple[int, int], int]) -> dict[tuple[int, int], int]:
    out: dict[tuple[int, int], int] = {}
    for (i1, j1), v1 in A.items():
        for (i2, j2), v2 in B.items():
            k = (i1 + i2, j1 + j2)
            out[k] = out.get(k, 0) + v1 * v2
    return {k: v for k, v in out.items() if v != 0}


def p_du(A: dict[tuple[int, int], int]) -> dict[tuple[int, int], int]:
    return {(i - 1, j): i * v for (i, j), v in A.items() if i > 0}


def p_dw(A: dict[tuple[int, int], int]) -> dict[tuple[int, int], int]:
    return {(i, j - 1): j * v for (i, j), v in A.items() if j > 0}


def build_T_star_monomial(max_deg: int) -> list[list[int]]:
    T_mono: list[list[int]] = [[1], [-1, 2]]
    for i in range(2, max_deg + 1):
        p1, p2 = T_mono[-1], T_mono[-2]
        cur = [0] * (i + 1)
        for k, c in enumerate(p1):
            cur[k] -= 2 * c
            cur[k + 1] += 4 * c
        for k, c in enumerate(p2):
            cur[k] -= c
        T_mono.append(cur)
    return T_mono


def to_bernstein_1d(coeffs: list[int], n: int) -> list[int]:
    L = 1
    for j in range(n + 1):
        L = pure_lcm(L, COMB[n][j])
    out = [0] * (n + 1)
    for j, c in enumerate(coeffs):
        if c == 0:
            continue
        fac = L // COMB[n][j]
        for i in range(j, n + 1):
            out[i] += c * fac * COMB[i][j]
    return out


def to_bernstein_2d(poly: dict[tuple[int, int], int], nu: int, nw: int) -> list[list[int]]:
    Lu = 1
    for j in range(nu + 1):
        Lu = pure_lcm(Lu, COMB[nu][j])
    Lw = 1
    for j in range(nw + 1):
        Lw = pure_lcm(Lw, COMB[nw][j])
    tmp = [[0] * (nw + 1) for _ in range(nu + 1)]
    for (ju, jw), c in poly.items():
        fac = Lu // COMB[nu][ju]
        for iu in range(ju, nu + 1):
            tmp[iu][jw] += c * fac * COMB[iu][ju]
    out = [[0] * (nw + 1) for _ in range(nu + 1)]
    for iu in range(nu + 1):
        row = tmp[iu]
        for jw in range(nw + 1):
            c = row[jw]
            if c == 0:
                continue
            fac = Lw // COMB[nw][jw]
            for iw in range(jw, nw + 1):
                out[iu][iw] += c * fac * COMB[iw][jw]
    return out


def split_1d_scaled(c: list[int]) -> tuple[list[int], list[int]]:
    """Exact De Casteljau bisection at 1/2 scaled by positive factor 2^n."""
    n = len(c) - 1
    tri = list(c)
    left = [0] * (n + 1)
    right = [0] * (n + 1)
    left[0] = tri[0] << n
    right[n] = tri[n] << n
    for k in range(1, n + 1):
        tri = [tri[j] + tri[j + 1] for j in range(n + 1 - k)]
        left[k] = tri[0] << (n - k)
        right[n - k] = tri[-1] << (n - k)
    return left, right


def split_2d_u(M: list[list[int]]) -> tuple[list[list[int]], list[list[int]]]:
    nu = len(M) - 1
    nw = len(M[0]) - 1
    L = [[0] * (nw + 1) for _ in range(nu + 1)]
    R = [[0] * (nw + 1) for _ in range(nu + 1)]
    for j in range(nw + 1):
        col = [M[i][j] for i in range(nu + 1)]
        cl, cr = split_1d_scaled(col)
        for i in range(nu + 1):
            L[i][j] = cl[i]
            R[i][j] = cr[i]
    return L, R


def split_2d_w(M: list[list[int]]) -> tuple[list[list[int]], list[list[int]]]:
    L: list[list[int]] = []
    R: list[list[int]] = []
    for row in M:
        rl, rr = split_1d_scaled(row)
        L.append(rl)
        R.append(rr)
    return L, R


def certify_pos_1d(c: list[int], max_boxes: int = 500) -> tuple[bool, int]:
    stack = [c]
    boxes = 0
    while stack:
        cur = stack.pop()
        if min(cur) > 0:
            boxes += 1
        elif max(cur) <= 0:
            return False, boxes
        else:
            if boxes + len(stack) > max_boxes:
                return False, boxes
            l, r = split_1d_scaled(cur)
            stack.append(l)
            stack.append(r)
    return True, boxes


def certify_pos_2d(M: list[list[int]], max_boxes: int = 400) -> tuple[bool, int, int]:
    stack: list[tuple[list[list[int]], int]] = [(M, 0)]
    boxes = 0
    max_d = 0
    while stack:
        cur, dep = stack.pop()
        if dep > max_d:
            max_d = dep
        if all(v > 0 for row in cur for v in row):
            boxes += 1
        elif cur[0][0] <= 0 or cur[0][-1] <= 0 or cur[-1][0] <= 0 or cur[-1][-1] <= 0:
            # Corner value is exact polynomial value at a corner of the box!
            return False, boxes, max_d
        else:
            if boxes + len(stack) > max_boxes or dep > 24:
                return False, boxes, max_d
            L, R = split_2d_u(cur) if (dep % 2 == 0) else split_2d_w(cur)
            stack.append((L, dep + 1))
            stack.append((R, dep + 1))
    return True, boxes, max_d


def verify_part1_bernstein(
    g: list[int],
    y: list[list[int]],
    corrupt_U0_idx: int | None = None,
) -> dict:
    T_mono = build_T_star_monomial(16)
    d = 10 ** 11

    dG: dict[tuple[int, int], int] = {}
    for i, gi in enumerate(g):
        for k, c in enumerate(T_mono[i]):
            dG[(k, 0)] = dG.get((k, 0), 0) + gi * c
    dG = {k: v for k, v in dG.items() if v != 0}

    dY: dict[tuple[int, int], int] = {}
    for i in range(17):
        for j in range(8):
            yij = y[i][j]
            if yij == 0:
                continue
            for ku, cu in enumerate(T_mono[i]):
                for kw, cw in enumerate(T_mono[j]):
                    dY[(ku, kw)] = dY.get((ku, kw), 0) + yij * cu * cw
    dY = {k: v for k, v in dY.items() if v != 0}

    one_m_u2 = {(0, 0): 1, (2, 0): -1}
    h_poly = {(2, 0): 1, (4, 0): -1}
    q_poly = {(1, 0): 1, (3, 0): -1}
    t_poly = {(0, 0): 1, (0, 1): -1}

    p4d = p_add(
        p_add(p_mul(one_m_u2, {(0, 0): 1, (0, 1): 2, (0, 2): 1}), {(2, 0): 4}, d, d),
        p_mul(h_poly, dY),
        1,
        4,
    )
    B8d = p_add(p4d, p_mul(t_poly, p_dw(p4d)), 2, -1)

    om_u = {(0, 0): 1, (1, 0): -1}
    om_u22: dict[tuple[int, int], int] = {(0, 0): 1}
    for _ in range(22):
        om_u22 = p_mul(om_u22, om_u)
    lam250 = p_add({(0, 0): 250}, p_mul(p_mul(om_u22, om_u), {(0, 0): 1, (1, 0): 23}), 1, -1)
    lamp250 = p_mul({(1, 0): 552}, om_u22)
    Ld = p_add(p_mul({(0, 0): 1, (2, 0): -2}, dG), p_mul(q_poly, p_du(dG)))

    U_inner = p_add(p_mul({(0, 0): 2, (2, 0): -3}, p4d), p_mul(q_poly, p_du(p4d)), 4, 1)
    U4000d = p_add(p_mul(lam250, U_inner), p_mul(p_mul(q_poly, p4d), lamp250), 1, 2)
    X4000d2 = p_add(
        p_mul(p_mul(dG, t_poly), U4000d),
        p_mul(p_mul(p_mul(lam250, Ld), {(0, 1): 1}), B8d),
        1,
        2,
    )
    lamB2000d = p_mul(lam250, B8d)
    K_scaled = p_add(p_mul(p_mul(dG, dG), p4d), p_mul(X4000d2, X4000d2), 4000000 * d, -1)
    K_scaled = p_add(
        K_scaled,
        p_mul(p_mul(h_poly, {(0, 1): 1}), p_mul(lamB2000d, lamB2000d)),
        1,
        -16 * d * d,
    )

    deg_u = max(i for i, _ in K_scaled)
    deg_w = max(j for _, j in K_scaled)
    K_div: dict[tuple[int, int], int] = {}
    div_exact = True
    for j in range(deg_w + 1):
        acc = 0
        for i in range(deg_u):
            acc += K_scaled.get((i, j), 0)
            if acc != 0:
                K_div[(i, j)] = acc
        if acc + K_scaled.get((deg_u, j), 0) != 0:
            div_exact = False
    E_scaled = p_mul(K_div, {(0, 0): 1, (1, 0): 1})
    e_deg = (max(i for i, _ in E_scaled), max(j for _, j in E_scaled))

    # 1. G > 0
    BG = to_bernstein_1d([dG.get((i, 0), 0) for i in range(15)], 14)
    G_ok, G_boxes = certify_pos_1d(BG)

    # 2. p > 0
    Bp = to_bernstein_2d(p4d, 20, 7)
    p_ok, p_boxes, p_dep = certify_pos_2d(Bp)

    # 3. E > 0
    BE = to_bernstein_2d(E_scaled, 120, 16)
    E_ok, E_boxes, E_dep = certify_pos_2d(BE)

    # 4. Simultaneous (B, U): B > 0 or U > 0 or U < 0 on every terminal box
    BB = to_bernstein_2d(B8d, 20, 7)
    BU = to_bernstein_2d(U4000d, 46, 7)
    stack_bu: list[tuple[list[list[int]], list[list[int]], int]] = [(BB, BU, 0)]
    bu_ok = True
    bu_boxes = 0
    bu_dep = 0
    while stack_bu:
        bM, uM, dep = stack_bu.pop()
        if dep > bu_dep:
            bu_dep = dep
        if (
            all(v > 0 for row in bM for v in row)
            or all(v > 0 for row in uM for v in row)
            or all(v < 0 for row in uM for v in row)
        ):
            bu_boxes += 1
        else:
            if bu_boxes + len(stack_bu) > 400 or dep > 24:
                bu_ok = False
                break
            if dep % 2 == 0:
                bL, bR = split_2d_u(bM)
                uL, uR = split_2d_u(uM)
            else:
                bL, bR = split_2d_w(bM)
                uL, uR = split_2d_w(uM)
            stack_bu.append((bL, uL, dep + 1))
            stack_bu.append((bR, uR, dep + 1))

    # 5. U(u, 0) on [0, 1/2] (all > 0) and [1/2, 1] (33+ then 14-), plus B(u, 0) > 0 on [1/2, 1]
    BU0 = to_bernstein_1d([U4000d.get((i, 0), 0) for i in range(47)], 46)
    UL, UR = split_1d_scaled(BU0)
    if corrupt_U0_idx is not None:
        UR = list(UR)
        UR[corrupt_U0_idx] = -UR[corrupt_U0_idx]
    U0_left_pos = (min(UL) > 0)
    UR_signs = [1 if v > 0 else (-1 if v < 0 else 0) for v in UR]
    U0_right_33p_14n = (UR_signs == [1] * 33 + [-1] * 14)

    BB0 = to_bernstein_1d([B8d.get((i, 0), 0) for i in range(21)], 20)
    _, BB0_R = split_1d_scaled(BB0)
    B0_right_ok, B0_right_boxes = certify_pos_1d(BB0_R)

    ok = (
        div_exact
        and e_deg == (120, 16)
        and G_ok
        and p_ok
        and E_ok
        and bu_ok
        and U0_left_pos
        and U0_right_33p_14n
        and B0_right_ok
    )
    return {
        "ok": ok,
        "exact_div_1_minus_u": div_exact,
        "E_degree": list(e_deg),
        "G_pos": {"ok": G_ok, "boxes": G_boxes},
        "p_pos": {"ok": p_ok, "boxes": p_boxes, "max_depth": p_dep},
        "E_pos": {"ok": E_ok, "boxes": E_boxes, "max_depth": E_dep},
        "BU_cert": {"ok": bu_ok, "boxes": bu_boxes, "max_depth": bu_dep},
        "U0_left_all_pos": U0_left_pos,
        "U0_right_33pos_14neg": U0_right_33p_14n,
        "B0_right_pos": {"ok": B0_right_ok, "boxes": B0_right_boxes},
    }


# =============================================================================
# Part 2A: Exact Volume V via two independent 200-bit int pi formulas
# =============================================================================

V_SHIFT = 200
V_SCALE = 1 << V_SHIFT


def v_atan_recip(m: int, even_terms: int) -> tuple[int, int]:
    s_lo = 0
    s_hi = 0
    m2 = m * m
    mp = m
    for k in range(even_terms):
        den = (2 * k + 1) * mp
        q, rem = divmod(V_SCALE, den)
        t_lo = q
        t_hi = q if rem == 0 else q + 1
        if k % 2 == 0:
            s_lo += t_lo
            s_hi += t_hi
        else:
            s_lo -= t_hi
            s_hi -= t_lo
        mp *= m2
    den_n = (2 * even_terms + 1) * mp
    qn, remn = divmod(V_SCALE, den_n)
    s_hi += qn if remn == 0 else qn + 1
    return s_lo, s_hi


def v_pi_machin() -> tuple[int, int]:
    a5 = v_atan_recip(5, 92)
    a239 = v_atan_recip(239, 32)
    return 16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0]


def v_pi_gauss_euler() -> tuple[int, int]:
    a18 = v_atan_recip(18, 52)
    a57 = v_atan_recip(57, 38)
    a239 = v_atan_recip(239, 32)
    lo = 48 * a18[0] + 32 * a57[0] - 20 * a239[1]
    hi = 48 * a18[1] + 32 * a57[1] - 20 * a239[0]
    return lo, hi


def compute_exact_volume(g: list[int]) -> dict:
    """
    V = 8*pi * int_0^1 u^4 * sqrt(1-u^2) * G(u) du = V_pi2 * pi^2 + V_pi1 * pi
    with exact rational V_pi2, V_pi1, evaluated via both Machin and Gauss-Euler pi.
    """
    T_mono = build_T_star_monomial(14)
    d = 10 ** 11
    G_mono = [Fraction(0)] * 15
    for i, gi in enumerate(g):
        for k, c in enumerate(T_mono[i]):
            G_mono[k] += Fraction(gi * c, d)

    J_pi = [Fraction(1, 4), Fraction(0)]
    J_rat = [Fraction(0), Fraction(1, 3)]
    for k in range(2, 20):
        fac = Fraction(k - 1, k + 2)
        J_pi.append(fac * J_pi[k - 2])
        J_rat.append(fac * J_rat[k - 2])

    V_pi2 = Fraction(0)
    V_pi1 = Fraction(0)
    for k in range(15):
        V_pi2 += 8 * G_mono[k] * J_pi[k + 4]
        V_pi1 += 8 * G_mono[k] * J_rat[k + 4]

    def eval_V_with_pi(pi_iv: tuple[int, int]) -> tuple[Fraction, Fraction]:
        pi_lo = Fraction(pi_iv[0], V_SCALE)
        pi_hi = Fraction(pi_iv[1], V_SCALE)
        pi2_lo = pi_lo * pi_lo
        pi2_hi = pi_hi * pi_hi
        # Term 1: V_pi2 * pi^2
        t1_lo, t1_hi = (V_pi2 * pi2_lo, V_pi2 * pi2_hi) if V_pi2 >= 0 else (V_pi2 * pi2_hi, V_pi2 * pi2_lo)
        # Term 2: V_pi1 * pi
        t2_lo, t2_hi = (V_pi1 * pi_lo, V_pi1 * pi_hi) if V_pi1 >= 0 else (V_pi1 * pi_hi, V_pi1 * pi_lo)
        return t1_lo + t2_lo, t1_hi + t2_hi

    vm_lo, vm_hi = eval_V_with_pi(v_pi_machin())
    vg_lo, vg_hi = eval_V_with_pi(v_pi_gauss_euler())
    overlap = (max(vm_lo, vg_lo) <= min(vm_hi, vg_hi))
    V_lo = min(vm_lo, vg_lo)
    V_hi = max(vm_hi, vg_hi)

    def fmt_frac(x: Fraction, digits: int, up: bool) -> str:
        s10 = 10 ** digits
        q, rem = divmod(x.numerator * s10, x.denominator)
        if up and rem != 0:
            q += 1
        ip, fp = divmod(q, s10)
        return f"{ip}.{fp:0{digits}d}"

    V_plus_paper = Fraction(2618868429967, 10 ** 12)
    return {
        "V_pi2_exact": f"{V_pi2.numerator}/{V_pi2.denominator}",
        "V_pi1_exact": f"{V_pi1.numerator}/{V_pi1.denominator}",
        "V_lo_str": fmt_frac(V_lo, 20, False),
        "V_hi_str": fmt_frac(V_hi, 20, True),
        "pi_routes_overlap": overlap,
        "V_lt_paper_V_plus": (V_hi < V_plus_paper),
        "_V_lo": V_lo,
        "_V_hi": V_hi,
    }


def check_cross_mul_bound(V_hi: Fraction, H_lo: Fraction, target_ratio: Fraction) -> bool:
    """Exact integer cross-multiplication: 12 * V_hi^4 < target_ratio^4 * H_lo^3."""
    if H_lo <= 0 or V_hi <= 0:
        return False
    lhs = Fraction(12) * (V_hi ** 4)
    rhs = (target_ratio ** 4) * (H_lo ** 3)
    return lhs < rhs


def run_c99_quad(c_src_path: str, g: list[int], y: list[list[int]]) -> dict[str, dict]:
    with tempfile.TemporaryDirectory() as td:
        bin_path = os.path.join(td, "c22a_gu_quad")
        coeff_path = os.path.join(td, "coeffs.txt")
        with open(coeff_path, "w", encoding="utf-8") as fh:
            fh.write(" ".join(str(v) for v in g) + "\n")
            for row in y:
                fh.write(" ".join(str(v) for v in row) + "\n")
        subprocess.run(
            ["cc", "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", c_src_path, "-o", bin_path],
            check=True,
        )
        proc = subprocess.run(
            [bin_path, coeff_path],
            check=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
    results: dict[str, dict] = {}
    cur_tag: str | None = None
    for line in proc.stdout.splitlines():
        parts = line.strip().split()
        if not parts:
            continue
        if parts[0] == "TAG":
            cur_tag = parts[1]
            meta: dict[str, int] = {}
            for tok in parts[2:]:
                k, v = tok.split("=")
                meta[k] = int(v)
            results[cur_tag] = meta
        elif parts[0] == "H_IV" and cur_tag is not None:
            results[cur_tag]["H_lo_str"] = parts[1]
            results[cur_tag]["H_hi_str"] = parts[2]
        elif parts[0] == "H_RAW" and cur_tag is not None:
            results[cur_tag]["H_raw_lo"] = int(parts[1])
            results[cur_tag]["H_raw_hi"] = int(parts[2])
    return results


def main() -> int:
    t0 = time.perf_counter_ns()
    script_path = os.path.abspath(__file__)
    base_dir = os.path.dirname(script_path)

    ast_res = self_ast_audit(script_path)
    if ast_res[:3] != (0, 0, 0) or ast_res[3]:
        print(f"FAIL: Python AST audit failed: {ast_res}", file=sys.stderr)
        return 1

    c_src_path = os.path.join(base_dir, "c22a_gu_quad.c")
    c_audit = c_source_audit(c_src_path)
    if any(v != 0 for v in c_audit.values()):
        print(f"FAIL: C99 zero-float audit failed: {c_audit}", file=sys.stderr)
        return 1

    proof_path = os.path.join(base_dir, "PROOF_gu22a.md")
    with open(proof_path, "rb") as fh:
        proof_sha256 = hashlib.sha256(fh.read()).hexdigest()
    with open(c_src_path, "rb") as fh:
        c_src_sha256 = hashlib.sha256(fh.read()).hexdigest()

    g, y = parse_proof_coeffs(proof_path)

    # Part 1: Exact integer Bernstein subdivision
    p1 = verify_part1_bernstein(g, y)

    # Part 2A: Exact Volume V
    vol = compute_exact_volume(g)

    # Part 2B: Zero-float C99 __int128 exact quadrature (Routes A, B, RC5, RC6)
    quad = run_c99_quad(c_src_path, g, y)
    C_SCALE = 1 << 60
    target = Fraction(8568893, 10 ** 6)
    H_minus_paper = Fraction(471316243586, 10 ** 12)
    V_plus_paper = Fraction(2618868429967, 10 ** 12)

    ra = quad["ROUTE_A_144_88"]
    rb = quad["ROUTE_B_96_56"]
    H_lo_A = Fraction(ra["H_raw_lo"], C_SCALE)
    H_lo_B = Fraction(rb["H_raw_lo"], C_SCALE)

    route_a_ok = (
        ra["wu_ok"] == 1
        and ra["ww_ok"] == 1
        and H_lo_A > H_minus_paper
        and check_cross_mul_bound(vol["_V_hi"], H_lo_A, target)
        and check_cross_mul_bound(V_plus_paper, H_minus_paper, target)
    )
    route_b_ok = (
        rb["wu_ok"] == 1
        and rb["ww_ok"] == 1
        and check_cross_mul_bound(vol["_V_hi"], H_lo_B, target)
    )

    # 6 Mandatory Red Negative Controls (all MUST fail/reject!)
    red_controls: dict[str, bool] = {}

    # RC1: Tighten claimed target to 8.568892 (below true 8.56889233...)
    red_controls["rc1_tighten_target_8568892"] = (
        not check_cross_mul_bound(vol["_V_hi"], Fraction(ra["H_raw_hi"], C_SCALE), Fraction(8568892, 10 ** 6))
    )

    # RC2: Perturb g[0] by +10^8 (+0.001) -> volume increases so bound fails 8.568893
    g_bad = list(g)
    g_bad[0] += 10 ** 8
    vol_bad = compute_exact_volume(g_bad)
    red_controls["rc2_corrupt_g0_fails_ratio"] = (
        not check_cross_mul_bound(vol_bad["_V_hi"], Fraction(ra["H_raw_hi"], C_SCALE), target)
    )

    # RC3: Perturb y[0][0] by -20*10^11 (-20.0) -> p and E violate positivity
    y_bad = [list(row) for row in y]
    y_bad[0][0] -= 20 * (10 ** 11)
    p1_bad_E = verify_part1_bernstein(g, y_bad)
    red_controls["rc3_corrupt_y00_fails_E_pos"] = (not p1_bad_E["E_pos"]["ok"])

    # RC4: Flip sign of one U(u, 0) Bernstein coeff -> breaks 33+ / 14- unique-root pattern
    p1_bad_U0 = verify_part1_bernstein(g, y, corrupt_U0_idx=33)
    red_controls["rc4_corrupt_U0_sign_pattern"] = (not p1_bad_U0["U0_right_33pos_14neg"])

    # RC5: Corrupt a_{0,0} of polynomial P by +0.1 (from C99 run) -> H_lb crashes to 0.372
    rc5_q = quad["RC5_CORRUPT_P"]
    red_controls["rc5_corrupt_P_fails_ratio"] = (
        not check_cross_mul_bound(vol["_V_hi"], Fraction(rc5_q["H_raw_hi"], C_SCALE), target)
    )

    # RC6: Under-resolved polynomial P at (32, 20) (from C99 run) -> ratio ~8.5692 > 8.568893
    rc6_q = quad["RC6_UNDER_32_20"]
    red_controls["rc6_under_resolved_P_32_20"] = (
        not check_cross_mul_bound(vol["_V_hi"], Fraction(rc6_q["H_raw_hi"], C_SCALE), target)
    )

    red_passed = sum(1 for v in red_controls.values() if v)
    all_pass = (
        p1["ok"]
        and vol["pi_routes_overlap"]
        and vol["V_lt_paper_V_plus"]
        and route_a_ok
        and route_b_ok
        and (red_passed == len(red_controls))
    )

    elapsed_ms = (time.perf_counter_ns() - t0) // 1_000_000

    receipt = {
        "constant": "C_22a",
        "reference": "Gu2026",
        "claim": "C_{22a} < 8.568893 (asymptotic tight knot constant upper bound)",
        "upstream_commit": "FireflySentinel/optimization-constants-llm-experiment@a94acafd7bdd3b01971a4a340e88b0e388a61f01",
        "proof_doc_basename": os.path.basename(proof_path),
        "proof_doc_sha256": proof_sha256,
        "verifier_basename": os.path.basename(script_path),
        "c99_engine_basename": os.path.basename(c_src_path),
        "c99_engine_sha256": c_src_sha256,
        "python_ast_audit": list(ast_res[:3]),
        "python_banned_imports": ast_res[3],
        "c99_zero_float_audit": c_audit,
        "all_pass": all_pass,
        "elapsed_ms": elapsed_ms,
        "part1_exact_bernstein": p1,
        "part2a_exact_volume": {k: v for k, v in vol.items() if not k.startswith("_")},
        "part2b_c99_int128_quad": {
            "route_a_144_88": ra,
            "route_a_ok": route_a_ok,
            "route_b_96_56_prime_nodes": rb,
            "route_b_ok": route_b_ok,
            "paper_cross_mul_12_Vplus4_lt_target4_Hminus3": check_cross_mul_bound(
                V_plus_paper, H_minus_paper, target
            ),
        },
        "red_controls": red_controls,
        "red_controls_rejected": f"{red_passed}/{len(red_controls)}",
        "scope_note": (
            "Independently certifies Section 3-4 polynomial constructions, exact (1-u)|K division, "
            "all Section 4.1 Bernstein positivity/unique-maximum constraints (G>0, p>0, E>0, (B,U), "
            "U(u,0) 33+/14- sign pattern, B(u,0)>0 on [1/2,1]), exact closed-form volume V < V_+, "
            "and two independent zero-float C99 __int128 Clenshaw-Curtis helicity lower bounds "
            "((144,88) on 1132x556 matching H > H_-, plus independent (96,56) on prime 853x373), "
            "both satisfying 12 V^4 < 8.568893^4 H^3 in exact integer arithmetic. "
            "Inherits the analytic flux-tube realization and Shumakovitch braid-crossing theorem in Section 2."
        ),
    }

    receipt_path = os.path.join(base_dir, "c22a_gu2026_replay_receipt.json")
    with open(receipt_path, "w", encoding="utf-8") as fh:
        json.dump(receipt, fh, indent=2, sort_keys=True)
        fh.write("\n")

    print(f"PY_AST_AUDIT: {ast_res[:3]} banned={ast_res[3]} | C99_AUDIT: {c_audit}")
    print(f"PART1_BERNSTEIN: ok={p1['ok']} G={p1['G_pos']['boxes']}b p={p1['p_pos']['boxes']}b E={p1['E_pos']['boxes']}b BU={p1['BU_cert']['boxes']}b U0_33p14n={p1['U0_right_33pos_14neg']} B0_R={p1['B0_right_pos']['ok']}")
    print(f"PART2A_VOLUME: V=[{vol['V_lo_str']}, {vol['V_hi_str']}] < V_+={vol['V_lt_paper_V_plus']}")
    print(f"PART2B_ROUTE_A (144,88 @ 1132x556): ok={route_a_ok} H=[{ra['H_lo_str']}, {ra['H_hi_str']}] > H_-={H_lo_A > H_minus_paper}")
    print(f"PART2B_ROUTE_B (96,56 @ 853x373):   ok={route_b_ok} H=[{rb['H_lo_str']}, {rb['H_hi_str']}]")
    print(f"RED_CONTROLS: {red_passed}/{len(red_controls)} rejected ({red_controls})")
    print(f"ALL_PASS: {all_pass} ({elapsed_ms} ms)")
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
