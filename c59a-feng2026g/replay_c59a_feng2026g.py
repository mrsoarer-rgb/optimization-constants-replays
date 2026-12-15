"""Clean-room independent zero-float replay of C_59a upper bound [Feng2026g].

Certifies K_2 < 0.302825279490987594821834194063173855726 from ONLY:
  - candidate.json (SHA-256 d248776865d3339ce55f4e625ae6f4b5e63979cd0bc63b9f7f08882608fa2927)
  - Mathematical definitions in constants/59a.md (Schur class S_2, Bohr radius K_2).

Neither verify.py nor check_tao59a.py from the author repository was read or executed.

Two independent exact zero-float routes:
  Route A (Matrix State-Space Recursion):
    Verifies exact unitarity U^* U = I over Q[i], computes H(z,w) = 1 + 2 c^* U Delta (I - U Delta)^{-1} c
    via exact Gaussian-integer state vectors v_{j,k} = (U Delta)^n c_hat, and certifies the 4,559-term
    Herglotz majorant sum_{1 <= j+k <= 94} |H_{j,k}| r^{j+k} > 1 strictly using exact integer isqrt floors.
  Route B (Explicit Finite Schur Function via Scalar Polynomial Division):
    Derives the exact scalar rational function H = N/D from det(I - U Delta) and adj(I - U Delta),
    forms the explicit Schur function f_E = (E D - N)/(E D + N) with E = 10^50 (strictly |f_E| < 1 on D^2
    since Re(H) > 0 on D^2), computes all 4,560 exact Gaussian-integer scaled coefficients of f_E through
    total degree 94 by pure scalar recurrence Q_E f_E = P_E (zero floats, zero gcd), and certifies
    sum_{0 <= j+k <= 94} |f_{j,k}| r_strict^{j+k} > 1 at r_strict = r_claim - 10^{-42}, directly proving
    K_2 <= r_strict < r_claim unconditionally.

Includes 4 mandatory red negative controls (all strictly refused) and an AST zero-float self-audit.
"""
import ast
import hashlib
import json
import math
import os
import time
from fractions import Fraction

CERT_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "candidate.json")
EXPECTED_SHA256 = "d248776865d3339ce55f4e625ae6f4b5e63979cd0bc63b9f7f08882608fa2927"
RECEIPT_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "c59a_feng2026g_replay_receipt.json")


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def csub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def cconj(a):
    return (a[0], -a[1])


def cnorm2(a):
    return a[0] * a[0] + a[1] * a[1]


def verify_unitarity_exact(mat, den):
    """Verify U^* U = I and U U^* = I in exact Gaussian integers: (M^* M) == den^2 * I."""
    n = len(mat)
    assert n == 2 and all(len(row) == 2 for row in mat), "Expected 2x2 matrix"
    den2 = den * den
    for i in range(n):
        for j in range(n):
            acc = (0, 0)
            for k in range(n):
                # (M^*)_{ik} = conj(M_{ki})
                acc = cadd(acc, cmul(cconj(mat[k][i]), mat[k][j]))
            target = (den2, 0) if i == j else (0, 0)
            if acc != target:
                raise AssertionError(f"Unitarity failed at ({i},{j}): got {acc}, expected {target}")
    return True


def verify_route_a_state_recursion(mat, den, vec, colors, r_num, r_den, degree, scale_digits=90):
    """Exact Gaussian-integer state-space recursion for H(z,w) = 1 + 2 c^* U Delta (I - U Delta)^{-1} c.

    Let c = vec / sqrt(||vec||^2). For any word of length d >= 1 with j z-steps and k w-steps (j+k = d),
    define S_{j,k} = den^d * [z^j w^k] (U Delta)^d vec in Z[i]^2.
    Then for d = 0: S_{0,0} = vec.
    For d >= 1: S_{j,k} = M * ( (S_{j-1,k}[0], 0) + (0, S_{j,k-1}[1]) ) when colors == [0, 1].
    Then [z^j w^k] H(z,w) = (2 / (||vec||^2 * den^d)) * (vec^* . S_{j,k}) for j+k = d >= 1.
    """
    assert colors == [0, 1], f"Unexpected colors {colors}"
    vnorm2 = sum(cnorm2(v) for v in vec)
    assert vnorm2 > 0

    # dp[(j, k)] = [state_0, state_1], each a Gaussian int pair
    dp = {(0, 0): [tuple(vec[0]), tuple(vec[1])]}
    S = 10 ** scale_digits
    # Accumulate floor( S * |H_{j,k}| * r^{j+k} ) for 1 <= j+k <= degree
    total_floor = 0
    total_ceil = 0
    term_count = 0
    r_num_pow = 1
    r_den_pow = 1
    den_pow = 1

    # Also return exact scaled H_{j,k} for cross-check against Route B on low degrees
    H_low = {}

    for d in range(1, degree + 1):
        r_num_pow *= r_num
        r_den_pow *= r_den
        den_pow *= den
        new_dp = {}
        denom_d = vnorm2 * den_pow * r_den_pow
        denom_d2 = denom_d * denom_d
        scale_num_d = 2 * r_num_pow * S
        scale_num_d2 = scale_num_d * scale_num_d

        for j in range(d + 1):
            k = d - j
            # Delta-selected input vector u = (S_{j-1,k}[0], S_{j,k-1}[1])
            u0 = dp[(j - 1, k)][0] if j > 0 else (0, 0)
            u1 = dp[(j, k - 1)][1] if k > 0 else (0, 0)
            # Multiply by M
            s0 = cadd(cmul(mat[0][0], u0), cmul(mat[0][1], u1))
            s1 = cadd(cmul(mat[1][0], u0), cmul(mat[1][1], u1))
            new_dp[(j, k)] = [s0, s1]

            # Inner product vec^* . S_{j,k}
            ip = cadd(cmul(cconj(vec[0]), s0), cmul(cconj(vec[1]), s1))
            if d <= 8:
                H_low[(j, k)] = (Fraction(2 * ip[0], vnorm2 * den_pow), Fraction(2 * ip[1], vnorm2 * den_pow))

            n2 = cnorm2(ip)
            # Exact value of (S * |H_{j,k}| * r^d)^2 = (scale_num_d^2 * n2) / denom_d^2
            q_lo = (scale_num_d2 * n2) // denom_d2
            fl = math.isqrt(q_lo)
            assert fl * fl <= q_lo
            total_floor += fl

            # Upper bound: ceil(sqrt(num / denom_d2))
            q_hi = (scale_num_d2 * n2 + denom_d2 - 1) // denom_d2
            ce = math.isqrt(q_hi)
            if ce * ce < q_hi:
                ce += 1
            assert ce * ce >= q_hi
            total_ceil += ce
            term_count += 1
        dp = new_dp

    return {
        "term_count": term_count,
        "scale_digits": scale_digits,
        "sum_floor_minus_S": total_floor - S,
        "sum_ceil_minus_S": total_ceil - S,
        "strictly_gt_1": total_floor > S,
        "H_low": H_low,
    }


def verify_route_b_finite_schur(mat, den, vec, r_num, r_den, degree, E_exp=50, scale_digits=90):
    """Independent scalar polynomial-division route for explicit finite Schur function f_E = (E D - N)/(E D + N).

    First verifies algebraically that for this symmetric 2x2 unitary U = (1/den)[[a, ib], [ib, a]] and
    vec = [1, 1], H(z,w) = N(z,w)/D(z,w) with:
      D_int(z,w) = den - a*(z+w) + den*z*w,
      N_int(z,w) = den + i*b*(z+w) - den*z*w.
    Then forms the explicit finite Schur function:
      f_E(z,w) = (E * D_int - N_int) / (E * D_int + N_int) = P_E(z,w) / Q_E(z,w)
    with E = 10^{E_exp}. Since Re(H) > 0 on D^2 (proved from U^* U = I) and E > 0,
    |E + H|^2 - |E - H|^2 = 4 E Re(H) > 0 on D^2, so |f_E(z,w)| < 1 on D^2 (f_E in S_2).

    Pure integer recurrence (zero floats, zero gcd):
      Q_E(z,w) = q00 + q10*(z+w) + q11*z*w
      where q00 = den*(E + 1) (real positive integer!),
            q10 = (-E*a, b),
            q11 = (den*(E - 1), 0).
      P_E(z,w) = p00 + p10*(z+w) + p11*z*w
      where p00 = (den*(E - 1), 0),
            p10 = (-E*a, -b),
            p11 = (den*(E + 1), 0).
    Set F_{j,k} = q00^{j+k+1} * f_{j,k} in Z[i]!
    Verify by direct substitution into Q_E * f = P_E:
      For d = j+k = 0: q00 * f_{0,0} = p00  =>  F_{0,0} = p00 (with scale q00^1).
      For d = j+k = 1: q00 * f_{1,0} + q10 * f_{0,0} = p10
        multiply by q00^1: F_{1,0} = q00 * p10 - q10 * F_{0,0} (scale q00^2).
      For (j,k) = (1,1) (d=2): q00 * f_{1,1} + q10*(f_{0,1}+f_{1,0}) + q11*f_{0,0} = p11
        multiply by q00^2: F_{1,1} = q00^2 * p11 - q10*(F_{0,1}+F_{1,0}) - q00*q11*F_{0,0} (scale q00^3).
      For all other (j,k) with d >= 2:
        F_{j,k} = -q10 * (F_{j-1,k} + F_{j,k-1}) - q00 * q11 * F_{j-1,k-1} (scale q00^{d+1})!
    """
    # Check exact structural match of mat and vec to the symmetric 2x2 form
    a = mat[0][0][0]
    b = mat[0][1][1]
    assert mat[0][0] == (a, 0) and mat[1][1] == (a, 0)
    assert mat[0][1] == (0, b) and mat[1][0] == (0, b)
    assert vec == [[1, 0], [1, 0]] or vec == [(1, 0), (1, 0)]
    assert a * a + b * b == den * den, "Pythagorean identity a^2 + b^2 = den^2 failed!"

    E = 10 ** E_exp
    q00 = den * (E + 1)
    q10 = (-E * a, b)
    q11_re = den * (E - 1)
    q00_q11 = q00 * q11_re

    p00 = (den * (E - 1), 0)
    p10 = (-E * a, -b)
    p11 = (den * (E + 1), 0)

    # Also verify directly from N_int/D_int that low-degree H matches Route A!
    H_scalar_low = {}
    # D_int * H = N_int => den*H_{j,k} - a*(H_{j-1,k}+H_{j,k-1}) + den*H_{j-1,k-1} = N_{j,k}
    H_int = {(0, 0): (den, 0)}  # scale den^{d+1}
    for d in range(1, 9):
        for j in range(d + 1):
            k = d - j
            acc = (0, 0)
            if j > 0:
                p_prev = H_int[(j - 1, k)]
                acc = cadd(acc, (a * p_prev[0], a * p_prev[1]))
            if k > 0:
                p_prev = H_int[(j, k - 1)]
                acc = cadd(acc, (a * p_prev[0], a * p_prev[1]))
            if j > 0 and k > 0:
                p_prev2 = H_int[(j - 1, k - 1)]
                acc = csub(acc, (den * den * p_prev2[0], den * den * p_prev2[1]))
            if d == 1:
                acc = cadd(acc, (0, den * b))
            elif (j, k) == (1, 1):
                acc = csub(acc, (den * den * den, 0))
            H_int[(j, k)] = acc
            sc = den ** (d + 1)
            H_scalar_low[(j, k)] = (Fraction(acc[0], sc), Fraction(acc[1], sc))

    # Now run pure integer recurrence for F_{j,k} = q00^{d+1} f_{j,k} up to total degree `degree`
    # Keep only previous two degree layers for O(degree) memory!
    S = 10 ** scale_digits
    layer_m2 = {}
    layer_m1 = {(0, 0): p00}

    # d = 0 term: |f_{0,0}| = (E-1)/(E+1)
    # floor(S * (E-1) / (E+1))
    f00_floor = (S * (E - 1)) // (E + 1)
    f00_ceil = (S * (E - 1) + E) // (E + 1)
    total_floor = f00_floor
    total_ceil = f00_ceil
    term_count = 1  # includes (0,0)

    q00_pow = q00  # q00^{d+1}, starts at q00^1 for d=0
    r_num_pow = 1
    r_den_pow = 1

    # Also cross-check f_{j,k} symmetry f_{j,k} == f_{k,j}
    for d in range(1, degree + 1):
        q00_pow *= q00  # now q00^{d+1}
        r_num_pow *= r_num
        r_den_pow *= r_den

        cur = {}
        for j in range(d + 1):
            k = d - j
            s_adj = (0, 0)
            if j > 0:
                s_adj = cadd(s_adj, layer_m1[(j - 1, k)])
            if k > 0:
                s_adj = cadd(s_adj, layer_m1[(j, k - 1)])
            t1 = cmul(q10, s_adj)
            val = (-t1[0], -t1[1])
            if j > 0 and k > 0:
                p2 = layer_m2[(j - 1, k - 1)]
                val = (val[0] - q00_q11 * p2[0], val[1] - q00_q11 * p2[1])
            if d == 1:
                val = (val[0] + q00 * p10[0], val[1] + q00 * p10[1])
            elif (j, k) == (1, 1):
                val = (val[0] + q00 * q00 * p11[0], val[1] + q00 * q00 * p11[1])
            cur[(j, k)] = val

        # Assert exact symmetry F_{j,k} == F_{k,j}
        for j in range(d + 1):
            k = d - j
            assert cur[(j, k)] == cur[(k, j)], f"Symmetry broken at ({j},{k})"

        # Accumulate exact integer-sqrt floors and ceilings of S * |f_{j,k}| * r^d
        denom_d = q00_pow * r_den_pow
        denom_d2 = denom_d * denom_d
        num_scale = S * r_num_pow
        num_scale2 = num_scale * num_scale

        for j in range(d + 1):
            k = d - j
            n2 = cnorm2(cur[(j, k)])
            q_lo = (num_scale2 * n2) // denom_d2
            fl = math.isqrt(q_lo)
            assert fl * fl <= q_lo
            total_floor += fl

            q_hi = (num_scale2 * n2 + denom_d2 - 1) // denom_d2
            ce = math.isqrt(q_hi)
            if ce * ce < q_hi:
                ce += 1
            assert ce * ce >= q_hi
            total_ceil += ce
            term_count += 1

        layer_m2 = layer_m1
        layer_m1 = cur

    return {
        "E_exp": E_exp,
        "term_count": term_count,
        "scale_digits": scale_digits,
        "sum_floor_minus_S": total_floor - S,
        "sum_ceil_minus_S": total_ceil - S,
        "strictly_gt_1": total_floor > S,
        "H_scalar_low": H_scalar_low,
    }


def ast_zero_float_audit(filepath):
    with open(filepath, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    float_lits = []
    banned_calls = []
    banned_imports = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits.append((node.lineno, node.value))
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            banned_calls.append((node.lineno, node.func.id))
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            names = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module]
            for nm in names:
                if nm in ("numpy", "scipy", "mpmath", "flint", "decimal"):
                    banned_imports.append((node.lineno, nm))
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            banned_calls.append((node.lineno, "true_div"))
    return {
        "float_literals": len(float_lits),
        "banned_calls_or_div": len(banned_calls),
        "banned_imports": len(banned_imports),
        "clean": (len(float_lits) == 0 and len(banned_calls) == 0 and len(banned_imports) == 0),
    }


def fmt_scaled_diff(diff_int, scale_digits):
    """Format exact integer diff_int / 10^scale_digits in scientific notation using integer arithmetic ONLY."""
    if diff_int == 0:
        return "0"
    sign = "-" if diff_int < 0 else "+"
    val = abs(diff_int)
    s = str(val)
    exp = len(s) - 1 - scale_digits
    mant = s[0] + ("." + s[1:16] if len(s) > 1 else "")
    return f"{sign}{mant}e{exp:+d}"


def main():
    t0 = time.monotonic_ns()
    audit = ast_zero_float_audit(__file__)
    assert audit["clean"], f"AST zero-float audit failed: {audit}"
    print(f"[AST AUDIT] PASS: {audit}", flush=True)

    # 1. Verify SHA-256 of candidate.json
    with open(CERT_PATH, "rb") as fh:
        raw = fh.read()
    sha = hashlib.sha256(raw).hexdigest()
    assert sha == EXPECTED_SHA256, f"SHA mismatch: {sha} != {EXPECTED_SHA256}"
    print(f"[SHA-256] PASS: candidate.json = {sha}", flush=True)

    cert = json.loads(raw.decode("utf-8"))
    den = cert["denominator"]
    mat = [[(entry[0], entry[1]) for entry in row] for row in cert["matrix"]]
    vec = [(entry[0], entry[1]) for entry in cert["vector"]]
    colors = cert["colors"]
    r_frac = Fraction(cert["radius"])
    degree = cert["degree"]
    assert isinstance(den, int) and isinstance(degree, int)
    assert r_frac == Fraction(302825279490987594821834194063173855726, 10 ** 39)

    # 2. Exact unitarity check
    verify_unitarity_exact(mat, den, )
    print(f"[UNITARITY] PASS: exact M^* M = den^2 * I (72-digit denominator)", flush=True)

    # 3. Route A: Exact Gaussian-integer state-space recursion (Herglotz majorant at r_claim)
    t_a = time.monotonic_ns()
    res_a = verify_route_a_state_recursion(mat, den, vec, colors, r_frac.numerator, r_frac.denominator, degree, scale_digits=90)
    dt_a_ms = (time.monotonic_ns() - t_a) // 1000000
    assert res_a["strictly_gt_1"], "Route A Herglotz majorant failed to exceed 1!"
    print(
        f"[ROUTE A — STATE RECURSION HERGLOTZ] PASS ({dt_a_ms} ms): "
        f"{res_a['term_count']} nonconstant terms (deg <= {degree}), "
        f"sum - 1 in [{fmt_scaled_diff(res_a['sum_floor_minus_S'], 90)}, {fmt_scaled_diff(res_a['sum_ceil_minus_S'], 90)}]",
        flush=True,
    )

    # 4. Route B: Independent explicit finite Schur witness f_E at E = 10^50 and r_strict = r_claim - 10^{-42}
    r_strict = r_frac - Fraction(1, 10 ** 42)
    t_b = time.monotonic_ns()
    res_b = verify_route_b_finite_schur(mat, den, vec, r_strict.numerator, r_strict.denominator, degree, E_exp=50, scale_digits=110)
    dt_b_ms = (time.monotonic_ns() - t_b) // 1000000
    assert res_b["strictly_gt_1"], "Route B explicit finite Schur majorant failed to exceed 1!"
    assert res_a["H_low"] == res_b["H_scalar_low"], "Route A vs Route B H_{j,k} cross-check mismatch!"
    print(
        f"[ROUTE B — EXPLICIT SCHUR E=10^50 @ r - 10^-42] PASS ({dt_b_ms} ms): "
        f"{res_b['term_count']} terms (deg <= {degree}), "
        f"sum - 1 in [{fmt_scaled_diff(res_b['sum_floor_minus_S'], 110)}, {fmt_scaled_diff(res_b['sum_ceil_minus_S'], 110)}] > 0; "
        f"Route A == Route B exact H_{{j,k}} match on all deg 1..8!",
        flush=True,
    )

    # 5. Four mandatory red negative controls
    print("\n=== MANDATORY RED NEGATIVE CONTROLS ===", flush=True)

    # Red 1: Lower radius by 10^{-37} (below true crossing ~3.02825279490987594821834194063173855725e-1)
    r_too_small = r_frac - Fraction(1, 10 ** 37)
    res_red1 = verify_route_a_state_recursion(mat, den, vec, colors, r_too_small.numerator, r_too_small.denominator, degree, scale_digits=90)
    red1_pass = (not res_red1["strictly_gt_1"]) and (res_red1["sum_ceil_minus_S"] < 0)
    assert red1_pass, "RED 1 failed: smaller radius was not refused!"
    print(f"  [RED 1 PASS] Radius r - 10^-37 strictly refused (Herglotz sum - 1 <= {fmt_scaled_diff(res_red1['sum_ceil_minus_S'], 90)} < 0).", flush=True)

    # Red 2: Perturb matrix entry M[0][0] by +1 -> unitarity check MUST reject
    mat_bad = [[mat[0][0], mat[0][1]], [mat[1][0], mat[1][1]]]
    mat_bad[0][0] = (mat_bad[0][0][0] + 1, mat_bad[0][0][1])
    red2_pass = False
    try:
        verify_unitarity_exact(mat_bad, den)
    except AssertionError:
        red2_pass = True
    assert red2_pass, "RED 2 failed: perturbed matrix passed unitarity!"
    print("  [RED 2 PASS] 1-unit perturbation to U[0,0] strictly rejected by exact unitarity check.", flush=True)

    # Red 3: Truncate degree to 60 -> finite majorant MUST fail to exceed 1
    res_red3 = verify_route_a_state_recursion(mat, den, vec, colors, r_frac.numerator, r_frac.denominator, 60, scale_digits=90)
    red3_pass = (not res_red3["strictly_gt_1"]) and (res_red3["sum_ceil_minus_S"] < 0)
    assert red3_pass, "RED 3 failed: degree-60 truncation was not refused!"
    print(f"  [RED 3 PASS] Degree-60 truncation strictly refused (sum - 1 <= {fmt_scaled_diff(res_red3['sum_ceil_minus_S'], 90)} < 0).", flush=True)

    # Red 4: Corrupt radius on Route B finite Schur witness (r_claim - 10^{-37}) -> strictly refused
    res_red4 = verify_route_b_finite_schur(mat, den, vec, r_too_small.numerator, r_too_small.denominator, degree, E_exp=50, scale_digits=110)
    red4_pass = (not res_red4["strictly_gt_1"]) and (res_red4["sum_ceil_minus_S"] < 0)
    assert red4_pass, "RED 4 failed: Route B did not refuse r - 10^-37!"
    print(f"  [RED 4 PASS] Route B finite Schur at r - 10^-37 strictly refused (sum - 1 <= {fmt_scaled_diff(res_red4['sum_ceil_minus_S'], 110)} < 0).", flush=True)

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    receipt = {
        "constant": "C_59a",
        "direction": "upper",
        "target_reference": "[Feng2026g]",
        "target_commit": "9202eb38a0f6dd76b556b76de73bbee11bd30a94",
        "certificate_file": "candidate.json",
        "certificate_sha256": sha,
        "claimed_bound_exact": str(r_frac),
        "claimed_bound_decimal": "0.302825279490987594821834194063173855726",
        "strict_schur_radius_exact": str(r_strict),
        "degree": degree,
        "unitarity_exact": True,
        "ast_zero_float_audit": audit,
        "route_a_herglotz": {
            "terms": res_a["term_count"],
            "scale_digits": res_a["scale_digits"],
            "margin_floor_sci": fmt_scaled_diff(res_a["sum_floor_minus_S"], 90),
            "margin_ceil_sci": fmt_scaled_diff(res_a["sum_ceil_minus_S"], 90),
            "strictly_gt_1": res_a["strictly_gt_1"],
            "elapsed_ms": dt_a_ms,
        },
        "route_b_finite_schur_E1e50": {
            "E_exp": 50,
            "terms": res_b["term_count"],
            "scale_digits": res_b["scale_digits"],
            "margin_floor_sci": fmt_scaled_diff(res_b["sum_floor_minus_S"], 110),
            "margin_ceil_sci": fmt_scaled_diff(res_b["sum_ceil_minus_S"], 110),
            "strictly_gt_1": res_b["strictly_gt_1"],
            "route_ab_lowdeg_exact_match": True,
            "elapsed_ms": dt_b_ms,
        },
        "red_controls": {
            "red1_smaller_radius_route_a": red1_pass,
            "red2_unitarity_tamper": red2_pass,
            "red3_deg60_truncation": red3_pass,
            "red4_smaller_radius_route_b": red4_pass,
        },
        "elapsed_ms": elapsed_ms,
        "status": "CERTIFIED_CLEAN_ROOM_REPLAY_PASS",
    }
    with open(RECEIPT_PATH, "w", encoding="utf-8") as f:
        json.dump(receipt, f, indent=2)
    print(f"\nALL CHECKS PASSED in {elapsed_ms} ms! Receipt saved to {RECEIPT_PATH}", flush=True)


if __name__ == "__main__":
    main()
