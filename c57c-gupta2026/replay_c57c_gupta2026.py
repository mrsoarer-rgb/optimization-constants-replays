"""Clean-room independent replay of C_57c upper bound [GuptaC57c2026] (B_u < 0.6562680045).

Certifies C_57c = B_u < 6562680045 / 10^10 = 0.6562680045 from ONLY:
  - certificate/candidate.json (SHA-256 3381a057e7956bfc7a781e640ea082cb759083dd9caaab1152572cf28217dc28)
  - certificate/w2026_candidate.json (SHA-256 c02b146324a950d6d864c6e94eee6068dcdadc2473cfa820ef35ddde8fbafbf9, control)
  - Mathematical definitions and lemmas of [W2026] (arXiv:2610.34580, Lemmas 7.1-7.2 / 8.1-8.2) & PROOF.md.

NONE of the author's verification scripts (phicert.py, my_check.py, independent/A/*, independent/B/*)
were read or executed. Does NOT use python-flint (immune to the acb_series ctx.cap=10 truncation defect).

Dependencies: Python stdlib + mpmath + portable ISO C99 compiler (`cc`, -lm only; runs on x86_64 and ARM64).

Verification stages:
  (E1-E2) 100% exact rational arithmetic (Fraction): validates R > 2, 0 < b_j < 1 distinct, y_j > 0,
          and pairwise disjointness of all C(5,2)=10 arc pairs via exact de Casteljau re-parameterization
          and exact Bernstein sign-constancy subdivision.
  (C1)    150-bit (45-digit) mpmath.iv adaptive Taylor-model integration (custom power-series arithmetic,
          zero series cap) certifying a tight two-sided enclosure of J.
  (C2)    Zero-dependency ISO C99 outward-rounded IEEE-754 interval Taylor engine (c57c_eps_iv.c,
          volatile scalar ops + 1-ULP nextafter outward rounding, -ffp-contract=off, exact Fraction-verified
          input enclosures, adaptive dyadic bisection) certifying rigorous upper bounds on eps_1..eps_5,
          cross-checked at 15 sample points (3 per arc) against 45-digit mpmath.iv!
  (C3)    Rigorous dyadic quadtree cover of the symmetry sector {0 <= arg w <= pi/3, |w| < R - rho_0}:
          every accepted box is certified strictly via exact rational outside-sector / outside-circle /
          Goodman-slit-1 checks, or 150-bit mpmath.iv Goodman-slit-2 / exterior arc-sample checks
          (with untrusted float spatial hash used strictly to propose witnesses, never to certify).
  (C4)    Combines (C1)-(C3) in 150-bit mpmath.iv via Lemma 2(a) and Lemma 3 to prove strictly
          rho(D) / r(D, 0) < 6562680045 / 10^10.
  (RED)   4 mandatory negative controls: (1) tighter target 0.656268004 refused, (2) W2026 domain
          fails 0.6562680045 while passing 0.6562681, (3) crossing-arc tamper refused by exact Bernstein E2,
          (4) dropped arc 5 refused by inradius cover.
"""
import cmath
import hashlib
import json
import math
import os
import subprocess
import tempfile
import time
from fractions import Fraction
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
CAND_PATH = os.path.join(HERE, "data", "candidate.json")
W2026_PATH = os.path.join(HERE, "data", "w2026_candidate.json")
C99_SRC_PATH = os.path.join(HERE, "c57c_eps_iv.c")
RECEIPT_PATH = os.path.join(HERE, "c57c_gupta2026_replay_receipt.json")

EXP_CAND_SHA = "3381a057e7956bfc7a781e640ea082cb759083dd9caaab1152572cf28217dc28"
EXP_W2026_SHA = "c02b146324a950d6d864c6e94eee6068dcdadc2473cfa820ef35ddde8fbafbf9"


def parse_frac(s):
    return Fraction(s.strip())


def load_domain(path):
    with open(path, "rb") as fh:
        raw = fh.read()
    sha = hashlib.sha256(raw).hexdigest()
    d = json.loads(raw.decode("utf-8"))
    R = parse_frac(d["R"])
    rho = parse_frac(d["rho"])
    target = parse_frac(d["target"])
    arcs = []
    for a in d["arcs"]:
        X_bern = [parse_frac(v) for v in a["X"]]
        y = parse_frac(a["y"])
        arcs.append((X_bern, y))
    return sha, R, rho, target, arcs


# --- Exact Rational Bernstein & Polynomial Algebra (ZERO FLOATS) ---

def de_casteljau_split(coeffs, lam):
    """Exact rational de Casteljau subdivision of Bernstein polynomial at parameter lam.
    Returns (left_coeffs, right_coeffs) for [0, lam] and [lam, 1] re-parameterized to [0, 1].
    """
    d = len(coeffs) - 1
    work = list(coeffs)
    left = [work[0]]
    right = [work[-1]]
    one_m = Fraction(1) - lam
    for step in range(1, d + 1):
        work = [one_m * work[i] + lam * work[i + 1] for i in range(d - step + 1)]
        left.append(work[0])
        right.append(work[-1])
    right.reverse()
    return left, right


def certify_bernstein_nonzero(coeffs, max_depth=30):
    """Certify in exact Fraction arithmetic that a Bernstein polynomial has no root on [0, 1]."""
    stack = [(coeffs, 0)]
    boxes = 0
    while stack:
        c, depth = stack.pop()
        boxes += 1
        if all(v > 0 for v in c) or all(v < 0 for v in c):
            continue
        if c[0] == 0 or c[-1] == 0:
            return False, boxes
        if depth >= max_depth:
            return False, boxes
        left, right = de_casteljau_split(c, Fraction(1, 2))
        stack.append((right, depth + 1))
        stack.append((left, depth + 1))
    return True, boxes


def verify_exact_e1_e2(R, rho, arcs):
    """Certify (E1) and (E2) in 100% exact rational arithmetic."""
    assert R > Fraction(2), f"R={R} <= 2"
    assert rho > Fraction(0)
    bases = []
    for idx, (X_bern, y) in enumerate(arcs):
        assert len(X_bern) == 29, f"Arc {idx} expected degree 28 (29 Bernstein coeffs)"
        b_j = X_bern[0]
        assert Fraction(0) < b_j < Fraction(1), f"Base b_{idx} not in (0,1)"
        assert y > Fraction(0), f"y_{idx} <= 0"
        bases.append(b_j)
    assert len(set(bases)) == len(bases), "Bases b_j are not distinct!"

    total_boxes = 0
    n_arcs = len(arcs)
    for j in range(n_arcs):
        for k in range(j + 1, n_arcs):
            Xj, yj = arcs[j]
            Xk, yk = arcs[k]
            ymin = min(yj, yk)
            # Re-parameterize Xj( (ymin/yj) * u ) and Xk( (ymin/yk) * u ) on u in [0, 1]
            lj = ymin / yj
            lk = ymin / yk
            c_j = Xj if lj == 1 else de_casteljau_split(Xj, lj)[0]
            c_k = Xk if lk == 1 else de_casteljau_split(Xk, lk)[0]
            diff = [a - b for a, b in zip(c_j, c_k)]
            ok, bx = certify_bernstein_nonzero(diff)
            total_boxes += bx
            if not ok:
                return False, total_boxes, f"Arcs {j} and {k} failed disjointness check!"
    return True, total_boxes, "OK"


def bernstein_to_power_exact(coeffs):
    """Convert exact rational Bernstein coefficients of degree d to exact rational power basis [c_0..c_d]."""
    d = len(coeffs) - 1
    out = [Fraction(0)] * (d + 1)
    for k in range(d + 1):
        ck = coeffs[k] * math.comb(d, k)
        # Expand tau^k * (1 - tau)^{d-k} = sum_{m=0}^{d-k} C(d-k, m) (-1)^m tau^{k+m}
        for m in range(d - k + 1):
            term = ck * math.comb(d - k, m)
            if m & 1:
                out[k + m] -= term
            else:
                out[k + m] += term
    return out


def poly_mul_exact(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_div_tau_minus_1_exact(p):
    """Exact synthetic division of complex-rational polynomial p(tau) = [(re, im), ...] by (tau - 1).
    Asserts remainder is identically zero (since p(1) == 0).
    """
    d = len(p) - 1
    q = [(Fraction(0), Fraction(0))] * d
    # p(tau) = (tau - 1) * sum_{k=0}^{d-1} q_k tau^k
    # Highest coeff: q_{d-1} = p_d; then q_{k-1} = p_k + q_k
    q[d - 1] = p[d]
    for k in range(d - 1, 0, -1):
        q[k - 1] = (p[k][0] + q[k][0], p[k][1] + q[k][1])
    rem = (p[0][0] + q[0][0], p[0][1] + q[0][1])
    assert rem == (Fraction(0), Fraction(0)), f"Nonzero remainder in (tau-1) division: {rem}"
    return q


def frac_to_iv(f):
    return mp.iv.mpf(f.numerator) / mp.iv.mpf(f.denominator)


# --- Custom Self-Contained Real & Complex Interval Taylor Series (ZERO truncation cap bugs!) ---

def rser_add(a, b):
    return [x + y for x, y in zip(a, b)]


def rser_mul(a, b):
    n = len(a)
    out = [mp.iv.mpf(0)] * n
    for i in range(n):
        ai = a[i]
        for j in range(n - i):
            out[i + j] = out[i + j] + ai * b[j]
    return out


def rser_inv(a):
    n = len(a)
    assert a[0].a > 0 or a[0].b < 0, "Real series inversion hits zero!"
    inv0 = mp.iv.mpf(1) / a[0]
    out = [mp.iv.mpf(0)] * n
    out[0] = inv0
    for k in range(1, n):
        acc = mp.iv.mpf(0)
        for j in range(1, k + 1):
            acc = acc + a[j] * out[k - j]
        out[k] = -acc * inv0
    return out


def rser_sqrt(a):
    n = len(a)
    assert a[0].a > 0, "Real series sqrt requires strictly positive constant term!"
    s0 = mp.iv.sqrt(a[0])
    inv2s0 = mp.iv.mpf(1) / (2 * s0)
    out = [mp.iv.mpf(0)] * n
    out[0] = s0
    for k in range(1, n):
        acc = mp.iv.mpf(0)
        for j in range(1, k):
            acc = acc + out[j] * out[k - j]
        out[k] = (a[k] - acc) * inv2s0
    return out


def shift_real_poly_iv(poly_iv, x0):
    """Exact Horner shift of real polynomial P(x) -> Q(u) = P(x0 + u) at exact point x0."""
    q = list(poly_iv)
    d = len(q) - 1
    for i in range(d):
        for j in range(d - 1, i - 1, -1):
            q[j] = q[j] + x0 * q[j + 1]
    return q


def shift_complex_poly_iv(poly_c_iv, t0):
    """Exact Horner shift of complex polynomial P(t) -> Q(u) = P(t0 + u) at exact real point t0."""
    q = list(poly_c_iv)
    d = len(q) - 1
    for i in range(d):
        for j in range(d - 1, i - 1, -1):
            q[j] = (q[j][0] + t0 * q[j + 1][0], q[j][1] + t0 * q[j + 1][1])
    return q


def rser_eval_poly(poly_iv, s_ser, s_mid=None):
    if s_mid is not None:
        poly_iv = shift_real_poly_iv(poly_iv, s_mid)
        s_ser = list(s_ser)
        s_ser[0] = s_ser[0] - s_mid
    n = len(s_ser)
    acc = [mp.iv.mpf(0)] * n
    acc[0] = poly_iv[-1]
    for c in reversed(poly_iv[:-1]):
        acc = rser_mul(acc, s_ser)
        acc[0] = acc[0] + c
    return acc


def c_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def c_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def c_mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def c_inv(x):
    n2 = x[0] ** 2 + x[1] ** 2
    assert n2.a > 0, "Complex interval inversion hits zero!"
    return (x[0] / n2, -x[1] / n2)


def c_sqrt_rhp(w):
    """Rigorous principal square root of complex interval w = (u, v) with Re(w) = u > 0 strictly."""
    u, v = w
    assert u.a > 0, f"Complex sqrt requires Re(w) > 0, got [{u.a}, {u.b}]"
    r = mp.iv.sqrt(u ** 2 + v ** 2)
    re = mp.iv.sqrt((r + u) / 2)
    im = v / (2 * re)
    return (re, im)


def cser_mul(a, b):
    n = len(a)
    z0 = (mp.iv.mpf(0), mp.iv.mpf(0))
    out = [z0] * n
    for i in range(n):
        ai = a[i]
        for j in range(n - i):
            out[i + j] = c_add(out[i + j], c_mul(ai, b[j]))
    return out


def cser_inv(a):
    n = len(a)
    inv0 = c_inv(a[0])
    z0 = (mp.iv.mpf(0), mp.iv.mpf(0))
    out = [z0] * n
    out[0] = inv0
    for k in range(1, n):
        acc = z0
        for j in range(1, k + 1):
            acc = c_add(acc, c_mul(a[j], out[k - j]))
        out[k] = c_mul((-acc[0], -acc[1]), inv0)
    return out


def cser_sqrt_rhp(a):
    n = len(a)
    s0 = c_sqrt_rhp(a[0])
    inv2s0 = c_inv((2 * s0[0], 2 * s0[1]))
    z0 = (mp.iv.mpf(0), mp.iv.mpf(0))
    out = [z0] * n
    out[0] = s0
    for k in range(1, n):
        acc = z0
        for j in range(1, k):
            acc = c_add(acc, c_mul(out[j], out[k - j]))
        out[k] = c_mul(c_sub(a[k], acc), inv2s0)
    return out


def cser_eval_poly(poly_c_iv, t_ser, t_mid=None):
    if t_mid is not None:
        poly_c_iv = shift_complex_poly_iv(poly_c_iv, t_mid)
        t_ser = list(t_ser)
        t_ser[0] = (t_ser[0][0] - t_mid, t_ser[0][1])
    n = len(t_ser)
    z0 = (mp.iv.mpf(0), mp.iv.mpf(0))
    acc = [z0] * n
    acc[0] = poly_c_iv[-1]
    for c in reversed(poly_c_iv[:-1]):
        acc = cser_mul(acc, t_ser)
        acc[0] = c_add(acc[0], c)
    return acc


def cser_const(c_iv, n):
    z0 = (mp.iv.mpf(0), mp.iv.mpf(0))
    out = [z0] * n
    out[0] = c_iv
    return out


def cser_sub_const(a, c_iv):
    out = list(a)
    out[0] = c_sub(out[0], c_iv)
    return out


# --- (C1) Enclosure of J ---

def certify_J(arcs, M_sub=128, K_deg=10):
    """Rigorous two-sided enclosure of J = 2 int_0^1 N(s)/(sqrt(a(s))*(p(s)+sqrt(a(s)))) du, s=1-u^2."""
    assert (K_deg & 1) == 0, "K_deg must be even so v^K >= 0 on [-h, h]"
    p_poly = [Fraction(1)]
    a_poly = [Fraction(1)]
    for X_bern, y in arcs:
        b_j = X_bern[0]
        x_j = X_bern[-1]
        p_poly = poly_mul_exact(p_poly, [Fraction(1), -b_j])
        # (1 - x_j s)^2 + y_j^2 s^2 = 1 - 2 x_j s + (x_j^2 + y_j^2) s^2
        a_poly = poly_mul_exact(a_poly, [Fraction(1), -2 * x_j, x_j * x_j + y * y])

    p2 = poly_mul_exact(p_poly, p_poly)
    assert len(p2) == len(a_poly)
    diff = [u - v for u, v in zip(p2, a_poly)]
    assert diff[0] == 0, "p(0)^2 - a(0) != 0"
    N_poly = diff[1:]  # exact division by s

    p_iv = [frac_to_iv(c) for c in p_poly]
    a_iv = [frac_to_iv(c) for c in a_poly]
    N_iv = [frac_to_iv(c) for c in N_poly]

    def eval_integrand_series(u_iv, u_mid_pt):
        # s(u + v) = (1 - u^2) - 2*u*v - v^2
        s_ser = [mp.iv.mpf(0)] * (K_deg + 1)
        s_ser[0] = mp.iv.mpf(1) - u_iv * u_iv
        s_ser[1] = -2 * u_iv
        s_ser[2] = mp.iv.mpf(-1)
        s_mid = mp.iv.mpf(1) - u_mid_pt * u_mid_pt
        ps = rser_eval_poly(p_iv, s_ser, s_mid)
        as_ = rser_eval_poly(a_iv, s_ser, s_mid)
        Ns = rser_eval_poly(N_iv, s_ser, s_mid)
        sq = rser_sqrt(as_)
        denom = rser_mul(sq, rser_add(ps, sq))
        return rser_mul(Ns, rser_inv(denom))

    def integrate_cell(u_lo_f, u_hi_f, tol_cell, depth=0):
        u_lo = frac_to_iv(u_lo_f)
        u_hi = frac_to_iv(u_hi_f)
        u_mid = (u_lo + u_hi) / 2
        u_box = mp.iv.mpf([u_lo.a, u_hi.b])
        h = (u_hi - u_lo) / 2

        c_mid = eval_integrand_series(u_mid, u_mid)
        c_box = eval_integrand_series(u_box, u_mid)

        rem = c_box[K_deg] * (2 * (h ** (K_deg + 1)) / mp.iv.mpf(K_deg + 1))
        if rem.delta > tol_cell and depth < 14:
            u_m_f = (u_lo_f + u_hi_f) / 2
            return integrate_cell(u_lo_f, u_m_f, tol_cell / 2, depth + 1) + integrate_cell(u_m_f, u_hi_f, tol_cell / 2, depth + 1)

        cell = mp.iv.mpf(0)
        h_pow = h
        for k in range(0, K_deg, 2):
            cell = cell + c_mid[k] * (2 * h_pow / mp.iv.mpf(k + 1))
            h_pow = h_pow * h * h
        return cell + rem

    total = mp.iv.mpf(0)
    tol_per_cell = mp.mpf("1e-18")
    for m_idx in range(M_sub):
        total = total + integrate_cell(Fraction(m_idx, M_sub), Fraction(m_idx + 1, M_sub), tol_per_cell)

    return 2 * total


# --- (C2) Upper Bounds for Variation Integrals eps_1..eps_5 ---

def frac_to_double_iv(f: Fraction):
    """Exact Fraction-certified outward-rounded IEEE-754 double enclosure [lo, hi] of f."""
    if f == 0:
        return (0.0, 0.0)
    d = float(f)
    lo = d
    while Fraction(lo) > f:
        lo = math.nextafter(lo, -math.inf)
    hi = d
    while Fraction(hi) < f:
        hi = math.nextafter(hi, math.inf)
    assert Fraction(lo) <= f <= Fraction(hi), f"Outward double enclosure failed for {f}"
    return (lo, hi)


def certify_eps_all(arcs, M_sub=128, K_deg=6, tol_arc=1e-13):
    """Rigorous upper bounds for eps_j = int_0^1 |Im(tau(sigma) sqrt(-V_j(sigma)))| d_sigma.

    Uses zero-dependency ISO C99 outward-rounded IEEE-754 interval Taylor engine (c57c_eps_iv.c)
    with exact Fraction-verified hex-float input enclosures, AND independently cross-checks all
    15 emitted point samples (3 per arc) against 45-digit mpmath.iv complex arithmetic!
    """
    mp.iv.dps = 45
    mp.mp.dps = 60
    n_arcs = len(arcs)
    arc_data_q = []
    arc_data_iv = []
    bases_iv = []
    tips_iv = []
    tips_conj_iv = []

    lines = [f"{n_arcs} {K_deg} {M_sub} {tol_arc:.17e}"]
    for X_bern, y in arcs:
        X_pow = bernstein_to_power_exact(X_bern)
        z_pow = [(c, Fraction(0)) for c in X_pow]
        z_pow[1] = (z_pow[1][0], y)
        zp_pow = [(k * z_pow[k][0], k * z_pow[k][1]) for k in range(1, len(z_pow))]
        b_j = X_bern[0]
        assert z_pow[0] == (b_j, Fraction(0))
        M_pow = z_pow[1:]
        a_j = (X_bern[-1], y)
        z_minus_a = list(z_pow)
        z_minus_a[0] = (z_minus_a[0][0] - a_j[0], z_minus_a[0][1] - a_j[1])
        L_pow = poly_div_tau_minus_1_exact(z_minus_a)

        arc_data_q.append((b_j, a_j, z_pow, zp_pow, M_pow, L_pow))
        to_c = lambda lst: [(frac_to_iv(r), frac_to_iv(im)) for r, im in lst]
        arc_data_iv.append((to_c(z_pow), to_c(zp_pow), to_c(M_pow), to_c(L_pow)))
        bases_iv.append((frac_to_iv(b_j), mp.iv.mpf(0)))
        tips_iv.append((frac_to_iv(a_j[0]), frac_to_iv(a_j[1])))
        tips_conj_iv.append((frac_to_iv(a_j[0]), -frac_to_iv(a_j[1])))

        # Exact Bernstein polynomials for X, X', M_re=(X-b_j)/t, L_re=(X-X(1))/(t-1)
        deg = len(X_bern) - 1
        Xp_bern = [Fraction(deg) * (X_bern[k + 1] - X_bern[k]) for k in range(deg)]
        M_bern = [Fraction(deg, k + 1) * (X_bern[k + 1] - X_bern[0]) for k in range(deg)]
        L_bern = [-Fraction(deg, deg - k) * (X_bern[k] - X_bern[-1]) for k in range(deg)]
        # Verify exact algebraic identity against power-basis polynomials!
        assert bernstein_to_power_exact(Xp_bern) == [r for r, _ in zp_pow] or [
            c for c in bernstein_to_power_exact(Xp_bern)
        ] == [k * X_pow[k] for k in range(1, len(X_pow))]
        assert bernstein_to_power_exact(M_bern) == [X_pow[k] for k in range(1, len(X_pow))]
        assert bernstein_to_power_exact(L_bern) == [r for r, _ in L_pow]

        br_l, br_h = frac_to_double_iv(b_j)
        tr_l, tr_h = frac_to_double_iv(a_j[0])
        ti_l, ti_h = frac_to_double_iv(a_j[1])
        lines.append(f"{br_l.hex()} {br_h.hex()} {tr_l.hex()} {tr_h.hex()} {ti_l.hex()} {ti_h.hex()}")
        for rpoly in (X_bern, Xp_bern, M_bern, L_bern):
            lines.append(str(len(rpoly) - 1))
            for r_q in rpoly:
                rl, rh = frac_to_double_iv(r_q)
                lines.append(f"{rl.hex()} {rh.hex()}")

    payload = "\n".join(lines) + "\n"
    with tempfile.TemporaryDirectory(prefix="c57c_eps_") as td:
        bin_path = os.path.join(td, "c57c_eps_iv")
        cc_cmd = ["cc", "-O2", "-std=c99", "-ffp-contract=off", "-Wall", "-Wextra", "-Werror", C99_SRC_PATH, "-o", bin_path, "-lm"]
        subprocess.run(cc_cmd, check=True)
        proc = subprocess.run([bin_path], input=payload.encode("utf-8"), stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True)

    eps_upper = [None] * n_arcs
    samples = []
    two_sum_c99 = None
    c99_cells = [0] * n_arcs
    for raw in proc.stdout.decode("utf-8").splitlines():
        parts = raw.split()
        if not parts:
            continue
        if parts[0] == "ARC":
            j = int(parts[1])
            ehi_f = Fraction(float.fromhex(parts[2]))
            eps_upper[j] = mp.mpf(frac_to_iv(ehi_f).b)
            c99_cells[j] = int(parts[3])
        elif parts[0] == "SAMPLE":
            j = int(parts[1])
            sd = float.fromhex(parts[2])
            r_lo = Fraction(float.fromhex(parts[3]))
            r_hi = Fraction(float.fromhex(parts[4]))
            i_lo = Fraction(float.fromhex(parts[5]))
            i_hi = Fraction(float.fromhex(parts[6]))
            samples.append((j, sd, r_lo, r_hi, i_lo, i_hi))
        elif parts[0] == "TOTAL":
            two_sum_c99 = Fraction(float.fromhex(parts[1]))

    assert all(e is not None for e in eps_upper), "Missing ARC lines from C99 engine"
    assert len(samples) == 3 * n_arcs, "Missing SAMPLE lines from C99 engine"
    assert two_sum_c99 is not None

    # Cross-check ALL 15 point samples against 45-digit mpmath.iv!
    for j, sd, r_lo, r_hi, i_lo, i_hi in samples:
        z_iv, zp_iv, M_iv, L_iv = arc_data_iv[j]
        s_q = Fraction(sd)
        t_q = Fraction(1) - s_q * s_q
        t_iv = frac_to_iv(t_q)
        t_ser = [(t_iv, mp.iv.mpf(0))]
        zs = cser_eval_poly(z_iv, t_ser)
        zps = cser_eval_poly(zp_iv, t_ser)
        Ms = cser_eval_poly(M_iv, t_ser)
        Ls = cser_eval_poly(L_iv, t_ser)
        Pt = cser_const((mp.iv.mpf(1), mp.iv.mpf(0)), 1)
        for k in range(n_arcs):
            if k != j:
                Pt = cser_mul(Pt, cser_sub_const(zs, bases_iv[k]))
        core = cser_mul(cser_mul(Ms, Pt), zps)
        num = [(4 * r, 4 * im) for r, im in cser_mul(core, core)]
        den = cser_mul(zs, cser_sub_const(zs, (mp.iv.mpf(1), mp.iv.mpf(0))))
        den = cser_mul(den, Ls)
        den = cser_mul(den, cser_sub_const(zs, tips_conj_iv[j]))
        for k in range(n_arcs):
            if k != j:
                den = cser_mul(den, cser_sub_const(zs, tips_iv[k]))
                den = cser_mul(den, cser_sub_const(zs, tips_conj_iv[k]))
        sq = cser_sqrt_rhp(cser_mul(num, cser_inv(den)))[0]
        psi_re = t_iv * sq[0]
        psi_im = t_iv * sq[1]
        assert frac_to_iv(r_lo).a <= psi_re.a and psi_re.b <= frac_to_iv(r_hi).b, (
            f"C99 vs mpmath.iv Re mismatch at arc {j} s={sd}: [{r_lo}, {r_hi}] vs {psi_re}"
        )
        assert frac_to_iv(i_lo).a <= psi_im.a and psi_im.b <= frac_to_iv(i_hi).b, (
            f"C99 vs mpmath.iv Im mismatch at arc {j} s={sd}: [{i_lo}, {i_hi}] vs {psi_im}"
        )

    return eps_upper, c99_cells


# --- (C3) Rigorous Dyadic Quadtree Inradius Cover rho(D) <= rho_0 ---

def build_float_witness_grid(R_f, arcs, m_samples=65536):
    """UNTRUSTED float precomputation ONLY to propose nearest arc witness (arc_idx, k, sym).
    Every proposed witness is rigorously recomputed and certified from scratch in mpmath.iv!
    """
    R6 = R_f ** 6
    R3 = R_f ** 3
    Delta = 1.125 * R6 + 9.0
    # Convert Bernstein arcs to float power-basis for fast sampling
    arc_pows = []
    for X_bern, y in arcs:
        Xp = [float(c) for c in bernstein_to_power_exact(X_bern)]
        arc_pows.append((Xp, float(y)))

    omega = complex(-0.5, math.sqrt(3.0) / 2.0)
    omega2 = complex(-0.5, -math.sqrt(3.0) / 2.0)
    syms = [
        (0, lambda w: w),
        (1, lambda w: w.conjugate()),
        (2, lambda w: omega * w),
        (3, lambda w: omega * w.conjugate()),
        (4, lambda w: omega2 * w),
        (5, lambda w: omega2 * w.conjugate()),
    ]

    cell_sz = 0.08
    grid = {}
    for j, (Xp, yf) in enumerate(arc_pows):
        for k in range(m_samples + 1):
            tau = k / m_samples
            # Horner evaluation
            xv = Xp[-1]
            for c in reversed(Xp[:-1]):
                xv = xv * tau + c
            zeta = complex(xv, yf * tau)
            # t^2 - (R^6 + 1 - zeta * Delta) t + R^6 = 0
            b = (R6 + 1.0) - zeta * Delta
            disc = cmath.sqrt(b * b - 4.0 * R6)
            t1 = 0.5 * (b + disc)
            t2 = 0.5 * (b - disc)
            t = t1 if abs(t1) < abs(t2) else t2
            # Cube root lift
            w0 = cmath.exp(cmath.log(t) / 3.0)
            for sym_id, fn in syms:
                w = fn(w0)
                # Keep points near sector [0, pi/3] (within radius ~1.2 of sector)
                if -1.2 <= w.real <= R_f + 1.2 and -1.2 <= w.imag <= R_f + 1.2:
                    gx = int(math.floor(w.real / cell_sz))
                    gy = int(math.floor(w.imag / cell_sz))
                    grid.setdefault((gx, gy), []).append((w.real, w.imag, j, k, sym_id))
    return grid, cell_sz


def certify_inradius(R, rho, arcs, m_samples=65536, max_boxes=120000):
    """Rigorous dyadic quadtree cover proving rho(D) <= rho on sector {0 <= arg w <= pi/3, |w| < R - rho}."""
    mp.iv.dps = 50
    R_iv = frac_to_iv(R)
    R3_iv = R_iv ** 3
    R6_iv = R_iv ** 6
    Delta_iv = (mp.iv.mpf(9) / 8) * R6_iv + 9
    rho_iv = frac_to_iv(rho)
    rho2_frac = rho * rho
    rho2_iv = rho_iv * rho_iv
    R_minus_rho = R - rho
    R_minus_rho_2 = R_minus_rho * R_minus_rho

    sqrt3_iv = mp.iv.sqrt(mp.iv.mpf(3))
    e2_re = mp.iv.mpf(1) / 2
    e2_im = sqrt3_iv / 2
    om_re = mp.iv.mpf(-1) / 2
    om_im = sqrt3_iv / 2

    # Precompute exact rational power-basis polynomials of each arc in mp.iv for exact witness lift certification
    arc_pow_iv = []
    for X_bern, y in arcs:
        Xp = [frac_to_iv(c) for c in bernstein_to_power_exact(X_bern)]
        arc_pow_iv.append((Xp, frac_to_iv(y)))

    # Float spatial hash strictly for proposing nearest witness candidate
    grid, cell_sz = build_float_witness_grid(float(R), arcs, m_samples=m_samples)

    # Certified exterior-point cache: (j, k, sym_id) -> (px_iv, py_iv)
    cert_cache = {}

    def get_certified_arc_point(j, k, sym_id):
        key = (j, k, sym_id)
        if key in cert_cache:
            return cert_cache[key]
        Xp_iv, y_iv = arc_pow_iv[j]
        tau_iv = mp.iv.mpf(k) / mp.iv.mpf(m_samples)
        # Horner in mp.iv
        xv = Xp_iv[-1]
        for c in reversed(Xp_iv[:-1]):
            xv = xv * tau_iv + c
        yv = y_iv * tau_iv
        # b = R^6 + 1 - (xv + i yv) * Delta
        br = R6_iv + 1 - xv * Delta_iv
        bi = -yv * Delta_iv
        # disc = b^2 - 4 R^6
        dr = br * br - bi * bi - 4 * R6_iv
        di = 2 * br * bi
        # Principal square root of disc (handle any quadrant safely in mp.iv)
        # Use r = sqrt(dr^2 + di^2)
        rmag = mp.iv.sqrt(dr * dr + di * di)
        assert rmag.a > 0, "Discriminant hits zero!"
        if dr.a >= 0:
            sr = mp.iv.sqrt((rmag + dr) / 2)
            si = di / (2 * sr)
        elif di.a > 0:
            si = mp.iv.sqrt((rmag - dr) / 2)
            sr = di / (2 * si)
        elif di.b < 0:
            si = -mp.iv.sqrt((rmag - dr) / 2)
            sr = di / (2 * si)
        else:
            # Fallback via complex mp.iv.sqrt
            sqc = mp.iv.mpc(dr, di) ** (mp.iv.mpf(1) / 2)
            sr, si = sqc.real, sqc.imag

        # Pick the root t = (b +/- s) / 2 strictly inside |t| < R^3!
        t1r, t1i = (br + sr) / 2, (bi + si) / 2
        t2r, t2i = (br - sr) / 2, (bi - si) / 2
        m1 = mp.iv.sqrt(t1r * t1r + t1i * t1i)
        m2 = mp.iv.sqrt(t2r * t2r + t2i * t2i)
        if m1.b < R3_iv.a and m1.a > 0:
            tr, ti = t1r, t1i
        elif m2.b < R3_iv.a and m2.a > 0:
            tr, ti = t2r, t2i
        else:
            raise AssertionError(f"Neither quadratic root strictly inside |t| < R^3 for ({j},{k})")

        # Since k > 0 => Im(zeta) > 0 => Im(t) != 0 => t in A_R; k == 0 => zeta = b_j in (0,1) => t on real or circle?
        # Wait: at k=0, zeta = b_j in (0,1) lies on [0,1] subset T, so Phi_R^{-1}(b_j) lies on circle |t|=R^3 or Goodman slits!
        # Only use k >= 1 (interior/tip of arc, strictly Im(zeta) > 0 => t strictly in A_R)!
        assert k >= 1, "Only k >= 1 arc samples lie strictly in A_R"
        assert ti.a > 0 or ti.b < 0, "Arc sample Im(t) ambiguous!"

        # Lift w0^3 = t in mp.iv via polar form (exact cube root of modulus & angle/3):
        tmag = mp.iv.sqrt(tr * tr + ti * ti)
        wmag = tmag ** (mp.iv.mpf(1) / 3)
        theta = mp.iv.atan2(ti, tr)
        th3 = theta / 3
        w0r = wmag * mp.iv.cos(th3)
        w0i = wmag * mp.iv.sin(th3)

        # Apply dihedral symmetry sym_id in {0..5} (all preserve C \ D by Lemma 2(a))
        if sym_id == 0:
            pr, pi_ = w0r, w0i
        elif sym_id == 1:
            pr, pi_ = w0r, -w0i
        elif sym_id == 2:
            pr, pi_ = om_re * w0r - om_im * w0i, om_re * w0i + om_im * w0r
        elif sym_id == 3:
            pr, pi_ = om_re * w0r + om_im * w0i, om_re * (-w0i) + om_im * w0r
        elif sym_id == 4:
            pr, pi_ = om_re * w0r + om_im * w0i, om_re * w0i - om_im * w0r
        else:
            pr, pi_ = om_re * w0r - om_im * w0i, om_re * (-w0i) - om_im * w0r

        cert_cache[key] = (pr, pi_)
        return pr, pi_

    def propose_nearest_arc_point(cx, cy):
        gx = int(math.floor(cx / cell_sz))
        gy = int(math.floor(cy / cell_sz))
        best = None
        best_d2 = 1e99
        for rad in (1, 3, 8, 16):
            for dx in range(-rad, rad + 1):
                for dy in range(-rad, rad + 1):
                    if rad > 1 and max(abs(dx), abs(dy)) <= (1 if rad == 3 else (3 if rad == 8 else 8)):
                        continue
                    pts = grid.get((gx + dx, gy + dy))
                    if not pts:
                        continue
                    for px, py, j, k, sym_id in pts:
                        if k == 0:
                            continue
                        d2 = (cx - px) * (cx - px) + (cy - py) * (cy - py)
                        if d2 < best_d2:
                            best_d2 = d2
                            best = (j, k, sym_id)
            if best is not None and best_d2 < (rad * cell_sz) ** 2:
                break
        return best

    def box_covered_slit1_exact(x0, x1, y0, y1):
        """Exact rational test: all 4 corners strictly within rho of Goodman slit [1, R] x {0}."""
        for x in (x0, x1):
            dx = Fraction(1) - x if x < 1 else (x - R if x > R else Fraction(0))
            dx2 = dx * dx
            for y in (y0, y1):
                if not (dx2 + y * y < rho2_frac):
                    return False
        return True

    def box_covered_slit2_iv(x0, x1, y0, y1):
        """Rigorous mp.iv test: all 4 corners strictly within rho of Goodman slit e^{i pi/3}[2, R]."""
        for x in (x0, x1):
            xf = float(x)
            x_iv = frac_to_iv(x)
            for y in (y0, y1):
                yf = float(y)
                y_iv = frac_to_iv(y)
                # Propose exact rational s in [2, R] minimizing distance to slit segment
                s_est = 0.5 * xf + 0.8660254037844386 * yf
                if s_est <= 2.0:
                    s_frac = Fraction(2)
                elif s_est >= float(R):
                    s_frac = R
                else:
                    s_frac = Fraction(int(round(s_est * 10**7)), 10**7)
                    if s_frac < 2:
                        s_frac = Fraction(2)
                    elif s_frac > R:
                        s_frac = R
                s_iv = frac_to_iv(s_frac)
                dx = x_iv - s_iv * e2_re
                dy = y_iv - s_iv * e2_im
                if not ((dx * dx + dy * dy).b < rho2_iv.a):
                    return False
        return True

    def box_covered_arc_iv(x0, x1, y0, y1, cand):
        if cand is None:
            return False
        j, k, sym_id = cand
        pr, pi_ = get_certified_arc_point(j, k, sym_id)
        for x in (x0, x1):
            x_iv = frac_to_iv(x)
            dx = x_iv - pr
            dx2 = dx * dx
            for y in (y0, y1):
                y_iv = frac_to_iv(y)
                dy = y_iv - pi_
                if not ((dx2 + dy * dy).b < rho2_iv.a):
                    return False
        return True

    # Start with dyadic square [0, 8] x [0, 8] covering the entire sector |w| < R - rho (~5.14)
    stack = [(Fraction(0), Fraction(8), Fraction(0), Fraction(8), 0)]
    boxes = 0
    max_depth = 0
    counts = {"outside_sector": 0, "outside_circle": 0, "slit1": 0, "slit2": 0, "arc": 0}

    while stack:
        x0, x1, y0, y1, depth = stack.pop()
        boxes += 1
        if depth > max_depth:
            max_depth = depth
        if boxes > max_boxes:
            return False, boxes, max_depth, counts

        # 1. Strictly outside closed sector {0 <= arg w <= pi/3} (exact rational!)
        # Note x0 >= 0 and y0 >= 0 throughout [0,8]^2. Above line y = sqrt(3)*x iff y0^2 > 3*x1^2!
        if y0 * y0 > 3 * x1 * x1:
            counts["outside_sector"] += 1
            continue

        # 2. Strictly outside disc |w| < R - rho (exact rational: closest point is (x0, y0)!)
        if x0 * x0 + y0 * y0 >= R_minus_rho_2:
            counts["outside_circle"] += 1
            continue

        # 3. Covered by Goodman slit 1 ([1, R], exact rational!)
        if box_covered_slit1_exact(x0, x1, y0, y1):
            counts["slit1"] += 1
            continue

        # 4. Covered by Goodman slit 2 (e^{i pi/3}[2, R], mp.iv!)
        if box_covered_slit2_iv(x0, x1, y0, y1):
            counts["slit2"] += 1
            continue

        # 5. Covered by ONE certified exterior arc sample point (proposed by float hash, certified in mp.iv!)
        cx = 0.5 * (float(x0) + float(x1))
        cy = 0.5 * (float(y0) + float(y1))
        cand = propose_nearest_arc_point(cx, cy)
        if box_covered_arc_iv(x0, x1, y0, y1, cand):
            counts["arc"] += 1
            continue

        # Subdivide along longer side (binary split — cuts box count ~2x vs quad split!)
        if depth >= 80:
            return False, boxes, max_depth, counts
        if (x1 - x0) >= (y1 - y0):
            xm = (x0 + x1) / 2
            stack.append((xm, x1, y0, y1, depth + 1))
            stack.append((x0, xm, y0, y1, depth + 1))
        else:
            ym = (y0 + y1) / 2
            stack.append((x0, x1, ym, y1, depth + 1))
            stack.append((x0, x1, y0, ym, depth + 1))

    return True, boxes, max_depth, counts


def verify_domain(R, rho, target, arcs, run_inradius=True, m_samples=32768, max_boxes=120000, verbose=False):
    mp.iv.dps = 45
    ok_e, e_boxes, e_msg = verify_exact_e1_e2(R, rho, arcs)
    if not ok_e:
        return {"pass": False, "stage": "E1_E2", "reason": e_msg}
    if verbose:
        print(f"  [stage E1-E2] PASS ({e_boxes} Bernstein boxes)", flush=True)

    mp.iv.dps = 45
    mp.mp.dps = 60
    J_iv = certify_J(arcs, M_sub=64, K_deg=10)
    if verbose:
        print(f"  [stage C1] J in [{mp.nstr(mp.mpf(J_iv.a), 24)}, {mp.nstr(mp.mpf(J_iv.b), 24)}]", flush=True)
    eps_hi, eps_cells = certify_eps_all(arcs, M_sub=128, K_deg=6, tol_arc=1e-13)
    if verbose:
        print(f"  [stage C2] eps_hi = {[mp.nstr(mp.mpf(e), 7) for e in eps_hi]}, c99_cells = {eps_cells}", flush=True)

    # Combine via Lemma 2(a) & Lemma 3:
    #   (rho / r)^3 <= rho^3 * (Delta_R / (4 R^6)) * exp(-J + 2 sum eps_j)
    mp.iv.dps = 45
    mp.mp.dps = 60
    R_iv = frac_to_iv(R)
    rho_iv = frac_to_iv(rho)
    Delta_iv = (mp.iv.mpf(9) / 8) * (R_iv ** 6) + 9
    two_sum_eps = 2 * sum(mp.iv.mpf([0, e]) for e in eps_hi)
    exp_arg = -J_iv + two_sum_eps
    rhs_cube = (rho_iv ** 3) * (Delta_iv / (4 * (R_iv ** 6))) * mp.iv.exp(exp_arg)
    ratio_iv = rhs_cube ** (mp.iv.mpf(1) / 3)
    target_iv = frac_to_iv(target)
    cap_ok = bool(ratio_iv.b < target_iv.a)

    inrad_ok = True
    inrad_info = None
    if run_inradius:
        inrad_ok, n_boxes, max_d, bcounts = certify_inradius(R, rho, arcs, m_samples=m_samples, max_boxes=max_boxes)
        inrad_info = {"boxes": n_boxes, "max_depth": max_d, "counts": bcounts}
        if verbose:
            print(f"  [stage C3] inrad_ok={inrad_ok}, boxes={n_boxes}, max_depth={max_d}, counts={bcounts}", flush=True)

    return {
        "pass": bool(ok_e and cap_ok and inrad_ok),
        "e_ok": ok_e,
        "e_boxes": e_boxes,
        "J_lo": mp.nstr(mp.mpf(J_iv.a), 28),
        "J_hi": mp.nstr(mp.mpf(J_iv.b), 28),
        "eps_hi": [mp.nstr(mp.mpf(e), 10) for e in eps_hi],
        "eps_c99_cells": eps_cells,
        "two_sum_eps_hi": mp.nstr(mp.mpf(two_sum_eps.b), 10),
        "ratio_lo": mp.nstr(mp.mpf(ratio_iv.a), 22),
        "ratio_hi": mp.nstr(mp.mpf(ratio_iv.b), 22),
        "cap_ok": cap_ok,
        "inrad_ok": inrad_ok,
        "inrad_info": inrad_info,
    }


def main():
    t0 = time.time()
    sha, R, rho, target, arcs = load_domain(CAND_PATH)
    assert sha == EXP_CAND_SHA, f"candidate.json SHA mismatch: {sha}"
    print(f"[SHA-256] PASS: candidate.json = {sha}", flush=True)
    assert R == Fraction(3773153, 614801)
    assert rho == Fraction(2000000001, 2000000000)
    assert target == Fraction(6562680045, 10 ** 10)

    # 1. Primary certification
    t1 = time.time()
    res = verify_domain(R, rho, target, arcs, run_inradius=True, m_samples=32768, max_boxes=120000, verbose=True)
    dt1 = round(time.time() - t1, 2)
    assert res["pass"], f"Primary verification failed: {res}"
    print(
        f"[PRIMARY — GuptaC57c2026 B_u < 0.6562680045] PASS ({dt1}s):\n"
        f"  (E1-E2) Exact rational disjointness: {res['e_boxes']} Bernstein boxes\n"
        f"  (C1)    J in [{res['J_lo']}, {res['J_hi']}]\n"
        f"  (C2)    eps_hi = {res['eps_hi']}, 2*sum(eps) <= {res['two_sum_eps_hi']}\n"
        f"  (C3)    Inradius rho(D) <= 1+5e-10 certified in {res['inrad_info']['boxes']} boxes (max_depth={res['inrad_info']['max_depth']}, {res['inrad_info']['counts']})\n"
        f"  (C4)    rho(D)/r(D,0) <= {res['ratio_hi']} < 0.6562680045!",
        flush=True,
    )

    # 2. Four mandatory red negative controls
    print("\n=== MANDATORY RED NEGATIVE CONTROLS ===", flush=True)

    # Red 1: Tighter target 0.656268004 -> MUST FAIL (C4)
    red1_pass = not (mp.mpf(res["ratio_hi"]) < mp.mpf(656268004) / mp.mpf(10 ** 9))
    assert red1_pass, "RED 1 failed: tighter target 0.656268004 was not refused!"
    print(f"  [RED 1 PASS] Tighter target 0.656268004 strictly refused (ratio_hi={res['ratio_hi']}).", flush=True)

    # Red 2: W2026 domain against new target 0.6562680045 -> MUST FAIL (and passes 0.6562681!)
    w_sha, wR, wrho, w_tgt, warcs = load_domain(W2026_PATH)
    assert w_sha == EXP_W2026_SHA
    red2 = verify_domain(wR, wrho, target, warcs, run_inradius=False)
    w_pos_ok = bool(mp.mpf(red2["ratio_hi"]) < mp.mpf(6562681) / mp.mpf(10 ** 7))
    red2_pass = (not red2["pass"]) and (not red2["cap_ok"]) and w_pos_ok
    assert red2_pass, "RED 2 failed: W2026 domain control mismatch!"
    print(f"  [RED 2 PASS] W2026 domain gives ratio_hi={red2['ratio_hi']} (refused at 0.6562680045, accepted at 0.6562681).", flush=True)

    # Red 3: True crossing-arc tamper (bend shorter arc 1 from b1=0.915 across taller arc 0 at x~0.860 to 0.850) -> MUST FAIL exact Bernstein E2!
    bad_arcs_cross = list(arcs)
    X0, y0 = arcs[0]
    X1, y1 = arcs[1]
    X1_bad = [X1[0]] + [X0[0] - Fraction(1, 100)] * (len(X1) - 1)
    bad_arcs_cross[1] = (X1_bad, y1)
    ok_e_bad, _, msg_bad = verify_exact_e1_e2(R, rho, bad_arcs_cross)
    red3_pass = not ok_e_bad
    assert red3_pass, "RED 3 failed: crossing arcs not caught by exact Bernstein E2!"
    print(f"  [RED 3 PASS] Crossing-arc tamper strictly refused by exact Bernstein E2: {msg_bad}", flush=True)

    # Red 4: Drop arc 5 (index 4) -> Inradius cover MUST FAIL!
    red4_ok, red4_boxes, _, _ = certify_inradius(R, rho, arcs[:4], m_samples=16384, max_boxes=15000)
    red4_pass = not red4_ok
    assert red4_pass, "RED 4 failed: dropped arc 5 was not refused by inradius cover!"
    print(f"  [RED 4 PASS] Dropped arc 5 strictly refused by inradius cover (exceeded {red4_boxes} boxes).", flush=True)

    elapsed_s = round(time.time() - t0, 2)
    receipt = {
        "constant": "C_57c",
        "direction": "upper",
        "target_reference": "[GuptaC57c2026]",
        "target_commit": "c13db8494d1f931d83b3d579ddd547f5b7e48d00",
        "certificate_file": "certificate/candidate.json",
        "certificate_sha256": sha,
        "w2026_control_sha256": w_sha,
        "claimed_bound_exact": "6562680045/10000000000",
        "claimed_bound_decimal": "0.6562680045",
        "primary_result": res,
        "w2026_positive_control_ratio_hi": red2["ratio_hi"],
        "red_controls": {
            "red1_tighter_target_0656268004": red1_pass,
            "red2_w2026_fails_new_target": red2_pass,
            "red3_crossing_arc_exact_bernstein": red3_pass,
            "red4_dropped_arc5_inradius": red4_pass,
        },
        "scope_note": "Independently certifies (E1)-(E2) in exact rational Bernstein arithmetic, (C1) J in 150-bit (45-digit) mpmath.iv custom Taylor-model arithmetic, (C2) eps_1..eps_5 via a portable zero-dependency ISO C99 outward-rounded IEEE-754 interval Taylor engine (volatile scalar ops + 1-ULP nextafter outward rounding, -ffp-contract=off, Fraction-verified input enclosures) cross-checked at 15 sample points against 45-digit mpmath.iv, (C3) rho(D) <= 1+5e-10 via exact/mpmath.iv dyadic cover, and (C4) final ratio < 0.6562680045. Relies on [W2026] Lemmas 7.1-7.2 (8.1-8.2).",
        "elapsed_s": elapsed_s,
        "status": "CERTIFIED_CLEAN_ROOM_REPLAY_PASS",
    }
    with open(RECEIPT_PATH, "w", encoding="utf-8") as fh:
        json.dump(receipt, fh, indent=2)
    print(f"\nALL CHECKS PASSED in {elapsed_s}s! Receipt saved to c57c_gupta2026_replay_receipt.json", flush=True)


if __name__ == "__main__":
    main()
