#!/usr/bin/env python3
"""Standalone zero-float pure-stdlib-Python exact verifier for C_59a (bidisc Bohr radius).

Verifies a truncated Agler-Herglotz matrix-cube lower-bound certificate in 100% exact
integer and rational arithmetic (ZERO floating-point operations, ZERO external libraries):

1. Schema & strict integer/rational validation (rejects floats, booleans, missing blocks).
2. Reconstructs exact symmetric swap-invariant Z_0, swap-equivariant Z_m, and symmetric
   P_m, Q_m for all m = 3..N-1, asserting exact swap symmetry Z_0[sw(p), sw(q)] == Z_0[p, q]
   and Z_{sw(m)}[p, q] == Z_m[sw(p), sw(q)].
3. Verifies exact rational Newman discrete-Parseval tail bound:
     sum_{n >= K+1} 2 * sqrt(n) * r^n <= tail_upper
   using certified integer square-root upper enclosures (s_n^2 >= n * 10^24) for K+1 <= n <= N_cut
   and the exact geometric majorant 2 * r^M * (M - (M-1)*r) / (1-r)^2 for n >= M = N_cut+1,
   and verifies B + tail_upper < 1 strictly in exact Fraction arithmetic.
4. Verifies strict positive definiteness (Hermitian PD over C^n) of:
   - Main LMI M = D_1(Z_0) - sum_{m=3}^{N-1} (P_m + Q_m) (scaled by 2 * S * q_r), and
   - ALL (N - 3) Matrix-Cube blocks C_m = [[P_m, D_1(Z_m)], [D_1(Z_m)^T, Q_m]]
     (scaled by 2 * S and diagonally congruent by E_m = diag(1, ..., q_r^{deg(m)} at idx N, ..., 1))
   via exact lower-triangular integer congruence G = V * M_int * V^T with V[i][i] > 0
   and strict diagonal dominance G[i][i] > sum_{j != i} |G[i][j]| for every row i.
"""
from __future__ import annotations

import argparse
import copy
import gzip
import hashlib
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from operator import mul


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _assert_exact_int(x, label: str) -> int:
    if isinstance(x, bool) or not isinstance(x, int):
        raise ValueError(f"Non-integer value for {label}: {type(x).__name__}")
    return x


def _check_no_floats(obj, path: str = "root") -> None:
    if isinstance(obj, float):
        raise ValueError(f"Float forbidden in certificate at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k == "summary":
                continue
            _check_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            if isinstance(v, (dict, list, float)):
                _check_no_floats(v, f"{path}[{i}]")


def exact_newman_tail_upper(K: int, R: Fraction, N_cut: int = 60) -> Fraction:
    """Exact rational upper bound on sum_{n=K+1}^inf 2 * sqrt(n) * R^n."""
    if not (Fraction(0) < R < Fraction(1)):
        raise ValueError(f"Radius must lie in (0, 1), got {R}")
    if N_cut < K + 1:
        raise ValueError(f"N_cut={N_cut} must be >= K+1={K+1}")
    scale = 10**12
    scale2 = scale * scale
    tot = Fraction(0)
    r_pow = R ** (K + 1)
    for n in range(K + 1, N_cut + 1):
        s_n = math.isqrt(n * scale2)
        if s_n * s_n < n * scale2:
            s_n += 1
        if s_n * s_n < n * scale2:
            raise AssertionError("isqrt upper bound failed")
        tot += Fraction(2 * s_n, scale) * r_pow
        r_pow *= R
    M = N_cut + 1
    geo = Fraction(2) * r_pow * (M - (M - 1) * R) / ((1 - R) ** 2)
    return tot + geo


def verify_congruence_spd_exact(M: list[list[int]], V_lower: list[list[int]], name: str) -> tuple[bool, str]:
    """100% exact integer verification that symmetric M is strictly PD via G = V * M * V^T."""
    n = len(M)
    if len(V_lower) != n:
        return False, f"{name}: V_lower row count {len(V_lower)} != {n}"
    for i in range(n):
        row_m = M[i]
        if len(row_m) != n:
            return False, f"{name}: M row {i} length != {n}"
        row_v = V_lower[i]
        if len(row_v) != i + 1:
            return False, f"{name}: V_lower row {i} length {len(row_v)} != {i+1}"
        if _assert_exact_int(row_v[i], f"{name}.V[{i}][{i}]") <= 0:
            return False, f"{name}: non-positive diagonal V[{i}][{i}] = {row_v[i]}"
        # Check exact symmetry of M on upper triangle
        for j in range(i + 1, n):
            if row_m[j] != M[j][i]:
                return False, f"{name}: M not symmetric at ({i},{j})"

    # T = V * M  (T[i][k] = sum_{j=0..i} V[i][j] * M[k][j], using M symmetric!)
    T = [[sum(map(mul, V_lower[i], M[k])) for k in range(n)] for i in range(n)]

    # G = T * V^T, check G[i][i] > sum_{k != i} |G[i][k]| for every row i!
    # Exploit symmetry: compute G_upper[i][k] for k >= i, then sum off-diagonals!
    off_sums = [0] * n
    diags = [0] * n
    for i in range(n):
        Ti = T[i]
        g_ii = sum(map(mul, V_lower[i], Ti))
        if g_ii <= 0:
            return False, f"{name}: G[{i}][{i}] = {g_ii} <= 0"
        diags[i] = g_ii
        for k in range(i + 1, n):
            g_ik = sum(map(mul, V_lower[k], Ti))
            ag = -g_ik if g_ik < 0 else g_ik
            off_sums[i] += ag
            off_sums[k] += ag

    worst_num = None
    worst_den = None
    for i in range(n):
        margin = diags[i] - off_sums[i]
        if margin <= 0:
            return False, f"{name}: row {i} fails strict diagonal dominance (G_ii={diags[i]}, off_sum={off_sums[i]})"
        if worst_num is None or margin * worst_den < worst_num * diags[i]:
            worst_num = margin
            worst_den = diags[i]

    # Exact rational lower bound on min margin ratio (10 decimal digits via integer division)
    ratio_10 = (worst_num * (10**10)) // worst_den
    return True, f"0.{ratio_10:010d}" if ratio_10 < 10**10 else "1.0000000000"


def _cube_worker(args):
    m, C_sc, V_m = args
    ok, info = verify_congruence_spd_exact(C_sc, V_m, f"Cube[{m}]")
    return m, ok, info


def load_cert(path: str) -> dict:
    if path.endswith(".gz"):
        with gzip.open(path, "rt", encoding="utf-8") as f:
            return json.load(f)
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)


def verify_certificate_dict(cert: dict, n_workers: int = 6, verbose: bool = True) -> dict:
    t0 = time.time()
    if cert.get("format") != "c59a-agler-matrix-cube-exact-int-v1":
        raise ValueError(f"Unsupported format: {cert.get('format')!r}")
    _check_no_floats(cert)

    K = _assert_exact_int(cert["K"], "K")
    N_expected = (K + 1) * (K + 2) // 2
    N = _assert_exact_int(cert["N"], "N")
    if N != N_expected:
        raise ValueError(f"N={N} != (K+1)(K+2)/2={N_expected}")

    pr = _assert_exact_int(cert["r_num"], "r_num")
    qr = _assert_exact_int(cert["r_den"], "r_den")
    if pr <= 0 or qr <= 0 or pr >= qr:
        raise ValueError(f"Invalid radius {pr}/{qr}")
    R = Fraction(pr, qr)
    if cert.get("radius") != f"{pr}/{qr}":
        raise ValueError(f"radius string mismatch: {cert.get('radius')} vs {pr}/{qr}")

    shift_bits = _assert_exact_int(cert["shift_bits"], "shift_bits")
    if shift_bits < 1:
        raise ValueError("shift_bits must be >= 1")
    S = 1 << shift_bits

    B_int = _assert_exact_int(cert["B_int"], "B_int")
    B_exact = Fraction(B_int, S)
    N_cut = _assert_exact_int(cert.get("tail_N_cut", 60), "tail_N_cut")
    tail_exact = exact_newman_tail_upper(K, R, N_cut=N_cut)
    slack_exact = Fraction(1) - B_exact - tail_exact

    if slack_exact <= 0:
        raise ValueError(f"Slack <= 0: B={B_exact}, tail={tail_exact}, slack={slack_exact}")

    # Verify index list I matches canonical total-degree order [(a, d-a) for d in 0..K for a in d..0]
    I_canon = [(a, d - a) for d in range(K + 1) for a in range(d, -1, -1)]
    I_cert = [tuple(_assert_exact_int(t, "I") for t in row) for row in cert["I"]]
    if I_cert != I_canon:
        raise ValueError("Index table I does not match canonical total-degree order")
    I = I_canon
    sw = [I.index((b, a)) for a, b in I]
    up = [I.index((a + 1, b)) if a + b < K else -1 for a, b in I]
    deg = [a + b for a, b in I]

    # Reconstruct Z0_int (1 <= p, q < N) with exact swap invariance & symmetry
    z0_canon = cert["Z0_canon"]
    Z0_int = [[0] * N for _ in range(N)]
    for p in range(1, N):
        for q in range(1, N):
            k1 = (p, q) if p <= q else (q, p)
            k2 = (sw[p], sw[q]) if sw[p] <= sw[q] else (sw[q], sw[p])
            k = k1 if k1 <= k2 else k2
            key = f"{k[0]},{k[1]}"
            if key not in z0_canon:
                raise ValueError(f"Missing Z0_canon key {key}")
            Z0_int[p][q] = _assert_exact_int(z0_canon[key], f"Z0_canon[{key}]")

    # Explicitly assert swap invariance & symmetry of Z0_int
    for p in range(1, N):
        for q in range(1, N):
            if not (Z0_int[p][q] == Z0_int[q][p] == Z0_int[sw[p]][sw[q]]):
                raise ValueError(f"Z0 swap/symmetry violation at ({p},{q})")

    # Reconstruct Zm_int (m = 3..N-1) with exact swap equivariance Z_{sw[m]}[p,q] = Z_m[sw[p],sw[q]]
    zm_blocks = cert["Zm_blocks"]
    Zm_int = {}
    for m in range(3, N):
        Zm_int[m] = [[0] * N for _ in range(N)]
        if m <= sw[m]:
            key = str(m)
            if key not in zm_blocks:
                raise ValueError(f"Missing Zm_blocks[{key}]")
            blk = zm_blocks[key]
            if len(blk) != N - 1:
                raise ValueError(f"Zm_blocks[{key}] bad row count")
            for p in range(1, N):
                row = blk[p - 1]
                if len(row) != N - 1:
                    raise ValueError(f"Zm_blocks[{key}][{p-1}] bad col count")
                for q in range(1, N):
                    Zm_int[m][p][q] = _assert_exact_int(row[q - 1], f"Zm[{m}][{p}][{q}]")
    # Populate sw[m] < m and verify exact equivariance everywhere (including self-dual m == sw[m]!)
    for m in range(3, N):
        if m > sw[m]:
            sm = sw[m]
            for p in range(1, N):
                for q in range(1, N):
                    Zm_int[m][p][q] = Zm_int[sm][sw[p]][sw[q]]
    for m in range(3, N):
        sm = sw[m]
        for p in range(1, N):
            for q in range(1, N):
                if Zm_int[m][p][q] != Zm_int[sm][sw[p]][sw[q]]:
                    raise ValueError(f"Zm swap-equivariance violation at m={m}, ({p},{q})")

    # Reconstruct Pm_int and Qm_int for ALL m = 3..N-1 (require EVERY block present!)
    pm_upper = cert["Pm_upper"]
    qm_upper = cert["Qm_upper"]
    v_cubes = cert["V_cubes_lower"]
    expected_tri = N * (N + 1) // 2
    Pm_int, Qm_int = {}, {}
    for m in range(3, N):
        ks = str(m)
        if ks not in pm_upper or ks not in qm_upper or ks not in v_cubes:
            raise ValueError(f"Missing cube block m={m} in Pm_upper/Qm_upper/V_cubes_lower")
        pu = pm_upper[ks]
        qu = qm_upper[ks]
        if len(pu) != expected_tri or len(qu) != expected_tri:
            raise ValueError(f"Bad upper-triangle length for block m={m}")
        Pm = [[0] * N for _ in range(N)]
        Qm = [[0] * N for _ in range(N)]
        idx = 0
        for p in range(N):
            for q in range(p, N):
                vp = _assert_exact_int(pu[idx], f"Pm[{m}][{idx}]")
                vq = _assert_exact_int(qu[idx], f"Qm[{m}][{idx}]")
                Pm[p][q] = Pm[q][p] = vp
                Qm[p][q] = Qm[q][p] = vq
                idx += 1
        Pm_int[m] = Pm
        Qm_int[m] = Qm

    # Build exact integer Main matrix (scaled by 2 * S * qr):
    Z0_sc = [[Z0_int[p][q] * 2 * qr for q in range(N)] for p in range(N)]
    Z0_sc[0][0] = -B_int * qr
    Z0_sc[0][1] = Z0_sc[1][0] = pr * S
    Z0_sc[0][2] = Z0_sc[2][0] = pr * S
    Main_sc = [[-Z0_sc[p][q] for q in range(N)] for p in range(N)]
    for p in range(N):
        if up[p] < 0:
            continue
        up_p = up[p]
        for q in range(N):
            if up[q] < 0:
                continue
            Main_sc[p][q] += Z0_sc[up_p][up[q]]
    for m in range(3, N):
        Pm = Pm_int[m]
        Qm = Qm_int[m]
        for p in range(N):
            for q in range(N):
                Main_sc[p][q] -= (Pm[p][q] + Qm[p][q]) * 2 * qr

    t_m = time.time()
    ok_m, marg_m = verify_congruence_spd_exact(Main_sc, cert["V_main_lower"], "Main")
    if not ok_m:
        raise ValueError(f"Main LMI SPD check FAILED: {marg_m}")
    t_main = time.time() - t_m

    # Build all (N - 3) exact integer diagonally-congruent Cube blocks and verify in parallel
    jobs = []
    for m in range(3, N):
        dm = deg[m]
        qpow = qr ** dm
        ppow = pr ** dm
        Pm = Pm_int[m]
        Qm = Qm_int[m]
        Zm = Zm_int[m]
        C_sc = [[0] * (2 * N) for _ in range(2 * N)]
        for p in range(N):
            up_p = up[p]
            for q in range(N):
                C_sc[p][q] = 2 * Pm[p][q]
                C_sc[N + p][N + q] = 2 * Qm[p][q]
                d_pq = -2 * Zm[p][q]
                if up_p >= 0 and up[q] >= 0:
                    d_pq += 2 * Zm[up_p][up[q]]
                C_sc[p][N + q] = d_pq
                C_sc[N + q][p] = d_pq
        for i in range(2 * N):
            C_sc[N][i] *= qpow
            C_sc[i][N] *= qpow
        C_sc[m][N] -= S * ppow
        C_sc[N][m] -= S * ppow
        jobs.append((m, C_sc, v_cubes[str(m)]))

    t_c = time.time()
    cube_margins = {}
    if n_workers > 1:
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for m, ok, info in ex.map(_cube_worker, jobs):
                if not ok:
                    raise ValueError(f"Cube block m={m} SPD check FAILED: {info}")
                cube_margins[m] = info
    else:
        for job in jobs:
            m, ok, info = _cube_worker(job)
            if not ok:
                raise ValueError(f"Cube block m={m} SPD check FAILED: {info}")
            cube_margins[m] = info
    t_cubes = time.time() - t_c

    min_cube_margin = min(cube_margins.values())
    # Exact decimal formatting (15 digits) without float():
    def frac_dec(fr: Fraction, digits: int = 15) -> str:
        sign = "-" if fr < 0 else ""
        fr = abs(fr)
        scaled = (fr.numerator * (10**digits)) // fr.denominator
        ip = scaled // (10**digits)
        fp = scaled % (10**digits)
        return f"{sign}{ip}.{fp:0{digits}d}"

    res = {
        "verified": True,
        "K": K,
        "N": N,
        "radius": f"{pr}/{qr}",
        "radius_dec15": frac_dec(R, 15),
        "B_exact": f"{B_exact.numerator}/{B_exact.denominator}",
        "B_dec15": frac_dec(B_exact, 15),
        "tail_exact": f"{tail_exact.numerator}/{tail_exact.denominator}",
        "tail_dec15": frac_dec(tail_exact, 15),
        "slack_exact": f"{slack_exact.numerator}/{slack_exact.denominator}",
        "slack_dec15": frac_dec(slack_exact, 15),
        "main_min_margin_str": marg_m,
        "cube_blocks_verified": len(cube_margins),
        "cube_min_margin_str": min_cube_margin,
        "elapsed_main_sec": round(t_main, 3),
        "elapsed_cubes_sec": round(t_cubes, 3),
        "elapsed_total_sec": round(time.time() - t0, 3),
    }
    if verbose:
        print(f"PASS: K={K} (N={N}), r={pr}/{qr} = {res['radius_dec15']}...")
        print(f"  B     = {res['B_dec15']}...")
        print(f"  tail  = {res['tail_dec15']}...")
        print(f"  slack = {res['slack_dec15']}... (> 0 EXACT)")
        print(f"  Main ({N}x{N}) EXACT SPD: PASS (min diag-dom margin >= {marg_m}) [{t_main:.2f}s]")
        print(f"  All {len(cube_margins)}/{N-3} Cube blocks ({2*N}x{2*N}) EXACT SPD: PASS (min margin >= {min_cube_margin}) [{t_cubes:.2f}s]")
        print(f"  Total pure-stdlib zero-float verification time: {res['elapsed_total_sec']:.2f}s")
    return res


def run_red_controls(cert: dict, n_workers: int = 4) -> list[dict]:
    """Run 5 mandatory hostile negative controls; EVERY control MUST be rejected."""
    results = []

    def expect_reject(name: str, mutate_fn):
        c2 = copy.deepcopy(cert)
        mutate_fn(c2)
        try:
            verify_certificate_dict(c2, n_workers=n_workers, verbose=False)
        except Exception as e:
            results.append({"control": name, "rejected": True, "reason": str(e)})
            print(f"  [RED CONTROL PASS] {name}: REJECTED -> {e}")
            return
        raise RuntimeError(f"RED CONTROL FAILED (unexpectedly accepted!): {name}")

    # 1. Bump radius above upper-bound ceiling (r = 30282528/100000000 > K_2)
    def mut_r_bump(c):
        c["r_num"] = 30282528
        c["r_den"] = 100000000
        c["radius"] = "30282528/100000000"

    # 2. Flip / perturb 1 matrix entry in P_3 diagonal
    def mut_flip_entry(c):
        c["Pm_upper"]["3"][0] = -abs(c["Pm_upper"]["3"][0]) - 10**12

    # 3. Drop 1 cube block (m = 3)
    def mut_drop_cube(c):
        del c["Pm_upper"]["3"]

    # 4. Tamper V_main diagonal to 0 (singular congruence matrix)
    def mut_bad_v_diag(c):
        c["V_main_lower"][0][0] = 0

    # 5. Inject a float into Z0_canon
    def mut_float_inject(c):
        k0 = next(iter(c["Z0_canon"]))
        c["Z0_canon"][k0] = float(c["Z0_canon"][k0])

    expect_reject("r_bump_above_ceiling", mut_r_bump)
    expect_reject("flip_single_matrix_entry", mut_flip_entry)
    expect_reject("drop_single_cube_block", mut_drop_cube)
    expect_reject("tamper_V_diagonal_zero", mut_bad_v_diag)
    expect_reject("inject_float_into_json", mut_float_inject)
    return results


def main() -> None:
    ap = argparse.ArgumentParser(description="Zero-float exact stdlib verifier for C_59a.")
    ap.add_argument("cert_path")
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--red-controls", action="store_true")
    ap.add_argument("--out-receipt", type=str, default="")
    args = ap.parse_args()

    cert_sha = sha256_file(args.cert_path)
    cert = load_cert(args.cert_path)
    res = verify_certificate_dict(cert, n_workers=args.workers, verbose=True)
    res["cert_file"] = os.path.basename(args.cert_path)
    res["cert_sha256"] = cert_sha
    if args.red_controls:
        print("\n=== RUNNING 5 MANDATORY RED NEGATIVE CONTROLS ===")
        res["red_controls"] = run_red_controls(cert, n_workers=min(4, args.workers))
        print(f"ALL {len(res['red_controls'])}/5 RED CONTROLS REJECTED AS REQUIRED.")
    if args.out_receipt:
        with open(args.out_receipt, "w", encoding="utf-8") as f:
            json.dump(res, f, indent=2)
            f.write("\n")
        print(f"Wrote verification receipt -> {args.out_receipt}")


if __name__ == "__main__":
    main()
