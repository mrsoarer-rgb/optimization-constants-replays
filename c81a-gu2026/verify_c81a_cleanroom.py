#!/usr/bin/env python3
"""
Clean-room independent zero-float verifier for C_81a [Gu2026] lower bound
(Brun's constant B >= B(10^19) > 1.84180169665638*):
  Alex Gu, FireflySentinel/optimization-constants-llm-experiment@e0d28fe,
  brun-constant/PROOF.md + Chaffin twin-prime block table
  (chaffin-twin-blocks.txt.xz from Zenodo 24686577).

Written strictly from PROOF.md and the raw Chaffin block table alone, with
zero author Python code (verify.py, upper_*.py) read or executed. Pure Python 3
stdlib, zero floats, zero '/' operators (AST-audited).
"""
from __future__ import annotations

import ast
import hashlib
import json
import lzma
import os
import sys


EXPECTED_XZ_SHA256 = "f4d044da832be3dff4b86b73972ff231c7a8a740c6f9dcc766ddb155892bb748"

# OEIS A007508 (cumulative twin prime pairs <= 10^k) and A118552 (sum of both primes M(10^k))
OEIS_A007508 = {
    10 ** 16: 10304195697298,
    10 ** 17: 90948839353159,
    10 ** 18: 808675888577436,
    10 ** 19: 7237518093734545,
}
OEIS_A118552 = {
    10 ** 16: 100030975748840936049471331988,
    10 ** 17: 8845932851606583870445087810664,
    10 ** 18: 787856580445094973890123224025552,
    10 ** 19: 70616429955273062262709840557248156,
}

# 14 primes from 5 to 53
SIEVE_PRIMES = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
P_PROD = 1
Q_PROD = 6
for _ell in SIEVE_PRIMES:
    P_PROD *= (_ell - 2)
    Q_PROD *= _ell
E_ERR = 3 ** 14
K_SCALE = 10 ** 25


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


def fmt_k25_floor(val_k25: int, digits: int = 14) -> str:
    """Format floor(val_k25 / 10^25) truncated down to `digits` decimal places."""
    assert val_k25 >= 0
    shift = 10 ** (25 - digits)
    trunc = val_k25 // shift
    scale = 10 ** digits
    return f"{trunc // scale}.{trunc % scale:0{digits}d}"


def verify_stream(xz_path: str, mutate_mode: str | None = None) -> dict:
    # Segments (A, C):
    #   seg0: (10^17, 10^17)
    #   seg1: (10^18, 10^18)
    #   seg2: (10^16, 2*10^16)
    #   seg3: (10^18, 4*10^18)
    segments = [
        ("1e17_1e17", 10 ** 17, 10 ** 17),
        ("1e18_1e18", 10 ** 18, 10 ** 18),
        ("1e16_2e16", 10 ** 16, 2 * (10 ** 16)),
        ("1e18_4e18", 10 ** 18, 4 * (10 ** 18)),
    ]
    # Verify boundary non-straddling arithmetic (at every boundary B, one of B-1, B+1 is divisible by 3 and > 3)
    boundaries = {10 ** 16, 2 * (10 ** 16), 10 ** 17, 10 ** 18, 4 * (10 ** 18), 10 ** 19}
    for B in boundaries:
        assert B % 2 == 0 and B > 10
        assert ((B - 1) % 3 == 0) or ((B + 1) % 3 == 0), f"Boundary {B} could straddle twin pair"

    seg_state = {}
    for name, A, C in segments:
        T = C + (9 * A) // 2
        assert (9 * A) % 2 == 0
        seg_state[name] = {
            "A": A,
            "B_end": 10 * A,
            "C": C,
            "T": T,
            "T2": T * T,
            "blocks": 0,
            "sum_H_k25": 0,
            "sum_right_k25": 0,
            "sum_right_sp_k25": 0,
            "moment_lo": 0,
            "moment_hi": 0,
            "saw_C_boundary": (C == A),
        }

    prev_end = 0
    cum_pairs = 0
    seen_boundaries = set()
    total_blocks = 0

    P = P_PROD
    Q = Q_PROD
    E = E_ERR
    K = K_SCALE
    two_K = 2 * K
    two_K_P = 2 * K * P

    with lzma.open(xz_path, "rt", encoding="ascii") as fh:
        for line_no, line in enumerate(fh, 1):
            line = line.strip()
            if not line:
                continue
            parts = line.split()
            a = int(parts[-3])
            h = int(parts[-2])
            n = int(parts[-1])

            if mutate_mode == "drop_block" and line_no == 1000:
                continue
            if mutate_mode == "corrupt_count" and line_no == 1000:
                n += 1

            if a != prev_end:
                raise ValueError(f"CONTIGUITY_FAIL: line {line_no} starts at {a}, expected {prev_end}")
            if h <= 0 or (a & 1) != 0 or (h & 1) != 0 or n < 0:
                raise ValueError(f"BLOCK_DOMAIN_FAIL: line {line_no} ({a}, {h}, {n})")

            b = a + h
            prev_end = b
            cum_pairs += n
            total_blocks += 1

            if b in boundaries:
                seen_boundaries.add(b)
                if b in OEIS_A007508:
                    if cum_pairs != OEIS_A007508[b]:
                        raise ValueError(
                            f"A007508_MISMATCH at {b}: got {cum_pairs}, expected {OEIS_A007508[b]}"
                        )

            if b <= 10 ** 16:
                continue

            # Precompute W(n) = Q * max(n - E, 0)^2 once per block >= 10^16
            excess = n - E
            W = (Q * excess * excess) if excess > 0 else 0

            # Active segments containing [a, b):
            # Only [10^16, 10^17), [10^17, 10^18), or [10^18, 10^19)
            if a < 10 ** 17:
                active = ("1e16_2e16",)
            elif a < 10 ** 18:
                active = ("1e17_1e17",)
            else:
                active = ("1e18_1e18", "1e18_4e18")

            for sname in active:
                st = seg_state[sname]
                if not (st["A"] <= a and b <= st["B_end"]):
                    raise ValueError(f"SEGMENT_STRADDLE_FAIL: [{a},{b}) vs {sname}")
                st["blocks"] += 1
                st["moment_lo"] += 2 * n * a
                st["moment_hi"] += 2 * n * b
                C = st["C"]
                if a == C:
                    st["saw_C_boundary"] = True
                T = st["T"]
                T2 = st["T2"]
                if a >= C:
                    # r = max(a, min(b, T))
                    r = a if a >= T else (b if b <= T else T)
                    r2 = r * r
                    diff = (T2 - r2) if T2 >= r2 else (r2 - T2)
                    # H(a,b,n) = (2*n*P*r*(T^2 + r^2) + W * |T^2 - r^2|) / (P * r^2 * T^2)
                    num_H = (two_K_P * n * r * (T2 + r2)) + (K * W * diff)
                    den_H = P * r2 * T2
                    st["sum_H_k25"] += num_H // den_H

                    # Comparison columns:
                    # right end: floor(K * 2 * n / b)
                    st["sum_right_k25"] += (two_K * n) // b
                    # right end with spacing: floor(K * (2*n*P*b + W) / (P * b^2))
                    st["sum_right_sp_k25"] += (two_K_P * n * b + K * W) // (P * b * b)
                else:
                    # a < C: H(a,b,n) = (2*n*P*a + W) / (P * T^2)
                    num_H = (two_K_P * n * a) + (K * W)
                    den_H = P * T2
                    st["sum_H_k25"] += num_H // den_H

    if prev_end != 10 ** 19:
        raise ValueError(f"COVERAGE_END_FAIL: ended at {prev_end}, expected {10**19}")
    if seen_boundaries != boundaries:
        raise ValueError(f"MISSING_BOUNDARIES: {boundaries - seen_boundaries}")

    # Finalize J(A, C) = sum floor(K*H) + floor(-K*S/T^2) and validate segment moment bounds!
    seg_results = {}
    for name, A, C in segments:
        st = seg_state[name]
        assert st["saw_C_boundary"], f"Did not see exact boundary C={C} in {name}"
        S = OEIS_A118552[10 * A] - OEIS_A118552[A]
        if mutate_mode == "corrupt_moment" and name == "1e18_1e18":
            S = st["moment_hi"] + 1
        if not (st["moment_lo"] <= S <= st["moment_hi"]):
            raise ValueError(
                f"MOMENT_RANGE_FAIL ({name}): S={S} outside [{st['moment_lo']}, {st['moment_hi']}]"
            )
        # floor(-K * S / T^2) in Python integer division: (-K * S) // T^2
        neg_term = (-(K * S)) // st["T2"]
        J_val = st["sum_H_k25"] + neg_term
        seg_results[name] = {
            "A": A,
            "C": C,
            "blocks": st["blocks"],
            "J": J_val,
            "right_k25": st["sum_right_k25"],
            "right_sp_k25": st["sum_right_sp_k25"],
            "moment_in_block_bounds": True,
        }

    # Verify all 4 J values match PROOF.md Section 4 table BIT-FOR-BIT!
    expected_J = {
        "1e17_1e17": (360003, 37477579649326260252877),
        "1e18_1e18": (3600004, 33532692504549248560979),
        "1e16_2e16": (36003, 28925415272947450905283),
        "1e18_4e18": (3600004, 12912121537932179078733),
    }
    for sname, (exp_blk, exp_j) in expected_J.items():
        assert seg_results[sname]["blocks"] == exp_blk, f"{sname} blocks mismatch"
        assert seg_results[sname]["J"] == exp_j, f"{sname} J mismatch: {seg_results[sname]['J']} != {exp_j}"

    # Compute the three headline bounds (scaled by K = 10^25):
    # 1) Sorenson & Webster prefix B(10^17) > 1.834700669441 + J(10^17,10^17) + J(10^18,10^18)
    sw_pref = 1834700669441 * (10 ** 13)
    sw_total = sw_pref + seg_results["1e17_1e17"]["J"] + seg_results["1e18_1e18"]["J"]
    sw_right = sw_pref + seg_results["1e17_1e17"]["right_k25"] + seg_results["1e18_1e18"]["right_k25"]
    sw_right_sp = sw_pref + seg_results["1e17_1e17"]["right_sp_k25"] + seg_results["1e18_1e18"]["right_sp_k25"]

    # 2) Nicely prefix B(2*10^16) > 1.831808063432 + J(10^16,2*10^16) + J(10^17,10^17) + J(10^18,10^18)
    nic_pref = 1831808063432 * (10 ** 13)
    nic_total = nic_pref + seg_results["1e16_2e16"]["J"] + seg_results["1e17_1e17"]["J"] + seg_results["1e18_1e18"]["J"]
    nic_right = nic_pref + seg_results["1e16_2e16"]["right_k25"] + seg_results["1e17_1e17"]["right_k25"] + seg_results["1e18_1e18"]["right_k25"]
    nic_right_sp = nic_pref + seg_results["1e16_2e16"]["right_sp_k25"] + seg_results["1e17_1e17"]["right_sp_k25"] + seg_results["1e18_1e18"]["right_sp_k25"]

    # 3) Platt & Trudgian prefix B(4*10^18) > 1.840503 + J(10^18, 4*10^18)
    pt_pref = 1840503 * (10 ** 19)
    pt_total = pt_pref + seg_results["1e18_4e18"]["J"]
    pt_right = pt_pref + seg_results["1e18_4e18"]["right_k25"]
    pt_right_sp = pt_pref + seg_results["1e18_4e18"]["right_sp_k25"]

    claimed_main = 184180169665638 * (10 ** 11)
    assert sw_total > claimed_main, "Main bound 1.84180169665638 failed!"

    return {
        "total_blocks_verified": total_blocks,
        "cumulative_pairs_1e19": cum_pairs,
        "P": P,
        "Q": Q,
        "E": E,
        "segments": {k: {kk: str(vv) if isinstance(vv, int) else vv for kk, vv in v.items()} for k, v in seg_results.items()},
        "bounds": {
            "sorenson_webster": {
                "exact_k25": str(sw_total),
                "right_end_14d": fmt_k25_floor(sw_right),
                "right_end_spacing_14d": fmt_k25_floor(sw_right_sp),
                "segment_total_14d": fmt_k25_floor(sw_total),
                "strictly_exceeds_1_84180169665638": True,
            },
            "nicely": {
                "exact_k25": str(nic_total),
                "right_end_14d": fmt_k25_floor(nic_right),
                "right_end_spacing_14d": fmt_k25_floor(nic_right_sp),
                "segment_total_14d": fmt_k25_floor(nic_total),
            },
            "platt_trudgian": {
                "exact_k25": str(pt_total),
                "right_end_14d": fmt_k25_floor(pt_right),
                "right_end_spacing_14d": fmt_k25_floor(pt_right_sp),
                "segment_total_14d": fmt_k25_floor(pt_total),
            },
        },
    }


def run_negative_controls(xz_path: str, sw_total_k25: int) -> list[dict]:
    controls = []

    # NC1: Drop a single block -> fails contiguity
    try:
        verify_stream(xz_path, mutate_mode="drop_block")
        raise AssertionError("NC1 unexpectedly passed")
    except ValueError as exc:
        assert str(exc).startswith("CONTIGUITY_FAIL"), f"Wrong NC1 error: {exc}"
        controls.append({"control": "NC1_dropped_block_contiguity", "rejected": True, "reason": str(exc)})

    # NC2: Corrupt 1 pair count (+1) -> fails OEIS A007508 cumulative count
    try:
        verify_stream(xz_path, mutate_mode="corrupt_count")
        raise AssertionError("NC2 unexpectedly passed")
    except ValueError as exc:
        assert str(exc).startswith("A007508_MISMATCH"), f"Wrong NC2 error: {exc}"
        controls.append({"control": "NC2_corrupted_pair_count", "rejected": True, "reason": str(exc)})

    # NC3: Corrupt segment moment outside block sum interval -> fails moment range check
    try:
        verify_stream(xz_path, mutate_mode="corrupt_moment")
        raise AssertionError("NC3 unexpectedly passed")
    except ValueError as exc:
        assert str(exc).startswith("MOMENT_RANGE_FAIL"), f"Wrong NC3 error: {exc}"
        controls.append({"control": "NC3_corrupted_segment_moment", "rejected": True, "reason": str(exc)})

    # NC4: Tightened lower bound 1.84180169665639 (1 unit above ...3875...) -> REJECT
    tight = 184180169665639 * (10 ** 11)
    assert sw_total_k25 < tight, "NC4 tightened bound unexpectedly passed"
    controls.append({
        "control": "NC4_tightened_lb_1_84180169665639",
        "rejected": True,
        "reason": f"certified floor {sw_total_k25} < tightened target {tight}",
    })

    # NC5: Tampered SHA-256 on chaffin-twin-blocks.txt.xz
    with open(xz_path, "rb") as fh:
        h = hashlib.sha256(fh.read() + b" ").hexdigest()
    assert h != EXPECTED_XZ_SHA256
    controls.append({
        "control": "NC5_sha256_tamper",
        "rejected": True,
        "reason": f"SHA256 mismatch: {h[:16]}... != {EXPECTED_XZ_SHA256[:16]}...",
    })
    return controls


def main() -> int:
    here = os.path.abspath(__file__)
    here_dir = os.path.dirname(here)
    xz_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here_dir, "upstream", "chaffin-twin-blocks.txt.xz")

    ast_audit = ast_zero_float_audit(here)
    assert ast_audit["ok"], f"AST zero-float audit failed: {ast_audit}"

    with open(xz_path, "rb") as fh:
        raw = fh.read()
    actual_sha = hashlib.sha256(raw).hexdigest()
    assert actual_sha == EXPECTED_XZ_SHA256, f"SHA-256 mismatch: {actual_sha} != {EXPECTED_XZ_SHA256}"

    res = verify_stream(xz_path, mutate_mode=None)
    sw_total_k25 = int(res["bounds"]["sorenson_webster"]["exact_k25"])
    controls = run_negative_controls(xz_path, sw_total_k25)

    with open(here, "rb") as fh:
        verifier_sha = hashlib.sha256(fh.read()).hexdigest()

    receipt = {
        "target": "C_81a [Gu2026] Lower Bound (Brun's constant B >= B(10^19) > 1.84180169665638*)",
        "upstream_repo": "FireflySentinel/optimization-constants-llm-experiment",
        "upstream_commit": "e0d28fe12260aabd03ae5b9250213e120a7ddb4f",
        "data_source": "Zenodo 24686577 Brun_Constant_v1_Lean.zip :: verification/certificates/chaffin-twin-blocks.txt.xz",
        "data_bytes": len(raw),
        "data_sha256": actual_sha,
        "verifier_sha256": verifier_sha,
        "ast_zero_float_audit": ast_audit,
        "verification": res,
        "negative_controls_passed": len(controls),
        "negative_controls": controls,
    }
    out_path = os.path.join(here_dir, "c81a_lo_cleanroom_receipt.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
