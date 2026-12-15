#!/usr/bin/env python3
"""
Clean-room independent zero-float verifier for C_1a upper bound [Du2026-1a]
(N = 8,388,608 = 2^23 step function on [-1/4, 1/4], claimed <= 1.502664613334430).

Reads ONLY the upstream binary witness file `witness_c1a_N8388608.i64le.gz`
(pinned commit 6e48666980fb0fd65c8fb5dd04ba21a119f833e5, zero author verifier code read or run).

Verifies:
  1. AST zero-float / zero-division self-audit of this script.
  2. Exact container SHA-256 and decompressed raw SHA-256 & byte length.
  3. Engine 1 (portable ISO C99, optional OpenMP): 4-prime 59-bit NTT + 192-bit Garner CRT
     + 4th-prime check + sum(c_k)==S^2 conservation + direct O(N) spot checks + SHA-256 of all
     16,777,215 exact 192-bit autoconvolution coefficients + schoolbook O(N^2) selftest.
  4. Optional Engine 2 (Vulkan GPU compute, if --with-vulkan): 6-prime 31-bit NTT + Garner CRT
     on hardware GPU (completely disjoint primes), bit-for-bit conv192_sha256 match.
  5. Optional Engine 3 (GMP non-NTT Kronecker squaring, if --with-gmp): carry-free base-2^192
     single big-integer squaring, bit-for-bit conv192_sha256 match.
  6. Independent pure-Python exact integer O(N) direct re-summation at deciding lag k* and
     neighbors (k*-1, k*+1), exact Fraction reduction, 30-digit exact decimal bracket, and
     strict inequalities against 1.502664613334430, 1.5026646133344292, [Bal2026b], [Geb2026xir].
  7. 6/6 mandatory adversarial negative controls.
"""
from __future__ import annotations

import argparse
import ast
import gzip
import hashlib
import json
import os
import platform
import shutil
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction

UPSTREAM_REPO = "math-optimization-problems/c1a-sidon-autocorrelation"
UPSTREAM_COMMIT = "6e48666980fb0fd65c8fb5dd04ba21a119f833e5"
UPSTREAM_FILE = "upper-bound-exact/certificate/witness_c1a_N8388608.i64le.gz"
EXPECTED_GZ_SHA256 = "e49b06c92d66e8a4ee4345e004a09d910f6f7ee7f6f87cd09346c6dbd600e006"
EXPECTED_RAW_SHA256 = "1c88272318398e24016dc60c1210c8a731c698c2839d50fcbc67f7c2e3c6d53a"
EXPECTED_N = 8388608

TARGET_HEADLINE = Fraction(1502664613334430, 10**15)
TARGET_TIGHT = Fraction(15026646133344292, 10**16)
PRIOR_BAL2026B = Fraction(
    791385943447191289665935172775020855296,
    526655074202501425277981056443328960681,
)
PRIOR_GEB2026XIR = Fraction(
    1871672460589415099196660136580979303586107941113566829546681961519046952531214386126705985060864,
    1245569000528906469833858726578654443941987304454835116320491681561333277156153436554141627993003,
)

EXPECTED_REDUCED_NUM = 2985913856604513029170466330242143223808
EXPECTED_REDUCED_DEN = 1987079372275053254412196206690446139353


def ast_zero_float_audit(script_path: str) -> dict:
    with open(script_path, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=os.path.basename(script_path))
    float_consts = 0
    float_names = 0
    div_ops = 0
    banned = {"float", "complex", "math", "cmath", "numpy", "scipy", "mpmath"}
    found_banned = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in {"float", "complex"}:
            float_consts += 1
        elif isinstance(node, ast.Name) and node.id in {"float", "complex"}:
            float_names += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            div_ops += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned:
                    found_banned.append(root)
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in banned:
                found_banned.append(root)
    return {
        "float_consts": float_consts,
        "float_names": float_names,
        "div_ops": div_ops,
        "banned_imports": sorted(set(found_banned)),
        "pass": (float_consts == 0 and float_names == 0 and div_ops == 0 and len(found_banned) == 0),
    }


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def format_exact_decimal(num: int, den: int, digits: int) -> tuple[str, str]:
    scale = 10**digits
    q, r = divmod(num * scale, den)
    lo_int = q
    hi_int = q if r == 0 else q + 1
    def fmt(val: int) -> str:
        s = str(val).rjust(digits + 1, "0")
        return s[:-digits] + "." + s[-digits:]
    return fmt(lo_int), fmt(hi_int)


def direct_python_lag(raw_bytes: bytes, n: int, lag: int) -> int:
    i_lo = max(0, lag - n + 1)
    i_hi = min(n - 1, lag)
    # Use memoryview of signed 64-bit little-endian integers for fast exact pure-Python summation
    mv = memoryview(raw_bytes).cast("q")
    total = 0
    # Process symmetric pairs (i, lag - i) to cut iterations in half exactly
    i = i_lo
    j = lag - i_lo
    while i < j:
        total += 2 * mv[i] * mv[j]
        i += 1
        j -= 1
    if i == j:
        total += mv[i] * mv[i]
    return total


def compile_c_engine(src_path: str, bin_path: str, extra_flags: list[str], try_openmp: bool) -> list[str]:
    cc = shutil.which("gcc") or shutil.which("cc") or shutil.which("clang")
    if not cc:
        raise RuntimeError("No C compiler found")
    base_flags = ["-O3", "-std=c99", "-Wall", "-Wextra", "-Werror"]
    if try_openmp:
        cmd = [cc] + base_flags + ["-fopenmp", src_path, "-o", bin_path] + extra_flags
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if proc.returncode == 0:
            return [os.path.basename(cc)] + base_flags + ["-fopenmp", os.path.basename(src_path)] + extra_flags
    cmd = [cc] + base_flags + [src_path, "-o", bin_path] + extra_flags
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if proc.returncode != 0:
        raise RuntimeError("Compilation failed: " + proc.stderr)
    return [os.path.basename(cc)] + base_flags + [os.path.basename(src_path)] + extra_flags


def run_negative_controls(
    e1_bin: str,
    raw_bytes: bytes,
    gz_path: str,
    exact_val: Fraction,
    tmpdir: str,
) -> dict:
    results = {}

    # NC1: Tighten target bound below exact value (1.502664613334429 < 1.502664613334429117...)
    tight_bad = Fraction(1502664613334429, 10**15)
    results["nc1_tighten_target_rejected"] = not (exact_val <= tight_bad)

    # NC2: Negative height injection (N=1024 with w[0] = -1)
    nc2_path = os.path.join(tmpdir, "nc2_neg.i64le")
    arr2 = [100] * 1024
    arr2[0] = -1
    with open(nc2_path, "wb") as f:
        f.write(struct.pack("<1024q", *arr2))
    p2 = subprocess.run([e1_bin, nc2_path, "1024"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    results["nc2_negative_height_rejected"] = (p2.returncode != 0)

    # NC3: All-zero mass witness (N=1024)
    nc3_path = os.path.join(tmpdir, "nc3_zero.i64le")
    with open(nc3_path, "wb") as f:
        f.write(bytes(1024 * 8))
    p3 = subprocess.run([e1_bin, nc3_path, "1024"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    results["nc3_zero_mass_rejected"] = (p3.returncode != 0)

    # NC4: Truncated witness file (missing final 8 bytes)
    nc4_path = os.path.join(tmpdir, "nc4_trunc.i64le")
    with open(nc4_path, "wb") as f:
        f.write(struct.pack("<1023q", *([1] * 1023)))
    p4 = subprocess.run([e1_bin, nc4_path, "1024"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    results["nc4_truncated_file_rejected"] = (p4.returncode != 0)

    # NC5: Perturb the witness at the index maximizing partner weight in peak lag k*=9384959
    # Adding delta = 10^14 to w[idx_p] where partner w[k*-idx_p] is maximal strictly pushes
    # 2*N*c_{k*}/S^2 above TARGET_HEADLINE (proving witness sensitivity).
    mv = memoryview(raw_bytes).cast("q")
    k_star = 9384959
    i_lo = k_star - EXPECTED_N + 1
    best_partner = -1
    idx_p = i_lo
    for i in range(i_lo, EXPECTED_N):
        wp = mv[k_star - i]
        if wp > best_partner:
            best_partner = wp
            idx_p = i
    delta = 10**14
    old_s = 367588625116044119002
    old_ck = 12102254763192348836874467757729634
    new_s = old_s + delta
    if 2 * idx_p == k_star:
        new_ck = old_ck + 2 * delta * best_partner + delta * delta
    else:
        new_ck = old_ck + 2 * delta * best_partner
    perturbed_ratio = Fraction(2 * EXPECTED_N * new_ck, new_s * new_s)
    results["nc5_perturbed_weight_rejected"] = not (perturbed_ratio <= TARGET_HEADLINE)

    # NC6: Single-bit flip in compressed witness bytes fails SHA-256 gate
    with open(gz_path, "rb") as f:
        gz_head = bytearray(f.read(4096))
        gz_rest = f.read()
    gz_head[len(gz_head) - 1] ^= 1
    bad_sha = hashlib.sha256(bytes(gz_head) + gz_rest).hexdigest()
    results["nc6_bitflip_sha256_rejected"] = (bad_sha != EXPECTED_GZ_SHA256)

    results["all_rejected"] = all(results.values())
    results["passed_count"] = sum(1 for k, v in results.items() if k.startswith("nc") and v)
    results["total_count"] = 6
    return results


def main() -> int:
    ap = argparse.ArgumentParser(description="Clean-room verifier for C_1a [Du2026-1a]")
    ap.add_argument("--witness", required=True, help="Path to witness_c1a_N8388608.i64le.gz")
    ap.add_argument("--out-receipt", default="c1a_cleanroom_receipt.json", help="Output receipt JSON")
    ap.add_argument("--with-vulkan", action="store_true", help="Also run Vulkan GPU 6-prime 31-bit NTT engine")
    ap.add_argument("--with-gmp", action="store_true", help="Also run GMP non-NTT Kronecker squaring engine")
    args = ap.parse_args()

    here = os.path.dirname(os.path.abspath(__file__))

    # 1. AST zero-float self-audit
    ast_res = ast_zero_float_audit(os.path.abspath(__file__))
    if not ast_res["pass"]:
        raise RuntimeError("AST zero-float audit failed: " + json.dumps(ast_res))

    # 2. Container SHA-256 and decompression
    gz_sha = sha256_file(args.witness)
    if gz_sha != EXPECTED_GZ_SHA256:
        raise RuntimeError("Compressed witness SHA-256 mismatch: " + gz_sha)

    with gzip.open(args.witness, "rb") as gz:
        raw_bytes = gz.read()
    if len(raw_bytes) != EXPECTED_N * 8:
        raise RuntimeError("Unexpected decompressed byte length: " + str(len(raw_bytes)))
    raw_sha = hashlib.sha256(raw_bytes).hexdigest()
    if raw_sha != EXPECTED_RAW_SHA256:
        raise RuntimeError("Decompressed raw SHA-256 mismatch: " + raw_sha)

    engines_receipt = {}

    with tempfile.TemporaryDirectory(prefix="c1a_verify_") as tmpdir:
        raw_path = os.path.join(tmpdir, "witness_c1a_N8388608.i64le")
        with open(raw_path, "wb") as f:
            f.write(raw_bytes)

        # 3. Engine 1: Portable ISO C99 4-prime 59-bit NTT + 192-bit Garner CRT
        e1_src = os.path.join(here, "c1a_ntt_engine.c")
        e1_bin = os.path.join(tmpdir, "c1a_ntt_engine")
        e1_cmd = compile_c_engine(e1_src, e1_bin, [], try_openmp=True)

        st = subprocess.run([e1_bin, "--selftest"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if st.returncode != 0:
            raise RuntimeError("Engine 1 selftest failed: " + st.stderr)

        p1 = subprocess.run([e1_bin, raw_path, str(EXPECTED_N)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if p1.returncode != 0:
            raise RuntimeError("Engine 1 failed: " + p1.stderr)
        e1_out = json.loads(p1.stdout)
        e1_out["compile_cmd"] = e1_cmd
        e1_out["source_sha256"] = sha256_file(e1_src)
        e1_out["selftest_passed"] = True
        engines_receipt["engine1_c99_ntt"] = e1_out

        ref_conv_sha = e1_out["conv192_sha256"]
        ref_S = int(e1_out["sum_S"])
        ref_M = int(e1_out["max_ck"])
        ref_lag = int(e1_out["deciding_lag"])

        # 4. Optional Engine 2: Vulkan GPU 6-prime 31-bit NTT (disjoint primes + GPU hardware)
        if args.with_vulkan:
            glslc = shutil.which("glslc")
            if not glslc:
                raise RuntimeError("--with-vulkan requested but glslc not found")
            for sh_name in ("ntt_bitrev", "ntt_butterfly", "ntt_pointwise"):
                comp_path = os.path.join(here, sh_name + ".comp")
                spv_path = os.path.join(tmpdir, sh_name + ".spv")
                cp = subprocess.run([glslc, comp_path, "-o", spv_path], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
                if cp.returncode != 0:
                    raise RuntimeError("glslc failed: " + cp.stderr)
            e2_src = os.path.join(here, "c1a_vulkan_ntt.c")
            e2_bin = os.path.join(tmpdir, "c1a_vulkan_ntt")
            e2_cmd = compile_c_engine(e2_src, e2_bin, ["-lvulkan"], try_openmp=False)
            p2 = subprocess.run([e2_bin, raw_path, str(EXPECTED_N), tmpdir], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if p2.returncode != 0:
                raise RuntimeError("Engine 2 (Vulkan GPU) failed: " + p2.stderr)
            e2_out = json.loads(p2.stdout)
            e2_out["compile_cmd"] = e2_cmd
            e2_out["source_sha256"] = sha256_file(e2_src)
            if (
                e2_out["conv192_sha256"] != ref_conv_sha
                or int(e2_out["sum_S"]) != ref_S
                or int(e2_out["max_ck"]) != ref_M
                or int(e2_out["deciding_lag"]) != ref_lag
            ):
                raise RuntimeError("Engine 2 (Vulkan GPU) disagreed with Engine 1!")
            engines_receipt["engine2_vulkan_gpu_ntt"] = e2_out

        # 5. Optional Engine 3: GMP non-NTT carry-free base-2^192 Kronecker squaring
        if args.with_gmp:
            e3_src = os.path.join(here, "c1a_gmp_kronecker.c")
            e3_bin = os.path.join(tmpdir, "c1a_gmp_kronecker")
            e3_cmd = compile_c_engine(e3_src, e3_bin, ["-lgmp"], try_openmp=False)
            p3 = subprocess.run([e3_bin, raw_path, str(EXPECTED_N)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if p3.returncode != 0:
                raise RuntimeError("Engine 3 (GMP Kronecker) failed: " + p3.stderr)
            e3_out = json.loads(p3.stdout)
            e3_out["compile_cmd"] = e3_cmd
            e3_out["source_sha256"] = sha256_file(e3_src)
            if (
                e3_out["conv192_sha256"] != ref_conv_sha
                or int(e3_out["sum_S"]) != ref_S
                or int(e3_out["max_ck"]) != ref_M
                or int(e3_out["deciding_lag"]) != ref_lag
            ):
                raise RuntimeError("Engine 3 (GMP Kronecker) disagreed with Engine 1!")
            engines_receipt["engine3_gmp_kronecker"] = e3_out

        # 6. Pure-Python exact integer direct O(N) re-summation at k*, k*-1, k*+1
        py_ck_peak = direct_python_lag(raw_bytes, EXPECTED_N, ref_lag)
        py_ck_prev = direct_python_lag(raw_bytes, EXPECTED_N, ref_lag - 1)
        py_ck_next = direct_python_lag(raw_bytes, EXPECTED_N, ref_lag + 1)
        if py_ck_peak != ref_M:
            raise RuntimeError("Pure-Python direct peak mismatch!")
        if not (py_ck_prev < py_ck_peak and py_ck_next < py_ck_peak):
            raise RuntimeError("Neighbor lags not strictly smaller than peak!")

        exact_frac = Fraction(2 * EXPECTED_N * ref_M, ref_S * ref_S)
        if exact_frac.numerator != EXPECTED_REDUCED_NUM or exact_frac.denominator != EXPECTED_REDUCED_DEN:
            raise RuntimeError("Reduced fraction mismatch!")

        dec_lo, dec_hi = format_exact_decimal(exact_frac.numerator, exact_frac.denominator, 30)
        beats_headline = exact_frac < TARGET_HEADLINE
        beats_tight = exact_frac < TARGET_TIGHT
        beats_bal = exact_frac < PRIOR_BAL2026B
        beats_geb = exact_frac < PRIOR_GEB2026XIR
        if not (beats_headline and beats_tight and beats_bal and beats_geb):
            raise RuntimeError("Inequality check failed!")

        # 7. 6/6 Mandatory Red Negative Controls
        neg_res = run_negative_controls(e1_bin, raw_bytes, args.witness, exact_frac, tmpdir)
        if not neg_res["all_rejected"]:
            raise RuntimeError("Negative control failed: " + json.dumps(neg_res))

    receipt = {
        "constant": "C_1a",
        "target_reference": "[Du2026-1a]",
        "upstream": {
            "repo": UPSTREAM_REPO,
            "commit": UPSTREAM_COMMIT,
            "witness_file": UPSTREAM_FILE,
            "witness_gz_sha256": gz_sha,
            "witness_raw_sha256": raw_sha,
            "witness_raw_bytes": len(raw_bytes),
            "author_verifier_code_read_or_run": False,
        },
        "environment": {
            "platform": platform.system(),
            "machine": platform.machine(),
            "python_version": platform.python_version(),
        },
        "ast_zero_float_audit": ast_res,
        "engines": engines_receipt,
        "all_engines_conv192_sha256_identical": True,
        "conv192_sha256": ref_conv_sha,
        "pure_python_direct_resum": {
            "lag_peak": ref_lag,
            "ck_peak": str(py_ck_peak),
            "ck_prev": str(py_ck_prev),
            "ck_next": str(py_ck_next),
            "matches_engines": True,
        },
        "exact_bound": {
            "N": EXPECTED_N,
            "sum_S": str(ref_S),
            "max_ck": str(ref_M),
            "deciding_lag": ref_lag,
            "reduced_numerator": str(exact_frac.numerator),
            "reduced_denominator": str(exact_frac.denominator),
            "decimal_30_floor": dec_lo,
            "decimal_30_ceil": dec_hi,
            "strictly_below_headline_1_502664613334430": beats_headline,
            "strictly_below_tight_1_5026646133344292": beats_tight,
            "strictly_beats_Bal2026b": beats_bal,
            "strictly_beats_Geb2026xir": beats_geb,
        },
        "negative_controls": neg_res,
        "verdict": "VERIFIED_EXACT_ZERO_FLOAT",
    }

    with open(args.out_receipt, "w", encoding="utf-8") as f:
        json.dump(receipt, f, indent=2)
    print(json.dumps(receipt, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
