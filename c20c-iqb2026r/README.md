# Independent Clean-Room Replay: $C_{20c}$ (`[Iqb2026r]`, KLS / Cheeger–Buser Transfer $< 5.8989$)

Standalone, zero-float, zero-shared-code independent replay of R. Iqbal's $K=5$ rational spectral-weight certificate `[Iqb2026r]` for the Cheeger–Buser transfer $\psi_\mu^2 < 2.5195\,C_P(\mu)$ and KLS upper bound $C_{20c} < 5.8989$ (`abdulrahimiqbal/verified-world-records`, commit `a695c319b510efe2c93ae01a31a8d2c41b2223ea`, file `examples/kls_buser_20c/cert_20c_buser.json`).

## Clean-Room Discipline & Scope

- **Upstream data read:** Only `cert_20c_buser.json` (SHA-256 `e3a4073feba93ed3a95d84fa253ffbaf374e6d657d703d78c1aba2d6c4fce547`) and `PROOF.md`.
- **Zero author code:** None of the submitter's Python, C11, or Lean verification files were read or executed.
- **Zero floats / zero `/` / pure Python stdlib:** AST-audited `(floats=0, float_calls=0, true_divs=0)` pure Python 3 standard library.
- **Verification scope:** Certifies $\Phi_w(u) > 1$ for all $u \ge 1$ via two distinct zero-float routes plus all rational squaring witnesses and headline corollary bounds; inherits the Bakry–Ledoux / spectral transfer proof in `PROOF.md` and external Poincaré bounds (`[BK2026]`, `[Du2026-20c]`, `KLS14`).

## Verified Receipts

- **Exact Machin $\pi$ & squaring witnesses:** 160-bit Machin $\pi$ confirms $\pi_{\mathrm{lb}} < \pi$; all 6 exact integer squaring witnesses verified (`I_ub = 2.813388248670`, `C_buser = 2.519471589907 < 2.5195`, `8/pi = 2.546479089478 < 2.5465`).
- **Tail $u \ge 2029$:** Certified `tail_phi_lb = 1.000001819043 > 1`.
- **Dual independent routes on $[1, 2029]$:**
  - **Route A (96 secant intervals):** `min_phi_lb = 1.000000338283 > 1` (worst interval `[522, 534]`).
  - **Route B (grid-free, secant-free 1st-order adaptive bisection using only monotonicity + unimodality):** `4,968` certified leaves, `min_phi_lb = 1.000000032504 > 1`.
- **All 6 headline corollaries verified:** `< 2.5195`, `< 2.5465`, `[BK2026]` `< 7.9365`, `[Du2026-20c]` `< 6.1085`, `KLS14` `< 5.8989`, and Theorem 1 `KLS14` `< 5.9304`.
- **Negative controls (`7/7` rejected):** tightened `C_buser`, tightened `KLS14` bound, shrunk `w_0`, broken grid start, tampered `sqrt_a` witness, truncated `U_max`, and shrunk interior atom `c_1`.
- **Dual-architecture confirmation:** Confirmed bit-for-bit on both `Linux x86_64` and `macOS ARM64` under `python3 -I -B -W error`.

## Reproduction

```bash
curl -fsSL -o cert_20c_buser.json \
  https://raw.githubusercontent.com/abdulrahimiqbal/verified-world-records/a695c319b510efe2c93ae01a31a8d2c41b2223ea/examples/kls_buser_20c/cert_20c_buser.json
echo "e3a4073feba93ed3a95d84fa253ffbaf374e6d657d703d78c1aba2d6c4fce547  cert_20c_buser.json" | sha256sum -c -
python3 -I -B -W error replay_c20c_iqb2026r.py cert_20c_buser.json --out-receipt c20c_replay_receipt.json
```

## Files and SHA-256 Digests

- `replay_c20c_iqb2026r.py`: `4285b9b827a312681142d95bf79ddb7ecf0e410430a695cb082dcfa697f3fc7c`
- `c20c_replay_receipt.json`: `1b7cfed780737ec3631743fd7db3b9d1483f51f7191a8104b62a0b4158d87fc7`

## Author & AI Disclosure

- **Author:** Reid Ryo Kawane (`@mrsoarer-rgb`, ORCID: `0009-0001-5616-7112`)
- **License:** Apache-2.0
- **AI assistance:** Prepared with AI assistance under the human author's direction, review, and verification.
