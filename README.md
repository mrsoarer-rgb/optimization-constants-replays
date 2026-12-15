# Certified Degree-12 Agler–Herglotz Lower Bound for the Bidisc Bohr Radius ($C_{59a}$)

Zero-float exact integer congruence certificate and pure Python standard-library verifier proving:

$$K_2 \ge \frac{7471}{24671} = 0.30282517936038263548\ldots$$

This improves the prior degree-12 lower bound $K_2 \ge 2101/6938 = 0.3028250216200634\ldots$ (`[Du2026-59a]`) by $+1.5774 \times 10^{-7}$, closing $61.17\%$ of the remaining gap to the upper bound $0.30282527949098759\ldots$ (`[Feng2026g]`).

## Method & Certificate Summary

See [`PROOF_C59A_K12.md`](PROOF_C59A_K12.md) for the complete self-contained proof outline.

- **Framework:** Degree-$12$ swap-reduced Agler–Herglotz SDP / matrix-cube weak duality (`N = 91`: `1` Main LMI of size $91 \times 91$ and `88` Matrix-Cube blocks of size $182 \times 182$) with Newman's discrete-Parseval tail bound ($\|H_n\|_1 \le 2\sqrt{n}$, split at $N_{\mathrm{cut}} = 60$).
- **Exact rational arithmetic (zero floats):**
  - Certified radius: $r = 7471/24671 = 0.3028251793603826\ldots$
  - Dyadic truncation bound: $B = 4398037743839 / 2^{42} = 0.999998006554733\ldots$
  - Exact tail bound: $T_{\mathrm{exact}} = 0.000001892850882\ldots$
  - Exact slack: $1 - B - T_{\mathrm{exact}} = 0.000000100594384\ldots > 0$
- **Exact integer congruence SPD certification ($G = V A V^T$ strictly diagonally dominant with $V_{ii} > 0$):**
  - Main $91 \times 91$ LMI: strictly positive definite (`min diag-dom margin >= 0.9999999993`).
  - All `88/88` Matrix-Cube $182 \times 182$ blocks: strictly positive definite (`min diag-dom margin >= 0.9999980601`).
- **Verification & negative controls:** Verified in `3.55 s` by pure-stdlib zero-float `verify_c59a_k12.py` (`5/5` red controls rejected) and corroborated by a separate zero-shared-code exact integer checker across both `Linux x86_64` and `macOS ARM64` (`3/3` additional red controls rejected).

## Reproduction

```bash
python3 -O -I verify_c59a_k12.py k12_7471_24671_cert.json.gz --workers 6 --red-controls --out-receipt k12_7471_24671_verify_receipt.json
```

Zero external packages required (Python 3 standard library only).

## Files and SHA-256 Digests

- `k12_7471_24671_cert.json.gz` (39.8 MB): `7f6c82bb953d0785fe70f20e92a9bba7a4d8c189c080d792f5b19a7bb6e2b060`
- `verify_c59a_k12.py`: `1bf2aaf82b22736a3ebe06a5ca1b707a584ad8a291274d9c27f7c04e21a86a19`
- `k12_7471_24671_verify_receipt.json`: `0f6e077fc9d25f7edbf6fd564e7870ed1e42e30a22834c379b589713063d28bc`
- `PROOF_C59A_K12.md`: `335665412f1f1f6335e8a255747de06b316ebc2912747111d719461d0903e218`

## Author & AI Disclosure

- **Author:** Reid Ryo Kawane (`@mrsoarer-rgb`, ORCID: `0009-0001-5616-7112`)
- **License:** Apache-2.0
- **AI assistance:** Prepared with AI assistance under the human author's direction, review, and verification.
