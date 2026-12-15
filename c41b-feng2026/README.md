# Clean-Room Independent Replay of `C_41b` Upper Bound (`[Feng2026c41b]`)

Independent zero-float, zero-shared-code verification of the ambidextrous moving sofa upper bound $C_{41b} \le 4317/2500 = 1.7268^*$ of `[Feng2026c41b]` (`kelvinfkr/tao-41b-certificate-20261207` at pinned commit `237c34ed515e207e493229b6fddb73ced33b8e88`, `2,914,790` terminal boxes).

## Clean-Room Boundary

- **Upstream data-only inputs:** Only `cert.json` (`1,197` bytes, SHA-256 `cc179d49653ac993bc1944e60be07d4f4db36f1ce9dc0401ccb70b11d3b36f0f`) and `tree.bin.gz` (`1,724,744` bytes compressed, SHA-256 `b6972820a028f5452f2e9698aa75654c0c91068a5fe85989aaccc5a0382dda66`) plus mathematical specifications (`PROOF.md`) were read.
- **Zero author verifier code read or executed:** None of the submission's `replay/check.py`, `replay/vendor/geometry.c`, or `audit/side_checks.py` files were downloaded, read, or run.

## Orthogonal Zero-Float Verification Engines

1. **Engine 1 (`c41b_u256_ie.c`, portable zero-GMP ISO C99, OpenMP/pthreads, zero external deps):** Exact `__int128` Cramer-rule polygon clipping (vertex denominators bounded by $1{,}481{,}089$), `U_fat(P)` via 16-subset **inclusion–exclusion** over the 4 shrunk inner quadrants, and `U_tan(P)` via exact Brunn–Minkowski tangent bounds with exact rational edge lengths $|E| = (v_b - v_a)\cdot t_i$ (zero `sqrt`), evaluated in strictly outward-rounded $2^{108}$-scaled `u256` fixed-point arithmetic (plus built-in geometric self-test).
2. **Engine 2 (`c41b_gmp_split.c`, orthogonal `libgmp` exact `mpq_t`):** `U_fat(P)` via **recursive convex polygon splitting** (no inclusion–exclusion) and `U_tan(P)` in exact arbitrary-precision `mpq_t` rational arithmetic (zero rounding) across all `2,914,790` terminal boxes.
3. **Pure-Python exact orchestrator (`replay_c41b_feng2026.py`, stdlib only, AST `float_consts=0, float_names=0, div_ops=0, banned_imports=[]`):** Independently verifies all rational side conditions (Pythagorean identity $705^2 + 992^2 = 1217^2$, strip margins $T - 1/s = 197/352500$, $T - 1/c = 309991/620000$, $T^2 - 2 = 6136489/6250000$, Lemma 2 & Lemma 3 root-box coverage), exact preorder tree completeness & 7D dyadic measure $\sum_P 2^{-\mathrm{depth}(P)} = 1$, independent pure-Python `Fraction` evaluation of the worst-case leaf (`1,484,444`) and 10 stratified leaves, and `8/8` mandatory adversarial negative controls.

## Verified Results

- **Preorder tree & 7D partition coverage:** `5,829,579` nodes, `2,914,790` terminal leaves, `max_total_depth = 73`, `max_coord_depth = [12, 11, 10, 11, 10, 13, 12]`, `0` trailing bytes, exact dyadic measure $= 1$.
- **Dual-engine bit-for-bit agreement across all `2,914,790` leaves (`0` failures):**
  - Closed by `U_fat`: `555,426` (identical across Engine 1 inclusion–exclusion and Engine 2 recursive convex splitting)
  - Closed by `U_tan`: `2,359,364` (identical across Engine 1 and Engine 2)
  - Worst-case leaf (`1`-based): `1,484,444`
  - Worst-case exact rational upper bound (confirmed bit-for-bit across Engine 2 `mpq_t` and pure-Python `Fraction`, matching Engine 1 `2^108`-scaled upper bound to all 18 printed decimals):
    $$1.726799998779953504\ldots < \frac{4317}{2500} = 1.7268 \quad (\text{margin } > 1.220046 \times 10^{-9})$$
- **Negative controls (`8/8` rejected):** coarse target tightening (`4316/2500`), razor-tight target below worst leaf (`1726799998/10^9`), truncated tree (`-1` byte), collapsed single-leaf root, corrupted root split coordinate, dropped corridor 3 (`--drop-cor3`), flipped corridor type (`L->R`) & non-unit angle (`991/1217`), and compressed-tree bit-flip SHA-256.

## Honest Scope

This replay certifies in zero-float arithmetic all finite computational claims of `[Feng2026c41b]`: the exact rational angle/strip/root-box side conditions, complete 7D partition coverage of the preorder tree, and `min(U_fat(P), U_tan(P)) < 4317/2500` on all `2,914,790` terminal boxes. The continuous-motion reduction to the 4-corridor relaxation (`[Kir2026]` §1–§3 with `[Pinho2026]`'s repaired middle-strip crossing argument) and the Brunn–Minkowski concavity lemma (`[Kir2026]` Lemma 6) remain unrefereed analytic arguments outside the finite computation; the `*` marker is retained per repository policy.

## Reproduction

```bash
# Download cert.json and tree.bin.gz from the pinned upstream commit, then run:
python3 -I -B -W error replay_c41b_feng2026.py --cert cert.json --tree tree.bin.gz
# Optionally include the orthogonal GMP mpq_t recursive-splitting engine (requires libgmp):
python3 -I -B -W error replay_c41b_feng2026.py --cert cert.json --tree tree.bin.gz --with-gmp
```

## Disclosure

Prepared with AI assistance under human direction and review (Reid Ryo Kawane, ORCID `0009-0001-5616-7112`).
