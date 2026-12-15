# Clean-Room Independent Replay of `C_1a` Upper Bound (`[Du2026-1a]`)

Independent zero-float, zero-shared-code verification of the $N = 8{,}388{,}608 = 2^{23}$ step-function upper bound $C_{1a} \le 1.502664613334430^*$ of `[Du2026-1a]` (`math-optimization-problems/c1a-sidon-autocorrelation` at pinned commit `6e48666980fb0fd65c8fb5dd04ba21a119f833e5`).

## Clean-Room Boundary

- **Upstream data-only input:** Only `upper-bound-exact/certificate/witness_c1a_N8388608.i64le.gz` (`20,442,571` bytes compressed, SHA-256 `e49b06c92d66e8a4ee4345e004a09d910f6f7ee7f6f87cd09346c6dbd600e006`; `67,108,864` bytes raw `int64le`, SHA-256 `1c88272318398e24016dc60c1210c8a731c698c2839d50fcbc67f7c2e3c6d53a`) and `upper-bound-exact/SPEC.md` were downloaded.
- **Zero author verifier code read or executed:** None of the submission's C, C++, or Python verification scripts were downloaded, read, or run.

## Orthogonal Zero-Float Verification Engines

All three engines compute all $2N - 1 = 16{,}777{,}215$ exact 192-bit discrete autoconvolution coefficients $c_k = \sum_{i+j=k} w_i w_j$, check the exact conservation law $\sum_{k=0}^{2N-2} c_k = S^2$, and emit a FIPS 180-4 SHA-256 digest over all $16{,}777{,}215$ little-endian 24-byte coefficients:

1. **Engine 1 (`c1a_ntt_engine.c`, portable ISO C99, zero external deps, optional OpenMP):** 3-prime 59-bit NTT ($p_0, p_1, p_2 \approx 5.76 \times 10^{17}$, product $> 2^{177} \gg S^2$) + 192-bit Garner CRT + 4th-prime check ($p_3$, `0` mismatches across all `16,777,215` lags) + runtime 12-base deterministic Miller–Rabin & primitive-root order proofs + direct $O(N)$ exact spot checks at $k^*$, $k^*\pm 1$, and boundary lags + built-in $O(N^2)$ schoolbook & NIST SHA-256 self-test.
2. **Engine 2 (`c1a_vulkan_ntt.c` + `ntt_*.comp`, Vulkan 1.4 GPU compute):** 5-prime + 6th-check-prime 31-bit NTT (`2130706433, 2113929217, 2013265921, 1811939329, 1711276033, 1224736769` — completely disjoint from Engine 1) executed on an `AMD Radeon 8060S Graphics (RADV STRIX_HALO)` GPU with GLSL 450 `uint64_t` modular arithmetic (`0` floating-point operations on CPU or GPU).
3. **Engine 3 (`c1a_gmp_kronecker.c`, non-NTT `libgmp`):** Carry-free base-$2^{192}$ Kronecker substitution via a single exact `mpz_mul` squaring (no NTT).
4. **Pure-Python exact orchestrator (`replay_c1a_du2026.py`, stdlib only, AST zero-float & zero-`/`):** Independently re-sums $c_{k^*}$, $c_{k^*-1}$, $c_{k^*+1}$ in pure Python `int`, computes exact reduced `Fraction(2*N*M, S*S)`, verifies strict inequalities, and runs `6/6` adversarial negative controls.

## Verified Results

- **All-lag 192-bit convolution SHA-256 (identical across Engines 1, 2, and 3):**
  `b46ebe88df2018c50e7b609e74f72928c2510594e1a65790fd5caf6ca1e948c5`
- **Height invariants:** $N = 8{,}388{,}608$, `min_w = 0`, `zeros = 400,647`, `max_w = 18014398509481982`, $S = 367588625116044119002$.
- **Unique global peak:** $c_{9384959} = 12102254763192348836874467757729634$ (`tie_count = 1`).
- **Exact reduced value:**
  $$\frac{2 N \max_k c_k}{S^2} = \frac{2985913856604513029170466330242143223808}{1987079372275053254412196206690446139353} \in [1.502664613334429117601844420771,\; 1.502664613334429117601844420772]$$
- **Strict inequalities:** `< 1.502664613334430` (table bound), `< 1.5026646133344292`, strictly beats `[Bal2026b]` and `[Geb2026xir]`.
- **Negative controls:** `6/6` rejected (tightened bound `1.502664613334429`, negative height injection, all-zero mass, truncated file, peak-partner weight perturbation, compressed-witness bit-flip SHA-256).

## Honest Scope & Continuous Bridge

For any non-negative piecewise-constant step function $f(x) = \sum_{i=0}^{N-1} w_i \mathbf{1}_{[-1/4 + i\Delta, -1/4 + (i+1)\Delta)}(x)$ with $\Delta = 1/(2N)$, each pairwise box convolution is a continuous piecewise-linear tent with knots on the $\Delta$-grid, so $f * f$ is continuous, piecewise linear on $[-1/2, 1/2]$, vanishes outside $[-1/2, 1/2]$, and attains its $L^\infty$ supremum at a grid knot $t_k = -1/2 + (k+1)\Delta$ with value $\Delta c_k$. Hence $\|f*f\|_\infty / (\int f)^2 = 2 N \max_k c_k / S^2$. This replay certifies the exact finite witness and step-function quotient; the asterisk policy decision remains with the maintainers.

## Reproduction

```bash
# Download witness_c1a_N8388608.i64le.gz from the pinned upstream commit, then run:
python3 -I -B -W error replay_c1a_du2026.py --witness witness_c1a_N8388608.i64le.gz
# Optionally enable the Vulkan GPU and GMP Kronecker engines on supported Linux hosts:
python3 -I -B -W error replay_c1a_du2026.py --witness witness_c1a_N8388608.i64le.gz --with-vulkan --with-gmp
```

## Disclosure

Prepared with AI assistance under human direction and review (Reid Ryo Kawane, ORCID `0009-0001-5616-7112`).
