# Independent Clean-Room Verification of `C_81a` (`[Du2026-81a]`, Brun's Constant Upper Bound $B < 2.270966^*$)

**Author:** Reid Ryo Kawane ([ORCID: 0009-0001-5616-7112](https://orcid.org/0009-0001-5616-7112)), prepared with AI assistance.

## Summary

This directory contains an independent, zero-shared-code, zero-floating-point verification of the unconditional upper bound on Brun's constant recorded as `[Du2026-81a]` ($B < 2270966 / 10^6 = 2.270966^*$) in [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems) (`constants/81a.md`).

- **Upstream data-only input (zero upstream verifier code read or executed):**
  - Repository: `math-optimization-problems/c81a-brun-constant` @ commit `471a6f42be7104a8c4364afe44924be6b2eceed3`
  - Certificate: `upper-bound-exact/certificate/c81a_certificate.json` (`SHA-256`: `80299abeec558f20cfbefb19d5d211d31981393ce1369ec11fb3bd896f3d3911`)
  - Mathematical specification: `upper-bound-exact/PROOF.md`
- **Clean-room verifier:**
  - `verify_c81a_up_cleanroom.py`: Pure Python 3 standard-library verifier using 320-bit outward-rounded integer interval arithmetic (`scale = 2^320`), exact rational JSON parsing (zero `float` objects constructed), AST self-audit (`float_consts=0, float_names=0, div_ops=0, banned_imports=[]`), and exact primary-table checks against BJS (2025, `arXiv:2207.09452`) Table 1 and published Bordignon (2021, *New York J. Math.* 27, 1415–1438) Table 6.
  - `verify_c81a_up_engine.c`: Standalone zero-float ISO C99 (`-O3 -std=c99 -Wall -Wextra -Werror`) Q60 (`__int128`, scale $2^{60}$) outward-rounded interval engine (zero `float`/`double`, zero `<math.h>`) computing prime sums to $P = 10^6$ and $W = 2 \cdot 10^6$, certifying all 219 even cosine majorants via adaptive linear-secant bisection, and cross-checked at 15 rational test points against pure-Python 320-bit `IV`.
  - `c81a_up_cleanroom_receipt.json`: Machine-readable verification receipt.

## Independent Verification Results

Running `python3 -I -B -W error verify_c81a_up_cleanroom.py` confirms **PASS**:

1. **Stage 0 (Exact Rational Structure & Primary Tables):**
   - Exact SHA-256 match (`80299abe...`), strict duplicate-key-free rational JSON parsing, Platt primorial $3 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 = 255{,}255 < 400{,}000 \implies q_1 \ge 19$.
   - Exact rational verification of $\Lambda_k, M_k, w_k$ and contiguous breakpoint tiling on $[0.008, 1]$ for all `219` majorants.
   - Exact digit-for-digit match of all `9` `(ie_tab, c1_tab)` entries against BJS (2025) Table 1 and all `25` `(Y0, a1, a2, cb)` rows against published Bordignon (2021, NYJM 27) Table 6; contiguous tiling of all `119` EBV panels on $[3120, 10^8]$.
2. **Stage 1 (Prime Constants at $P = 10^6$, `78,498` primes):**
   - Twin-prime constant $C \in [1.320322400854,\, 1.320323721180]$; self-certified Euler–Maclaurin $\gamma_1 \in [-0.072815845484,\, -0.072815845483] \subset [-0.0728159,\, -0.0728158]$; $H_6(-2/5) \le 309.72941467 < 309.7295$.
3. **Stage 2 (All `219` Cosine Majorants $f_k(x) \ge 1$ on $[0, \Lambda_k]$):**
   - Certified across `168,445` intervals (`7,471` adaptive bisections) via $B_2 = 4\pi^2\sqrt{2M_k/5}$ and $\min(f_k(a), f_k(b)) - \frac{1}{8}B_2 h^2 \ge 1.000000071926 > 1$; `15/15` pure-Python 320-bit `IV` vs C99 Q60 spot checks overlap tightly.
4. **Stage 3 (Vaaler Tail & Lower-Range Shifted-Interval Quadrature on $[0, e^{3120}]$):**
   - Vaaler $c_v(L_1) \le 1.2420081963 < 1.242009$; exact 36-term alternating analytic power series for $J_1, J_2, J_{-2/5}$ on $[0, u_1]$ ($A_{6,\mathrm{eff}} \in [10.628888, 10.629008]$, $A_{7,\mathrm{eff}} \in [1.148870, 1.157238]$); monotonicity $v_{12}'(Q) > 0$ verified; `19,120` exact rational left-endpoint cells on $[30, 3120]$ give $\le 0.425331209173 \le 0.4253602000$; trivial $[0, e^{30}] \le 1.1896 \times 10^{-12}$; $\pi(Q)$ exception $\le 1.5088 \times 10^{-20}$.
5. **Stage 4 (All-Pairs Continuum $\varepsilon(\mathbb{Q})$ over `148,932` odd primes $\le 2\cdot 10^6$):**
   - Self-certified Meissel–Mertens $M \in [0.2614969790,\, 0.2614972291]$; Broadbent et al. (2021) excess $\le 2.6451 \times 10^{-6} < \texttt{lem25} \ge 9.74737 \times 10^{-5}$; all `9/9` prime-exclusion sets certified $\varepsilon_{\mathrm{cert}} < 1/\texttt{ie\_tab} \le 1/74$.
6. **Stage 5 (Effective Bombieri–Vinogradov Panels & Monotone Infinite Tail):**
   - All `119` contiguous panels on $[3120, 10^8]$ (with exact 140-term power series for Cai/BJS $F(s)$ at $s \in \{3.2, 3.5\}$, Büthe $\log y \ge 21$ preconditions, Kadiri $E_0^*$ lacunary sum, and Abel-reweighted Akbary–Hambrook) sum to $\le 0.004983985676 \le 0.0049849430$.
   - All `14` monotone infinite-tail envelopes on $[10^8, \infty)$ (with explicit derivative monotonicity checks) give $K_\infty \le 4.29261231 \le 4.292613$ and tail integral $\le 1.13353 \times 10^{-7} \le 1.134 \times 10^{-7}$.
7. **Stage 6 (Total Budget & Adversarial Controls):**
   - Certified total: $B \le 2.270833308202 < 2.2708632566 < 2270966 / 10^6 = 2.270966$.
   - `6/6` adversarial negative controls rejected cleanly (`NC1` tampered majorant coefficient, `NC2` tampered $M_k$, `NC3` tightened `ie_tab`, `NC4` panel tiling gap, `NC5` tampered Bordignon Table 6 row, `NC6` tightened false target `2270833/10^6`).

## Scope & Honest Limitations

This replay independently certifies every numerical, combinatorial, prime-sum, majorant-feasibility, quadrature, panel-sieve, and infinite-tail bound derived from `c81a_certificate.json` and `PROOF.md`, and cross-checks all tabulated inputs against BJS (2025) Table 1 and published Bordignon (2021, NYJM 27) Table 6. The upstream mathematical derivation relies on external published theorems (Platt & Trudgian 2018/2020/2021, Platt 2016, Vaaler 1985, Kadiri 2005, Akbary & Hambrook 2015, Bordignon 2021, BJS 2025, Cai 2002, Büthe 2015, Rosser & Schoenfeld 1962, Dusart 2018, Broadbent et al. 2021) and on the unrefereed 2026 preprint of O. Ramaré (`arXiv:2609.25885`) for the Parseval-based weighted large sieve on disjoint Farey arcs. In accordance with `teorth/optimizationproblems` policy, the `*` marker on `[Du2026-81a]` should remain pending formal peer review.

## Usage

```bash
python3 -I -B -W error verify_c81a_up_cleanroom.py
```

## License

Apache-2.0
