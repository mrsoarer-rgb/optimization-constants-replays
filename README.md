# Independent Clean-Room Replays for `teorth/optimizationproblems`

Collection of standalone, zero-float, zero-shared-code clean-room replays of computer-assisted certificates in [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems).

Each subdirectory is self-contained, reads only the pinned upstream data certificate (or published mathematical specification) with zero author verifier code read or executed, verifies exact SHA-256 digests, enforces negative controls, and is confirmed across both `Linux x86_64` and `macOS ARM64`.

## Replays on `main`

| Subdirectory | Constant | Target Reference(s) | Summary |
| --- | --- | --- | --- |
| `c68a-wik2026b/` | $C_{68a}$ | `[Wik2026b]` | Zero-float 260-bit Python + ISO C99 `u128` Korenblum lower bound (`>= 0.52755`, `5/5` red controls) |
| `c20c-iqb2026r/` | $C_{20c}$ | `[Iqb2026r]` | Zero-float dual-route Cheeger–Buser / KLS spectral-weight certificate (`< 5.8989`, `7/7` red controls) |
| `c59a-feng2026g/` | $C_{59a}$ | `[Feng2026g]` | Zero-float dual-route bidisc Bohr radius upper bound (`< 0.302825279490987594821834194063173855726`, `4/4` red controls) |
| `c33a-ihara/` | $C_{33a}$ | `[Iqb2026m]`, `[Feng2026-33a]` | Zero-float Artin–Schreier, subfield logarithmic witness, and Golod–Shafarevich replay (`49152/154187`, `1572864/4949243`, `6/6` red controls) |
| `c81a-gu2026/` | $C_{81a}$ | `[Gu2026]` (lower) | Zero-float sieve/convexity replay over 4,000,075 Chaffin twin-prime blocks (`> 1.84180169665638`, `5/5` red controls) |
| `c31a-gu2026/` | $C_{31a}$ | `[Gu2026]` | Zero-float dual-route KL-divergence redistribution replay (`< 0.82196291938286845`, `6/6` red controls) |
| `c87a-iqb2026k/` | $C_{87a}$ | `[Iqb2026k]` | Zero-float discriminant, 9 genus generators, Hensel rank 9, Pell unit, and GS polynomial replay (`< 770.643156`, `7/7` red controls) |
| `c84b-iqb2026l/` | $C_{84b}$ | `[Iqb2026d]`, `[Iqb2026l]` | Zero-float 320-bit prime-splitting, dual LP, hyperbolic-cosine & B-spline replay (`<= 1.94828`, `<= 1.94573`, `6/6` red controls) |
| `c3b-eri3b2026/` | $C_{3b}$ | `[Eri3b2026]` | Zero-float pure-$\mathbb{Z}$ HNF + difference-injective closure + Matúš cuts replay (`1002539/550576`, `6/6` red controls) |
| `c15b-du2026/` | $C_{15b}$ | `[Du2026-15b]` | Zero-float 34-step completion recurrence dual-engine replay (`> 0.46652562338232`, `4/4` red controls) |
| `c1d-kir2026b/` | $C_{1d}$ | `[Kir2026b]` | Zero-float dual-engine transfer-box and 107,200 surviving-pairs replay (`1.333333333441`, `4/4` red controls) |
| `c24a-eri24a2026/` | $C_{24a}$ | `[Eri24a2026]` | Zero-float dual-route algebraic/rational/combinatorial replay (`6.83885`, `6.8389`) |
| `c1a-du2026/` | $C_{1a}$ | `[Du2026-1a]` | Triple-engine bit-for-bit replay ($N=2^{23}$ C99 NTT + Vulkan GPU NTT + GMP Kronecker + ARM64, `6/6` red controls) |
| `c22a-gu2026/` | $C_{22a}$ | `[Gu2026]` | Zero-float Python Bernstein + ISO C99 `__int128` helicity quadrature (`< 8.568893`, `6/6` red controls) |
| `c57a-gu2026/` | $C_{57a}$ | `[Gu2026]` | Clean-room 185-bit `mpmath.iv` + Kronecker $L^2$ residual Bloch upper bound (`< 0.47185675`, `4/4` red controls) |
| `c81a-du2026-up/` | $C_{81a}$ | `[Du2026-81a]` | Zero-float 320-bit Python + ISO C99 Q60 Brun upper bound (`< 2.270966`, 219 majorants / 119 EBV panels, `6/6` red controls) |
| `c23c-eri23c2026/` | $C_{23c}$ | `[Eri23c2026]` | Zero-float dual-route algebraic, parity, exhaustive peak & Table 2 audit (`<= 2`, `6/6` red controls) |
| `c17a-gu2026/` | $C_{17a}$ | `[Gu2026]` | Zero-float dual-engine ($10^{90}$ / $2^{300}$) diagonal Ramsey recursion (`< 3.4270852`, 77 rows / 45,312 log audits, `5/5` red controls) |
| `c13b-gu2026/` | $C_{13b}$ | `[Gu2026]` | Zero-float dual-engine ($10^{60}$ / $2^{200}$) degree-24 Taylor-Jet Lebesgue universal cover (`< 0.84408618768656634`, `5/5` red controls) |
| `c12a-gu2026/` | $C_{12a}$ | `[Gu2026]` | Zero-float dual-engine ($10^{60}$ / $2^{200}$) BHH TSP upper (`< 0.83422`) and lower (`> 0.66575`) bounds (`6/6` red controls) |
| `c57c-gupta2026/` | $C_{57c}$ | `[GuptaC57c2026]` | Clean-room exact `Fraction` Bernstein + 150-bit `mpmath.iv` + C99 outward-rounded interval univalent Bloch upper bound (`< 0.6562680045`, `4/4` red controls) |
| `c41b-feng2026/` | $C_{41b}$ | `[Feng2026c41b]` | Dual orthogonal zero-float C99 (`u256` inclusion–exclusion + GMP `mpq_t` convex splitting) across 2,914,790 boxes (`<= 4317/2500`, `8/8` red controls) |

## Standalone Certificate Branches

- Branch `c59a-k12-bohr-lower-record`: Certified degree-12 Agler–Herglotz lower bound $K_2 \ge 7471/24671$ for $C_{59a}$ (`k12_7471_24671_cert.json.gz`, 39.8 MB, kept on an isolated branch to keep `main` lightweight).

## Author & AI Disclosure

- **Author:** Reid Ryo Kawane (`@mrsoarer-rgb`, ORCID: `0009-0001-5616-7112`)
- **License:** Apache-2.0
- **AI assistance:** Prepared with AI assistance under the human author's direction, review, and verification.
