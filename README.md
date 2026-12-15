# Independent Clean-Room Replays for `teorth/optimizationproblems`

Collection of standalone, zero-float, zero-shared-code clean-room replays of computer-assisted certificates in [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems).

Each subdirectory is self-contained, reads only the pinned upstream data certificate (or published mathematical specification) with zero author verifier code read or executed, verifies exact SHA-256 digests, enforces negative controls, and is confirmed across both `Linux x86_64` and `macOS ARM64`.

## Replays

| Subdirectory | Constant | Target Reference(s) | Summary |
| --- | --- | --- | --- |
| `c20c-iqb2026r/` | $C_{20c}$ | `[Iqb2026r]` | Zero-float dual-route Cheeger–Buser / KLS spectral-weight certificate (`< 5.8989`, `7/7` red controls) |
| `c59a-feng2026g/` | $C_{59a}$ | `[Feng2026g]` | Zero-float dual-route bidisc Bohr radius upper bound (`< 0.302825279490987594821834194063173855726`, `4/4` red controls) |
| `c33a-ihara/` | $C_{33a}$ | `[Iqb2026m]`, `[Feng2026-33a]` | Zero-float Artin–Schreier, subfield logarithmic witness, and Golod–Shafarevich replay (`49152/154187`, `1572864/4949243`, `6/6` red controls) |
| `c81a-gu2026/` | $C_{81a}$ | `[Gu2026]` (lower) | Zero-float sieve/convexity replay over 4,000,075 Chaffin twin-prime blocks (`> 1.84180169665638`, `5/5` red controls) |
| `c31a-gu2026/` | $C_{31a}$ | `[Gu2026]` | Zero-float dual-route KL-divergence redistribution replay (`< 0.82196291938286845`, `6/6` red controls) |
| `c87a-iqb2026k/` | $C_{87a}$ | `[Iqb2026k]` | Zero-float discriminant, 9 genus generators, Hensel rank 9, Pell unit, and GS polynomial replay (`< 770.643156`, `7/7` red controls) |
| `c84b-iqb2026l/` | $C_{84b}$ | `[Iqb2026d]`, `[Iqb2026l]` | Zero-float 320-bit prime-splitting, dual LP, hyperbolic-cosine & B-spline replay (`<= 1.94828`, `<= 1.94573`, `6/6` red controls) |

## Author & AI Disclosure

- **Author:** Reid Ryo Kawane (`@mrsoarer-rgb`, ORCID: `0009-0001-5616-7112`)
- **License:** Apache-2.0
- **AI assistance:** Prepared with AI assistance under the human author's direction, review, and verification.
