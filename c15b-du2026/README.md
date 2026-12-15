# Independent Clean-Room Replay: $C_{15b}$ (`[Du2026-15b]`, $> 0.46652562338232$)

Standalone, zero-float, zero-shared-code independent replay of `[Du2026-15b]` (`math-optimization-problems/c15b-dual-matrix-multiplication-exponent`, commit `c2c6a7e`, `certificate/cert_exact.json`, SHA-256 `3cbe966f57efe26e9a82a154313f8c664fb41b4067830cb2693a3ef20236c98f`).

## Verified Receipts

- **Clean-room discipline & scope:** Reads only `cert_exact.json`; zero author verifier code read or executed. AST zero-float/zero-`/` clean `(0, 0, 0)`. Certifies the 34-step completion recurrence and rational lower bound unconditionally; cites `[OAI2026]` Lemma 12.1 for the analytic reduction.
- **Dual-architecture (`Linux x86_64` + `macOS ARM64`) exact results:** `34` steps, `b = 15655155793920`, coarse-word counts `2*2^m - 1` verified for `m = 2..6`; Engine A (`2^320` Mercator) and Engine B (`10^96` $\operatorname{atanh}$) on both reduced and unreduced recurrences overlap at `[0.46652562338232663495181771450381, ...382] > 5831570292279/12500000000000`, reproduce `[OAI2026]` 7-step control (`0.466101554898...`), and refuse `4/4` red negative controls.

## Author & AI Disclosure

- **Author:** Reid Ryo Kawane (`@mrsoarer-rgb`, ORCID: `0009-0001-5616-7112`), Apache-2.0, prepared with AI assistance under human direction, review, and verification.
