# Clean-Room Independent Replay — `C_57c` Upper Bound `[GuptaC57c2026]` ($B_u < 0.6562680045^*$)

**Author:** Reid Ryo Kawane (ORCID: [0009-0001-5616-7112](https://orcid.org/0009-0001-5616-7112))  
**Target row:** `constants/57c.md`, upper bound `$< 0.6562680045$`\* (`[GuptaC57c2026]`)  
**Upstream data-only inputs (ZERO author verifier code read or executed):**
- `certificate/candidate.json` at commit `c13db8494d1f931d83b3d579ddd547f5b7e48d00` (SHA-256 `3381a057e7956bfc7a781e640ea082cb759083dd9caaab1152572cf28217dc28`)
- `certificate/w2026_candidate.json` control at commit `c13db8494d1f931d83b3d579ddd547f5b7e48d00` (SHA-256 `c02b146324a950d6d864c6e94eee6068dcdadc2473cfa820ef35ddde8fbafbf9`)

## Method
`replay_c57c_gupta2026.py` + `c57c_eps_iv.c` independently certify every computational stage of the proof without `python-flint` (avoiding `acb_series` truncation cap issues) using only Python stdlib + `mpmath.iv` + a portable zero-dependency ISO C99 compiler (`cc -O2 -std=c99 -ffp-contract=off -Wall -Wextra -Werror`, `-lm` only):
1. **(E1–E2) Exact rational Bernstein geometry:** Validates $R = 3773153/614801 > 2$, $\rho_0 = 1 + 5\times 10^{-10}$, distinct $0 < b_j < 1$, $y_j > 0$, and pairwise disjointness of all $\binom{5}{2} = 10$ degree-28 Bernstein arcs in 100% exact `Fraction` arithmetic via exact de Casteljau subdivision.
2. **(C1) Real integral $J$:** 150-bit (45-digit) `mpmath.iv` adaptive Taylor-model integration (degree 10, exact shifted Horner polynomials) certifying a tight 15-digit enclosure of $J \approx -0.00480352674098$.
3. **(C2) Variation integrals $\varepsilon_1 \dots \varepsilon_5$:** Zero-dependency ISO C99 outward-rounded IEEE-754 interval Taylor engine (`c57c_eps_iv.c`: `volatile` scalar ops + 1-ULP `nextafter` outward rounding, `-ffp-contract=off`, exact `Fraction`-verified hex-float input enclosures, exact Bernstein de Casteljau subdivision + convex hull with $O(1)$ conditioning, adaptive dyadic bisection) certifying $2\sum_{j=1}^5 \varepsilon_j < 10^{-11}$, independently cross-checked at 15 point samples (3 per arc) against 45-digit `mpmath.iv`.
4. **(C3) Inradius cover $\rho(D) \le 1 + 5\times 10^{-10}$:** Rigorous dyadic quadtree cover of the symmetry sector $\{0 \le \arg w \le \pi/3, |w| < R - \rho_0\}$ where every leaf is certified strictly by exact rational (`outside_sector`, `outside_circle`, Goodman `slit1`) or 150-bit `mpmath.iv` (`slit2`, `arc` boundary sample) tests; an untrusted float grid is used solely to propose candidate arc witnesses, never to certify.
5. **(C4) Final ratio & 4 mandatory red negative controls:** Combines (C1)–(C3) via Lemmas 2(a) and 3 in 150-bit `mpmath.iv` to certify $\rho(D)/r(D,0) < 0.6562680045$, and rejects all 4 red controls: (1) tighter target `0.656268004`, (2) `[W2026]` domain tested against `0.6562680045` (while accepting it at `0.6562681`), (3) crossing-arc tamper caught by exact Bernstein (E2), and (4) dropped arc 5 refused by the inradius cover.

## Reproduce
```bash
python3 -I -B -W error replay_c57c_gupta2026.py
```

## Honest Scope & AI Disclosure
- **Scope:** Independently certifies all finite computational stages (E1–E2, C1–C4) from the raw JSON arc certificates with zero shared author code and without `python-flint`. Relies on the analytic Schwarz–Christoffel / Goodman-domain lemmas of `[W2026]` (arXiv:2610.34580, Lemmas 7.1–7.2 / 8.1–8.2) cited in `PROOF.md`. Per `CONTRIBUTING.md`, `*` is retained pending maintainer review.
- **AI assistance:** Independent verifier implementation, testing, and documentation were prepared with AI coding assistance under human direction and review.
