# Independent Clean-Room Replay: $C_{22a}$ (`[Gu2026]`)

Independent zero-float verification of the asymptotic tight-knot constant upper bound
$C_{22a} < 8.568893$ from `[Gu2026]`
(`FireflySentinel/optimization-constants-llm-experiment @ a94acafd7bdd3b01971a4a340e88b0e388a61f01`).

## Clean-Room Provenance
- Written solely from the mathematical definitions and integer Chebyshev tables `(g, y)` in
  `PROOF.md` (SHA-256 `78b4c7faddfa007ed2171f999a2a6ab6a1a6cc857535f81e5158f3655a71e66f`).
- Zero upstream Python code (`certificate.py`, `pressure_data.py`) was read, imported, or executed.
- Run: `python3 -I -B -W error replay_c22a_gu2026.py` (compiles `c22a_gu_quad.c` with
  `cc -O3 -std=c99 -Wall -Wextra -Werror`; Python AST `(0, 0, 0)` with `banned=[]`;
  C99 audit `float_kw=0, double_kw=0, math_h=0`).

## Verification Summary
1. **Part 1 — Exact Integer Bernstein Subdivision (Pure Python):**
   - Builds exact integer polynomials $G$ (deg 14), $p$ (deg 20, 7), $B$ (deg 20, 7),
     $U$ (deg 46, 7), $X$ (deg 60, 8), $K$ (deg 120, 16), verifies exact zero-remainder
     division $(1-u) \mid K$, and constructs $E = \frac{1+u}{1-u}K$ of degree `(120, 16)`.
   - Certifies $G > 0$ (`2` boxes), $p > 0$ (`10` boxes), $E > 0$ (`53` boxes),
     simultaneous $(B, U)$ subdivision (`11` boxes: $B > 0$ or $U > 0$ or $U < 0$),
     $U(u, 0) > 0$ on $[0, 1/2]$, exact `33` positive followed by `14` negative Bernstein
     coefficients for $U(u, 0)$ on $[1/2, 1]$ (unique simple root), and $B(u, 0) > 0$ on $[1/2, 1]$.
2. **Part 2A — Exact Closed-Form Volume $V$ (200-bit integer $\pi$, Machin & Gauss–Euler):**
   - Exact rational formula $V = \left(-\frac{9265634938414643}{4000000000}\right)\pi^2
     + \left(\frac{101371086546800062424}{13929931640625}\right)\pi$.
   - Both $\pi$ routes overlap: $V \in [2.61886842996697003912, 2.61886842996697003913]
     < V_+ = 2618868429967/10^{12}$.
3. **Part 2B — Zero-Float C99 `__int128` (`SHIFT = 60`) Exact Polynomial Helicity Quadrature:**
   - Uses the exact division-free algebraic cancellation
     $W(u)(3EP^2 - E^2P^6) = u^6(1+u)^2\lambda(u)\bigl(3(1-u)KP^2 - (1+u)(KP^2)^2 P^2\bigr)$
     and verifies every Clenshaw–Curtis moment identity $\sum_a \omega_a^{(N,k)} T_i^*(x_a^{(N)}) = \ell_{ki}$.
   - **Route A (`(144, 88)`, `Z = 10^14`, `1132 x 556`):**
     $H \in [0.471316243586043, 0.471316243586597] > H_- = 471316243586/10^{12}$,
     and exact integer cross-multiplication $12 V^4 < (8568893/10^6)^4 H^3$ holds.
   - **Route B (independent `(96, 56)`, `Z = 10^10`, prime grid `853 x 373`):**
     $H \in [0.471316240496245, 0.471316240496758]$, independently satisfying
     $12 V^4 < (8568893/10^6)^4 H^3$.
4. **Red Negative Controls:** `6/6` rejected (`tighten target to 8.568892`, `corrupt g[0]`,
   `corrupt y[0][0] breaks E>0`, `flip U(u,0) sign`, `corrupt P breaks H`, `under-resolved (32,20)`).

## Honest Scope & Disclosure
This replay certifies all Section 3–4 polynomial identities, Bernstein positivity and unique-maximum
constraints, exact volume $V$, exact polynomial helicity lower bounds, and integer cross-multiplication
in zero-float arithmetic. The analytic flux-tube realization and Shumakovitch braid-crossing theorem
in Section 2 remain paper arguments. Prepared with AI assistance under human direction and review;
keep `*` pending refereed publication.
