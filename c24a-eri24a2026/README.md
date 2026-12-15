# Independent Clean-Room Replay: $C_{24a}$ (`[Eri24a2026]`)

Independent zero-float verification of the Komlós discrepancy upper bound
$C_{24} \le 683885/100000 = 6.83885$ (and primary bound $68389/10000 = 6.8389$)
from `[Eri24a2026]` (`lluiseriksson/komlos-weighted-epigraph-lift @ d91e0f5182e06ea9d68df4b13f83fc22ffa31c04`).

## Clean-Room Provenance
- Built solely from the mathematical definitions, Theorem 1.3 / Theorem 1.5, and Table 1–2
  specification in `komlos_weighted_epigraph_lift.tex` (SHA-256 `2323dde9dc5b07da756dd64669954d808b8a69f097496fbf87850108d6dd41e2`).
- Zero upstream Python or Lean verifier code was read, imported, or executed.
- Run: `python3 -I -B -W error replay_c24a_eri24a2026.py` (pure stdlib, AST audit `(0, 0, 0)`).

## Dual Independent Zero-Float Routes
1. **Route A (180-bit fixed-point `int`, zero `Decimal`/`Fraction`/`math`):** Machin $\pi$,
   binary-halving Taylor $\exp$, `atanh` $\log$, alternating Taylor $\Phi_{\mathrm{N}}$,
   4th-order Composite Simpson quadrature (exact $f^{(4)}$ Peano remainder, $N_1 = 60$ panels),
   independent 17-knot uniform partition $m_k = 1 + k/8$ of $[1, 3]$ ($N_2 = 600$ cells),
   and direct 9-point Lemma 3.1 exact $A_\delta(\xi)$ enclosure check.
   - Sharp `683885/100000`: $h^*_{\mathrm{Gauss}} \in [2.0000591398, 2.0000591401]$,
     $\mathcal{E}_{1\mathrm{D}} \le 5.77028\times 10^{-5}$, net margin $\ge +1.4371\times 10^{-6} > 0$.
   - Primary `68389/10000`: $h^*_{\mathrm{Gauss}} \in [2.0000652024, 2.0000652026]$,
     $\mathcal{E}_{1\mathrm{D}} \le 5.77051\times 10^{-5}$, net margin $\ge +7.4973\times 10^{-6} > 0$.
2. **Route B (36-digit `Decimal` explicit `ROUND_FLOOR`/`ROUND_CEILING`, zero black-box `exp`/`ln`/`sqrt`):**
   Gauss–Euler $\pi$, Mercator $\log$ ($2 = \frac{4}{3}\frac{5}{4}\frac{6}{5}$), Marsaglia positive-term
   series for $\Phi_{\mathrm{N}}$, 2nd-order Composite Trapezoidal quadrature ($f''$ Peano, $N_1 = 480$)
   auditing all 6 half-unit blocks of Table 2, and paper's 10-knot partition ($N_2 = 300$) auditing
   all 6 unit blocks of Table 2.
   - Sharp `683885/100000`: $h^*_{\mathrm{Gauss}} \in [2.0000584705, 2.0000597917]$,
     $\mathcal{E}_{1\mathrm{D}} \le 5.64547\times 10^{-5}$, net margin $\ge +2.0159\times 10^{-6} > 0$.
   - Primary `68389/10000`: $h^*_{\mathrm{Gauss}} \in [2.0000645331, 2.0000658542]$,
     $\mathcal{E}_{1\mathrm{D}} \le 5.64570\times 10^{-5}$, net margin $\ge +8.0761\times 10^{-6} > 0$.
3. **Controls:** Route A/B strictly overlap on both targets; `[AS2026]` uniform-lift ($a=0$) positive
   control strictly brackets $C_{\mathrm{AS}} \in (6.901257401, 6.901257402)$; `7/7` red negative
   controls rejected (`6.838`, `6.83880`, weak `a=1/100`, `a=1/5`, `lambda=1003/1000`, `C=6`, corrupt knot).

## Honest Scope & Disclosure
This replay certifies all numerical enclosures of Theorem 1.3 and Theorem 1.5, Table 1–2 blocks,
Lemma 3.1 pointwise checks, and precondition gates in zero-float arithmetic. The continuous
measure-theoretic steps of Theorem 1.1 / Lemma 2.2 (Tonelli/Fubini, Hahn–Banach) and the
cosine-transform ODE of `[AS2026]` Lemma 2.7 / Theorem 1.2 remain analytic paper arguments.
Prepared with AI assistance under human direction and review; keep `*` pending refereed publication.
