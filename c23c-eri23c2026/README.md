# Independent Clean-Room Replay: $C_{23c}$ (`[Eri23c2026]`)

Independent zero-float verification of the algebraic, rational/transcendental threshold,
combinatorial, and small-case components of $C_{23c} \le 2$ from `[Eri23c2026]`
(`lluiseriksson/partial-hadamard-quadratic-c23c @ 664db41d992ae6b66d0646617c0789a967d1886a`).

## Clean-Room Provenance
- Written solely from `ARR-2026-79SY4NJKH18HF8DW.tex`
  (SHA-256 `a490ae9e03358f3356ea3a5aeb142eb99d60050ab5c44546fc12c7bf1afd2b57`).
- Zero upstream Python or Lean verifier code was read, imported, or executed.
- Run: `python3 -I -B -W error replay_c23c_eri23c2026.py` (pure stdlib, AST `(0, 0, 0)`,
  `banned_imports=[]`, `0.06s`).

## Verification Summary
1. **Exact Algebraic & Gram–Wick Identities (`22/22` checks):**
   - Telescoping identities ($n=1\ldots 50$), Lemma 3.1 exact sextic Taylor expansion of
     $h'(u)\cos u$ (margin $\frac{319}{307200} > 0$), Gram–Wick $\frac{1}{32}+\frac{1}{96}=\frac{1}{24}$,
     Sylvester cancellation ($\frac{1}{64}+\frac{1}{192}-\frac{1}{48}=0$), and exact $n=4$
     constant $-\frac{1}{32}$.
   - Dual-route zero-float certification (180-bit `int` Machin/Mercator AND exact `Fraction`
     `atanh`/Taylor) of all transcendental & threshold inequalities in Sections 3–6:
     $\log 2 > 11/16$, $t_0(2) \ge 2816$, $e^{10^{-3}} < 48/47$, Bernstein rate $89/1350 > 1/16$,
     shell $\frac{1}{2}\log(16/3) < 0.84$, far-arc $e^{-1/8} < 113/128$ and $15/128 > 1/9$,
     all three $C_0 = 1024$ Lemma 6.1 dominance bounds ($844 < 1024$, $469 < 1024$, $26.1 < 64$),
     and Theorem 1.1 inductive margins ($\frac{1}{47}+\frac{6}{2816^4}<\frac{1}{45}$ and
     $\frac{1}{42}+\frac{28}{2816^4}<\frac{1}{40}$).
2. **Exhaustive Combinatorial & Small-Case Suite:**
   - Lemma 2.2 all-peak $+1$ sign congruence verified exhaustively over all `128` peaks of
     column-sign-flipped Sylvester $H_4$, all `32,768` peaks of column-sign-flipped Sylvester $H_8$,
     and common row-negativity parity on Paley $H_{12}$; exact Gram-quartic sums verified
     ($H_4: 1024$, $H_8: 32768$, $H_3: 336$).
   - Theorem 1.5 dichotomy: explicit extra peak $H_4^\top(1,1,1,1)=(4,0,0,0)$, exhaustive
     $2^8=256$ check on $H_4^{(H_4,2)}$ (`16` orthogonal 5th rows), and exhaustive
     $2^{12}=4096$ check on $H_4^{(H_4,3)}$ (`0` orthogonal 5th rows).
   - Brute-force exact counts $N_{1,4}=16$, $N_{2,4}=96$, $N_{3,4}=384$, $N_{4,4}=768$.
3. **180-Bit Zero-Float Audit of Table 2 & Referee Notes:**
   - All `8/8` right-table Sylvester ratios and `6/8` left-table rows match to all printed digits;
     every row lies strictly inside Theorem 1.1's two-sided enclosure.
   - Benign errata caught (zero impact on theorem):
     - Descriptive Table 2 rows `(2, 1000)` and `(3, 1000)` reported `+0.000004` / `+0.000015`
       due to 64-bit float `lgamma` cancellation; exact 180-bit zero-float values are
       `+0.000000651...` ($= 1/(1536\cdot 1000)$) and `+0.000011068...` ($= 17/(1536\cdot 1000)$),
       matching exact $O(t^{-3})$ Stirling asymptotics.
     - In Proof of Theorem 1.1 (lower step), subtracting $t^{-6}$ from a quantity $\ge \frac{1}{4} R_m$
       holds directly because the quantity exceeds $\frac{1}{4}$ unconditionally ($R_m > 0.9999$),
       and even under the weaker $R_m \ge \frac{1}{2}$ yields $-28 t^{-6}$ with $\frac{1}{42}+\frac{28}{2816^4}<\frac{1}{40}$.
4. **Red Negative Controls:** `6/6` rejected (`odd-cardinality peak`, `corrupted H_4 entry`,
   `Bernstein 1/15`, `far-arc 1/8`, `C_0=400`, `odd-K extinction`).

## Honest Scope & Disclosure
This replay certifies all discrete, algebraic, parity, exact-count, Table 2, and rational/transcendental
margin checks zero-float. The continuous real-analytic arguments of Sections 2–6 (elementary $\tan u$
integration, Gaussian moments/Jensen, $\chi_m^2$ Markov tail, sphere-packing covering net, and
Fubini–Cauchy–Schwarz) were audited analytically on paper. Prepared with AI assistance under human
direction and review; keep `*` pending refereed publication.
