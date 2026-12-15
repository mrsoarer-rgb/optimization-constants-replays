# Clean-Room Independent Replay — `C_57a` Upper Bound `[Gu2026]` ($B < 0.47185675^*$)

**Author:** Reid Ryo Kawane (ORCID: [0009-0001-5616-7112](https://orcid.org/0009-0001-5616-7112))  
**Target row:** `constants/57a.md`, upper bound `$< 0.47185675$`\* (`[Gu2026]`)  
**Upstream specification:** `FireflySentinel/optimization-constants-llm-experiment @ 93d0b95156ebb653abf58e8f7fa80616efc75eb7`, `bloch-constant/PROOF.md` (SHA-256 `dfd1e81f462094a175bfc7d4f5b7d430affafb4775903ce778aea5d00f667579`). Zero author verifier code (`bounds.py`) was downloaded, read, or executed.

## Method
`replay_c57a_gu2026.py` independently re-derives and certifies every numerical inequality and table entry across Sections 2, 6, 7, 8, 9, 10, and 11 of `PROOF.md` using only Python stdlib + `mpmath.iv` (55 decimal digits / ~185-bit real interval arithmetic; zero `python-flint` / Arb dependency):
1. **Stirling $\Gamma$ enclosure for $A$:** Exact rational Bernoulli numbers $B_0\dots B_{42}$ + shifted Stirling series at $z = x + 64$ with exact alternating remainder bracket (self-tested against $\Gamma(1)=1$, $\Gamma(1/2)=\sqrt{\pi}$, and Euler reflection identities) certify $A \in [0.4718616534526818, 0.4718616534526818] < 0.471861654$.
2. **Sections 6–7:** Certifies $a_t, b_t, \|L\|_{\mathrm{op}} \le 1.007542507 < 1.008$ at $t=3/400$, axis coordinates $(u_1,v_1), (u_2,v_2)$, Cauchy decay $|d_n| \le 17 p^{|n|}$, $2\times 2$ system for $(d_1,d_2)$, degree-5 Laurent inversion for $c_1, c_2, |c_n| < 0.004$, and eq. (11) kernel integrals + infinite tail yielding $q(U^{(1)})+q(U^{(2)}) \in [0.0004570634286, 0.0004575426182] > 0.00045706$.
3. **Section 8:** Evaluates all 48 directed geodesic edges (22 + 22 + 4) on 8 subintervals each with degree-64 Taylor log polynomials (asserting $|\log|z(x_0)|| < 2$, $|D_i| < 1/2$, $\|P\|_{\ell^1} < 4$, $\|P'\|_{\ell^1} \le 2$ on every subinterval), reproducing `0.0737004350035`, `0.0337073029160`, `0.0239506065060` to $<10^{-12}$ and certifying $W \in [0.50074035341, 0.50074522355] < 0.500746$.
4. **Sections 9–11:** Certifies $M/|c| < 0.393$, $T_0 < 1.6\times 10^{-5}$, $e_s < 0.000161$, truncation (16) $< 10^{-6}$, and all 8 vertex disk classes (42 disjoint disks, $m=0\dots 96$) via exact integer Kronecker polynomial squaring + rigorous $L^2([0,1], x\,dx)$ Hilbert-space residual, reproducing all 16 table entries to 9 digits ($X_0 \approx 0.2176715586 > 0.21767$, $E_0 \approx 0.0867385424 \in (0.086738, 0.086739)$, $X \ge 0.2176280045 > 0.21761$), giving $\log k \le -1.0399734\times 10^{-5} < -10395/10^9$ and $B \le 0.471856746242451 < 0.47185675$.
5. **Four red negative controls (4/4 refused):** tighter target `0.47185670`, over-large deformation $t=1/50$ (full Section 6+10 recomputation), omitting primary vertex disk $P$, and flipping the sign of $q(U^{(1)})+q(U^{(2)})$.

## Reproduce
```bash
python3 -I -B -W error replay_c57a_gu2026.py
```

## Honest Scope & AI Disclosure
- **Scope:** Certifies all finite interval arithmetic inequalities and numerical bounds of `PROOF.md` Sections 2 and 6–11 with an independent interval engine (`mpmath.iv` + Kronecker exact squaring) and zero shared author code. Inherits the analytic triangulation/developing-map theorems of `[Zha2026]` (Lemmas 2.5, 3.1, Prop. 3.2) and Ahlfors–Bers straightening (Theorems 5, 6) as proved in `PROOF.md` Sections 2–6. Per `CONTRIBUTING.md`, `*` is retained pending maintainer review.
- **AI assistance:** Independent verifier implementation, testing, and documentation were prepared with AI coding assistance under human direction and review.
