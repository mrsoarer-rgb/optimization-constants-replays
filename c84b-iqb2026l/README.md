# Independent Clean-Room Replay: $C_{84b}$ (`[Iqb2026d]` $1.94828$ & `[Iqb2026l]` $1.94573$)

Independent zero-float, zero-shared-code, zero-external-dependency replay of both unconditional real sum-product upper bounds of Rahim Iqbal (`[Iqb2026d]` $C_{84b} \le 48707/25000 = 1.94828$ and `[Iqb2026l]` $C_{84b} \le 194573/100000 = 1.94573$, `abdulrahimiqbal/verified-world-records`, commit `00d4e4acac99c86358b61959a5b7b0019b10a453`).

## Scope & Provenance

- **Upstream specification read:** `examples/sum_product_c84b/PROOF.md` (SHA-256 `6a5717deb5a5fa5f02ba5a350002f0514590adacc527933778d0fcf443333e1e`) and `examples/martinet_87a/PROOF.md` (for the `[Iqb2026l]` parameters $\operatorname{rd} < 770.643156$, $b = 3/50$, $\eta = 1/3000$).
- **Clean-room discipline:** None of the author's code (`verify_c84b.py`, `verify_c84b_bonus.py`, `C84bSumProduct.lean`) was read or executed.
- **Orthogonal arithmetic engine:** Pure Python 3 standard library implementing 320-bit outward-rounded integer interval arithmetic (`0` floats, `0` `/` operators, `0` external libraries), with Euler–Maclaurin $\gamma$, shifted Stirling $\ln\Gamma$ and digamma $\psi$, Machin $\pi$, binary-reduced `atanh` $\ln$, and exact $\mathbb{F}_p[x]$ distinct-degree factorization.
- **Verification scope:** Independently certifies the entire prime-splitting / $p$-adic Newton-polygon audit of $f_{\mathrm{HMR}}$ up to $P_{\max} = 10{,}000$, the zero-tail-error `[TV2002]` dual LP ($\lambda = 543/10000$) including monotonicity across all `1,280` consecutive prime powers, the $K_{\cosh}(R)$ volume/entropy parameters, the 4-fold B-spline Poisson dual margin $\Lambda_0 > 4$, and both headline upper bounds (`1.948276452322 < 1.94828` and `1.945724277051 < 1.94573`). The analytic proofs of Propositions 2.2, 3.1, 4.2, the field isomorphism $K_0 \cong K_H$ (for `[Iqb2026l]`), and the external `[HMR2021]` / `[TV2002]` / `[Iqb2026k]` theorems are cited rather than formalized here.

## Verified Receipts

- **Zero-float AST audit:** `float_consts=0, float_names=0, div_ops=0, banned_imports=[]`; runtime `2.2s`.
- **Prime-splitting audit (`1,229` primes $p < 10{,}000$):** `f_HMR` irreducible mod `11`; `1,220` squarefree Case-A primes factored via exact $\mathbb{F}_p[x]$ DDF; exact `9` non-squarefree primes `[2, 3, 7, 13, 29, 41, 97, 113, 3079]` audited with all 8 Case-B Newton-polygon / residual-polynomial checks + conservative cap `1` at `3079`, yielding `313` active prime powers.
- **Dual LP & monotonicity (`1,280` prime powers $q < 10{,}000$):** Tail threshold $\in [0.054297668685, 0.054297668686] < 0.0543 = \lambda$; strict decrease $s(q_{\mathrm{next}}) < s(q)$ verified across all `1,280` prime powers.
- **`[Iqb2026d]` ($\operatorname{rd} < 857.5662$, $b=29/500$, $\eta=1/4000$):** $\log(h_K R_K)/d \le 2.811298774099$ ($R_0 \le 16.6315047654$), $\Lambda_0 \ge 20.79161228 > 16 > 4$, $c \ge 0.051723547678$, **$C_{84b} \le 1.948276452322 < 48707/25000 = 1.94828$**.
- **`[Iqb2026l]` ($\operatorname{rd} < 770.643156$, $b=3/50$, $\eta=1/3000$):** $\log(h_K R_K)/d \le 2.754960701939$ ($R_0 \le 15.7204231086$), $\Lambda_0 \ge 17.78961049 > 16 > 4$, $c \ge 0.054275722949$, **$C_{84b} \le 1.945724277051 < 194573/100000 = 1.94573$**.
- **Red negative controls (`6/6` rejected for exact intended reason):** $\lambda = 0.05429$ (tail failure), tightened targets `1.94572` and `1.94827`, small $\eta = 1/100000$ ($\Lambda_0 \le 4$), tampered $g_{\mathrm{HMR}}(0)$, and `PROOF.md` SHA-256 tamper.

## Run

```bash
python3 -B -W error verify_c84b_cleanroom.py upstream/PROOF.md
```

## Author

Reid Ryo Kawane (ORCID: `0009-0001-5616-7112`), prepared with AI assistance.
