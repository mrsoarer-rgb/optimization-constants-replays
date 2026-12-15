# Independent Clean-Room Replay: $C_{87a}$ (`[Iqb2026k]`, $770.643156$)

Independent zero-float, zero-shared-code, zero-dependency replay of the unconditional totally real Hilbert $2$-class field tower certificate of Rahim Iqbal (`[Iqb2026k]`, `abdulrahimiqbal/verified-world-records`, commit `00d4e4acac99c86358b61959a5b7b0019b10a453`, `examples/martinet_87a/PROOF.md`).

## Scope & Provenance

- **Upstream specification read:** `examples/martinet_87a/PROOF.md` (SHA-256 `4c169efb6ceb9ad302e36520d9af12a2690d575fdb67e7a7f1758ef3edb10bd8`).
- **Clean-room discipline:** None of the author's code (`verify_c87a.py`, `verify_c87a.gp`, `C87aMartinet.lean`) was read or executed. All auxiliary algebraic witnesses not tabulated in `PROOF.md` (the integral quotients $c_i = \eta / b_i$, mod-$4$ square roots $\tilde{w}_i$ of $c_i$, exact Bézout pairs $(u_i, v_i)$ with $u_i b_i + v_i c_i \equiv 1 \pmod{f_k}$, and the $\mathbb{F}_2$ inverse matrix $M^{-1}$) are independently computed and verified from scratch.
- **Verification scope:** Independently certifies every algebraic number-theoretic, mod-$4$ discriminant, Bézout coprimality, Hensel/Legendre rank-$9$, $\mathbb{Z}[z]$ Pell unit, Golod–Shafarevich dichotomy, and $12$th-power root discriminant inequality of Section 2 (`0.06s`, pure stdlib zero-float `int`/`Fraction`). Section 1's characteristic-$2$ Galois–Jordan-block Golod–Shafarevich theorem (Step A pro-$2$ Zassenhaus filtration, Step B equivariant Shafarevich–Tate–Nakayama, Step C Vinberg's theorem) was audited mathematically on paper and is outside machine-checked scope here.

## Verified Receipts

- **Zero-float AST audit:** Pure Python 3 stdlib (`ast`, `copy`, `hashlib`, `json`, `os`, `sys`, `fractions`), `float_consts=0, float_names=0, div_ops=0, banned_imports=[]`.
- **Base field $k = \mathbb{Q}[z]/(f_k)$:** Irreducible over $\mathbb{F}_2$, exact Sturm count `6` distinct real roots (+ 7-point IVT sign alternation), exact trace-matrix $\operatorname{disc}(f_k) = 3{,}527{,}069 = 7^4 \cdot 13 \cdot 113$.
- **Quadratic generator $\eta$:** Exact Faddeev–LeVerrier characteristic polynomial matches `PROOF.md` §2.1 identically, strictly alternating signs ($\eta \gg 0$), $N_{k/\mathbb{Q}}(\eta) = 7^2 \cdot 13^5 \cdot 29^4 \cdot 41^4 \cdot 97$ ($v_{97}=1$ odd $\implies \eta \notin k^{\times 2}$), exact mod-$4$ square witness $\eta = (z^4)^2 + 4 r_\eta$, yielding $|\Delta_K| \le D_K = 43{,}877{,}301{,}079{,}692{,}647{,}552{,}556{,}883{,}635{,}770{,}629$.
- **Nine genus generators $b_1, \dots, b_9$:** All `9/9` strictly alternating charpolys ($b_i \gg 0$) with exact norms `[61789, 841, 2197, 200941, 142129, 1681, 200941, 240149, 448253]`, exact integral $c_i = \eta/b_i \in \mathbb{Z}[z]/(f_k)$, exact mod-$4$ square witnesses for both $b_i$ and $c_i$, and independently computed integer HNF Bézout identities $u_i b_i + v_i c_i \equiv 1 \pmod{f_k}$.
- **Hensel/Legendre rank-$9$ & Pell unit:** All `9/9` prime-root pairs verified simple roots of $f_k$ with $(\eta(s_i)/p_i) = +1$, reproducing row masks `[185, 317, 90, 110, 97, 211, 171, 349, 246]` with explicit $\mathbb{F}_2$ inverse `M^{-1} = [146, 511, 41, 348, 446, 411, 281, 490, 448]` (rank `9`); exact polynomial identity $(2A)^2 - \eta(2B)^2 + 4 = Q \cdot f_k$ holds in $\mathbb{Z}[z]$.
- **Golod–Shafarevich & root discriminant:** $P(9/40) = -71/64000 < 0$ ($d = 9, n = 12, s_u \ge 1$) and exact $12$th-power enclosure $770.643155397248 < \operatorname{rd}(K_H) < 770.643155397249 < 770.643156$.
- **Red negative controls (`7/7` rejected for exact intended reason):** `b_1` tamper (non-integral `c_1`), `w_1` mod-4 tamper, duplicate generator (rank drop over $\mathbb{F}_2$), Pell unit tamper, `s_u = 0` (`P(9/40) = +61/1600 > 0`), tightened target `770.643155`, and `PROOF.md` SHA-256 tamper.

## Run

```bash
python3 -B -W error verify_c87a_cleanroom.py upstream/PROOF.md
```

## Author

Reid Ryo Kawane (ORCID: `0009-0001-5616-7112`), prepared with AI assistance.
