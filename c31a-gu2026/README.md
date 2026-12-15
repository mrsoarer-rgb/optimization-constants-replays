# Independent Clean-Room Replay: $C_{31a}$ (`[Gu2026]`, Binary Chvátal–Sankoff Upper Bound $< 0.82196291938286845$)

Standalone, zero-float, zero-shared-code independent replay of Alex Gu's rational redistribution and KL-divergence upper bound `[Gu2026]` for $C_{31a} = \gamma_2$ (`FireflySentinel/optimization-constants-llm-experiment`, commit `87ea4fb29209436e83dd5d7871986fc6a3696d9f`, `chvatal-sankoff-constant/PROOF.md`, SHA-256 `157e51a7b428609afd2195619f5c70e02102aac133986cdee9f75551e82050d0`).

## Clean-Room Discipline & Scope

- **Zero author code:** Author's `check.py` was never downloaded, read, or executed.
- **Zero floats / zero `/` / pure Python stdlib:** AST-audited `(0, 0, 0)` pure Python 3.9+ standard library.
- **Verification scope:** Independently verifies all rational parameters, eq. (9)/(11)/(12) redistribution inequalities, all 16 Section 6 table entries, KL-divergence series identity $\Delta = \sum_{t\ge 0} P_t \log(P_t/Q_t)$, and the final bound $\gamma_2 < 0.82196291938286845$ via two orthogonal zero-float routes; inherits `[Tom2026]`'s $h=13$ automaton certificate ($z = 223/625$, $\lambda = 8116075413730513074/2^{64}$) and the analytic covering/max-flow proof in `PROOF.md`.

## Verified Receipts

- **Route A (exact `Fraction` + $\operatorname{atanh}$ log + series $\Delta$):** Verifies eq. (9) (`t=0..16`), single sign change of $f_t$, eq. (11) `Z(0), Z(1), Z(2)` (`N=15, 30`), eq. (12) `B_0(m) > C_0(m)` + 2D regrouping + all 16 Section 6 table entries, enclosing $\Delta \in [0.0011012949182504588927662679,\ \ldots 2680]$ and $\gamma_2 \le 0.8219629193828684452925471881 < 0.82196291938286845$.
- **Route B (pure 220-bit `int`, zero `Fraction` / zero `atanh`, Mercator + direct KL-divergence sum with closed-form tail):** Overlaps Route A within width $\le 5 \times 10^{-30}$ on $\Delta$ and $\le 1 \times 10^{-30}$ on $\gamma_2$.
- **Negative controls (`6/6` rejected):** tightened target `...844`, bumped $\lambda + 2^{-33}$, `j_max = 10`, corrupted `c_0 = 8/1000`, corrupted Section 6 table entry, and zero-$\Delta$ baseline.
- **Dual-architecture confirmation:** Confirmed bit-for-bit on both `Linux x86_64` and `macOS ARM64` under `python3 -I -B -W error`.

## Reproduction

```bash
curl -fsSL -o PROOF_gu.md \
  https://raw.githubusercontent.com/FireflySentinel/optimization-constants-llm-experiment/87ea4fb29209436e83dd5d7871986fc6a3696d9f/chvatal-sankoff-constant/PROOF.md
echo "157e51a7b428609afd2195619f5c70e02102aac133986cdee9f75551e82050d0  PROOF_gu.md" | sha256sum -c -
python3 -I -B -W error replay_c31a_gu2026.py PROOF_gu.md --out-receipt c31a_replay_receipt.json
```

## Files and SHA-256 Digests

- `replay_c31a_gu2026.py`: `2b35dffb5f817cc64bb2206a51ded06dcc3916b31f65284d9892d4dde6e48381`
- `c31a_replay_receipt.json`: `4f8259e277574943bcfa4fab4f37252da4bd736a914ecc9eb8efafa2a297996d`

## Author & AI Disclosure

- **Author:** Reid Ryo Kawane (`@mrsoarer-rgb`, ORCID: `0009-0001-5616-7112`), Apache-2.0, prepared with AI assistance under human direction, review, and verification.
