# Independent Clean-Room Replay: $C_{68a}$ (`[Wik2026b]`, Korenblum's Constant $c_2 \ge 0.52755$)

Standalone, zero-float, zero-shared-code independent replay of Frank Wikström's computer-assisted lower-bound certificate `[Wik2026b]` for Korenblum's constant $C_{68} = \kappa \ge 10551/20000 = 0.52755$ (`arXiv:2611.39110v1`, Zenodo DOI `10.5281/zenodo.24636468`, archive `korenblum-052755-v1.0.0.zip` MD5 `b3ed91a5afb70868b15eb6cfe23884c7`, inner data file `certificate_c052755.json` SHA-256 `4a68ced13518ed0e7d758662cf876880a501f0ec9ee70010c541624686ccb51b`).

## Clean-Room Discipline & Scope

- **Upstream data read:** Only the rational data fields (`c`, `R`, `27` radial atoms, `749` kernel atoms) of `certificate_c052755.json` and the mathematical definitions in `arXiv:2611.39110v1`.
- **Zero author code:** None of the author's Python verification programs were read or executed.
- **Zero-float dual-layer engine:** AST-audited pure Python 3 stdlib (`0` float literals, `0` banned calls, `0` external libraries) paired with a zero-dependency ISO C99 (`-O3 -std=c99 -Wall -Wextra -Werror`) `u128` fixed-point (`2^116`-scale) sweep engine.
- **Verification scope:** Certifies all quantitative inequalities of Theorem 5.1 / Section 6 of `arXiv:2611.39110v1` unconditionally in zero-float arithmetic; relies on Theorems 1.2, 4.6, 5.1, and Lemma 6.1 of `arXiv:2611.39110v1`.

## Verified Receipts

- **Pure-rational 260-bit $\Phi_{85}$ enclosures & tails:** $\gamma_R \approx +8.7522711378 \times 10^{-3}$, $\hat{\nu}(1462) \le 2.85229 \times 10^{-39}$, exact `0..1461` (`749` kernel atoms) PASS, Tail A ($k_A = 2{,}495{,}779$) PASS, Tail B ($k_B = 2{,}230{,}322$, `+1.0113133e-16 > +1.0113069e-16`) PASS.
- **Exhaustive C99 `u128` point-by-point sweep:** All `2,494,317` $A_k$ degrees (`minA_rel = 2.8480609e-8` at `k = 187022`) and all `2,228,861` $B_k$ degrees (`minB_rel = 2.8460795e-8` at `k = 7235`, matching Table 2) pass, corroborated by 260-bit Python spot checks at both bottlenecks.
- **Negative controls (`5/5` strictly refused):** larger $c = 0.52756$, C99 $A_k$ weight scale $-10^{-7}$, C99 $B_k$ weight scale $+10^{-7}$, dropped kernel atom, and degraded $\gamma_R$ on Tail B.
- **Dual-architecture confirmation:** Confirmed bit-for-bit on both `Linux x86_64` and `macOS ARM64` under `python3 -I -B -W error`.

## Reproduction

Extract `certificate_c052755.json` from Zenodo DOI `10.5281/zenodo.24636468` (`korenblum-052755-v1.0.0.zip`) into `data/certificate_c052755.json`, verify its SHA-256, and run:

```bash
echo "4a68ced13518ed0e7d758662cf876880a501f0ec9ee70010c541624686ccb51b  data/certificate_c052755.json" | sha256sum -c -
python3 -I -B -W error replay_c68a_wik2026b.py
```

## Files and SHA-256 Digests

- `replay_c68a_wik2026b.py`: `9f5518a0e0841f0eaf5b588aaef5ab3c7f6e44a9fcef91ac31aca6a82244e9d9`
- `c68a_sweep_u128.c`: `2dc02b2c4085fa8bf94be9c019d337b994882603dd863ad4a4008545b909ec69`
- `c68a_wik2026b_replay_receipt.json`: `d4a3a91f6e2c3b76eaf09a4e8bda8d4f19557628f7a76ed0a241e11578a2fbd5`

## Author & AI Disclosure

- **Author:** Reid Ryo Kawane (`@mrsoarer-rgb`, ORCID: `0009-0001-5616-7112`)
- **License:** Apache-2.0
- **AI assistance:** Prepared with AI assistance under the human author's direction, review, and verification.
