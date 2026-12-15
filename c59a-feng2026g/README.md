# Independent Clean-Room Replay: $C_{59a}$ Upper Bound (`[Feng2026g]`, $K_2 < 0.302825279490987594821834194063173855726$)

Standalone, zero-float, zero-shared-code independent replay of Kairui Feng's exact rational upper-bound certificate `[Feng2026g]` for the bidisc Bohr radius $C_{59} = K_2$ (`kelvinfkr/tao-59a-certificate-20261207`, commit `9202eb38a0f6dd76b556b76de73bbee11bd30a94`, file `candidate.json`).

## Clean-Room Discipline & Scope

- **Upstream data read:** Only `candidate.json` (SHA-256 `d248776865d3339ce55f4e625ae6f4b5e63979cd0bc63b9f7f08882608fa2927`).
- **Zero author code:** Neither `verify.py` nor `check_tao59a.py` was read or executed.
- **Zero floats / zero `/` / pure Python stdlib:** AST-audited pure Python 3 standard library (`0` float literals, `0` banned calls/divisions, `0` external dependencies).
- **Verification scope:** Pure elementary end-to-end verification (no external black-box theorem): exact $2\times 2$ unitarity $M^* M = \mathrm{den}^2 I$ establishes the Schur property, followed by two independent exact expansion routes.

## Verified Receipts

- **Route A (matrix state recursion, 4,559 nonconstant Herglotz terms, deg $\le 94$):** $\sum_{1 \le j+k \le 94} |h_{jk}| r^{j+k} - 1 = +1.753588521710922 \times 10^{-39} > 0$ at $r = 0.302825279490987594821834194063173855726$.
- **Route B (independent scalar polynomial division $Q_E f_E = P_E$ for explicit finite Schur witness $f_E$ at $E = 10^{50}$ and $r_{\mathrm{strict}} = r_{\mathrm{claim}} - 10^{-42}$, 4,560 terms):** $\sum_{j+k \le 94} |f_{E,jk}| r_{\mathrm{strict}}^{j+k} - 1 = +3.496636214261339 \times 10^{-89} > 0$ (exact deg `1..8` cross-match between Routes A and B).
- **Negative controls (`4/4` strictly refused):** smaller radius $r - 10^{-37}$ on Route A and Route B, $+1$ unitarity tamper, and degree-60 truncation.
- **Dual-architecture confirmation:** Confirmed bit-for-bit on both `Linux x86_64` and `macOS ARM64` under `python3 -I -B -W error`.

## Reproduction

```bash
mkdir -p data
curl -fsSL -o data/candidate.json \
  https://raw.githubusercontent.com/kelvinfkr/tao-59a-certificate-20261207/9202eb38a0f6dd76b556b76de73bbee11bd30a94/candidate.json
echo "d248776865d3339ce55f4e625ae6f4b5e63979cd0bc63b9f7f08882608fa2927  data/candidate.json" | sha256sum -c -
python3 -I -B -W error replay_c59a_feng2026g.py
```

## Files and SHA-256 Digests

- `replay_c59a_feng2026g.py`: `bc8583c9ddfa5501f69deeacb84abed07c10c59912f7074cf39f987869b0d62d`
- `c59a_feng2026g_replay_receipt.json`: `c213f1721ae0ca9ecfc56ab2019d6d40c4bf770fd6f632b3f2f1081863d1a21d`

## Author & AI Disclosure

- **Author:** Reid Ryo Kawane (`@mrsoarer-rgb`, ORCID: `0009-0001-5616-7112`)
- **License:** Apache-2.0
- **AI assistance:** Prepared with AI assistance under the human author's direction, review, and verification.
