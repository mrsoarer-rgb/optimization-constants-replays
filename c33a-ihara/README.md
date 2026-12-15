# Independent Clean-Room Replay: $C_{33a}$ (`[Iqb2026m]` & `[Feng2026-33a]`)

Standalone, zero-float, zero-shared-code independent replay of both `[Iqb2026m]` ($A(2) \ge 49152/154187$) and `[Feng2026-33a]` ($A(2) \ge 1572864/4949243$) for the Ihara constant $C_{33} = A(2)$ over $\mathbb{F}_2$.

## Clean-Room Discipline & Scope

- **Upstream data read:**
  - `[Feng2026-33a]`: `kelvinfkr/tao-33a-certificate-20261208` @ `9b9eb1d7006c5365b257ee3b6842dd5513111a64`, `candidate.json` (SHA-256 `6d91f9bb538aa46592df4eaf640119274917bf7ec0cdba5259531173b48feaea`).
  - `[Iqb2026m]`: Explicit hex witness polynomials from `abdulrahimiqbal/verified-world-records` @ `00d4e4acac99c86358b61959a5b7b0019b10a453`, `examples/ihara_33a/README.md`.
- **Zero author code:** None of the authors' verifier or Lean scripts were read or executed.
- **Zero floats / zero `/` / pure Python stdlib:** AST-audited `(floats=0, float_calls=0, true_divs=0)`.
- **Verification scope:** Verifies all finite-field, Artin–Schreier conductor, characteristic-2 logarithmic witness identity, differential valuation, zero-count, and Golod–Shafarevich arithmetic unconditionally; the underlying class-field-tower transfer framework cites `[MXX2026]` Theorems 2.4, 3.2, 4.2 and Corollary 5.5.

## Verified Receipts

- **`[Iqb2026m]`:** Rebuilt $H: y^2 + (x^3+x+1)y + x^2+x = 0$, verified all 31 Artin–Schreier conductors (`1×4P_3`, `3×(2P_3+2P_4)`, `27×(4P_3+2P_4)`), $g(k) = 330$, $|T_k| = 192$, exact char-2 identity $u^2 + x w^2 = w$ in $M$, exact valuations $v_{Q_{3,M}}(w\,dx) = v_{Q_{4,M}}(w\,dx) = 0$, `5` deg-5 + `1` deg-10 zeros lifting to `28 >= 26` deg-10 places of $k$, and $P_G(21/881) = -1/881 < 0 \implies A(2) \ge 49152/154187 = 0.318781739057118\ldots$.
- **`[Feng2026-33a]`:** Irreducible deg-13 modulus, smooth point `(22, 7346)` on $H$, $C = 5475$, `5/5` split roots, and $P_G(81/3274) = -13/6548 < 0 \implies A(2) \ge 1572864/4949243 = 0.317798903791953\ldots$.
- **Negative controls (`6/6` rejected):** 3 per entry (`iqb_flip_1bit_w`, `iqb_flip_1bit_u`, `iqb_bad_tau`, `feng_flip_root_z0`, `feng_drop_deg13_place`, `feng_reducible_modulus`).
- **Dual-architecture confirmation:** Confirmed bit-for-bit on both `Linux x86_64` and `macOS ARM64` under `python3 -I -B -W error`.

## Reproduction

```bash
curl -fsSL -o candidate_feng.json \
  https://raw.githubusercontent.com/kelvinfkr/tao-33a-certificate-20261208/9b9eb1d7006c5365b257ee3b6842dd5513111a64/candidate.json
echo "6d91f9bb538aa46592df4eaf640119274917bf7ec0cdba5259531173b48feaea  candidate_feng.json" | sha256sum -c -
python3 -I -B -W error replay_c33a_ihara.py candidate_feng.json --out-receipt c33a_replay_receipt.json
```

## Files and SHA-256 Digests

- `replay_c33a_ihara.py`: `21a8171243a1bd39824c20fa6b7d29a6543225e6b5f60621c04ff4aa3ec947b4`
- `c33a_replay_receipt.json`: `85e06cc63912963abc296026cfc9d0b5a08d970f1457d6520fc1e45696aa430a`

## Author & AI Disclosure

- **Author:** Reid Ryo Kawane (`@mrsoarer-rgb`, ORCID: `0009-0001-5616-7112`), Apache-2.0, prepared with AI assistance under human direction, review, and verification.
