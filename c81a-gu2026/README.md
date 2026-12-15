# Independent Clean-Room Replay: $C_{81a}$ Lower Bound (`[Gu2026]`, $1.84180169665638$)

Independent zero-float, zero-shared-code replay of the Brun's constant lower bound $B \ge B(10^{19}) > 1.84180169665638$ of Alex Gu (`[Gu2026]`, `FireflySentinel/optimization-constants-llm-experiment`, commit `e0d28fe12260aabd03ae5b9250213e120a7ddb4f`).

## Scope & Provenance

- **Upstream data & spec read:** `brun-constant/PROOF.md` (`e0d28fe`) and Chaffin's corrected twin-prime block table `verification/certificates/chaffin-twin-blocks.txt.xz` (`12,711,092` bytes, SHA-256 `f4d044da832be3dff4b86b73972ff231c7a8a740c6f9dcc766ddb155892bb748`) inside `Brun_Constant_v1_Lean.zip` (outer archive SHA-256 `dcf56eae…`) from Zenodo record `24686577`, plus live OEIS `A007508` and `A118552` b-files.
- **Clean-room discipline:** None of the author's Python scripts (`verify.py`, `upper_bounds.py`, `upper_prefix.py`) were read or executed.
- **Verification scope:** Independently audits the elementary sieve/spacing and convexity algebra of `PROOF.md` §§1–4 and recomputes every integer sum across all `4,000,075` contiguous even blocks up to $10^{19}$ in zero-float Python 3 standard-library `int` arithmetic. As noted in `PROOF.md`, the published twin-prime enumerations (Chaffin blocks, OEIS `A007508`/`A118552`, and prefixes from `[SW2020]`, `[N2010]`, `[PT2018]`) are external numerical inputs not re-enumerated here.

## Verified Receipts

- **Zero-float AST audit:** Pure Python 3 stdlib (`ast`, `hashlib`, `json`, `lzma`, `os`, `sys`), `float_consts=0, float_names=0, div_ops=0, banned_imports=[]`.
- **Contiguity & OEIS cross-checks:** All `4,000,075` blocks strictly contiguous covering $[0, 10^{19})$ with even endpoints; all cutoff boundaries ($10^{16}, 2\cdot 10^{16}, 10^{17}, 10^{18}, 4\cdot 10^{18}, 10^{19}$) exact block boundaries with an adjacent odd multiple of $3$ (preventing straddling pairs); cumulative pair counts match OEIS `A007508` identically (`7,237,518,093,734,545` at $10^{19}$); all segment moments $M(10A) - M(A)$ from OEIS `A118552` lie strictly within exact block bounds $[\sum 2na, \sum 2nb]$.
- **Exact $K = 10^{25}$-scaled segment sums $J(A, C)$ (100% bit-for-bit match to `PROOF.md` §4):**
  - $J(10^{17}, 10^{17})$ (`360,003` blocks): `37477579649326260252877`
  - $J(10^{18}, 10^{18})$ (`3,600,004` blocks): `33532692504549248560979`
  - $J(10^{16}, 2\cdot 10^{16})$ (`36,003` blocks): `28925415272947450905283`
  - $J(10^{18}, 4\cdot 10^{18})$ (`3,600,004` blocks): `12912121537932179078733`
- **Headline bounds (all 9 table entries in `PROOF.md` §4 reproduced exactly):**
  - Sorenson–Webster prefix (`1.834700669441`): `1.8418016966563875508813856 > 1.84180169665638`
  - Nicely prefix (`1.831808063432`): `1.8418016321746822959719139 > 1.84180163217468`
  - Platt–Trudgian prefix (`1.840503`): `1.8417942121537932179078733 > 1.84179421215379`
- **Red negative controls (`5/5` rejected):** dropped block (contiguity), `+1` pair count tamper (OEIS `A007508`), out-of-range segment moment, tightened bound `1.84180169665639`, and SHA-256 tamper.
- **Dual-architecture confirmation:** Confirmed bit-for-bit on both `Linux x86_64` and `macOS ARM64` under `python3 -I -B -W error`.

## Reproduction

Extract `verification/certificates/chaffin-twin-blocks.txt.xz` from Zenodo record `24686577` (`Brun_Constant_v1_Lean.zip`), verify its SHA-256, and run:

```bash
echo "f4d044da832be3dff4b86b73972ff231c7a8a740c6f9dcc766ddb155892bb748  chaffin-twin-blocks.txt.xz" | sha256sum -c -
python3 -I -B -W error verify_c81a_cleanroom.py chaffin-twin-blocks.txt.xz
```

## Files and SHA-256 Digests

- `verify_c81a_cleanroom.py`: `5dde973ab13d04d697059a3bf36a09125939c7b0507687a94cddd248ff63ec7b`
- `c81a_lo_cleanroom_receipt.json`: `c60ce5056b2d78cf4d12a30cda4d5691c0c41767f9aa4c6f54c5a0be9552cff8`

## Author & AI Disclosure

- **Author:** Reid Ryo Kawane (`@mrsoarer-rgb`, ORCID: `0009-0001-5616-7112`), Apache-2.0, prepared with AI assistance under human direction, review, and verification.
