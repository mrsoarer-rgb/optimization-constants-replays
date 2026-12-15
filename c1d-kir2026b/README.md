# Independent Clean-Room Replay: $C_{1d}$ (`[Kir2026b]`, $1.333333333441$)

Standalone, zero-float, zero-shared-code independent replay of `[Kir2026b]` (`willk30/optimization-certificates`, commit `c1ead4c`, `c1d-lower/results/transfer.json.gz` SHA-256 `e8f93e4f0a639f1a6f271c434c92337529b91befbcf8b3d1cee9e89390a1f210` and `tomar_header.json` SHA-256 `731167e8c8e8236e8fd611fb93341dce31c44076e3c89527c69e9c47940c6987`).

## Verified Receipts

- **Clean-room discipline & scope:** Zero author verifier code read or executed; zero floats (`fractions.Fraction` exact arithmetic). Independently certifies all transfer-box exclusions and surviving pairs; takes `[Tom2026]`'s published 2,048-part Proposition 6.12 verification as external input.
- **Dual-architecture (`Linux x86_64` + `macOS ARM64`) exact results:** Both Engine A (`10^24`) and Engine B (`2^80`) verify `256` primary + `800` current + `1,600` older boxes, `122` excluded primary arcs (`976` sub-arcs), and all `107,200` surviving pairs (`min_c4 >= 0.250396`, `min_c5 >= 0.414372`), refusing `4/4` red negative controls.

## Author & AI Disclosure

- **Author:** Reid Ryo Kawane (`@mrsoarer-rgb`, ORCID: `0009-0001-5616-7112`), Apache-2.0, prepared with AI assistance under human direction, review, and verification.
