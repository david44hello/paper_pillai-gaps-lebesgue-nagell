# Pillai's (1936) Conjecture Proved Without abc; Sierpiński's (1970) Question Settled

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/SOJPR.RCNCA  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25564610  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25245096  
**Hexagon:** https://hexagonmath.org/2612.02411  

## Abstract

We prove Pillai's 1936 conjecture effectively without abc, obtaining explicit polynomial-size bounds in the gap k outside four low-exponent square cases and classifying all fourteen gaps 1 <= k <= 14. We settle Sierpiński's 1970 question by showing that 6 is the smallest positive integer not a difference of two proper powers (m^e, integers m, e >= 2), and 14 is the second; 3^3 - 5^2 = 2, 2^7 - 5^3 = 3, and 13^3 - 3^7 = 10 are unique at gaps 2, 3, and 10. For distinct powers with odd prime exponents p >= 5, q >= 3 and integers x, y >= 2 without coprimality, max(x^p, y^q) < 2^89 |x^p - y^q|^43. For integer solutions of x^2 - D = y^p (y >= 2, D != 0, prime p >= 13), p log y < 21.44 log |D| + 160, closing all 26 open prime intervals in Barros's tables for 1 <= D <= 100.

## Repository Contents

- `paper/pillai_lebesgue_nagell_156_v2.pdf` — Frozen `v2` manuscript PDF (23 pages).
- `paper/pillai_lebesgue_nagell_156_v2.tex` — Public LaTeX source for `v2` (with `paper/figures/`).
- `lean/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1.05`](https://github.com/david44hello/paper_pillai-gaps-lebesgue-nagell/tree/v1.05/lean), Apache License 2.0).
- `pillai_cert_156.cpp`, `pillai_cert_156_output.txt` — Exact C++17/GMP verifier and recorded transcript for the four bounded searches (Appendix A).
- Earlier release: tag [`v1.05`](https://github.com/david44hello/paper_pillai-gaps-lebesgue-nagell/tree/v1.05).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_pillai-gaps-lebesgue-nagell/tree/v1.05/lean (checked with `lake comparator` using `nanoda` 0.4.32). 5 of 10 checked statements are proved unconditionally (exact table cardinalities and arithmetic sanity checks, prime-exponent reduction, cube-vs-cube and square-vs-square bounds, mod-31 obstruction, and extraction of 362 squared versus 2 to the 17 in Section 2, soundness and completeness of Table 1 through 100000 in Appendix A, dihedral structural divisibility and order-5 gain in Section 3 and Appendix C, and twelfth-root coprimality, divisibility, constant accounting, and stability steps in Section 4 and Appendix D), and 5 (Theorems 1.3, 1.4, 1.2, 1.1 with Proposition B.1, and Corollary 1.5) are proved from global spectral comparisons, low-exponent classifications, and superelliptic bounds cited from OpenAI, 2026, Bugeaud, Mignotte, and Siksek, 2006, Barros, 2010, Bennett and Ghadermarzi, 2015, and Berczes, Bugeaud, Gyory, Mello, Ostafe, and Sha, 2023 together with unformalized local estimates and computer-search completeness established in this paper: dihedral local penalties in Proposition 3.1 and Appendix C, twelfth-root local estimates in Lemmas 4.2–4.4 and Appendix D, and the four bounded C++/GMP searches in Appendix A, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The spectral comparison proofs, the local penalty and twelfth-root analytic estimates of Appendices C–D, machine-checked verification of the C++/GMP bounded searches in Appendix A, and the unconditional statements of Theorems 1.1–1.4, Proposition B.1, and Corollary 1.5 are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c SHA256SUMS && (cd lean && sha256sum -c FROZEN_STATEMENTS_SHA256SUMS && lake build --no-cache PillaiLebesgueNagell && lake env lean PrintAxioms.lean && lake --no-cache comparator --config=comparator.json)
```

To replay the standalone C++/GMP bounded searches:

```bash
g++ -O3 -std=c++17 pillai_cert_156.cpp -lgmp -lgmpxx -o pillai_cert_156 && ./pillai_cert_156 --verify
```

---

## Repository Layout

| Path | Role |
|---|---|
| `paper/` | Preprint PDF (`v1.05`, `23` pages), clean LaTeX source, and `figures/` (Figures 1–3) |
| `lean/` | Lean 4.35.0 + Mathlib `v4.35.0` package (`PillaiLebesgueNagell`), `comparator/`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `FROZEN_STATEMENTS_SHA256SUMS`, `README.md`, `LICENSE` |
| `pillai_cert_156.cpp` | Exact C++17/GMP verifier for the four bounded searches (Appendix A) |
| `pillai_cert_156_output.txt` | Recorded byte-identical verifier transcript (`SHA-256: 7b2c3a16...`) |
| `SHA256SUMS` | Root SHA-256 manifest for preprint, C++/GMP verifier, metadata, and `lean/FROZEN_STATEMENTS_SHA256SUMS` |
| `CITATION.cff` | Citation metadata (`v1.05`) |
| `LICENSE` | Dual-scope license (`All rights reserved` for `paper/`; Apache License 2.0 for `lean/` and C++/GMP verifier, full text in `lean/LICENSE`) |

---

## License

- **Preprint manuscript and figures (`paper/`):** All rights reserved. Copyright © 2026 Dave Goel.
- **Lean 4 formalization, Lake Comparator files, and C++/GMP verifier (`lean/`, `pillai_cert_156.cpp`, `pillai_cert_156_output.txt`):** Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [lean/LICENSE](lean/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:51:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
