# Pillai's (1936) Conjecture Proven Without abc; Sierpiński's (1970) Question Settled

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/SOJPR.RCNCA  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25769888  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25245096  
**Hexagon Math:** https://hexagonmath.org/2612.02411

## Abstract

We prove Pillai's 1936 conjecture effectively without abc, obtaining explicit polynomial-size bounds in the gap k outside four low-exponent square cases and classifying all fourteen gaps 1 <= k <= 14. We settle Sierpiński's 1970 question by showing that 6 is the smallest positive integer not a difference of two proper powers (m^e, integers m, e >= 2), and 14 is the second; 3^3 - 5^2 = 2, 2^7 - 5^3 = 3, and 13^3 - 3^7 = 10 are unique at gaps 2, 3, and 10. For distinct powers with odd prime exponents p >= 5, q >= 3 and integers x, y >= 2 without coprimality, max(x^p, y^q) < 2^89 |x^p - y^q|^43. For integer solutions of x^2 - D = y^p (y >= 2, D != 0, prime p >= 13), p log y < 21.44 log |D| + 160, closing all 26 open prime intervals in Barros's tables for 1 <= D <= 100.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_pillai-gaps-lebesgue-nagell/tree/v1.05/lean (checked with `lake comparator` using `nanoda` 0.4.32). 5 of 10 checked statements are proved unconditionally (exact table cardinalities and arithmetic sanity checks, prime-exponent reduction, cube-vs-cube and square-vs-square bounds, mod-31 obstruction, and extraction of 362 squared versus 2 to the 17 in Section 2, soundness and completeness of Table 1 through 100000 in Appendix A, dihedral structural divisibility and order-5 gain in Section 3 and Appendix C, and twelfth-root coprimality, divisibility, constant accounting, and stability steps in Section 4 and Appendix D), and 5 (Theorems 1.3, 1.4, 1.2, 1.1 with Proposition B.1, and Corollary 1.5) are proved from global spectral comparisons, low-exponent classifications, and superelliptic bounds cited from OpenAI, 2026, Bugeaud, Mignotte, and Siksek, 2006, Barros, 2010, Bennett and Ghadermarzi, 2015, and Berczes, Bugeaud, Gyory, Mello, Ostafe, and Sha, 2023 together with unformalized local estimates and computer-search completeness established in this paper: dihedral local penalties in Proposition 3.1 and Appendix C, twelfth-root local estimates in Lemmas 4.2–4.4 and Appendix D, and the four bounded C++/GMP searches in Appendix A, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The spectral comparison proofs, the local penalty and twelfth-root analytic estimates of Appendices C–D, machine-checked verification of the C++/GMP bounded searches in Appendix A, and the unconditional statements of Theorems 1.1–1.4, Proposition B.1, and Corollary 1.5 are not formalized as stated.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_pillai-gaps-lebesgue-nagell/

## Contents

- `paper/pillai_lebesgue_nagell_156_v3.pdf`: the paper (v3, 23 pages).
- `paper/pillai_lebesgue_nagell_156_v3.tex`: its LaTeX source.
- `paper/figures/fig1_pillai_gaps.pdf, paper/figures/fig2_exponent_map.pdf, paper/figures/fig3_lebesgue_nagell.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_pillai-gaps-lebesgue-nagell/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_pillai-gaps-lebesgue-nagell/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:51:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_pillai-gaps-lebesgue-nagell/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_pillai-gaps-lebesgue-nagell/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 21:55:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982218** (`2026-12-29 22:41:59 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
