# Pillai's (1936) Conjecture Proved Without abc; Sierpiński's (1970) Question Settled

Preprint manuscript (`v1.05`), companion Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) formalization, and exact multiple-precision C++/GMP verifier for:

> **Dave Goel** (ORCID [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943)), *Pillai's (1936) Conjecture Proved Without abc; Sierpiński's (1970) Question Settled* (December 15, 2026).

---

## Preprint (`paper/`)

- [`paper/pillai_lebesgue_nagell_156_v1.05_dd62cb58.pdf`](paper/pillai_lebesgue_nagell_156_v1.05_dd62cb58.pdf) — Preprint PDF (`v1.05`, `23` pages: `14`-page main body + `9`-page Appendices A–D).
- [`paper/pillai_lebesgue_nagell_156_v1.05.tex`](paper/pillai_lebesgue_nagell_156_v1.05.tex) — Clean public LaTeX source (compiles directly with `paper/figures/`).
- [`paper/figures/`](paper/figures/) — Figures 1–3 (`fig1_pillai_gaps.pdf`, `fig2_exponent_map.pdf`, `fig3_lebesgue_nagell.pdf`).

---

## Lean 4 Formalization (`lean/`) & C++/GMP Verifier

The Lean 4 library (`PillaiLebesgueNagell`, `4,510` lines across `10` top-level targets checked with `lake comparator` using `nanoda 0.4.32`) builds with **zero `sorry`**, **zero custom axioms** (only Lean's three standard axioms `propext`, `Classical.choice`, `Quot.sound`), and **zero warnings** (the intentional challenge placeholders live solely in `lean/comparator/Challenge.lean`):

- **Unconditionally Proved (`5/10` targets):**
  - `nv_witnesses_and_arithmetic_sanity` — exact cardinalities (`28` proper-power pairs / `31` with unit `1` in Table 1, `25` square-present pairs in Proposition B.1, `26` Barros shifts), arithmetic checks, and constant positivity.
  - `t01_prime_reduction_elementary_bounds_and_mod31` — Section 2 prime-exponent reduction, cube-vs-cube and square-vs-square bounds, unit pairs `{(1,4), (1,8), (1,9)}`, `ZMod 31` obstruction `z⁵ ± 12 ≠ t³`, and exact extraction of `(|x|, y, p) = (362, 2, 17)` from `(131044, 131072)` *(note: in Lean this extraction uses direct monotonicity/injectivity rather than the paper's factorization proof)*.
  - `t02_small_table_12_soundness_and_up_to_100000` — soundness of Table 1 and exact completeness for all `u < v ≤ 100,000` with `v − u ≤ 14` (Appendix A), including gaps `6` and `14` empty and gaps `2` and `10` unique.
  - `t03_dihedral_structural_divisibility_and_order5_gain` — Section 3 / Appendix C dihedral structural divisibility, cubic root bound, order-5 gain inequality, and coprimality-removal prime-order bound.
  - `t05_twelfth_root_lemmas_4_2_and_algebraic_accounting` — Section 4 / Appendix D twelfth-root coprimality and divisibility (`Lemma 4.1`), exact constant accounting, prime-by-prime summation, and stability/frame-error absorption.
- **Formally Reduced to Explicit Typed Hypotheses (`5/10` targets):**
  - `t04_theorem_1_3_dihedral_height_bound` (`DihedralLocalComparison`) — Theorem 1.3 (`M < 2⁸⁹ A⁴³` for all `x, y ≥ 2` and odd primes `p ≥ 5, q ≥ 3` with `xᵖ ≠ y^q`, plus the small-gap `1 ≤ A ≤ 14` cutoffs `2²¹⁵` [general `p ≥ 5, q ≥ 3`], `2¹²⁶` [`p ≥ 7, q ≥ 3`], `2⁹⁰` [`p ≥ 5, q ≥ 5`], and noncoprime `gcd(x, y) > 1` cutoffs `2¹³⁶` [`p ≥ 5, q = 3`] and `2⁸⁰` [`p ≥ 7, q = 3`]).
  - `t06_theorem_1_4_cyclic_twelfth_root_bound` (`EMWTwelfthRootInequality`) — Theorem 1.4 (`p log y < 21.44 log |D| + 160` and `|D| ≤ 100, p ≥ 17` cutoffs).
  - `t07_theorem_1_2_lebesgue_nagell_100` (`EMWTwelfthRootInequality` + `CertSearch4_SquareVsGe17`) — Theorem 1.2 (two-sided Lebesgue–Nagell through `|A| ≤ 100` and uniform closure of all `26` Barros shifts).
  - `t08_theorem_1_1_pillai_gaps_1_to_14_and_prop_6_3` (`DihedralLocalComparison`, `EMWTwelfthRootInequality`, `CertSearch1`–`4`, `BMS06Classification`, `BarrosLowExponentClassification`) — Proposition B.1 and Theorem 1.1 (`28` proper-power pairs, `31` with unit `1`, Sierpiński's gap-6 and gap-14 question settled).
  - `t09_corollary_1_5_effective_pillai` (`DihedralLocalComparison`, `EMWTwelfthRootInequality`, `BBGMOS23SuperellipticBound`) — Corollary 1.5 (polynomial-size effective Pillai bounds without `abc` and finiteness at every `k ≥ 1`).
- **Multiple-Precision Computer Certificate (`pillai_cert_156.cpp` & `pillai_cert_156_output.txt`):**
  - Exact C++17/GMP verification of the four bounded searches (`CertSearch1`–`4`, Appendix A), independently replayed with byte-identical output (`SHA-256: 7b2c3a16bbd11c82847a10d374e5023aeee90dca56b2f28d1f3ea4c2b11ea7ad`).

> **Historical numbering note (`v1.05` vs. preserved Lean archive):** The Lean files under `lean/` are preserved verbatim as verified against an earlier section layout. In `v1.05`, **Table 1**, **Lemmas 4.1–4.4**, **Appendix A**, **Appendix B** (`Proposition B.1`, `Remark B.2`), **Appendix C**, and **Appendix D** correspond respectively to `Table (1.2)`, `Lemmas 4.2–4.5`, `Section 5`, `Section 6` (`Proposition 6.3`, `Remark 6.2`), `Section 3` local estimates, and `Section 4` local verifications in the preserved Lean identifiers and `lean/CLAIM_MAP.tsv` / `lean/README.md`.

---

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
