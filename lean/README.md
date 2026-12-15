# Lean 4 Formalization: Pillai Gaps 1–14 and High-Exponent Lebesgue–Nagell Equations Through 100

This directory contains the Lean 4 (`v4.35.0` + Mathlib) formalization of the manuscript
*Polynomial-Size Effective Bounds for Pillai's Conjecture Without abc, Exact Classification
Through Gap Fourteen, and Closure of All High-Exponent Lebesgue–Nagell Equations Through
One Hundred* (`../paper.md`, `SHA-256: 1fec8722bf3e0c0a806a47a763c434b914dfea525f96622ad3c6b4adc36966fa`).

## Verification Scope: `PROVED` vs `PROVED GIVEN`

Every completed target in the solution library `PillaiLebesgueNagell` (`Solution`) has axiom
dependencies that are a subset of Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), with `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`, and `0`
warnings. (The frozen specification file `comparator/Challenge.lean` intentionally holds the
`sorry`-stubbed target statements verified against `Solution` by `lake comparator`.)

### Unconditionally Proved in Lean (`PROVED`, 5/10 targets)

- **`nv_witnesses_and_arithmetic_sanity`**: Exact cardinalities (`28` proper-power pairs in Table
  (1.2), `31` with unit `1`, `25` square-present pairs in Proposition 6.3, `26` Barros shifts in
  `[1, 100]`), Remark 6.2 arithmetic checks (`47² − 12 = 13³`, `17² − 64 = 15²`, `9² − 82 = −1`),
  `2¹⁷ − 362² = 28`, and positivity/consistency of the Section 3 and Section 4 constants.
- **`t01_prime_reduction_elementary_bounds_and_mod31`**: Section 2 prime-exponent reduction,
  cube-vs-cube gap `≥ 19` and `(k/3)^{3/2} + k < 2^{89} k^{43}`, square-vs-square bound and exact
  classification `(6.3)`, unit pairs `{(1,4), (1,8), (1,9)}`, the `ZMod 31` obstruction
  `S_{31}(±12) = ∅` proving `z⁵ ± 12 ≠ t³` for all `z, t ∈ ℤ`, and exact 2-adic + primality
  extraction of `(|x|, y, p) = (362, 2, 17)` (`x² − yᵖ = −28`) from the sorted value pair
  `(131044, 131072)`.
- **`t02_small_table_12_soundness_and_up_to_100000`**: Soundness of all `28` / `31` pairs of
  Table (1.2), exact completeness of Table (1.2) for all `u < v ≤ 100000` with `v − u ≤ 14`
  (Section 5.3), and exact gap-wise properties (gaps `6` and `14` empty, gaps `2` and `10` unique).
- **`t03_dihedral_structural_divisibility_and_order5_gain`**: Section 3.1 structural divisibility
  (for `x, y ≥ 2`, odd primes `p ≥ 5, q ≥ 3`, `1 ≤ |xᵖ − y^q| ≤ 14`, and `gcd(x, y) > 1`,
  necessarily `q = 3`, `v₂(y) = 1`, `g = A = 8`, `v₂(xᵖ/8) = p v₂(x) − 3 ≥ 2`, `≠ 3`, and
  `≥ 4` for `p ≥ 7`), Section 3.1 cubic root bound (`Z < 1.589`, `R_D < 0.232`), Section 3.2
  order-5 short-flag scaled-gain inequality `(3.4)` (`3·500⁴ − 400·147⁴ = 720447600`,
  `(13/10) g_v > 17/20`, hence `g_v > 17/26 > 5(0.13075)`), and Section 3.5 coprimality-removal
  prime-order bound (`v_ℓ(g) ≥ 3` for `x, y ≥ 2`, odd primes `p ≥ 5, q ≥ 3`, and
  `0.70/3 + 1831/300000 ≤ 10/39`).
- **`t05_twelfth_root_lemmas_4_2_and_algebraic_accounting`**: Section 4 Lemma 4.2 (coprimality,
  `P_{>3}(N) ∣ g`, even `v_ℓ(g) ≥ 2` on `gcd(g, D)`), exact identity `Q = 1 − √(5/8)` `(4.14)`,
  active-place ratio bounds `(4.15)`–`(4.16)`, prime-by-prime summation `(4.25)`, and — under the
  contradiction hypothesis `p log y ≥ 21.44 log |A| + 160` — stability verification (`ρ > R_*/2`)
  and `d = 1` frame-error absorption (`4 s_* W / M < R_* log 12`).

### Proved Conditional on Explicit External / Unformalized-Local Inputs (`PROVED GIVEN`, 5/10 targets)

- **`t04_theorem_1_3_dihedral_height_bound`** (`PROVED GIVEN DihedralLocalComparison`):
  Theorem 1.3 for all `x, y ≥ 2` and odd primes `p ≥ 5, q ≥ 3` with `xᵖ ≠ y^q` (no coprimality or
  `p ≥ q` assumption): `M < 2^{89} A^{43}`, `2^{215}` / `2^{126}` / `2^{90}` for `1 ≤ A ≤ 14`, and
  the sharper noncoprime small-gap cutoffs `2^{136}` / `2^{80}` when `1 ≤ A ≤ 14` and
  `gcd(x, y) > 1`, deduced from the explicit hypothesis `DihedralLocalComparison` (combining
  `[OAI26beal]` with the manuscript's unformalized local-gain estimates in §§3.2, 3.3, and 3.5).
- **`t06_theorem_1_4_cyclic_twelfth_root_bound`** (`PROVED GIVEN EMWTwelfthRootInequality`):
  Theorem 1.4 (`p log y < 21.44 log |A| + 160`, both signs of `A`; `1 ≤ |A| ≤ 100, p ≥ 17 ⇒
  p log y < 258.74 < 300, p ≤ 373 ≤ 431, yᵖ < 2^{374} < 2^{433}`), deduced from the explicit
  hypothesis `EMWTwelfthRootInequality` (combining `[OAI26emw]` with the manuscript's unformalized
  local estimates of Lemmas 4.4–4.5 on `4 < M` and stability `ρ > R_*/2`).
- **`t07_theorem_1_2_lebesgue_nagell_100`** (`PROVED GIVEN EMWTwelfthRootInequality` and
  `CertSearch4_SquareVsGe17`): Theorem 1.2 (unique `(|x|, y, p) = (362, 2, 17)`, non-existence for
  `x² − D = yᵖ` with `1 ≤ D ≤ 100, p ≥ 17, |y| ≥ 2` including `y ≤ −2`, and uniform closure of all
  `26` Barros shifts for `|y| ≥ 2` and positive `n` divisible by a prime `p ≥ 17`).
- **`t08_theorem_1_1_pillai_gaps_1_to_14_and_prop_6_3`** (`PROVED GIVEN DihedralLocalComparison`,
  `EMWTwelfthRootInequality`, `CertSearch1_HighPowers`, `CertSearch2_CubesVsGe7`,
  `CertSearch3_FifthVsCubes`, `CertSearch4_SquareVsGe17`, `BMS06Classification`, and
  `BarrosLowExponentClassification`): Proposition 6.3 and Theorem 1.1 (`28` proper-power pairs,
  `31` with unit `1`, Sierpiński's gap-6 and gap-14 theorem, gap-2 and gap-10 uniqueness).
- **`t09_corollary_1_5_effective_pillai`** (`PROVED GIVEN DihedralLocalComparison`,
  `EMWTwelfthRootInequality`, and `BBGMOS23SuperellipticBound`): Corollary 1.5 (all four explicit
  bound regimes, including `p ∣ b` / `p ∣ a` and the polynomial bound on `log X` for
  `p ∈ {3, 5, 7, 11}`, plus `Set.Finite` of all solutions at every `k ≥ 1`).

### External Computer Certificate (`CHECKED BY COMPUTER`)

The four finite-search predicates `CertSearch1_HighPowers`, `CertSearch2_CubesVsGe7`,
`CertSearch3_FifthVsCubes`, and `CertSearch4_SquareVsGe17` correspond to the four exhaustive
exact-integer searches in `../pillai_cert_156.cpp --verify` (`SHA-256: 3059cd42...`, receipt
`../pillai_cert_156_output.txt`, `SHA-256: 7b2c3a16...`). They are stated explicitly as bounded
`Prop` hypotheses in `PillaiLebesgueNagell/Definitions.lean` rather than proved inside the Lean
kernel.

## Building & Checking

```bash
cd lean
lake build --no-cache PillaiLebesgueNagell
lake env lean PrintAxioms.lean
lake --no-cache comparator --config=comparator.json
```
