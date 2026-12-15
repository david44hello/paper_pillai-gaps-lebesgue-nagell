-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PillaiLebesgueNagell.Definitions

@[expose] public section

namespace PillaiLebesgueNagell

open scoped BigOperators

/-!
# Formalized Theorem Statements (`Challenge.lean`)

This file states the ten frozen target theorems for the formalization of
*Polynomial-Size Effective Bounds for Pillai's Conjecture Without abc, Exact Classification
Through Gap Fourteen, and Closure of All High-Exponent Lebesgue–Nagell Equations Through
One Hundred*: `nv_witnesses_and_arithmetic_sanity` and `t01`–`t09`.
-/

/-- Non-vacuity and sanity witness (`nv`, UNCONDITIONAL):
exact cardinalities of Table (1.2) (`28` proper-power pairs, `31` with unit `1`, `25`
square-present pairs, `26` Barros shifts), exact arithmetic verification of Remark 6.2 and
`(362, 2, 17)`, and joint positivity/consistency of the Section 3 and Section 4 constants. -/
theorem nv_witnesses_and_arithmetic_sanity :
    table12Pairs.card = 28 ∧
    table12WithUnitPairs.card = 31 ∧
    prop63Pairs.card = 25 ∧
    barros26Shifts.card = 26 ∧
    (∀ D ∈ barros26Shifts, 1 ≤ D ∧ D ≤ 100) ∧
    (47 : ℤ) ^ 2 - 12 = 13 ^ 3 ∧
    (17 : ℤ) ^ 2 - 64 = 15 ^ 2 ∧
    (9 : ℤ) ^ 2 - 82 = -1 ∧
    (2 : ℤ) ^ 17 - 362 ^ 2 = 28 ∧
    (∀ row : Fin 3, dihedralRateS row + dihedralRateT row < 1 ∧
      (1 / 6 : ℝ) < dihedralRateS row + dihedralRateT row) ∧
    0 < RStar ∧ 0 < QStar ∧ 0 < sStar := by
  sorry

/-- Target 01 (UNCONDITIONAL; Section 2, §5.2 `S_31(±12) = ∅`, §5.1(4) `(131044, 131072)`
extraction, and §6.2 Case 1):
(1) Prime-exponent reduction: every proper power is a proper square or an odd-prime power;
    every odd integer `n ≥ 3` has an odd prime divisor;
(2) Cube-vs-cube gap & bound `(2.2)`: distinct cubes of bases `≥ 2` satisfy `3 v^2 < u^3 - v^3`,
    `19 ≤ u^3 - v^3`, and `(u^3 : ℝ) < ((u^3 - v^3 : ℝ) / 3) ^ (3 / 2 : ℝ) + (u^3 - v^3 : ℝ) <
    2 ^ 89 * (u^3 - v^3 : ℝ) ^ 43`;
(3) Square-vs-square bound & exact classification `(6.3)`: `x > y ≥ 2` gives
    `4 * x ^ 2 ≤ (x ^ 2 - y ^ 2 + 1) ^ 2`, and `x > y ≥ 1` has `1 ≤ x^2 - y^2 ≤ 14` iff
    `(y^2, x^2) ∈ case1SquarePairsWithUnit`;
(4) Unit pairs: for `1 ≤ k ≤ 14`, `IsProperPower (1 + k) ↔ (1, 1 + k) ∈ unitExtraPairs`;
(5) Modular obstruction `S_31(±12) = ∅`: for all `z, t : ℤ`, `z^5 + 12 ≠ t^3` and
    `z^5 - 12 ≠ t^3`;
(6) Exact 2-adic + primality extraction from `(131044, 131072)`: for prime `p ≥ 17`, `y ≥ 2`,
    `x : ℤ`, `(min (x.natAbs ^ 2) (y ^ p), max (x.natAbs ^ 2) (y ^ p)) = (131044, 131072)`
    forces `x.natAbs = 362 ∧ y = 2 ∧ p = 17 ∧ x ^ 2 - (y : ℤ) ^ p = -28`. -/
theorem t01_prime_reduction_elementary_bounds_and_mod31 :
    (∀ n : ℕ, IsProperPower n →
      IsSquareProper n ∨ ∃ x p : ℕ, 2 ≤ x ∧ p.Prime ∧ 3 ≤ p ∧ x ^ p = n) ∧
    (∀ n : ℕ, 3 ≤ n → Odd n → ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ n) ∧
    (∀ u v : ℕ, 2 ≤ v → v < u →
      3 * v ^ 2 < u ^ 3 - v ^ 3 ∧
      19 ≤ u ^ 3 - v ^ 3 ∧
      ((u ^ 3 : ℕ) : ℝ) <
        (((u ^ 3 - v ^ 3 : ℕ) : ℝ) / 3) ^ ((3 : ℝ) / 2) + ((u ^ 3 - v ^ 3 : ℕ) : ℝ) ∧
      (((u ^ 3 - v ^ 3 : ℕ) : ℝ) / 3) ^ ((3 : ℝ) / 2) + ((u ^ 3 - v ^ 3 : ℕ) : ℝ) <
        (2 : ℝ) ^ 89 * ((u ^ 3 - v ^ 3 : ℕ) : ℝ) ^ 43) ∧
    (∀ x y : ℕ, 2 ≤ y → y < x → 4 * x ^ 2 ≤ (x ^ 2 - y ^ 2 + 1) ^ 2) ∧
    (∀ x y : ℕ, 1 ≤ y → y < x →
      (x ^ 2 - y ^ 2 ≤ 14 ↔ (y ^ 2, x ^ 2) ∈ case1SquarePairsWithUnit)) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 14 →
      (IsProperPower (1 + k) ↔ (1, 1 + k) ∈ unitExtraPairs)) ∧
    (∀ z t : ℤ, z ^ 5 + 12 ≠ t ^ 3 ∧ z ^ 5 - 12 ≠ t ^ 3) ∧
    (∀ (x : ℤ) (y p : ℕ), p.Prime → 17 ≤ p → 2 ≤ y →
      (min (x.natAbs ^ 2) (y ^ p), max (x.natAbs ^ 2) (y ^ p)) = (131044, 131072) →
      x.natAbs = 362 ∧ y = 2 ∧ p = 17 ∧ x ^ 2 - (y : ℤ) ^ p = -28) := by
  sorry

/-- Target 02 (UNCONDITIONAL; Section 5.3 & Table (1.2) exactness through `100,000`):
(1) Soundness of all 28 pairs of `table12Pairs` and all 31 pairs of `table12WithUnitPairs`;
(2) Exact completeness through `100,000`: for all `u < v ≤ 100000` with `v - u ≤ 14`,
    `(IsProperPower u ∧ IsProperPower v) ↔ (u, v) ∈ table12Pairs` and
    `(IsPerfectPowerWithUnit u ∧ IsPerfectPowerWithUnit v) ↔ (u, v) ∈ table12WithUnitPairs`;
(3) Exact gap-wise properties of `table12Pairs` (gaps `6` and `14` empty, all other `1 ≤ k ≤ 14`
    nonempty, gap `2` unique `(25, 27)`, gap `10` unique `(2187, 2197)`). -/
theorem t02_small_table_12_soundness_and_up_to_100000 :
    (∀ p ∈ table12Pairs, IsProperPower p.1 ∧ IsProperPower p.2 ∧ p.1 < p.2 ∧ p.2 - p.1 ≤ 14) ∧
    (∀ p ∈ table12WithUnitPairs,
      IsPerfectPowerWithUnit p.1 ∧ IsPerfectPowerWithUnit p.2 ∧ p.1 < p.2 ∧ p.2 - p.1 ≤ 14) ∧
    (∀ u v : ℕ, u < v → v ≤ 100000 → v - u ≤ 14 →
      ((IsProperPower u ∧ IsProperPower v) ↔ (u, v) ∈ table12Pairs) ∧
      ((IsPerfectPowerWithUnit u ∧ IsPerfectPowerWithUnit v) ↔
        (u, v) ∈ table12WithUnitPairs)) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 14 →
      ((table12Pairs.filter (fun p => p.2 - p.1 = k)).card = 0 ↔ k = 6 ∨ k = 14) ∧
      ((table12WithUnitPairs.filter (fun p => p.2 - p.1 = k)).card = 0 ↔ k = 6 ∨ k = 14)) ∧
    table12Pairs.filter (fun p => p.2 - p.1 = 2) = {(25, 27)} ∧
    table12Pairs.filter (fun p => p.2 - p.1 = 10) = {(2187, 2197)} := by
  sorry

/-- Target 03 (UNCONDITIONAL; Section 3.1-3.2 & §3.5 paper-internal dihedral lemmas):
(1) Section 3.1 structural divisibility: for `x, y ≥ 2`, odd primes `p ≥ 5, q ≥ 3`,
    `1 ≤ |x^p - y^q| ≤ 14`, and `gcd(x, y) > 1`, necessarily `q = 3`, `v_2(y) = 1`,
    `gcd(x^p, y^q) = 8`, `|x^p - y^q| = 8`, `v_2(x^p / 8) = p * v_2(x) - 3 ≥ 2`,
    `v_2(x^p / 8) ≠ 3`, and `7 ≤ p → 4 ≤ v_2(x^p / 8)`;
(2) Section 3.1 cubic root bound: for `0 < α ≤ 2^{-13}` and `IsDihedralRoot α Z`,
    `Z < 1.589` and `(1/2) log Z < 0.232`;
(3) Section 3.2 order-5 short-flag scaled gain `(3.4)`: exact integer check
    `3 * 500^4 - 400 * 147^4 = 720447600`, scaled gain `(13/10) g_v > 17/20` (hence `g_v > 17/26`),
    `17/26 > 5 * 0.13075`, and `5 * 0.13075 + 2 * 0.146745 > 7 * 0.13530`;
(4) Section 3.5 coprimality-removal prime-order bound: every prime `ℓ ∣ gcd(x^p, y^q)` satisfies
    `3 ≤ v_ℓ(gcd(x^p, y^q))`, and `0.70 / 3 + 1831 / 300000 ≤ 10 / 39`. -/
theorem t03_dihedral_structural_divisibility_and_order5_gain :
    (∀ x y p q : ℕ, 2 ≤ x → 2 ≤ y → p.Prime → q.Prime → 5 ≤ p → 3 ≤ q →
      1 ≤ Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)) →
      Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)) ≤ 14 →
      1 < Nat.gcd x y →
      q = 3 ∧
      padicValNat 2 y = 1 ∧
      Nat.gcd (x ^ p) (y ^ q) = 8 ∧
      Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)) = 8 ∧
      padicValNat 2 (x ^ p / 8) = p * padicValNat 2 x - 3 ∧
      2 ≤ padicValNat 2 (x ^ p / 8) ∧
      padicValNat 2 (x ^ p / 8) ≠ 3 ∧
      (7 ≤ p → 4 ≤ padicValNat 2 (x ^ p / 8))) ∧
    (∀ α Z : ℝ, 0 < α → α ≤ (2 : ℝ) ^ (-13 : ℤ) → IsDihedralRoot α Z →
      Z < 1589 / 1000 ∧ Real.log Z / 2 < 232 / 1000) ∧
    (3 * 500 ^ 4 - 400 * 147 ^ 4 = 720447600 ∧
      (17 / 20 : ℝ) <
        (21 / 20 : ℝ) *
          (Real.log (500 / 147) - Real.log 10 / 2 - Real.log (2 / Real.sqrt 3) / 2) +
          21 / 10 - 3 / 4 - 1 / 2 ∧
      5 * (13075 / 100000 : ℝ) < 17 / 26 ∧
      7 * (13530 / 100000 : ℝ) < 5 * (13075 / 100000) + 2 * (146745 / 1000000)) ∧
    ((∀ x y p q ℓ : ℕ, 2 ≤ x → 2 ≤ y → p.Prime → q.Prime → 5 ≤ p → 3 ≤ q →
        ℓ.Prime → ℓ ∣ Nat.gcd (x ^ p) (y ^ q) →
        3 ≤ padicValNat ℓ (Nat.gcd (x ^ p) (y ^ q))) ∧
      (70 / 100 : ℝ) / 3 + 1831 / 300000 ≤ 10 / 39) := by
  sorry

/-- Target 04 (`PROVED GIVEN DihedralLocalComparison`; Theorem 1.3):
Unconditional-in-coprimality polynomial-size dihedral height bound for all integers `x, y ≥ 2`
and odd primes `p ≥ 5, q ≥ 3` (no `p ≥ q` assumption!) with `A = |x^p - y^q| > 0` and
`M = max(x^p, y^q)`:
(1) `M < 2^89 * A^43` (eq. (1.4));
(2) For `1 ≤ A ≤ 14`: `M < 2^215`, `p ≥ 7 → M < 2^126`, and `q ≥ 5 → M < 2^90` (eq. (1.5));
(3) For `1 ≤ A ≤ 14` and `gcd(x, y) > 1`: `A = 8`, `gcd(x^p, y^q) = 8`, `q = 3`, `M < 2^136`,
    and `p ≥ 7 → M < 2^80`. -/
theorem t04_theorem_1_3_dihedral_height_bound :
    DihedralLocalComparison →
    ∀ x y p q : ℕ, 2 ≤ x → 2 ≤ y → p.Prime → q.Prime → 5 ≤ p → 3 ≤ q →
      x ^ p ≠ y ^ q →
      let A : ℕ := Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ))
      let M : ℕ := max (x ^ p) (y ^ q)
      M < 2 ^ 89 * A ^ 43 ∧
      (A ≤ 14 →
        M < 2 ^ 215 ∧
        (7 ≤ p → M < 2 ^ 126) ∧
        (5 ≤ q → M < 2 ^ 90) ∧
        (1 < Nat.gcd x y →
          A = 8 ∧ Nat.gcd (x ^ p) (y ^ q) = 8 ∧ q = 3 ∧
          M < 2 ^ 136 ∧ (7 ≤ p → M < 2 ^ 80))) := by
  sorry

/-- Target 05 (UNCONDITIONAL; Section 4.1-4.4 paper-internal twelfth-root lemmas):
(1) Lemma 4.2: pairwise coprimality of `(D, U, N)`, divisibility of simple primes `P_{>3}(N) ∣ g`
    with `ℓ ∤ D * U`, and even `v_ℓ(g) ≥ 2` for every prime `ℓ ∣ gcd(g, D)`;
(2) Exact algebraic identity `(4.14)`: `QStar = 1 - √(5/8)` and `QStar - 1/6 > 0.042763918`;
(3) Active-place ratio bounds `(4.15)`–`(4.16)`: `1/2 ≤ d'/c < 1` in all three active regimes;
(4) Prime-by-prime summation `(4.25)`:
    `∑_{ℓ > 3, ℓ ∣ DU} Δ_ℓ log ℓ + Q log P_{>3}(N) + (Q - 1/6) log g ≤ (11/12) log |A|`;
(5) Stability verification (`ρ > R_*/2`) and `d = 1` frame-error absorption
    (`4 s_* W / M < R_* log 12`) under the contradiction hypothesis
    `p log y ≥ 21.44 log |A| + 160`. -/
theorem t05_twelfth_root_lemmas_4_2_and_algebraic_accounting :
    (∀ (A : ℤ) (x y p : ℕ),
      A ≠ 0 → p.Prime → 13 ≤ p → 1 ≤ x → 2 ≤ y →
      (x : ℤ) ^ 2 = (y : ℤ) ^ p + A →
      let g : ℕ := Nat.gcd (y ^ p) A.natAbs
      let D : ℕ := y ^ p / g
      let U : ℕ := A.natAbs / g
      let N : ℕ := x ^ 2 / g
      Nat.Coprime D U ∧ Nat.Coprime N D ∧ Nat.Coprime N U ∧
      simplePrimesGt3 N ∣ g ∧
      (∀ ℓ : ℕ, ℓ.Prime → 3 < ℓ → padicValNat ℓ N = 1 → ℓ ∣ g ∧ ¬(ℓ ∣ D * U)) ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Nat.gcd g D → 2 ≤ padicValNat ℓ g ∧ Even (padicValNat ℓ g)) ∧
      ((∑ ℓ ∈ (D * U).primeFactors.filter (fun ℓ => 3 < ℓ),
          inactiveDefect D U N ℓ * Real.log (ℓ : ℝ)) +
        QStar * Real.log (simplePrimesGt3 N : ℝ) +
        (QStar - 1 / 6) * Real.log (g : ℝ) ≤
        (11 / 12 : ℝ) * Real.log (A.natAbs : ℝ)) ∧
      ((2144 / 100 : ℝ) * Real.log (A.natAbs : ℝ) + 160 ≤ (p : ℝ) * Real.log (y : ℝ) →
        RStar / 2 < activeWeightW N / 2 - sStar * (splitHeightHsp D U + Real.log 2 / 2) ∧
        4 * sStar * activeWeightW N / ((D : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 12) <
          RStar * Real.log 12)) ∧
    (QStar = 1 - Real.sqrt (5 / 8) ∧ (42763918 / 1000000000 : ℝ) < QStar - 1 / 6) ∧
    (∀ m : ℕ, 2 ≤ m → (1 / 2 : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) ∧ ((m : ℝ) - 1) / (m : ℝ) < 1) ∧
    (∀ m : ℕ, 3 ≤ m →
      (1 / 2 : ℝ) ≤ ((m : ℝ) - 3 / 2) / ((m : ℝ) - 1) ∧
      ((m : ℝ) - 3 / 2) / ((m : ℝ) - 1) < 1) ∧
    (∀ m : ℕ, 5 ≤ m →
      (1 / 2 : ℝ) ≤ ((m : ℝ) - 5 / 2) / ((m : ℝ) - 2) ∧
      ((m : ℝ) - 5 / 2) / ((m : ℝ) - 2) < 1) := by
  sorry

/-- Target 06 (`PROVED GIVEN EMWTwelfthRootInequality`; Theorem 1.4 / Theorem 4.1):
For every nonzero integer `A` (both signs allowed!), prime `p ≥ 13`, and integers `x ≥ 1, y ≥ 2`
satisfying `x^2 = y^p + A`:
(1) `p log y < 21.44 log |A| + 160` and `y^p < exp(160) * |A|^{21.44}` (eqs. (1.6), (4.2));
(2) Whenever `1 ≤ |A| ≤ 100` and `p ≥ 17` is prime: `p log y < 258.74 < 300`, `p ≤ 373`
    (hence `p ≤ 431`), and `y^p < 2^374` (hence `y^p < 2^433`) (eq. (4.3)). -/
theorem t06_theorem_1_4_cyclic_twelfth_root_bound :
    EMWTwelfthRootInequality →
    ∀ (A : ℤ) (x y p : ℕ),
      A ≠ 0 → p.Prime → 13 ≤ p → 1 ≤ x → 2 ≤ y →
      (x : ℤ) ^ 2 = (y : ℤ) ^ p + A →
      (p : ℝ) * Real.log (y : ℝ) < (2144 / 100 : ℝ) * Real.log (A.natAbs : ℝ) + 160 ∧
      ((y ^ p : ℕ) : ℝ) < Real.exp 160 * (A.natAbs : ℝ) ^ (2144 / 100 : ℝ) ∧
      (A.natAbs ≤ 100 → 17 ≤ p →
        (p : ℝ) * Real.log (y : ℝ) < 25874 / 100 ∧
        (p : ℝ) * Real.log (y : ℝ) < 300 ∧
        p ≤ 373 ∧ p ≤ 431 ∧
        y ^ p < 2 ^ 374 ∧ y ^ p < 2 ^ 433) := by
  sorry

/-- Target 07 (`PROVED GIVEN EMWTwelfthRootInequality ∧ CertSearch4_SquareVsGe17`;
Theorem 1.2 / Theorem 6.1):
(1) Two-sided high-exponent Lebesgue–Nagell classification: for prime `p ≥ 17`, `y ≥ 2`, `x : ℤ`,
    `0 < |x^2 - y^p| ≤ 100` iff `|x| = 362 ∧ y = 2 ∧ p = 17` (with `x^2 - y^p = -28`);
(2) Negative-shift non-existence: for `1 ≤ D ≤ 100`, prime `p ≥ 17`, and `x, y : ℤ` with
    `2 ≤ |y|` (both `y ≥ 2` and `y ≤ -2`), `x^2 - D ≠ y^p`;
(3) Uniform closure of all 26 open shifts in `barros26Shifts` for every exponent `n` divisible
    by a prime `p ≥ 17` and `2 ≤ |y|`. -/
theorem t07_theorem_1_2_lebesgue_nagell_100 :
    EMWTwelfthRootInequality →
    CertSearch4_SquareVsGe17 →
    (∀ (x : ℤ) (y p : ℕ), p.Prime → 17 ≤ p → 2 ≤ y →
      ((1 ≤ Int.natAbs (x ^ 2 - (y : ℤ) ^ p) ∧ Int.natAbs (x ^ 2 - (y : ℤ) ^ p) ≤ 100) ↔
        (x.natAbs = 362 ∧ y = 2 ∧ p = 17))) ∧
    (∀ (D : ℕ) (p : ℕ) (x y : ℤ),
      1 ≤ D → D ≤ 100 → p.Prime → 17 ≤ p → 2 ≤ y.natAbs →
      x ^ 2 - (D : ℤ) ≠ y ^ p) ∧
    (∀ (D : ℕ), D ∈ barros26Shifts →
      ∀ (n p : ℕ) (x y : ℤ),
        p.Prime → 17 ≤ p → 1 ≤ n → p ∣ n → 2 ≤ y.natAbs →
        x ^ 2 - (D : ℤ) ≠ y ^ n) := by
  sorry

/-- Target 08 (`PROVED GIVEN DihedralLocalComparison ∧ EMWTwelfthRootInequality ∧
CertSearch1_HighPowers ∧ CertSearch2_CubesVsGe7 ∧ CertSearch3_FifthVsCubes ∧
CertSearch4_SquareVsGe17 ∧ BMS06Classification ∧ BarrosLowExponentClassification`;
Proposition 6.3 & Theorem 1.1):
(1) Proposition 6.3: complete classification of square-present proper-power pairs (`25` pairs,
    plus `3` with `u = 1`);
(2) Theorem 1.1: complete global classification of ALL proper-power pairs `u < v` with
    `1 ≤ v - u ≤ 14` (`28` value pairs of `table12Pairs`; `31` pairs of `table12WithUnitPairs`
    with `u = 1`);
(3) Sierpiński's Problem 238a question: `6` is the smallest positive integer not representable
    as a difference of two proper powers, `14` is the second such integer, `(25, 27)` is unique
    at gap `2`, `(2187, 2197)` is unique at gap `10`, and `6, 14` remain empty with unit `1`. -/
theorem t08_theorem_1_1_pillai_gaps_1_to_14_and_prop_6_3 :
    DihedralLocalComparison →
    EMWTwelfthRootInequality →
    CertSearch1_HighPowers →
    CertSearch2_CubesVsGe7 →
    CertSearch3_FifthVsCubes →
    CertSearch4_SquareVsGe17 →
    BMS06Classification →
    BarrosLowExponentClassification →
    (∀ u v : ℕ, u < v → v - u ≤ 14 →
      ((IsProperPower u ∧ IsProperPower v ∧ (IsSquareProper u ∨ IsSquareProper v)) ↔
        (u, v) ∈ prop63Pairs)) ∧
    (∀ u v : ℕ, u < v → v - u ≤ 14 →
      ((IsProperPower u ∧ IsProperPower v) ↔ (u, v) ∈ table12Pairs) ∧
      ((IsPerfectPowerWithUnit u ∧ IsPerfectPowerWithUnit v) ↔
        (u, v) ∈ table12WithUnitPairs)) ∧
    (¬∃ u v : ℕ, IsProperPower u ∧ IsProperPower v ∧ v = u + 6) ∧
    (¬∃ u v : ℕ, IsProperPower u ∧ IsProperPower v ∧ v = u + 14) ∧
    (¬∃ u v : ℕ, IsPerfectPowerWithUnit u ∧ IsPerfectPowerWithUnit v ∧ v = u + 6) ∧
    (¬∃ u v : ℕ, IsPerfectPowerWithUnit u ∧ IsPerfectPowerWithUnit v ∧ v = u + 14) ∧
    (∀ k : ℕ, 1 ≤ k → k < 6 → ∃ u v : ℕ, IsProperPower u ∧ IsProperPower v ∧ v = u + k) ∧
    (∀ k : ℕ, 6 < k → k < 14 → ∃ u v : ℕ, IsProperPower u ∧ IsProperPower v ∧ v = u + k) ∧
    (∀ u v : ℕ, IsProperPower u ∧ IsProperPower v ∧ v = u + 2 → (u, v) = (25, 27)) ∧
    (∀ u v : ℕ, IsProperPower u ∧ IsProperPower v ∧ v = u + 10 → (u, v) = (2187, 2197)) := by
  sorry

/-- Target 09 (`PROVED GIVEN DihedralLocalComparison ∧ EMWTwelfthRootInequality ∧
BBGMOS23SuperellipticBound`; Corollary 1.5):
Tower-free effective resolution of Pillai's conjecture for every positive integer `k ≥ 1`:
(1) Explicit case-by-case bounds matching Corollary 1.5(1)-(4) (including the polynomial bound
    on `log X` in Case 4 for `p ∈ {3, 5, 7, 11}`);
(2) Effective finiteness of all solutions `(x, y, a, b)` with `x, y, a, b ≥ 2` and
    `x^a - y^b = k`. -/
theorem t09_corollary_1_5_effective_pillai :
    DihedralLocalComparison →
    EMWTwelfthRootInequality →
    BBGMOS23SuperellipticBound →
    ∀ k : ℕ, 1 ≤ k →
      (∀ x y a b : ℕ, 2 ≤ x → 2 ≤ y → 2 ≤ a → 2 ≤ b → x ^ a = y ^ b + k →
        let M : ℕ := max (x ^ a) (y ^ b)
        (¬IsSquareProper (x ^ a) → ¬IsSquareProper (y ^ b) →
          M < 2 ^ 89 * k ^ 43 ∧
          ((∃ u : ℕ, u ^ 3 = x ^ a) → (∃ v : ℕ, v ^ 3 = y ^ b) →
            (M : ℝ) < ((k : ℝ) / 3) ^ ((3 : ℝ) / 2) + (k : ℝ))) ∧
        (IsSquareProper (x ^ a) → IsSquareProper (y ^ b) →
          (M : ℝ) ≤ (((k : ℝ) + 1) / 2) ^ 2) ∧
        (((IsSquareProper (x ^ a) ∧ ¬IsSquareProper (y ^ b) ∧
            ∃ p : ℕ, p.Prime ∧ 13 ≤ p ∧ p ∣ b) ∨
          (IsSquareProper (y ^ b) ∧ ¬IsSquareProper (x ^ a) ∧
            ∃ p : ℕ, p.Prime ∧ 13 ≤ p ∧ p ∣ a)) →
          (M : ℝ) < Real.exp 160 * (k : ℝ) ^ (2144 / 100 : ℝ) + (k : ℝ)) ∧
        (((IsSquareProper (x ^ a) ∧ ¬IsSquareProper (y ^ b) ∧
            ∀ p : ℕ, p.Prime → p ∣ b → p < 13) ∨
          (IsSquareProper (y ^ b) ∧ ¬IsSquareProper (x ^ a) ∧
            ∀ p : ℕ, p.Prime → p ∣ a → p < 13)) →
          ∃ X Y p : ℕ, 2 ≤ X ∧ 2 ≤ Y ∧ p ∈ ({3, 5, 7, 11} : Finset ℕ) ∧
            ((X ^ 2 = x ^ a ∧ Y ^ p = y ^ b ∧ p ∣ b) ∨
              (X ^ 2 = y ^ b ∧ Y ^ p = x ^ a ∧ p ∣ a)) ∧
            (X ^ 2 + k = Y ^ p ∨ X ^ 2 = Y ^ p + k) ∧
            Real.log (X : ℝ) ≤ (12 : ℝ) ^ (112 * p ^ 3) * (k : ℝ) ^ (64 * p ^ 2) ∧
            M ≤ X ^ 2 + k)) ∧
      Set.Finite {t : ℕ × ℕ × ℕ × ℕ |
        2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧
        t.1 ^ t.2.2.1 = t.2.1 ^ t.2.2.2 + k} := by
  sorry

end PillaiLebesgueNagell
