-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PillaiLebesgueNagell.Definitions
public import PillaiLebesgueNagell.Witnesses
public import PillaiLebesgueNagell.Section2ReductionAndTable
public import PillaiLebesgueNagell.Section3Dihedral
public import PillaiLebesgueNagell.Section4TwelfthRoot
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace PillaiLebesgueNagell

/-!
# Section 6: Assembly of Theorem 1.2, Proposition 6.3, Theorem 1.1, and Corollary 1.5

This module proves the complete assembly lemmas for `t07`, `t08`, and `t09` from `t01`, `t02`,
`t04`, and `t06` (and exports the exact target theorems once `Section2ReductionAndTable` and
`Section4TwelfthRoot` are imported in the integrator).
-/

/-- Exact statement type of `t01_prime_reduction_elementary_bounds_and_mod31`. -/
abbrev T01Stmt : Prop :=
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
    x.natAbs = 362 ∧ y = 2 ∧ p = 17 ∧ x ^ 2 - (y : ℤ) ^ p = -28)

/-- Exact statement type of `t02_small_table_12_soundness_and_up_to_100000`. -/
abbrev T02Stmt : Prop :=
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
  table12Pairs.filter (fun p => p.2 - p.1 = 10) = {(2187, 2197)}

/-- Exact statement type of `t06_theorem_1_4_cyclic_twelfth_root_bound`. -/
abbrev T06Stmt : Prop :=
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
      y ^ p < 2 ^ 374 ∧ y ^ p < 2 ^ 433)

/-! ## Section 6.1: Theorem 1.2 (`t07`) -/

lemma t07_from_t01_t06 (ht01 : T01Stmt) (ht06 : T06Stmt) :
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
  intro hEMW hCert4
  have hpart1 : ∀ (x : ℤ) (y p : ℕ), p.Prime → 17 ≤ p → 2 ≤ y →
      ((1 ≤ Int.natAbs (x ^ 2 - (y : ℤ) ^ p) ∧ Int.natAbs (x ^ 2 - (y : ℤ) ^ p) ≤ 100) ↔
        (x.natAbs = 362 ∧ y = 2 ∧ p = 17)) := by
    intro x y p hp hp17 hy
    constructor
    · rintro ⟨hA1, hA100⟩
      set A : ℤ := x ^ 2 - (y : ℤ) ^ p
      have hA_ne : A ≠ 0 := by
        intro h0
        rw [h0] at hA1
        omega
      have hx2_eq : ((x.natAbs : ℕ) : ℤ) ^ 2 = (y : ℤ) ^ p + A := by
        dsimp only [A]
        rw [Int.natAbs_sq]
        ring
      have hyp_ge : (2 ^ 17 : ℕ) ≤ y ^ p := by
        calc 2 ^ 17 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp17
          _ ≤ y ^ p := Nat.pow_le_pow_left hy p
      have hx_pos : 1 ≤ x.natAbs := by
        by_contra h0
        have hx0 : x.natAbs = 0 := by omega
        rw [hx0] at hx2_eq
        have hA_eq : A = -((y : ℤ) ^ p) := by simp at hx2_eq; linarith
        have hnat : A.natAbs = y ^ p := by
          rw [hA_eq, Int.natAbs_neg]
          exact_mod_cast Int.natAbs_natCast (y ^ p)
        omega
      have hbounds := (ht06 hEMW A x.natAbs y p hA_ne hp (by omega) hx_pos hy hx2_eq).2.2 hA100 hp17
      have hp431 : p ≤ 431 := hbounds.2.2.2.1
      have hyp433 : y ^ p < 2 ^ 433 := hbounds.2.2.2.2.2
      have hpair := hCert4 x y p hp hp17 hp431 hy hyp433 hA1 hA100
      have hextr := ht01.2.2.2.2.2.2.2 x y p hp hp17 hy hpair
      exact ⟨hextr.1, hextr.2.1, hextr.2.2.1⟩
    · rintro ⟨hx, rfl, rfl⟩
      have hx2 : x ^ 2 = (362 : ℤ) ^ 2 := by
        rw [← Int.natAbs_sq, hx]; norm_num
      rw [hx2]
      norm_num
  have hpart2 : ∀ (D : ℕ) (p : ℕ) (x y : ℤ),
      1 ≤ D → D ≤ 100 → p.Prime → 17 ≤ p → 2 ≤ y.natAbs →
      x ^ 2 - (D : ℤ) ≠ y ^ p := by
    intro D p x y hD1 hD100 hp hp17 hy2 heq
    by_cases hy0 : 0 ≤ y
    · have hy_eq : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy0
      have hsub : x ^ 2 - (y.natAbs : ℤ) ^ p = (D : ℤ) := by
        rw [hy_eq]; linarith
      have habs : Int.natAbs (x ^ 2 - (y.natAbs : ℤ) ^ p) = D := by
        rw [hsub]; exact Int.natAbs_natCast D
      have hsol := (hpart1 x y.natAbs p hp hp17 hy2).mp ⟨by omega, by omega⟩
      rcases hsol with ⟨hx362, hy_val, hp_val⟩
      subst hp_val
      have hx2 : x ^ 2 = (362 : ℤ) ^ 2 := by rw [← Int.natAbs_sq, hx362]; norm_num
      rw [hx2, hy_val] at hsub
      norm_num at hsub
    · have hy_neg : y < 0 := by omega
      have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
      have hy_eq : y = -(y.natAbs : ℤ) := by omega
      have hyp_eq : y ^ p = -((y.natAbs : ℤ) ^ p) := by
        conv_lhs => rw [hy_eq]
        exact Odd.neg_pow hp_odd _
      have hge17 : (2 ^ 17 : ℕ) ≤ y.natAbs ^ p := by
        calc 2 ^ 17 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp17
          _ ≤ y.natAbs ^ p := Nat.pow_le_pow_left hy2 p
      have hge17_z : (131072 : ℤ) ≤ (y.natAbs : ℤ) ^ p := by
        have : (131072 : ℕ) ≤ y.natAbs ^ p := by simpa using hge17
        exact_mod_cast this
      have hx2_nonneg : (0 : ℤ) ≤ x ^ 2 := sq_nonneg x
      linarith
  refine ⟨hpart1, hpart2, ?_⟩
  intro D hD n p x y hp hp17 hn1 hdvd hy2 heq
  have hDrange : 1 ≤ D ∧ D ≤ 100 := nv_witnesses_and_arithmetic_sanity.2.2.2.2.1 D hD
  obtain ⟨m, rfl⟩ := hdvd
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    omega
  have hym2 : 2 ≤ (y ^ m).natAbs := by
    rw [Int.natAbs_pow]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
      _ ≤ y.natAbs ^ m := Nat.pow_le_pow_left hy2 m
  have hpow : y ^ (p * m) = (y ^ m) ^ p := by
    rw [mul_comm, pow_mul]
  rw [hpow] at heq
  exact hpart2 D p x (y ^ m) hDrange.1 hDrange.2 hp hp17 hym2 heq

/-! ## Section 6.2: Proposition 6.3 and Theorem 1.1 (`t08`) -/

lemma prop63_pairs_have_square :
    ∀ p ∈ prop63Pairs, IsSquareProper p.1 ∨ IsSquareProper p.2 := by
  intro p hp
  have hdec : ∀ q ∈ prop63Pairs,
      (∃ x ∈ ({2, 3, 4, 5, 6, 7, 11, 15, 16, 47, 56, 58, 70, 181, 253, 312} : Finset ℕ),
        2 ≤ x ∧ x ^ 2 = q.1) ∨
      (∃ x ∈ ({2, 3, 4, 5, 6, 7, 11, 15, 16, 47, 56, 58, 70, 181, 253, 312} : Finset ℕ),
        2 ≤ x ∧ x ^ 2 = q.2) := by
    decide
  rcases hdec p hp with ⟨x, _, hx2, hxeq⟩ | ⟨x, _, hx2, hxeq⟩
  · left; exact ⟨x, hx2, hxeq⟩
  · right; exact ⟨x, hx2, hxeq⟩

lemma case1_ge4_subset_prop63 :
    ∀ p ∈ case1SquarePairsWithUnit, 4 ≤ p.1 → p ∈ prop63Pairs := by
  decide

lemma case2_ge4_subset_prop63 :
    ∀ p ∈ case2BMSPairsWithUnit, 4 ≤ p.1 → p ∈ prop63Pairs := by
  decide

lemma case3_subset_prop63 :
    ∀ p ∈ case3BarrosLowPairs, p ∈ prop63Pairs := by
  decide

lemma prop63_subset_table12 : prop63Pairs ⊆ table12Pairs := by
  decide

lemma isProperPower_ge_four {n : ℕ} (hn : IsProperPower n) : 4 ≤ n := by
  rcases hn with ⟨m, e, hm, he, rfl⟩
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    _ ≤ m ^ e := Nat.pow_le_pow_left hm e

lemma t08_from_t01_t02_t06 (ht01 : T01Stmt) (ht02 : T02Stmt) (ht06 : T06Stmt) :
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
  intro hDih hEMW hC1 hC2 hC3 hC4 hBMS hBarros
  have ht07 := t07_from_t01_t06 ht01 ht06 hEMW hC4
  -- Proposition 6.3
  have hProp63 : ∀ u v : ℕ, u < v → v - u ≤ 14 →
      ((IsProperPower u ∧ IsProperPower v ∧ (IsSquareProper u ∨ IsSquareProper v)) ↔
        (u, v) ∈ prop63Pairs) := by
    intro u v huv hgap
    constructor
    · rintro ⟨hu, hv, hsq⟩
      set k : ℕ := v - u
      have hk1 : 1 ≤ k := by omega
      have hk14 : k ≤ 14 := hgap
      have hv_eq : v = u + k := by omega
      have hu4 : 4 ≤ u := isProperPower_ge_four hu
      by_cases hsu : IsSquareProper u
      · by_cases hsv : IsSquareProper v
        · rcases hsu with ⟨y, hy2, rfl⟩
          rcases hsv with ⟨x, hx2, rfl⟩
          have hyx : y < x := by nlinarith
          have hmem : (y ^ 2, x ^ 2) ∈ case1SquarePairsWithUnit :=
            (ht01.2.2.2.2.1 x y (by omega) hyx).mp hgap
          exact case1_ge4_subset_prop63 (y ^ 2, x ^ 2) hmem hu4
        · rcases hsu with ⟨x, hx2, rfl⟩
          rcases ht01.1 v hv with hsv' | ⟨y, p, hy2, _, hp3, rfl⟩
          · exact absurd hsv' hsv
          · have hmem : (x ^ 2, y ^ p) ∈ case2BMSPairsWithUnit :=
              hBMS k x y p hk1 hk14 (by omega) hy2 hp3 (by omega)
            exact case2_ge4_subset_prop63 (x ^ 2, y ^ p) hmem hu4
      · have hsv : IsSquareProper v := hsq.resolve_left hsu
        rcases hsv with ⟨x, hx2, rfl⟩
        rcases ht01.1 u hu with hsu' | ⟨y, p, hy2, hp, hp3, rfl⟩
        · exact absurd hsu' hsu
        · by_cases hp17 : 17 ≤ p
          · exfalso
            have heq : (x : ℤ) ^ 2 - (k : ℤ) = (y : ℤ) ^ p := by
              have : x ^ 2 = y ^ p + k := by omega
              have hcast : (x : ℤ) ^ 2 = (y : ℤ) ^ p + (k : ℤ) := by exact_mod_cast this
              linarith
            exact ht07.2.1 k p (x : ℤ) (y : ℤ) hk1 (by omega) hp hp17 (by simpa using hy2) heq
          · have hp13 : p ≤ 13 := by
              by_contra hgt
              have h14_16 : p = 14 ∨ p = 15 ∨ p = 16 := by omega
              rcases h14_16 with rfl | rfl | rfl <;> exact absurd hp (by decide)
            have hmem : (y ^ p, x ^ 2) ∈ case3BarrosLowPairs :=
              hBarros k x y p hk1 hk14 (by omega) hy2 hp hp3 hp13 (by omega)
            exact case3_subset_prop63 (y ^ p, x ^ 2) hmem
    · intro hmem
      have htab : (u, v) ∈ table12Pairs := prop63_subset_table12 hmem
      have hsnd := ht02.1 (u, v) htab
      exact ⟨hsnd.1, hsnd.2.1, prop63_pairs_have_square (u, v) hmem⟩
  -- Theorem 1.1 proper powers
  have hThm11_proper : ∀ u v : ℕ, u < v → v - u ≤ 14 →
      ((IsProperPower u ∧ IsProperPower v) ↔ (u, v) ∈ table12Pairs) := by
    intro u v huv hgap
    constructor
    · rintro ⟨hu, hv⟩
      by_cases hsq : IsSquareProper u ∨ IsSquareProper v
      · exact prop63_subset_table12 ((hProp63 u v huv hgap).mp ⟨hu, hv, hsq⟩)
      · push Not at hsq
        rcases ht01.1 u hu with hsu | ⟨x1, p1, hx1, hp1, hp1_3, rfl⟩
        · exact absurd hsu hsq.1
        rcases ht01.1 v hv with hsv | ⟨x2, p2, hx2, hp2, hp2_3, rfl⟩
        · exact absurd hsv hsq.2
        -- Cannot have p1 = 3 and p2 = 3
        have hnot33 : ¬(p1 = 3 ∧ p2 = 3) := by
          rintro ⟨rfl, rfl⟩
          have hx12 : x1 < x2 := by
            by_contra hge
            have hle : x2 ≤ x1 := by omega
            have : x2 ^ 3 ≤ x1 ^ 3 := Nat.pow_le_pow_left hle 3
            omega
          have h19 := (ht01.2.2.1 x2 x1 hx1 hx12).2.1
          omega
        -- Helper for an odd-prime power pair with p ≥ 5, q ≥ 3
        have hodd_pair : ∀ x y p q : ℕ, 2 ≤ x → 2 ≤ y → p.Prime → q.Prime →
            5 ≤ p → 3 ≤ q → x ^ p ≠ y ^ q →
            Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)) ≤ 14 →
            (min (x ^ p) (y ^ q), max (x ^ p) (y ^ q)) ∈ table12Pairs := by
          intro x y p q hx hy hp hq hp5 hq3 hne hA14
          have hA1 : 1 ≤ Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)) := by
            apply Int.natAbs_pos.mpr
            intro h0
            apply hne
            have : (x ^ p : ℤ) = (y ^ q : ℤ) := sub_eq_zero.mp h0
            exact_mod_cast this
          have h13 := (t04_theorem_1_3_dihedral_height_bound hDih x y p q hx hy hp hq hp5 hq3 hne).2 hA14
          by_cases hq5 : 5 ≤ q
          · exfalso
            have hM90 : max (x ^ p) (y ^ q) < 2 ^ 90 := h13.2.2.1 hq5
            have h14lt := hC1 x y p q hx hy hp hq hp5 hq5
              (lt_of_le_of_lt (le_max_left _ _) hM90)
              (lt_of_le_of_lt (le_max_right _ _) hM90) hne
            omega
          · have hq_eq3 : q = 3 := by
              by_contra hne3
              have : q = 4 := by omega
              subst this
              exact absurd hq (by decide)
            subst hq_eq3
            by_cases hp7 : 7 ≤ p
            · have hM126 : max (x ^ p) (y ^ 3) < 2 ^ 126 := h13.2.1 hp7
              have hxp126 : x ^ p < 2 ^ 126 := lt_of_le_of_lt (le_max_left _ _) hM126
              rcases hC2 x p y hx hy hp hp7 hxp126 hA1 hA14 with h1 | h2
              · rw [h1]; decide
              · rw [h2]; decide
            · have hp_eq5 : p = 5 := by
                by_contra hne5
                have : p = 6 := by omega
                subst this
                exact absurd hp (by decide)
              subst hp_eq5
              have hM215 : max (x ^ 5) (y ^ 3) < 2 ^ 215 := h13.1
              have hx43 : x < 2 ^ 43 := by
                by_contra hge
                have hle : 2 ^ 43 ≤ x := by omega
                have h5 : (2 ^ 43) ^ 5 ≤ x ^ 5 := Nat.pow_le_pow_left hle 5
                have h215 : (2 ^ 43 : ℕ) ^ 5 = 2 ^ 215 := by norm_num
                have hmax : x ^ 5 ≤ max (x ^ 5) (y ^ 3) := le_max_left _ _
                omega
              have hpair := hC3 x y hx hx43 hy hA1 hA14
              rw [hpair]
              decide
        have habs14 : Int.natAbs ((x1 ^ p1 : ℤ) - (x2 ^ p2 : ℤ)) ≤ 14 := by
          have hsub : Int.natAbs ((x1 ^ p1 : ℤ) - (x2 ^ p2 : ℤ)) = x2 ^ p2 - x1 ^ p1 := by
            rw [← Int.natAbs_neg, neg_sub]
            have : (x2 ^ p2 : ℤ) - (x1 ^ p1 : ℤ) = ((x2 ^ p2 - x1 ^ p1 : ℕ) : ℤ) := by
              rw [Int.ofNat_sub (le_of_lt huv)]; push_cast; rfl
            rw [this, Int.natAbs_natCast]
          omega
        by_cases hp1_5 : 5 ≤ p1
        · have hres := hodd_pair x1 x2 p1 p2 hx1 hx2 hp1 hp2 hp1_5 hp2_3 (Nat.ne_of_lt huv) habs14
          rwa [min_eq_left (le_of_lt huv), max_eq_right (le_of_lt huv)] at hres
        · have hp1_eq3 : p1 = 3 := by
            by_contra hne3
            have : p1 = 4 := by omega
            subst this; exact absurd hp1 (by decide)
          have hp2_5 : 5 ≤ p2 := by
            by_contra hlt5
            have h34 : p2 = 3 ∨ p2 = 4 := by omega
            rcases h34 with h3 | h4
            · exact hnot33 ⟨hp1_eq3, h3⟩
            · subst h4; exact absurd hp2 (by decide)
          have habs14' : Int.natAbs ((x2 ^ p2 : ℤ) - (x1 ^ p1 : ℤ)) ≤ 14 := by
            rwa [← Int.natAbs_neg, neg_sub]
          have hres := hodd_pair x2 x1 p2 p1 hx2 hx1 hp2 hp1 hp2_5 hp1_3 (Nat.ne_of_gt huv) habs14'
          rwa [min_eq_right (le_of_lt huv), max_eq_left (le_of_lt huv)] at hres
    · intro hmem
      have hsnd := ht02.1 (u, v) hmem
      exact ⟨hsnd.1, hsnd.2.1⟩
  -- Theorem 1.1 with unit 1
  have hThm11_unit : ∀ u v : ℕ, u < v → v - u ≤ 14 →
      ((IsPerfectPowerWithUnit u ∧ IsPerfectPowerWithUnit v) ↔
        (u, v) ∈ table12WithUnitPairs) := by
    intro u v huv hgap
    constructor
    · rintro ⟨hu, hv⟩
      have hu1 : 1 ≤ u := by
        rcases hu with rfl | hup
        · omega
        · exact le_trans (by norm_num) (isProperPower_ge_four hup)
      have hv_prop : IsProperPower v := by
        rcases hv with rfl | hvp
        · omega
        · exact hvp
      rcases hu with rfl | hup
      · set k := v - 1
        have hk1 : 1 ≤ k := by omega
        have hk14 : k ≤ 14 := hgap
        have hv_eq : v = 1 + k := by omega
        rw [hv_eq] at hv_prop ⊢
        have hmem := (ht01.2.2.2.2.2.1 k hk1 hk14).mp hv_prop
        exact Finset.mem_union_right table12Pairs hmem
      · exact Finset.mem_union_left unitExtraPairs ((hThm11_proper u v huv hgap).mp ⟨hup, hv_prop⟩)
    · intro hmem
      have hsnd := ht02.2.1 (u, v) hmem
      exact ⟨hsnd.1, hsnd.2.1⟩
  refine ⟨hProp63, fun u v huv hgap => ⟨hThm11_proper u v huv hgap, hThm11_unit u v huv hgap⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    have hmem : (u, u + 6) ∈ table12Pairs.filter (fun p => p.2 - p.1 = 6) := by
      rw [Finset.mem_filter]
      exact ⟨(hThm11_proper u (u + 6) (by omega) (by omega)).mp ⟨hu, hv⟩, by omega⟩
    have hcard := (ht02.2.2.2.1 6 (by norm_num) (by norm_num)).1.mpr (Or.inl rfl)
    rw [Finset.card_eq_zero.mp hcard] at hmem
    exact Finset.notMem_empty _ hmem
  · rintro ⟨u, v, hu, hv, rfl⟩
    have hmem : (u, u + 14) ∈ table12Pairs.filter (fun p => p.2 - p.1 = 14) := by
      rw [Finset.mem_filter]
      exact ⟨(hThm11_proper u (u + 14) (by omega) (by omega)).mp ⟨hu, hv⟩, by omega⟩
    have hcard := (ht02.2.2.2.1 14 (by norm_num) (by norm_num)).1.mpr (Or.inr rfl)
    rw [Finset.card_eq_zero.mp hcard] at hmem
    exact Finset.notMem_empty _ hmem
  · rintro ⟨u, v, hu, hv, rfl⟩
    have hmem : (u, u + 6) ∈ table12WithUnitPairs.filter (fun p => p.2 - p.1 = 6) := by
      rw [Finset.mem_filter]
      exact ⟨(hThm11_unit u (u + 6) (by omega) (by omega)).mp ⟨hu, hv⟩, by omega⟩
    have hcard := (ht02.2.2.2.1 6 (by norm_num) (by norm_num)).2.mpr (Or.inl rfl)
    rw [Finset.card_eq_zero.mp hcard] at hmem
    exact Finset.notMem_empty _ hmem
  · rintro ⟨u, v, hu, hv, rfl⟩
    have hmem : (u, u + 14) ∈ table12WithUnitPairs.filter (fun p => p.2 - p.1 = 14) := by
      rw [Finset.mem_filter]
      exact ⟨(hThm11_unit u (u + 14) (by omega) (by omega)).mp ⟨hu, hv⟩, by omega⟩
    have hcard := (ht02.2.2.2.1 14 (by norm_num) (by norm_num)).2.mpr (Or.inr rfl)
    rw [Finset.card_eq_zero.mp hcard] at hmem
    exact Finset.notMem_empty _ hmem
  · intro k hk1 hk6
    have hne : (table12Pairs.filter (fun p => p.2 - p.1 = k)).card ≠ 0 := by
      intro h0
      have hor := (ht02.2.2.2.1 k hk1 (by omega)).1.mp h0
      omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter] at hp
    have hsnd := ht02.1 p hp.1
    exact ⟨p.1, p.2, hsnd.1, hsnd.2.1, by omega⟩
  · intro k hk6 hk14
    have hne : (table12Pairs.filter (fun p => p.2 - p.1 = k)).card ≠ 0 := by
      intro h0
      have hor := (ht02.2.2.2.1 k (by omega) (by omega)).1.mp h0
      omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter] at hp
    have hsnd := ht02.1 p hp.1
    exact ⟨p.1, p.2, hsnd.1, hsnd.2.1, by omega⟩
  · rintro u v ⟨hu, hv, rfl⟩
    have hmem : (u, u + 2) ∈ table12Pairs.filter (fun p => p.2 - p.1 = 2) := by
      rw [Finset.mem_filter]
      exact ⟨(hThm11_proper u (u + 2) (by omega) (by omega)).mp ⟨hu, hv⟩, by omega⟩
    rw [ht02.2.2.2.2.1, Finset.mem_singleton] at hmem
    exact hmem
  · rintro u v ⟨hu, hv, rfl⟩
    have hmem : (u, u + 10) ∈ table12Pairs.filter (fun p => p.2 - p.1 = 10) := by
      rw [Finset.mem_filter]
      exact ⟨(hThm11_proper u (u + 10) (by omega) (by omega)).mp ⟨hu, hv⟩, by omega⟩
    rw [ht02.2.2.2.2.2, Finset.mem_singleton] at hmem
    exact hmem

/-! ## Section 6.3: Corollary 1.5 (`t09`) -/

lemma odd_of_not_isSquareProper_pow {x a : ℕ} (hx : 2 ≤ x) (ha : 2 ≤ a)
    (hnsq : ¬IsSquareProper (x ^ a)) : Odd a := by
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  rcases hnot with ⟨m, rfl⟩
  apply hnsq
  refine ⟨x ^ m, ?_, by ring⟩
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ x ^ m := Nat.pow_le_pow_left hx m

lemma prime_lt13_ge3_mem {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp13 : p < 13) :
    p ∈ ({3, 5, 7, 11} : Finset ℕ) := by
  have hcases : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · exact absurd hp (by decide)
  · decide
  · exact absurd hp (by decide)
  · decide
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · decide
  · exact absurd hp (by decide)

lemma t09_from_t01_t06 (ht01 : T01Stmt) (ht06 : T06Stmt) :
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
  intro hDih hEMW hBBG k hk1
  have hcases : ∀ x y a b : ℕ, 2 ≤ x → 2 ≤ y → 2 ≤ a → 2 ≤ b → x ^ a = y ^ b + k →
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
          M ≤ X ^ 2 + k) := by
    intro x y a b hx hy ha hb heq
    set M : ℕ := max (x ^ a) (y ^ b)
    have hM_eq : M = x ^ a := max_eq_left (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Case 1: neither is a square
      intro hnsq1 hnsq2
      have hcube_bound : (∃ u : ℕ, u ^ 3 = x ^ a) → (∃ v : ℕ, v ^ 3 = y ^ b) →
          (M : ℝ) < ((k : ℝ) / 3) ^ ((3 : ℝ) / 2) + (k : ℝ) ∧ M < 2 ^ 89 * k ^ 43 := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩
        have hv2 : 2 ≤ v := by
          have hyb4 : 4 ≤ y ^ b := isProperPower_ge_four ⟨y, b, hy, hb, rfl⟩
          by_contra hv1
          have : v ≤ 1 := by omega
          have : v ^ 3 ≤ 1 := by
            calc v ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left this 3
              _ = 1 := by norm_num
          omega
        have hvu : v < u := by
          by_contra hge
          have : u ^ 3 ≤ v ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
        have hdiff : u ^ 3 - v ^ 3 = k := by omega
        have hc := ht01.2.2.1 u v hv2 hvu
        rw [hdiff] at hc
        have hreal1 : (M : ℝ) < ((k : ℝ) / 3) ^ ((3 : ℝ) / 2) + (k : ℝ) := by
          rw [hM_eq, ← hu]; exact hc.2.2.1
        have hreal2 : (M : ℝ) < ((2 ^ 89 * k ^ 43 : ℕ) : ℝ) := by
          have hcast : ((2 ^ 89 * k ^ 43 : ℕ) : ℝ) = (2 : ℝ) ^ 89 * (k : ℝ) ^ 43 := by
            push_cast; ring
          rw [hcast]
          exact lt_trans hreal1 hc.2.2.2
        exact ⟨hreal1, by exact_mod_cast hreal2⟩
      refine ⟨?_, fun hu hv => (hcube_bound hu hv).1⟩
      by_cases hboth_cubes : (∃ u : ℕ, u ^ 3 = x ^ a) ∧ (∃ v : ℕ, v ^ 3 = y ^ b)
      · exact (hcube_bound hboth_cubes.1 hboth_cubes.2).2
      · rcases ht01.1 (x ^ a) ⟨x, a, hx, ha, rfl⟩ with hsq | ⟨X1, p1, hX1, hp1, hp1_3, hX1_eq⟩
        · exact absurd hsq hnsq1
        rcases ht01.1 (y ^ b) ⟨y, b, hy, hb, rfl⟩ with hsq | ⟨X2, p2, hX2, hp2, hp2_3, hX2_eq⟩
        · exact absurd hsq hnsq2
        have hne : X1 ^ p1 ≠ X2 ^ p2 := by omega
        have hnot33 : ¬(p1 = 3 ∧ p2 = 3) := by
          rintro ⟨rfl, rfl⟩
          exact hboth_cubes ⟨⟨X1, hX1_eq⟩, ⟨X2, hX2_eq⟩⟩
        have habs : Int.natAbs ((X1 ^ p1 : ℤ) - (X2 ^ p2 : ℤ)) = k := by
          have : (X1 ^ p1 : ℤ) - (X2 ^ p2 : ℤ) = (k : ℤ) := by
            have h1 : X1 ^ p1 = X2 ^ p2 + k := by omega
            have h2 : (X1 ^ p1 : ℤ) = (X2 ^ p2 : ℤ) + (k : ℤ) := by exact_mod_cast h1
            linarith
          rw [this, Int.natAbs_natCast]
        by_cases hp1_5 : 5 ≤ p1
        · have h13 := (t04_theorem_1_3_dihedral_height_bound hDih X1 X2 p1 p2 hX1 hX2 hp1 hp2
            hp1_5 hp2_3 hne).1
          rw [hX1_eq, hX2_eq] at h13
          simpa only [habs, M, ← hX1_eq, ← hX2_eq] using h13
        · have hp1_eq3 : p1 = 3 := by
            by_contra hne3
            have : p1 = 4 := by omega
            subst this; exact absurd hp1 (by decide)
          have hp2_5 : 5 ≤ p2 := by
            by_contra hlt5
            have h34 : p2 = 3 ∨ p2 = 4 := by omega
            rcases h34 with h3 | h4
            · exact hnot33 ⟨hp1_eq3, h3⟩
            · subst h4; exact absurd hp2 (by decide)
          have habs' : Int.natAbs ((X2 ^ p2 : ℤ) - (X1 ^ p1 : ℤ)) = k := by
            rwa [← Int.natAbs_neg, neg_sub]
          have h13 := (t04_theorem_1_3_dihedral_height_bound hDih X2 X1 p2 p1 hX2 hX1 hp2 hp1
            hp2_5 hp1_3 hne.symm).1
          rw [habs', max_comm, hX1_eq, hX2_eq] at h13
          exact h13
    · -- Case 2: both squares
      rintro ⟨X, hX2, hXeq⟩ ⟨Y, hY2, hYeq⟩
      have hYX : Y < X := by nlinarith
      have h4 := ht01.2.2.2.1 X Y hY2 hYX
      have hsub : X ^ 2 - Y ^ 2 = k := by omega
      rw [hsub] at h4
      have hreal : 4 * (M : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
        rw [hM_eq, ← hXeq]
        exact_mod_cast h4
      linarith
    · -- Case 3: one square, other exponent divisible by prime p ≥ 13
      rintro (⟨⟨X, hX2, hXeq⟩, _, ⟨p, hp, hp13, ⟨m, rfl⟩⟩⟩ |
              ⟨⟨X, hX2, hXeq⟩, _, ⟨p, hp, hp13, ⟨m, rfl⟩⟩⟩)
      · have hm1 : 1 ≤ m := by
          by_contra hm0; have : m = 0 := by omega
          subst this; simp at hb
        set Y : ℕ := y ^ m
        have hY2 : 2 ≤ Y := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
            _ ≤ y ^ m := Nat.pow_le_pow_left hy m
        have hYp : Y ^ p = y ^ (p * m) := by dsimp only [Y]; rw [← pow_mul, mul_comm]
        have hX_eq : (X : ℤ) ^ 2 = (Y : ℤ) ^ p + (k : ℤ) := by
          have : X ^ 2 = Y ^ p + k := by omega
          exact_mod_cast this
        have h14 := (ht06 hEMW (k : ℤ) X Y p (by exact_mod_cast Nat.ne_of_gt hk1) hp hp13
          (by omega) hY2 hX_eq).2.1
        rw [Int.natAbs_natCast] at h14
        have hM_real : (M : ℝ) = ((Y ^ p : ℕ) : ℝ) + (k : ℝ) := by
          have h1 : M = Y ^ p + k := by omega
          exact_mod_cast h1
        linarith
      · have hm1 : 1 ≤ m := by
          by_contra hm0; have : m = 0 := by omega
          subst this; simp at ha
        set Y : ℕ := x ^ m
        have hY2 : 2 ≤ Y := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
            _ ≤ x ^ m := Nat.pow_le_pow_left hx m
        have hYp : Y ^ p = x ^ (p * m) := by dsimp only [Y]; rw [← pow_mul, mul_comm]
        have hX_eq : (X : ℤ) ^ 2 = (Y : ℤ) ^ p + (-(k : ℤ)) := by
          have : Y ^ p = X ^ 2 + k := by omega
          have hcast : (Y : ℤ) ^ p = (X : ℤ) ^ 2 + (k : ℤ) := by exact_mod_cast this
          linarith
        have h14 := (ht06 hEMW (-(k : ℤ)) X Y p (by omega) hp hp13 (by omega) hY2 hX_eq).2.1
        rw [Int.natAbs_neg, Int.natAbs_natCast] at h14
        have hM_real : (M : ℝ) = ((Y ^ p : ℕ) : ℝ) := by
          rw [hM_eq, ← hYp]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        linarith
    · -- Case 4: one square, all primes dividing other exponent < 13
      rintro (⟨⟨X, hX2, hXeq⟩, hnsq, hlt13⟩ | ⟨⟨X, hX2, hXeq⟩, hnsq, hlt13⟩)
      · have hb_odd : Odd b := odd_of_not_isSquareProper_pow hy hb hnsq
        have hb3 : 3 ≤ b := by
          rcases hb_odd with ⟨m, rfl⟩; omega
        obtain ⟨p, hp, hp3, hdvd⟩ := ht01.2.1 b hb3 hb_odd
        have hpmem : p ∈ ({3, 5, 7, 11} : Finset ℕ) := prime_lt13_ge3_mem hp hp3 (hlt13 p hp hdvd)
        obtain ⟨m, hm_eq⟩ := hdvd
        have hm1 : 1 ≤ m := by
          by_contra hm0; have : m = 0 := by omega
          subst this; simp at hm_eq; omega
        set Y : ℕ := y ^ m
        have hY2 : 2 ≤ Y := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
            _ ≤ y ^ m := Nat.pow_le_pow_left hy m
        have hYp : Y ^ p = y ^ b := by dsimp only [Y]; rw [hm_eq, ← pow_mul, mul_comm]
        have heq_XY : X ^ 2 = Y ^ p + k := by omega
        have hlogX := hBBG k X Y p hk1 hX2 hY2 hpmem (Or.inr heq_XY)
        exact ⟨X, Y, p, hX2, hY2, hpmem, Or.inl ⟨hXeq, hYp, ⟨m, hm_eq⟩⟩, Or.inr heq_XY, hlogX,
          by omega⟩
      · have ha_odd : Odd a := odd_of_not_isSquareProper_pow hx ha hnsq
        have ha3 : 3 ≤ a := by
          rcases ha_odd with ⟨m, rfl⟩; omega
        obtain ⟨p, hp, hp3, hdvd⟩ := ht01.2.1 a ha3 ha_odd
        have hpmem : p ∈ ({3, 5, 7, 11} : Finset ℕ) := prime_lt13_ge3_mem hp hp3 (hlt13 p hp hdvd)
        obtain ⟨m, hm_eq⟩ := hdvd
        have hm1 : 1 ≤ m := by
          by_contra hm0; have : m = 0 := by omega
          subst this; simp at hm_eq; omega
        set Y : ℕ := x ^ m
        have hY2 : 2 ≤ Y := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
            _ ≤ x ^ m := Nat.pow_le_pow_left hx m
        have hYp : Y ^ p = x ^ a := by dsimp only [Y]; rw [hm_eq, ← pow_mul, mul_comm]
        have heq_XY : X ^ 2 + k = Y ^ p := by omega
        have hlogX := hBBG k X Y p hk1 hX2 hY2 hpmem (Or.inl heq_XY)
        exact ⟨X, Y, p, hX2, hY2, hpmem, Or.inr ⟨hXeq, hYp, ⟨m, hm_eq⟩⟩, Or.inl heq_XY, hlogX,
          by omega⟩
  refine ⟨hcases, ?_⟩
  -- Finiteness of all solutions (x, y, a, b)
  set B_real : ℝ :=
    max ((2 ^ 89 * k ^ 43 : ℕ) : ℝ)
      (max ((((k : ℝ) + 1) / 2) ^ 2)
        (max (Real.exp 160 * (k : ℝ) ^ (2144 / 100 : ℝ) + (k : ℝ))
          (Real.exp (2 * (12 : ℝ) ^ (112 * 11 ^ 3) * (k : ℝ) ^ (64 * 11 ^ 2)) + (k : ℝ))))
  set B : ℕ := Nat.ceil B_real
  have hbound : ∀ x y a b : ℕ, 2 ≤ x → 2 ≤ y → 2 ≤ a → 2 ≤ b → x ^ a = y ^ b + k →
      x ^ a ≤ B := by
    intro x y a b hx hy ha hb heq
    have hc := hcases x y a b hx hy ha hb heq
    have hxa_le_Breal : ((x ^ a : ℕ) : ℝ) ≤ B_real := by
      have hM_eq : max (x ^ a) (y ^ b) = x ^ a := max_eq_left (by omega)
      by_cases h1 : IsSquareProper (x ^ a)
      · by_cases h2 : IsSquareProper (y ^ b)
        · have h := hc.2.1 h1 h2
          rw [hM_eq] at h
          exact le_trans h (le_trans (le_max_left _ _) (le_max_right _ _))
        · by_cases hp13 : ∃ p : ℕ, p.Prime ∧ 13 ≤ p ∧ p ∣ b
          · have h := hc.2.2.1 (Or.inl ⟨h1, h2, hp13⟩)
            rw [hM_eq] at h
            exact le_trans (le_of_lt h)
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          · have hlt13 : ∀ p : ℕ, p.Prime → p ∣ b → p < 13 := by
              intro p hp hd; by_contra hge; exact hp13 ⟨p, hp, by omega, hd⟩
            obtain ⟨X, Y, p, hX2, _, hpmem, _, _, hlogX, hMle⟩ := hc.2.2.2 (Or.inl ⟨h1, h2, hlt13⟩)
            rw [hM_eq] at hMle
            have hp11 : p ≤ 11 := by
              have : ∀ q ∈ ({3, 5, 7, 11} : Finset ℕ), q ≤ 11 := by decide
              exact this p hpmem
            have h12mono : (12 : ℝ) ^ (112 * p ^ 3) ≤ (12 : ℝ) ^ (112 * 11 ^ 3) :=
              pow_le_pow_right₀ (by norm_num) (by gcongr)
            have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            have hkmono : (k : ℝ) ^ (64 * p ^ 2) ≤ (k : ℝ) ^ (64 * 11 ^ 2) :=
              pow_le_pow_right₀ hk1_real (by gcongr)
            have hlog_le : Real.log (X : ℝ) ≤
                (12 : ℝ) ^ (112 * 11 ^ 3) * (k : ℝ) ^ (64 * 11 ^ 2) :=
              le_trans hlogX (mul_le_mul h12mono hkmono
                (pow_nonneg (Nat.cast_nonneg k) _)
                (pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) _))
            have hX2_le : ((X ^ 2 : ℕ) : ℝ) ≤
                Real.exp (2 * (12 : ℝ) ^ (112 * 11 ^ 3) * (k : ℝ) ^ (64 * 11 ^ 2)) := by
              have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
              have hlogX2 : Real.log ((X ^ 2 : ℕ) : ℝ) = 2 * Real.log (X : ℝ) := by
                rw [Nat.cast_pow, Real.log_pow]; norm_num
              rw [← Real.exp_log (by positivity : (0 : ℝ) < ((X ^ 2 : ℕ) : ℝ)), hlogX2, mul_assoc]
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
            have hxa_le : ((x ^ a : ℕ) : ℝ) ≤ ((X ^ 2 : ℕ) : ℝ) + (k : ℝ) := by
              exact_mod_cast hMle
            exact le_trans (by linarith)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · by_cases h2 : IsSquareProper (y ^ b)
        · by_cases hp13 : ∃ p : ℕ, p.Prime ∧ 13 ≤ p ∧ p ∣ a
          · have h := hc.2.2.1 (Or.inr ⟨h2, h1, hp13⟩)
            rw [hM_eq] at h
            exact le_trans (le_of_lt h)
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          · have hlt13 : ∀ p : ℕ, p.Prime → p ∣ a → p < 13 := by
              intro p hp hd; by_contra hge; exact hp13 ⟨p, hp, by omega, hd⟩
            obtain ⟨X, Y, p, hX2, _, hpmem, _, _, hlogX, hMle⟩ := hc.2.2.2 (Or.inr ⟨h2, h1, hlt13⟩)
            rw [hM_eq] at hMle
            have hp11 : p ≤ 11 := by
              have : ∀ q ∈ ({3, 5, 7, 11} : Finset ℕ), q ≤ 11 := by decide
              exact this p hpmem
            have h12mono : (12 : ℝ) ^ (112 * p ^ 3) ≤ (12 : ℝ) ^ (112 * 11 ^ 3) :=
              pow_le_pow_right₀ (by norm_num) (by gcongr)
            have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            have hkmono : (k : ℝ) ^ (64 * p ^ 2) ≤ (k : ℝ) ^ (64 * 11 ^ 2) :=
              pow_le_pow_right₀ hk1_real (by gcongr)
            have hlog_le : Real.log (X : ℝ) ≤
                (12 : ℝ) ^ (112 * 11 ^ 3) * (k : ℝ) ^ (64 * 11 ^ 2) :=
              le_trans hlogX (mul_le_mul h12mono hkmono
                (pow_nonneg (Nat.cast_nonneg k) _)
                (pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) _))
            have hX2_le : ((X ^ 2 : ℕ) : ℝ) ≤
                Real.exp (2 * (12 : ℝ) ^ (112 * 11 ^ 3) * (k : ℝ) ^ (64 * 11 ^ 2)) := by
              have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
              have hlogX2 : Real.log ((X ^ 2 : ℕ) : ℝ) = 2 * Real.log (X : ℝ) := by
                rw [Nat.cast_pow, Real.log_pow]; norm_num
              rw [← Real.exp_log (by positivity : (0 : ℝ) < ((X ^ 2 : ℕ) : ℝ)), hlogX2, mul_assoc]
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
            have hxa_le : ((x ^ a : ℕ) : ℝ) ≤ ((X ^ 2 : ℕ) : ℝ) + (k : ℝ) := by
              exact_mod_cast hMle
            exact le_trans (by linarith)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        · have h := (hc.1 h1 h2).1
          rw [hM_eq] at h
          have hreal : ((x ^ a : ℕ) : ℝ) ≤ ((2 ^ 89 * k ^ 43 : ℕ) : ℝ) := by
            exact_mod_cast le_of_lt h
          exact le_trans hreal (le_max_left _ _)
    exact_mod_cast le_trans hxa_le_Breal (Nat.le_ceil B_real)
  have hsub :
      {t : ℕ × ℕ × ℕ × ℕ |
        2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧
        t.1 ^ t.2.2.1 = t.2.1 ^ t.2.2.2 + k} ⊆
      ((Finset.Iic B ×ˢ Finset.Iic B ×ˢ Finset.Iic B ×ˢ Finset.Iic B :
        Finset (ℕ × ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ × ℕ)) := by
    rintro ⟨x, y, a, b⟩ ⟨hx, hy, ha, hb, heq⟩
    dsimp only at hx hy ha hb heq
    have hxa : x ^ a ≤ B := hbound x y a b hx hy ha hb heq
    have hyb : y ^ b ≤ B := by omega
    have hxB : x ≤ B := le_trans (Nat.le_self_pow (by omega) x) hxa
    have hyB : y ≤ B := le_trans (Nat.le_self_pow (by omega) y) hyb
    have haB : a ≤ B :=
      le_trans (le_of_lt (Nat.lt_two_pow_self))
        (le_trans (Nat.pow_le_pow_left hx a) hxa)
    have hbB : b ≤ B :=
      le_trans (le_of_lt (Nat.lt_two_pow_self))
        (le_trans (Nat.pow_le_pow_left hy b) hyb)
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Iic]
    exact ⟨hxB, hyB, haB, hbB⟩
  exact Finset.finite_toSet _ |>.subset hsub

/-! ## Exported Frozen Target Theorems (`t07`, `t08`, `t09`) -/

/-- Target 07 (`PROVED GIVEN EMWTwelfthRootInequality ∧ CertSearch4_SquareVsGe17`;
Theorem 1.2 / Theorem 6.1). -/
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
        x ^ 2 - (D : ℤ) ≠ y ^ n) :=
  t07_from_t01_t06 t01_prime_reduction_elementary_bounds_and_mod31
    t06_theorem_1_4_cyclic_twelfth_root_bound

/-- Target 08 (`PROVED GIVEN DihedralLocalComparison ∧ EMWTwelfthRootInequality ∧
CertSearch1_HighPowers ∧ CertSearch2_CubesVsGe7 ∧ CertSearch3_FifthVsCubes ∧
CertSearch4_SquareVsGe17 ∧ BMS06Classification ∧ BarrosLowExponentClassification`;
Proposition 6.3 & Theorem 1.1). -/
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
    (∀ u v : ℕ, IsProperPower u ∧ IsProperPower v ∧ v = u + 10 → (u, v) = (2187, 2197)) :=
  t08_from_t01_t02_t06 t01_prime_reduction_elementary_bounds_and_mod31
    t02_small_table_12_soundness_and_up_to_100000
    t06_theorem_1_4_cyclic_twelfth_root_bound

/-- Target 09 (`PROVED GIVEN DihedralLocalComparison ∧ EMWTwelfthRootInequality ∧
BBGMOS23SuperellipticBound`; Corollary 1.5). -/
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
        t.1 ^ t.2.2.1 = t.2.1 ^ t.2.2.2 + k} :=
  t09_from_t01_t06 t01_prime_reduction_elementary_bounds_and_mod31
    t06_theorem_1_4_cyclic_twelfth_root_bound

end PillaiLebesgueNagell
