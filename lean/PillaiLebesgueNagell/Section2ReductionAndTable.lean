-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PillaiLebesgueNagell.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace PillaiLebesgueNagell

/-!
# Section 2 Prime-Exponent Reduction, Elementary Bounds, Mod-31 Obstruction, and Table (1.2)
(`Section2ReductionAndTable.lean`)

This module proves Targets `t01` and `t02` unconditionally via pure kernel-checked reflection and
zero external hypotheses:
- `t01_prime_reduction_elementary_bounds_and_mod31`
- `t02_small_table_12_soundness_and_up_to_100000`
-/

/-! ## Helper lemmas for Target `t01` -/

private lemma odd_has_odd_prime_divisor {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ n := by
  refine ⟨n.minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd n⟩
  have hge2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hne2 : n.minFac ≠ 2 := by
    intro h2
    have hdvd : 2 ∣ n := h2 ▸ Nat.minFac_dvd n
    obtain ⟨k, hk⟩ := hodd
    omega
  omega

private lemma properPower_reduction {n : ℕ} (hn : IsProperPower n) :
    IsSquareProper n ∨ ∃ x p : ℕ, 2 ≤ x ∧ p.Prime ∧ 3 ≤ p ∧ x ^ p = n := by
  obtain ⟨m, e, hm, he, rfl⟩ := hn
  by_cases heven : Even e
  · left
    obtain ⟨k, hk⟩ := heven
    have hk1 : 1 ≤ k := by omega
    refine ⟨m ^ k, ?_, ?_⟩
    · calc 2 ≤ m := hm
        _ = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ k := Nat.pow_le_pow_right (by omega) hk1
    · rw [← pow_mul]
      congr 1
      omega
  · right
    have hodd : Odd e := Nat.not_even_iff_odd.mp heven
    have he3 : 3 ≤ e := by
      obtain ⟨k, hk⟩ := hodd
      omega
    obtain ⟨p, hp, hp3, hpdvd⟩ := odd_has_odd_prime_divisor he3 hodd
    obtain ⟨k, rfl⟩ := hpdvd
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · omega
      · exact hkpos
    refine ⟨m ^ k, p, ?_, hp, hp3, ?_⟩
    · calc 2 ≤ m := hm
        _ = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ k := Nat.pow_le_pow_right (by omega) hk1
    · rw [← pow_mul, mul_comm]

private lemma cube_diff_bounds {u v : ℕ} (hv : 2 ≤ v) (hvu : v < u) :
    3 * v ^ 2 < u ^ 3 - v ^ 3 ∧
    19 ≤ u ^ 3 - v ^ 3 ∧
    ((u ^ 3 : ℕ) : ℝ) <
      (((u ^ 3 - v ^ 3 : ℕ) : ℝ) / 3) ^ ((3 : ℝ) / 2) + ((u ^ 3 - v ^ 3 : ℕ) : ℝ) ∧
    (((u ^ 3 - v ^ 3 : ℕ) : ℝ) / 3) ^ ((3 : ℝ) / 2) + ((u ^ 3 - v ^ 3 : ℕ) : ℝ) <
      (2 : ℝ) ^ 89 * ((u ^ 3 - v ^ 3 : ℕ) : ℝ) ^ 43 := by
  have huv1 : v + 1 ≤ u := hvu
  have hpow : (v + 1) ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left huv1 3
  have hv3lt : v ^ 3 < u ^ 3 := by
    have : v ^ 3 < (v + 1) ^ 3 := by nlinarith
    omega
  have hdiff_ge : 3 * v ^ 2 + 3 * v + 1 ≤ u ^ 3 - v ^ 3 := by
    have hsub : (v + 1) ^ 3 - v ^ 3 = 3 * v ^ 2 + 3 * v + 1 := by
      have : (v + 1) ^ 3 = v ^ 3 + (3 * v ^ 2 + 3 * v + 1) := by ring
      omega
    omega
  have h1 : 3 * v ^ 2 < u ^ 3 - v ^ 3 := by omega
  have h2 : 19 ≤ u ^ 3 - v ^ 3 := by nlinarith
  set k : ℕ := u ^ 3 - v ^ 3 with hk_def
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge_19 : (19 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
  have hu3_eq : ((u ^ 3 : ℕ) : ℝ) = (v : ℝ) ^ 3 + (k : ℝ) := by
    have hnat : u ^ 3 = v ^ 3 + k := by omega
    exact_mod_cast hnat
  have h3 : ((u ^ 3 : ℕ) : ℝ) < ((k : ℝ) / 3) ^ ((3 : ℝ) / 2) + (k : ℝ) := by
    rw [hu3_eq]
    have hv2_lt : (v : ℝ) ^ 2 < (k : ℝ) / 3 := by
      have h1r : (3 : ℝ) * (v : ℝ) ^ 2 < (k : ℝ) := by exact_mod_cast h1
      linarith
    have hrpow_lt : ((v : ℝ) ^ 2) ^ ((3 : ℝ) / 2) < ((k : ℝ) / 3) ^ ((3 : ℝ) / 2) :=
      Real.rpow_lt_rpow (by positivity) hv2_lt (by norm_num)
    have hv3_eq : ((v : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = (v : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast (v : ℝ) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have h4 : ((k : ℝ) / 3) ^ ((3 : ℝ) / 2) + (k : ℝ) < (2 : ℝ) ^ 89 * (k : ℝ) ^ 43 := by
    have hk_ge_1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
    have hk3_le : (k : ℝ) / 3 ≤ (k : ℝ) := by linarith
    have hp1 : ((k : ℝ) / 3) ^ ((3 : ℝ) / 2) ≤ (k : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hk3_le (by norm_num)
    have hp2 : (k : ℝ) ^ ((3 : ℝ) / 2) ≤ (k : ℝ) ^ ((43 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk_ge_1 (by norm_num)
    rw [Real.rpow_natCast] at hp2
    have hk_le_pow : (k : ℝ) ≤ (k : ℝ) ^ 43 := by
      simpa using pow_le_pow_right₀ hk_ge_1 (show 1 ≤ 43 by omega)
    have hk43_pos : (0 : ℝ) < (k : ℝ) ^ 43 := by positivity
    nlinarith
  exact ⟨h1, h2, h3, h4⟩

private lemma square_diff_bound {x y : ℕ} (_hy : 2 ≤ y) (hyx : y < x) :
    4 * x ^ 2 ≤ (x ^ 2 - y ^ 2 + 1) ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, x = y + 1 + d := ⟨x - y - 1, by omega⟩
  have hsq : y ^ 2 + 2 * (y + 1 + d) ≤ (y + 1 + d) ^ 2 + 1 := by nlinarith
  have h2x : 2 * (y + 1 + d) ≤ (y + 1 + d) ^ 2 - y ^ 2 + 1 := by omega
  nlinarith

private lemma square_diff_le_14_iff {x y : ℕ} (hy : 1 ≤ y) (hyx : y < x) :
    x ^ 2 - y ^ 2 ≤ 14 ↔ (y ^ 2, x ^ 2) ∈ case1SquarePairsWithUnit := by
  constructor
  · intro hle
    obtain ⟨d, rfl⟩ : ∃ d, x = y + 1 + d := ⟨x - y - 1, by omega⟩
    have hge : 2 * y + 1 + 2 * d ≤ (y + 1 + d) ^ 2 - y ^ 2 := by
      have : y ^ 2 + (2 * y + 1 + 2 * d) ≤ (y + 1 + d) ^ 2 := by nlinarith
      omega
    have hy_le : y ≤ 6 := by omega
    have hd_le : d ≤ 6 := by omega
    interval_cases y <;> interval_cases d <;>
      first | omega | (simp only [case1SquarePairsWithUnit]; decide)
  · intro hmem
    simp only [case1SquarePairsWithUnit, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private lemma unit_plus_k_properPower_iff {k : ℕ} (hk1 : 1 ≤ k) (hk14 : k ≤ 14) :
    IsProperPower (1 + k) ↔ (1, 1 + k) ∈ unitExtraPairs := by
  have haux : ∀ n : ℕ, n ≤ 15 → IsProperPower n → n = 4 ∨ n = 8 ∨ n = 9 := by
    intro n hn ⟨m, e, hm, he, hme⟩
    have hm3 : m ≤ 3 := by
      by_contra hm4
      push Not at hm4
      have : 4 ^ 2 ≤ m ^ e := by
        calc 4 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ m ^ e := Nat.pow_le_pow_right (by omega) he
      omega
    have he3 : e ≤ 3 := by
      by_contra he4
      push Not at he4
      have : 2 ^ 4 ≤ m ^ e := by
        calc 2 ^ 4 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ m ^ e := Nat.pow_le_pow_left hm e
      omega
    interval_cases m <;> interval_cases e <;> omega
  constructor
  · intro hp
    rcases haux (1 + k) (by omega) hp with h | h | h <;> rw [h] <;> decide
  · intro hmem
    simp only [unitExtraPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · rw [h]; exact ⟨2, 2, by omega, by omega, by norm_num⟩
    · rw [h]; exact ⟨2, 3, by omega, by omega, by norm_num⟩
    · rw [h]; exact ⟨3, 2, by omega, by omega, by norm_num⟩

private lemma mod31_obstruction_zmod :
    ∀ a b : ZMod 31, a ^ 5 + 12 ≠ b ^ 3 ∧ a ^ 5 - 12 ≠ b ^ 3 := by
  decide

private lemma mod31_obstruction (z t : ℤ) : z ^ 5 + 12 ≠ t ^ 3 ∧ z ^ 5 - 12 ≠ t ^ 3 := by
  have h := mod31_obstruction_zmod (z : ZMod 31) (t : ZMod 31)
  constructor
  · intro heq
    apply h.1
    have := congrArg (Int.cast (R := ZMod 31)) heq
    simpa using this
  · intro heq
    apply h.2
    have := congrArg (Int.cast (R := ZMod 31)) heq
    simpa using this

private lemma extract_131044_131072 (x : ℤ) (y p : ℕ)
    (_hp : p.Prime) (hp17 : 17 ≤ p) (hy2 : 2 ≤ y)
    (hpair : (min (x.natAbs ^ 2) (y ^ p), max (x.natAbs ^ 2) (y ^ p)) = (131044, 131072)) :
    x.natAbs = 362 ∧ y = 2 ∧ p = 17 ∧ x ^ 2 - (y : ℤ) ^ p = -28 := by
  have hmin : min (x.natAbs ^ 2) (y ^ p) = 131044 := congrArg Prod.fst hpair
  have hmax : max (x.natAbs ^ 2) (y ^ p) = 131072 := congrArg Prod.snd hpair
  have hyp_ge : 131072 ≤ y ^ p := by
    calc 131072 = 2 ^ 17 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp17
      _ ≤ y ^ p := Nat.pow_le_pow_left hy2 p
  have hx_lt_yp : x.natAbs ^ 2 ≤ y ^ p := by
    by_contra hgt
    push Not at hgt
    rw [min_eq_right (le_of_lt hgt)] at hmin
    omega
  have hxsq : x.natAbs ^ 2 = 131044 := by rwa [min_eq_left hx_lt_yp] at hmin
  have hyp : y ^ p = 131072 := by rwa [max_eq_right hx_lt_yp] at hmax
  have hxabs : x.natAbs = 362 := by
    have hsq : x.natAbs ^ 2 = 362 ^ 2 := by omega
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
  have hy_eq : y = 2 := by
    by_contra hne
    have hy3 : 3 ≤ y := by omega
    have : 3 ^ 17 ≤ y ^ p := by
      calc 3 ^ 17 ≤ 3 ^ p := Nat.pow_le_pow_right (by omega) hp17
        _ ≤ y ^ p := Nat.pow_le_pow_left hy3 p
    omega
  have hp_eq : p = 17 := by
    rw [hy_eq] at hyp
    have hpow : 2 ^ p = 2 ^ 17 := by omega
    exact Nat.pow_right_injective (by omega) hpow
  have hdiff : x ^ 2 - (y : ℤ) ^ p = -28 := by
    have h1 : x ^ 2 = (x.natAbs : ℤ) ^ 2 := (Int.natAbs_sq x).symm
    rw [h1, hxabs, hy_eq, hp_eq]
    norm_num
  exact ⟨hxabs, hy_eq, hp_eq, hdiff⟩

/-- Target 01 (UNCONDITIONAL; Section 2, §5.2 `S_31(±12) = ∅`, §5.1(4) `(131044, 131072)`
extraction, and §6.2 Case 1). -/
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
      x.natAbs = 362 ∧ y = 2 ∧ p = 17 ∧ x ^ 2 - (y : ℤ) ^ p = -28) :=
  ⟨fun _ hn => properPower_reduction hn,
   fun _ hn ho => odd_has_odd_prime_divisor hn ho,
   fun _ _ hv hvu => cube_diff_bounds hv hvu,
   fun _ _ hy hyx => square_diff_bound hy hyx,
   fun _ _ hy hyx => square_diff_le_14_iff hy hyx,
   fun _ hk1 hk14 => unit_plus_k_properPower_iff hk1 hk14,
   fun z t => mod31_obstruction z t,
   fun x y p hp hp17 hy2 hpair => extract_131044_131072 x y p hp hp17 hy2 hpair⟩

/-! ## Helper definitions and lemmas for Target `t02` (kernel-checked reflection) -/

private def table12Witnesses : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (8, 9, 2, 3, 3, 2),
    (25, 27, 5, 2, 3, 3),
    (125, 128, 5, 3, 2, 7),
    (4, 8, 2, 2, 2, 3),
    (32, 36, 2, 5, 6, 2),
    (121, 125, 11, 2, 5, 3),
    (4, 9, 2, 2, 3, 2),
    (27, 32, 3, 3, 2, 5),
    (9, 16, 3, 2, 4, 2),
    (25, 32, 5, 2, 2, 5),
    (121, 128, 11, 2, 2, 7),
    (32761, 32768, 181, 2, 2, 15),
    (8, 16, 2, 3, 4, 2),
    (97336, 97344, 46, 3, 312, 2),
    (16, 25, 4, 2, 5, 2),
    (27, 36, 3, 3, 6, 2),
    (216, 225, 6, 3, 15, 2),
    (64000, 64009, 40, 3, 253, 2),
    (2187, 2197, 3, 7, 13, 3),
    (16, 27, 4, 2, 3, 3),
    (25, 36, 5, 2, 6, 2),
    (3125, 3136, 5, 5, 56, 2),
    (3364, 3375, 58, 2, 15, 3),
    (4, 16, 2, 2, 4, 2),
    (2197, 2209, 13, 3, 47, 2),
    (36, 49, 6, 2, 7, 2),
    (243, 256, 3, 5, 16, 2),
    (4900, 4913, 70, 2, 17, 3) ]

private def table12List : List (ℕ × ℕ) :=
  table12Witnesses.map (fun t => (t.1, t.2.1))

private lemma table12Witnesses_valid :
    table12Witnesses.all (fun t =>
      2 ≤ t.2.2.1 && 2 ≤ t.2.2.2.1 && t.2.2.1 ^ t.2.2.2.1 == t.1 &&
      2 ≤ t.2.2.2.2.1 && 2 ≤ t.2.2.2.2.2 && t.2.2.2.2.1 ^ t.2.2.2.2.2 == t.2.1 &&
      t.1 < t.2.1 && t.2.1 - t.1 ≤ 14) = true := by
  decide

private lemma table12Pairs_subset_list :
    ∀ p ∈ table12Pairs, p ∈ table12List := by
  decide

private lemma table12List_subset_pairs :
    ∀ p ∈ table12List, p ∈ table12Pairs := by
  decide

private lemma table12Pairs_sound (p : ℕ × ℕ) (hp : p ∈ table12Pairs) :
    IsProperPower p.1 ∧ IsProperPower p.2 ∧ p.1 < p.2 ∧ p.2 - p.1 ≤ 14 := by
  have hmem : p ∈ table12List := table12Pairs_subset_list p hp
  simp only [table12List, List.mem_map] at hmem
  obtain ⟨t, ht_mem, ht_eq⟩ := hmem
  have hval := List.all_eq_true.mp table12Witnesses_valid t ht_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
  obtain ⟨⟨⟨⟨⟨⟨⟨hm1, he1⟩, hpow1⟩, hm2⟩, he2⟩, hpow2⟩, hlt⟩, hdiff⟩ := hval
  rw [← ht_eq]
  exact ⟨⟨t.2.2.1, t.2.2.2.1, hm1, he1, hpow1⟩,
         ⟨t.2.2.2.2.1, t.2.2.2.2.2, hm2, he2, hpow2⟩,
         hlt, hdiff⟩

private lemma table12WithUnitPairs_sound (p : ℕ × ℕ) (hp : p ∈ table12WithUnitPairs) :
    IsPerfectPowerWithUnit p.1 ∧ IsPerfectPowerWithUnit p.2 ∧ p.1 < p.2 ∧ p.2 - p.1 ≤ 14 := by
  simp only [table12WithUnitPairs, Finset.mem_union] at hp
  rcases hp with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := table12Pairs_sound p h
    exact ⟨Or.inr h1, Or.inr h2, h3, h4⟩
  · simp only [unitExtraPairs, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨Or.inl rfl, Or.inr ⟨2, 2, by omega, by omega, by norm_num⟩, by omega, by omega⟩
    · exact ⟨Or.inl rfl, Or.inr ⟨2, 3, by omega, by omega, by norm_num⟩, by omega, by omega⟩
    · exact ⟨Or.inl rfl, Or.inr ⟨3, 2, by omega, by omega, by norm_num⟩, by omega, by omega⟩

/-- The 60 odd-prime powers `x ^ p ≤ 100000` (`x ≥ 2`, `p ≥ 3` prime). -/
private def oddPrimePowersList : List ℕ :=
  (List.range' 2 45).map (· ^ 3) ++
  (List.range' 2 9).map (· ^ 5) ++
  (List.range' 2 4).map (· ^ 7) ++
  [2 ^ 11, 2 ^ 13]

private lemma oddPrimePower_mem_list {n x p : ℕ} (hx : 2 ≤ x) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hxp : x ^ p = n) (hle : n ≤ 100000) : n ∈ oddPrimePowersList := by
  subst hxp
  have hp17 : p < 17 := by
    by_contra hge
    push Not at hge
    have : 2 ^ 17 ≤ x ^ p := by
      calc 2 ^ 17 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hge
        _ ≤ x ^ p := Nat.pow_le_pow_left hx p
    omega
  have hp_cases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    interval_cases p <;> first | (exfalso; exact absurd hp (by decide)) | omega
  simp only [oddPrimePowersList, List.mem_append, List.mem_map, List.mem_range'_1,
    List.mem_cons, List.not_mem_nil, or_false]
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl
  · left; left; left
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    by_contra hx47
    push Not at hx47
    have : 47 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  · left; left; right
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    by_contra hx11
    push Not at hx11
    have : 11 ^ 5 ≤ x ^ 5 := Nat.pow_le_pow_left (by omega) 5
    omega
  · left; right
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    by_contra hx6
    push Not at hx6
    have : 6 ^ 7 ≤ x ^ 7 := Nat.pow_le_pow_left (by omega) 7
    omega
  · right; left
    have hx2 : x = 2 := by
      by_contra hne
      have : 3 ^ 11 ≤ x ^ 11 := Nat.pow_le_pow_left (by omega) 11
      omega
    rw [hx2]
  · right; right
    have hx2 : x = 2 := by
      by_contra hne
      have : 3 ^ 13 ≤ x ^ 13 := Nat.pow_le_pow_left (by omega) 13
      omega
    rw [hx2]

/-- Kernel-reducible 9-step binary-search integer square root for `n ≤ 100014`. -/
private def bsqrtGo (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid * mid ≤ n then bsqrtGo n fuel mid hi else bsqrtGo n fuel lo mid

private def bsqrt (n : ℕ) : ℕ :=
  bsqrtGo n 9 0 318

private lemma check_odd_vs_odd :
    (oddPrimePowersList.all fun u =>
      oddPrimePowersList.all fun v =>
        !(u < v && v - u ≤ 14) || table12List.contains (u, v)) = true := by
  decide

private lemma check_sq_lt_odd :
    (oddPrimePowersList.all fun v =>
      let lo := bsqrt (v - 14)
      let hi := bsqrt v
      lo ^ 2 ≤ v - 14 && v < (hi + 1) ^ 2 &&
      (List.range' lo (hi + 1 - lo)).all fun x =>
        !(2 ≤ x && x ^ 2 < v && v - x ^ 2 ≤ 14) || table12List.contains (x ^ 2, v)) = true := by
  decide

private lemma check_odd_lt_sq :
    (oddPrimePowersList.all fun u =>
      let lo := bsqrt u
      let hi := bsqrt (u + 14)
      lo ^ 2 ≤ u && u + 14 < (hi + 1) ^ 2 &&
      (List.range' lo (hi + 1 - lo)).all fun x =>
        !(2 ≤ x && u < x ^ 2 && x ^ 2 - u ≤ 14) || table12List.contains (u, x ^ 2)) = true := by
  decide

private lemma case1_proper_subset_table12 :
    ∀ p ∈ case1SquarePairsWithUnit, 2 ≤ p.1 → p ∈ table12Pairs := by
  decide

private lemma completeness_proper_up_to_100000 {u v : ℕ}
    (huv : u < v) (hv : v ≤ 100000) (hdiff : v - u ≤ 14)
    (hu : IsProperPower u) (hvP : IsProperPower v) :
    (u, v) ∈ table12Pairs := by
  rcases properPower_reduction hu with ⟨x, hx2, rfl⟩ | ⟨a, p, ha, hp, hp3, rfl⟩
  · rcases properPower_reduction hvP with ⟨y, hy2, rfl⟩ | ⟨b, q, hb, hq, hq3, rfl⟩
    · have hxy : x < y := by nlinarith
      have hmem := (square_diff_le_14_iff (by omega) hxy).mp hdiff
      exact case1_proper_subset_table12 (x ^ 2, y ^ 2) hmem (by nlinarith)
    · have hv_mem : b ^ q ∈ oddPrimePowersList := oddPrimePower_mem_list hb hq hq3 rfl hv
      have hblk := List.all_eq_true.mp check_sq_lt_odd (b ^ q) hv_mem
      dsimp only at hblk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hblk
      obtain ⟨⟨hlo_sq, hhi_sq⟩, hall⟩ := hblk
      have h1 : b ^ q - 14 ≤ x ^ 2 := by omega
      have hx_lo : bsqrt (b ^ q - 14) ≤ x := by nlinarith
      have hx_hi : x ≤ bsqrt (b ^ q) := by nlinarith
      have hx_mem : x ∈ List.range' (bsqrt (b ^ q - 14))
          (bsqrt (b ^ q) + 1 - bsqrt (b ^ q - 14)) := by
        rw [List.mem_range'_1]
        omega
      have hc := List.all_eq_true.mp hall x hx_mem
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, List.contains_iff_mem] at hc
      rcases hc with ((h1 | h2) | h3) | hmem
      · exact absurd hx2 h1
      · exact absurd huv h2
      · exact absurd hdiff h3
      · exact table12List_subset_pairs (x ^ 2, b ^ q) hmem
  · have hu_mem : a ^ p ∈ oddPrimePowersList :=
      oddPrimePower_mem_list ha hp hp3 rfl (by omega)
    rcases properPower_reduction hvP with ⟨y, hy2, rfl⟩ | ⟨b, q, hb, hq, hq3, rfl⟩
    · have hblk := List.all_eq_true.mp check_odd_lt_sq (a ^ p) hu_mem
      dsimp only at hblk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hblk
      obtain ⟨⟨hlo_sq, hhi_sq⟩, hall⟩ := hblk
      have h1 : y ^ 2 ≤ a ^ p + 14 := by omega
      have hy_lo : bsqrt (a ^ p) ≤ y := by nlinarith
      have hy_hi : y ≤ bsqrt (a ^ p + 14) := by nlinarith
      have hy_mem : y ∈ List.range' (bsqrt (a ^ p))
          (bsqrt (a ^ p + 14) + 1 - bsqrt (a ^ p)) := by
        rw [List.mem_range'_1]
        omega
      have hc := List.all_eq_true.mp hall y hy_mem
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, List.contains_iff_mem] at hc
      rcases hc with ((h1 | h2) | h3) | hmem
      · exact absurd hy2 h1
      · exact absurd huv h2
      · exact absurd hdiff h3
      · exact table12List_subset_pairs (a ^ p, y ^ 2) hmem
    · have hv_mem : b ^ q ∈ oddPrimePowersList := oddPrimePower_mem_list hb hq hq3 rfl hv
      have hc := List.all_eq_true.mp (List.all_eq_true.mp check_odd_vs_odd (a ^ p) hu_mem)
        (b ^ q) hv_mem
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, List.contains_iff_mem] at hc
      rcases hc with (h1 | h2) | hmem
      · exact absurd huv h1
      · exact absurd hdiff h2
      · exact table12List_subset_pairs (a ^ p, b ^ q) hmem

private lemma gap_properties_check :
    ∀ k ∈ Finset.Icc 1 14,
      ((table12Pairs.filter (fun p => p.2 - p.1 = k)).card = 0 ↔ k = 6 ∨ k = 14) ∧
      ((table12WithUnitPairs.filter (fun p => p.2 - p.1 = k)).card = 0 ↔ k = 6 ∨ k = 14) := by
  decide

/-- Target 02 (UNCONDITIONAL; Section 5.3 & Table (1.2) exactness through `100,000`). -/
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
  refine ⟨table12Pairs_sound, table12WithUnitPairs_sound, ?_, ?_, by decide, by decide⟩
  · intro u v huv hv hdiff
    constructor
    · constructor
      · rintro ⟨hu, hvP⟩
        exact completeness_proper_up_to_100000 huv hv hdiff hu hvP
      · intro hmem
        obtain ⟨h1, h2, _, _⟩ := table12Pairs_sound (u, v) hmem
        exact ⟨h1, h2⟩
    · constructor
      · rintro ⟨hu, hvP⟩
        rcases hu with rfl | huP
        · have hv_prop : IsProperPower v := by
            rcases hvP with h1 | hP
            · omega
            · exact hP
          have hveq : v = 1 + (v - 1) := by omega
          rw [hveq] at hv_prop ⊢
          have hunit := (unit_plus_k_properPower_iff (by omega) (by omega)).mp hv_prop
          exact Finset.mem_union_right _ hunit
        · have hv_prop : IsProperPower v := by
            rcases hvP with h1 | hP
            · obtain ⟨m, e, hm, he, rfl⟩ := huP
              have : 4 ≤ m ^ e := by
                calc 4 = 2 ^ 2 := by norm_num
                  _ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he
                  _ ≤ m ^ e := Nat.pow_le_pow_left hm e
              omega
            · exact hP
          exact Finset.mem_union_left _ (completeness_proper_up_to_100000 huv hv hdiff huP hv_prop)
      · intro hmem
        obtain ⟨h1, h2, _, _⟩ := table12WithUnitPairs_sound (u, v) hmem
        exact ⟨h1, h2⟩
  · intro k hk1 hk14
    exact gap_properties_check k (Finset.mem_Icc.mpr ⟨hk1, hk14⟩)

end PillaiLebesgueNagell
