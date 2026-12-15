-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PillaiLebesgueNagell.Definitions
import PillaiLebesgueNagell.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace PillaiLebesgueNagell

open scoped BigOperators

/-!
# Section 4 Cyclic Twelfth-Root Lemmas and Theorem 1.4 (`Section4TwelfthRoot.lean`)

This module proves:
- `t05_twelfth_root_lemmas_4_2_and_algebraic_accounting` (UNCONDITIONAL)
- `t06_theorem_1_4_cyclic_twelfth_root_bound` (`PROVED GIVEN EMWTwelfthRootInequality`)
-/

/-! ## 1. Algebraic Constants and Ratio Bounds -/

private lemma bStar_gt : (17905694 / 10000000 : ℝ) < bStar := by
  unfold bStar
  linarith [sqrt_five_eighths_gt]

private lemma bStar_lt : bStar < (17905695 / 10000000 : ℝ) := by
  unfold bStar
  linarith [sqrt_five_eighths_lt]

private lemma bStar_pos : (0 : ℝ) < bStar := by
  linarith [bStar_gt]

private lemma RStar_gt : (421 / 100 : ℝ) < RStar := by
  unfold RStar
  have hb1 := bStar_gt
  have hpos := bStar_pos
  have hinv : 1 / bStar < 56 / 100 := by
    rw [div_lt_iff₀ hpos]
    linarith
  linarith

private lemma RStar_lt : RStar < (422 / 100 : ℝ) := by
  unfold RStar
  have hb2 := bStar_lt
  have hpos := bStar_pos
  have hinv : (558 / 1000 : ℝ) < 1 / bStar := by
    rw [lt_div_iff₀ hpos]
    linarith
  linarith

private lemma RStar_pos : (0 : ℝ) < RStar := by
  linarith [RStar_gt]

private lemma sStar_pos : (0 : ℝ) < sStar := by
  unfold sStar
  positivity

private lemma sStar_lt : sStar < (116 / 100 : ℝ) := by
  unfold sStar
  have hs := sqrt_three_gt
  rw [div_lt_iff₀ (by positivity)]
  linarith

private lemma QStar_eq : QStar = 1 - Real.sqrt (5 / 8) := by
  unfold QStar YStar RStar
  have hRpos : (0 : ℝ) < 8 * bStar / 3 - 1 / bStar := RStar_pos
  have hbpos : (0 : ℝ) < bStar := bStar_pos
  rw [div_eq_iff (ne_of_gt hRpos)]
  have hsq : Real.sqrt (5 / 8) ^ 2 = 5 / 8 := Real.sq_sqrt (by norm_num)
  have hne : bStar ≠ 0 := ne_of_gt hbpos
  field_simp [hne]
  unfold bStar
  nlinarith [hsq]

private lemma QStar_sub_one_sixth_gt : (42763918 / 1000000000 : ℝ) < QStar - 1 / 6 := by
  rw [QStar_eq]
  have hsqrt : Real.sqrt (5 / 8) < 5 / 6 - 42763918 / 1000000000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma QStar_gt : (2094305 / 10000000 : ℝ) < QStar := by
  rw [QStar_eq]
  linarith [sqrt_five_eighths_lt]

private lemma QStar_lt : QStar < (2094306 / 10000000 : ℝ) := by
  rw [QStar_eq]
  linarith [sqrt_five_eighths_gt]

private lemma active_ratios :
    (∀ m : ℕ, 2 ≤ m → (1 / 2 : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) ∧ ((m : ℝ) - 1) / (m : ℝ) < 1) ∧
    (∀ m : ℕ, 3 ≤ m →
      (1 / 2 : ℝ) ≤ ((m : ℝ) - 3 / 2) / ((m : ℝ) - 1) ∧
      ((m : ℝ) - 3 / 2) / ((m : ℝ) - 1) < 1) ∧
    (∀ m : ℕ, 5 ≤ m →
      (1 / 2 : ℝ) ≤ ((m : ℝ) - 5 / 2) / ((m : ℝ) - 2) ∧
      ((m : ℝ) - 5 / 2) / ((m : ℝ) - 2) < 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    constructor
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · rw [div_lt_one (by linarith)]
      linarith
  · intro m hm
    have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    constructor
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · rw [div_lt_one (by linarith)]
      linarith
  · intro m hm
    have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    constructor
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · rw [div_lt_one (by linarith)]
      linarith

/-! ## 2. Coprime Reduction, Lemma 4.2, and Prime-by-Prime Summation (4.25) -/

private lemma padicValNat_pow_eq {ℓ a k : ℕ} (hℓ : ℓ.Prime) :
    padicValNat ℓ (a ^ k) = k * padicValNat ℓ a := by
  rw [← Nat.factorization_def (a ^ k) hℓ, ← Nat.factorization_def a hℓ,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

private lemma log_nat_eq_sum_padicVal {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) = ∑ ℓ ∈ n.primeFactors, (padicValNat ℓ n : ℝ) * Real.log (ℓ : ℝ) := by
  have hprod : (n : ℝ) = ∏ ℓ ∈ n.primeFactors, (ℓ : ℝ) ^ (padicValNat ℓ n) := by
    have hnat : n = ∏ ℓ ∈ n.primeFactors, ℓ ^ (padicValNat ℓ n) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
      rw [Finsupp.prod, Nat.support_factorization]
      refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hℓ)]
    exact_mod_cast hnat
  rw [hprod, Real.log_prod]
  · refine Finset.sum_congr rfl fun ℓ _ => Real.log_pow _ _
  · intro ℓ hℓ
    have hpos : 0 < ℓ := (Nat.prime_of_mem_primeFactors hℓ).pos
    positivity

private lemma log_nat_eq_sum_padicVal_of_subset {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : n.primeFactors ⊆ S) (hS_prime : ∀ ℓ ∈ S, ℓ.Prime) :
    Real.log (n : ℝ) = ∑ ℓ ∈ S, (padicValNat ℓ n : ℝ) * Real.log (ℓ : ℝ) := by
  rw [log_nat_eq_sum_padicVal hn]
  refine Finset.sum_subset hS fun ℓ hℓS hnot => ?_
  have hpr : ℓ.Prime := hS_prime ℓ hℓS
  have hndvd : ¬(ℓ ∣ n) := fun hdvd => hnot (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hn⟩)
  rw [padicValNat.eq_zero_of_not_dvd hndvd]
  simp

private lemma prod_primes_dvd {S : Finset ℕ} {g : ℕ}
    (hprime : ∀ ℓ ∈ S, ℓ.Prime) (hdvd : ∀ ℓ ∈ S, ℓ ∣ g) :
    (∏ ℓ ∈ S, ℓ) ∣ g := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr : a.Prime := hprime a (Finset.mem_insert_self a s)
    have ha_dvd : a ∣ g := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ ℓ ∈ s, ℓ) ∣ g :=
      ih (fun ℓ hℓ => hprime ℓ (Finset.mem_insert_of_mem hℓ))
         (fun ℓ hℓ => hdvd ℓ (Finset.mem_insert_of_mem hℓ))
    have hcop : Nat.Coprime a (∏ ℓ ∈ s, ℓ) := by
      refine Nat.Coprime.prod_right fun b hb => ?_
      have hb_pr : b.Prime := hprime b (Finset.mem_insert_of_mem hb)
      have hne : a ≠ b := fun h => ha (h ▸ hb)
      exact (Nat.coprime_primes ha_pr hb_pr).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

private lemma section4_basic_setup {A : ℤ} {x y p : ℕ}
    (hA : A ≠ 0) (hx : 1 ≤ x) (hy : 2 ≤ y) (heq : (x : ℤ) ^ 2 = (y : ℤ) ^ p + A) :
    let g := Nat.gcd (y ^ p) A.natAbs
    let D := y ^ p / g
    let U := A.natAbs / g
    let N := x ^ 2 / g
    0 < g ∧ 0 < D ∧ 0 < U ∧ 0 < N ∧
    D * g = y ^ p ∧ U * g = A.natAbs ∧ N * g = x ^ 2 ∧
    (N = D + U ∨ N + U = D) ∧
    Nat.Coprime D U ∧ Nat.Coprime N D ∧ Nat.Coprime N U := by
  intro g D U N
  have hX_pos : 0 < y ^ p := by positivity
  have hA_pos : 0 < A.natAbs := Int.natAbs_pos.mpr hA
  have hx2_pos : 0 < x ^ 2 := by positivity
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hX_pos
  have hg_dvd_X : g ∣ y ^ p := Nat.gcd_dvd_left _ _
  have hg_dvd_A : g ∣ A.natAbs := Nat.gcd_dvd_right _ _
  have hg_dvd_x2 : g ∣ x ^ 2 := by
    have h1 : (g : ℤ) ∣ (y : ℤ) ^ p := by exact_mod_cast hg_dvd_X
    have h2 : (g : ℤ) ∣ A := Int.natCast_dvd.mpr hg_dvd_A
    have h3 : (g : ℤ) ∣ (x : ℤ) ^ 2 := by
      rw [heq]
      exact dvd_add h1 h2
    exact_mod_cast h3
  have hDg : D * g = y ^ p := Nat.div_mul_cancel hg_dvd_X
  have hUg : U * g = A.natAbs := Nat.div_mul_cancel hg_dvd_A
  have hNg : N * g = x ^ 2 := Nat.div_mul_cancel hg_dvd_x2
  have hD_pos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | hp
    · rw [h0, zero_mul] at hDg; omega
    · exact hp
  have hU_pos : 0 < U := by
    rcases Nat.eq_zero_or_pos U with h0 | hp
    · rw [h0, zero_mul] at hUg; omega
    · exact hp
  have hN_pos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | hp
    · rw [h0, zero_mul] at hNg; omega
    · exact hp
  have hNU_D : N = D + U ∨ N + U = D := by
    by_cases hAn : 0 ≤ A
    · left
      have hnat : x ^ 2 = y ^ p + A.natAbs := by
        have : ((x ^ 2 : ℕ) : ℤ) = ((y ^ p + A.natAbs : ℕ) : ℤ) := by
          push_cast; rw [abs_of_nonneg hAn]; exact heq
        exact_mod_cast this
      have hmul : N * g = (D + U) * g := by rw [add_mul, hDg, hUg, hNg, hnat]
      exact Nat.eq_of_mul_eq_mul_right hg_pos hmul
    · right
      have hAneg : A < 0 := lt_of_not_ge hAn
      have hnat : x ^ 2 + A.natAbs = y ^ p := by
        have : ((x ^ 2 + A.natAbs : ℕ) : ℤ) = ((y ^ p : ℕ) : ℤ) := by
          push_cast; rw [abs_of_neg hAneg]; linarith
        exact_mod_cast this
      have hmul : (N + U) * g = D * g := by rw [add_mul, hNg, hUg, hDg, hnat]
      exact Nat.eq_of_mul_eq_mul_right hg_pos hmul
  have hDU : Nat.Coprime D U := Nat.coprime_div_gcd_div_gcd hg_pos
  have hND : Nat.Coprime N D := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd N D
    have hdN : d ∣ N := Nat.gcd_dvd_left _ _
    have hdD : d ∣ D := Nat.gcd_dvd_right _ _
    have hdU : d ∣ U := by
      rcases hNU_D with h | h
      · have : U = N - D := by omega
        rw [this]; exact Nat.dvd_sub hdN hdD
      · have : U = D - N := by omega
        rw [this]; exact Nat.dvd_sub hdD hdN
    have hd1 : d ∣ Nat.gcd D U := Nat.dvd_gcd hdD hdU
    rw [hDU.gcd_eq_one] at hd1
    exact Nat.eq_one_of_dvd_one hd1
  have hNU : Nat.Coprime N U := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd N U
    have hdN : d ∣ N := Nat.gcd_dvd_left _ _
    have hdU : d ∣ U := Nat.gcd_dvd_right _ _
    have hdD : d ∣ D := by
      rcases hNU_D with h | h
      · have : D = N - U := by omega
        rw [this]; exact Nat.dvd_sub hdN hdU
      · rw [← h]; exact dvd_add hdN hdU
    have hd1 : d ∣ Nat.gcd D U := Nat.dvd_gcd hdD hdU
    rw [hDU.gcd_eq_one] at hd1
    exact Nat.eq_one_of_dvd_one hd1
  exact ⟨hg_pos, hD_pos, hU_pos, hN_pos, hDg, hUg, hNg, hNU_D, hDU, hND, hNU⟩

private lemma lemma_4_2_and_4_25 {A : ℤ} {x y p : ℕ}
    (hA : A ≠ 0) (_hp : p.Prime) (hp13 : 13 ≤ p) (hx : 1 ≤ x) (hy : 2 ≤ y)
    (heq : (x : ℤ) ^ 2 = (y : ℤ) ^ p + A) :
    let g := Nat.gcd (y ^ p) A.natAbs
    let D := y ^ p / g
    let U := A.natAbs / g
    let N := x ^ 2 / g
    Nat.Coprime D U ∧ Nat.Coprime N D ∧ Nat.Coprime N U ∧
    simplePrimesGt3 N ∣ g ∧
    (∀ ℓ : ℕ, ℓ.Prime → 3 < ℓ → padicValNat ℓ N = 1 → ℓ ∣ g ∧ ¬(ℓ ∣ D * U)) ∧
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Nat.gcd g D → 2 ≤ padicValNat ℓ g ∧ Even (padicValNat ℓ g)) ∧
    ((∑ ℓ ∈ (D * U).primeFactors.filter (fun ℓ => 3 < ℓ),
        inactiveDefect D U N ℓ * Real.log (ℓ : ℝ)) +
      QStar * Real.log (simplePrimesGt3 N : ℝ) +
      (QStar - 1 / 6) * Real.log (g : ℝ) ≤
      (11 / 12 : ℝ) * Real.log (A.natAbs : ℝ)) := by
  intro g D U N
  obtain ⟨hg_pos, hD_pos, hU_pos, hN_pos, hDg, hUg, hNg, _hNU_D, hDU, hND, hNU⟩ :=
    section4_basic_setup hA hx hy heq
  have hg_ne : g ≠ 0 := ne_of_gt hg_pos
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hU_ne : U ≠ 0 := ne_of_gt hU_pos
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hA_ne : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hval_sum : ∀ ℓ : ℕ, ℓ.Prime →
      padicValNat ℓ N + padicValNat ℓ g = 2 * padicValNat ℓ x := by
    intro ℓ hℓ
    have : Fact ℓ.Prime := ⟨hℓ⟩
    rw [← padicValNat.mul hN_ne hg_ne, hNg, padicValNat_pow_eq hℓ]
  have hsimple_pt : ∀ ℓ : ℕ, ℓ.Prime → 3 < ℓ → padicValNat ℓ N = 1 →
      ℓ ∣ g ∧ ¬(ℓ ∣ D * U) := by
    intro ℓ hℓ _h3 hv1
    have hsum := hval_sum ℓ hℓ
    rw [hv1] at hsum
    have hgdvd : ℓ ∣ g := by
      by_contra hndvd
      have hv0 : padicValNat ℓ g = 0 := padicValNat.eq_zero_of_not_dvd hndvd
      omega
    have hNdvd : ℓ ∣ N := by
      by_contra hndvd
      have hv0 : padicValNat ℓ N = 0 := padicValNat.eq_zero_of_not_dvd hndvd
      omega
    have hnotD : ¬(ℓ ∣ D) := fun hD => hℓ.not_dvd_one (hND.gcd_eq_one ▸ Nat.dvd_gcd hNdvd hD)
    have hnotU : ¬(ℓ ∣ U) := fun hU => hℓ.not_dvd_one (hNU.gcd_eq_one ▸ Nat.dvd_gcd hNdvd hU)
    have hnotDU : ¬(ℓ ∣ D * U) := fun hDUd => (hℓ.dvd_mul.mp hDUd).elim hnotD hnotU
    exact ⟨hgdvd, hnotDU⟩
  have hsimple_dvd : simplePrimesGt3 N ∣ g := by
    unfold simplePrimesGt3
    refine prod_primes_dvd ?_ ?_
    · intro ℓ hℓ
      exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1
    · intro ℓ hℓ
      obtain ⟨hmem, h3, hv1⟩ := Finset.mem_filter.mp hℓ
      exact (hsimple_pt ℓ (Nat.prime_of_mem_primeFactors hmem) h3 hv1).1
  have hgcd_even : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Nat.gcd g D →
      2 ≤ padicValNat ℓ g ∧ Even (padicValNat ℓ g) := by
    intro ℓ hℓ hdvd
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hgd : ℓ ∣ g := dvd_trans hdvd (Nat.gcd_dvd_left _ _)
    have hDd : ℓ ∣ D := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
    have hnotN : ¬(ℓ ∣ N) := fun hNd => hℓ.not_dvd_one (hND.gcd_eq_one ▸ Nat.dvd_gcd hNd hDd)
    have hvN0 : padicValNat ℓ N = 0 := padicValNat.eq_zero_of_not_dvd hnotN
    have hsum := hval_sum ℓ hℓ
    rw [hvN0, zero_add] at hsum
    have hv1 : 1 ≤ padicValNat ℓ g := one_le_padicValNat_of_dvd hg_ne hgd
    refine ⟨by omega, ⟨padicValNat ℓ x, by omega⟩⟩
  -- Prime-by-prime summation (4.25)
  have h425 :
      (∑ ℓ ∈ (D * U).primeFactors.filter (fun ℓ => 3 < ℓ),
          inactiveDefect D U N ℓ * Real.log (ℓ : ℝ)) +
        QStar * Real.log (simplePrimesGt3 N : ℝ) +
        (QStar - 1 / 6) * Real.log (g : ℝ) ≤
        (11 / 12 : ℝ) * Real.log (A.natAbs : ℝ) := by
    set S : Finset ℕ := (D * U).primeFactors ∪ A.natAbs.primeFactors
    set F_DU : Finset ℕ := (D * U).primeFactors.filter (fun ℓ => 3 < ℓ)
    set F_N : Finset ℕ := N.primeFactors.filter (fun ℓ => 3 < ℓ ∧ padicValNat ℓ N = 1)
    have hS_prime : ∀ ℓ ∈ S, ℓ.Prime := by
      intro ℓ hℓ
      rcases Finset.mem_union.mp hℓ with h | h
      · exact Nat.prime_of_mem_primeFactors h
      · exact Nat.prime_of_mem_primeFactors h
    have hF_DU_sub : F_DU ⊆ S :=
      Finset.Subset.trans (Finset.filter_subset _ _) Finset.subset_union_left
    have hg_sub : g.primeFactors ⊆ S := by
      intro ℓ hℓ
      have hpr := Nat.prime_of_mem_primeFactors hℓ
      have hdvd := Nat.dvd_of_mem_primeFactors hℓ
      exact Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨hpr, dvd_trans hdvd (Nat.gcd_dvd_right _ _), hA_ne⟩)
    have hA_sub : A.natAbs.primeFactors ⊆ S := Finset.subset_union_right
    have hF_N_sub : F_N ⊆ S := by
      intro ℓ hℓ
      obtain ⟨hmem, h3, hv1⟩ := Finset.mem_filter.mp hℓ
      have hpr := Nat.prime_of_mem_primeFactors hmem
      have hgd := (hsimple_pt ℓ hpr h3 hv1).1
      exact hg_sub (Nat.mem_primeFactors.mpr ⟨hpr, hgd, hg_ne⟩)
    have hT1 :
        ∑ ℓ ∈ F_DU, inactiveDefect D U N ℓ * Real.log (ℓ : ℝ) =
        ∑ ℓ ∈ S, (if ℓ ∈ F_DU then inactiveDefect D U N ℓ else 0) * Real.log (ℓ : ℝ) := by
      rw [← Finset.sum_subset hF_DU_sub]
      · refine Finset.sum_congr rfl fun ℓ hℓ => by simp [hℓ]
      · intro ℓ _ hnot; simp [hnot]
    have hT2 :
        QStar * Real.log (simplePrimesGt3 N : ℝ) =
        ∑ ℓ ∈ S, (if ℓ ∈ F_N then QStar else 0) * Real.log (ℓ : ℝ) := by
      have hlogP : Real.log (simplePrimesGt3 N : ℝ) = ∑ ℓ ∈ F_N, Real.log (ℓ : ℝ) := by
        unfold simplePrimesGt3
        rw [Nat.cast_prod, Real.log_prod]
        intro ℓ hℓ
        have hpos : 0 < ℓ := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).pos
        positivity
      rw [hlogP, Finset.mul_sum, ← Finset.sum_subset hF_N_sub]
      · refine Finset.sum_congr rfl fun ℓ hℓ => by simp [hℓ]
      · intro ℓ _ hnot; simp [hnot]
    have hT3 :
        (QStar - 1 / 6) * Real.log (g : ℝ) =
        ∑ ℓ ∈ S, ((QStar - 1 / 6) * (padicValNat ℓ g : ℝ)) * Real.log (ℓ : ℝ) := by
      rw [log_nat_eq_sum_padicVal_of_subset hg_ne hg_sub hS_prime, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    have hRHS :
        (11 / 12 : ℝ) * Real.log (A.natAbs : ℝ) =
        ∑ ℓ ∈ S, ((11 / 12 : ℝ) * (padicValNat ℓ A.natAbs : ℝ)) * Real.log (ℓ : ℝ) := by
      rw [log_nat_eq_sum_padicVal_of_subset hA_ne hA_sub hS_prime, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    rw [hT1, hT2, hT3, hRHS, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have hpr : ℓ.Prime := hS_prime ℓ hℓ
    have : Fact ℓ.Prime := ⟨hpr⟩
    have hlog_nonneg : 0 ≤ Real.log (ℓ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hpr.one_le)
    have hval_A : (padicValNat ℓ A.natAbs : ℝ) =
        (padicValNat ℓ U : ℝ) + (padicValNat ℓ g : ℝ) := by
      have hnat : padicValNat ℓ A.natAbs = padicValNat ℓ U + padicValNat ℓ g := by
        rw [← hUg, padicValNat.mul hU_ne hg_ne]
      exact_mod_cast hnat
    have hQ1 : (0 : ℝ) < QStar - 1 / 6 := by linarith [QStar_sub_one_sixth_gt]
    have hQ2 : QStar < 21 / 100 := by linarith [QStar_lt]
    have hcoeff :
        (if ℓ ∈ F_DU then inactiveDefect D U N ℓ else 0) +
        (if ℓ ∈ F_N then QStar else 0) +
        (QStar - 1 / 6) * (padicValNat ℓ g : ℝ) ≤
        (11 / 12 : ℝ) * (padicValNat ℓ A.natAbs : ℝ) := by
      rw [hval_A]
      have hvg_nn : (0 : ℝ) ≤ (padicValNat ℓ g : ℝ) := by positivity
      have hvU_nn : (0 : ℝ) ≤ (padicValNat ℓ U : ℝ) := by positivity
      by_cases hgt3 : 3 < ℓ
      · have hne2 : ℓ ≠ 2 := by omega
        have hne3 : ℓ ≠ 3 := by omega
        by_cases hℓU : ℓ ∣ U
        · have hnotD : ¬(ℓ ∣ D) := fun hD =>
            hpr.not_dvd_one (hDU.gcd_eq_one ▸ Nat.dvd_gcd hD hℓU)
          have hnotN : ¬(ℓ ∣ N) := fun hN =>
            hpr.not_dvd_one (hNU.gcd_eq_one ▸ Nat.dvd_gcd hN hℓU)
          have hnotFN : ℓ ∉ F_N := fun h =>
            hnotN (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
          have hmemFDU : ℓ ∈ F_DU := Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_right hℓU D, mul_ne_zero hD_ne hU_ne⟩,
              hgt3⟩
          have hvU_ge1 : (1 : ℝ) ≤ (padicValNat ℓ U : ℝ) := by
            exact_mod_cast one_le_padicValNat_of_dvd hU_ne hℓU
          have hdef : inactiveDefect D U N ℓ ≤ (11 / 12 : ℝ) * (padicValNat ℓ U : ℝ) := by
            unfold inactiveDefect
            simp only [hne2, hne3, hgt3, hnotD, hℓU, ↓reduceIte]
            apply max_le <;> linarith
          simp only [hmemFDU, hnotFN, ↓reduceIte, add_zero]
          nlinarith
        · by_cases hℓD : ℓ ∣ D
          · have hnotN : ¬(ℓ ∣ N) := fun hN =>
              hpr.not_dvd_one (hND.gcd_eq_one ▸ Nat.dvd_gcd hN hℓD)
            have hnotFN : ℓ ∉ F_N := fun h =>
              hnotN (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
            have hmemFDU : ℓ ∈ F_DU := Finset.mem_filter.mpr
              ⟨Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_left hℓD U, mul_ne_zero hD_ne hU_ne⟩,
                hgt3⟩
            have hdef_eq : inactiveDefect D U N ℓ = max 0 (1 - (padicValNat ℓ D : ℝ) / 12) := by
              unfold inactiveDefect
              simp only [hne2, hne3, hgt3, hℓD, ↓reduceIte]
            by_cases hℓg : ℓ ∣ g
            · have hvD_ge1 : (1 : ℝ) ≤ (padicValNat ℓ D : ℝ) := by
                exact_mod_cast one_le_padicValNat_of_dvd hD_ne hℓD
              have hvg_ge2 : (2 : ℝ) ≤ (padicValNat ℓ g : ℝ) := by
                exact_mod_cast (hgcd_even ℓ hpr (Nat.dvd_gcd hℓg hℓD)).1
              have hdef_le : inactiveDefect D U N ℓ ≤ 11 / 12 := by
                rw [hdef_eq]
                apply max_le <;> linarith
              simp only [hmemFDU, hnotFN, ↓reduceIte, add_zero]
              nlinarith
            · have hvg0 : padicValNat ℓ g = 0 := padicValNat.eq_zero_of_not_dvd hℓg
              have hℓyp : ℓ ∣ y ^ p := by rw [← hDg]; exact dvd_mul_of_dvd_left hℓD g
              have hℓy : ℓ ∣ y := hpr.dvd_of_dvd_pow hℓyp
              have hvy_ge1 : 1 ≤ padicValNat ℓ y := one_le_padicValNat_of_dvd (by omega) hℓy
              have hvD_ge13 : 13 ≤ padicValNat ℓ D := by
                have h1 : padicValNat ℓ D + padicValNat ℓ g = p * padicValNat ℓ y := by
                  rw [← padicValNat.mul hD_ne hg_ne, hDg, padicValNat_pow_eq hpr]
                rw [hvg0, add_zero] at h1
                nlinarith
              have hvD_ge13R : (13 : ℝ) ≤ (padicValNat ℓ D : ℝ) := by exact_mod_cast hvD_ge13
              have hdef0 : inactiveDefect D U N ℓ = 0 := by
                rw [hdef_eq]
                exact max_eq_left (by linarith)
              simp only [hmemFDU, hnotFN, ↓reduceIte, hdef0, hvg0, Nat.cast_zero, mul_zero,
                add_zero]
              linarith
          · have hnotDU : ¬(ℓ ∣ D * U) := fun h => (hpr.dvd_mul.mp h).elim hℓD hℓU
            have hnotFDU : ℓ ∉ F_DU := fun h =>
              hnotDU (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
            by_cases hmemFN : ℓ ∈ F_N
            · have hvN1 : padicValNat ℓ N = 1 := (Finset.mem_filter.mp hmemFN).2.2
              have hℓg : ℓ ∣ g := (hsimple_pt ℓ hpr hgt3 hvN1).1
              have hvg_ge1 : (1 : ℝ) ≤ (padicValNat ℓ g : ℝ) := by
                exact_mod_cast one_le_padicValNat_of_dvd hg_ne hℓg
              simp only [hnotFDU, hmemFN, ↓reduceIte, zero_add]
              nlinarith
            · simp only [hnotFDU, hmemFN, ↓reduceIte, zero_add]
              nlinarith
      · have hnotFDU : ℓ ∉ F_DU := fun h => hgt3 (Finset.mem_filter.mp h).2
        have hnotFN : ℓ ∉ F_N := fun h => hgt3 (Finset.mem_filter.mp h).2.1
        simp only [hnotFDU, hnotFN, ↓reduceIte, zero_add]
        nlinarith
    calc ((if ℓ ∈ F_DU then inactiveDefect D U N ℓ else 0) * Real.log (ℓ : ℝ) +
          (if ℓ ∈ F_N then QStar else 0) * Real.log (ℓ : ℝ) +
          (QStar - 1 / 6) * (padicValNat ℓ g : ℝ) * Real.log (ℓ : ℝ))
        = ((if ℓ ∈ F_DU then inactiveDefect D U N ℓ else 0) +
           (if ℓ ∈ F_N then QStar else 0) +
           (QStar - 1 / 6) * (padicValNat ℓ g : ℝ)) * Real.log (ℓ : ℝ) := by ring
      _ ≤ ((11 / 12 : ℝ) * (padicValNat ℓ A.natAbs : ℝ)) * Real.log (ℓ : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff hlog_nonneg
  exact ⟨hDU, hND, hNU, hsimple_dvd, hsimple_pt, hgcd_even, h425⟩

/-! ## 3. Stability, `M > 4`, `log N` Approximation, and `d = 1` Absorption -/

private lemma exp_one_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
  have h := exp_ge_poly8 (x := 1) (by norm_num)
  norm_num at h
  linarith

private lemma exp_ge_cube_div_six {u : ℝ} (hu : 0 ≤ u) : u ^ 3 / 6 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at h
  have hnn : (0 : ℝ) ≤ 1 + u + u ^ 2 / 2 := by positivity
  linarith only [h, hnn]

private lemma exp_bounds_13_26 :
    (100000 : ℝ) < Real.exp 13 ∧ 2 * (10 : ℝ) ^ 10 < Real.exp 26 := by
  have hexp1 := exp_one_ge
  constructor
  · have h1 : Real.exp 13 = Real.exp 1 ^ 13 := by
      rw [show (13 : ℝ) = (13 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    rw [h1]
    have h2 : (5 / 2 : ℝ) ^ 13 ≤ Real.exp 1 ^ 13 :=
      pow_le_pow_left₀ (by norm_num) hexp1 13
    norm_num at h2
    linarith only [h1, h2]
  · have h1 : Real.exp 26 = Real.exp 1 ^ 26 := by
      rw [show (26 : ℝ) = (26 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    rw [h1]
    have h2 : (5 / 2 : ℝ) ^ 26 ≤ Real.exp 1 ^ 26 :=
      pow_le_pow_left₀ (by norm_num) hexp1 26
    norm_num at h2
    linarith only [h1, h2]

private lemma stability_algebra {H lg t W hsp : ℝ}
    (ht_ge : 160 ≤ t) (hlg_le : lg ≤ t / 20) (hHg_ge : t ≤ H - lg)
    (hW_ge : H - 2 * lg - 4 * Real.log 2 - 2 * Real.log 3 - 1 / (10 : ℝ) ^ 10 ≤ W)
    (hhsp_le : hsp ≤ (H - lg) / 12 + 1 / (2 * (10 : ℝ) ^ 10)) :
    RStar / 2 < W / 2 - sStar * (hsp + Real.log 2 / 2) := by
  have hs_pos := sStar_pos
  have hs_lt := sStar_lt
  have hR_lt := RStar_lt
  have hl2_gt := log_two_gt
  have hl2_lt := log_two_lt
  have hl3_lt := log_three_lt
  have h1 : sStar * (hsp + Real.log 2 / 2) ≤
      sStar * ((H - lg) / 12 + 1 / (2 * (10 : ℝ) ^ 10) + Real.log 2 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hhsp_le]) (le_of_lt hs_pos)
  have h2 : sStar * ((H - lg) / 12) ≤ (116 / 100 : ℝ) * ((H - lg) / 12) :=
    mul_le_mul_of_nonneg_right (le_of_lt hs_lt) (by linarith only [ht_ge, hHg_ge])
  have h3 : sStar * (1 / (2 * (10 : ℝ) ^ 10) + Real.log 2 / 2) ≤
      (116 / 100 : ℝ) * (1 / (2 * (10 : ℝ) ^ 10) + Real.log 2 / 2) :=
    mul_le_mul_of_nonneg_right (le_of_lt hs_lt) (by linarith only [hl2_gt])
  have hsplit : sStar * ((H - lg) / 12 + 1 / (2 * (10 : ℝ) ^ 10) + Real.log 2 / 2) =
      sStar * ((H - lg) / 12) + sStar * (1 / (2 * (10 : ℝ) ^ 10) + Real.log 2 / 2) := by ring
  linarith only [ht_ge, hlg_le, hHg_ge, hW_ge, hR_lt, hl2_lt, hl3_lt, h1, h2, h3, hsplit]

private lemma absorb_algebra {t W M : ℝ}
    (ht_ge : 160 ≤ t) (hM_eq : M = Real.exp (t / 12)) (hW_le : W ≤ 2 * t) :
    4 * sStar * W / M < RStar * Real.log 12 := by
  set u : ℝ := t / 12 with hu_def
  have hu_ge13 : (13 : ℝ) ≤ u := by linarith only [ht_ge, hu_def]
  have hu_nn : (0 : ℝ) ≤ u := by linarith only [hu_ge13]
  have hM_ge_cube : u ^ 3 / 6 ≤ M := by
    rw [hM_eq]
    exact exp_ge_cube_div_six hu_nn
  have hM_pos : (0 : ℝ) < M := by rw [hM_eq]; exact Real.exp_pos _
  have hW_le_24u : W ≤ 24 * u := by linarith only [hW_le, hu_def]
  have hs_pos := sStar_pos
  have hs_lt := sStar_lt
  have hnum_le : 4 * sStar * W ≤ 4 * (116 / 100 : ℝ) * (24 * u) := by
    nlinarith only [hs_pos, hs_lt, hW_le_24u, hu_nn]
  have hfrac_le : 4 * sStar * W / M ≤ 4 * (116 / 100 : ℝ) * 144 / u ^ 2 := by
    rw [div_le_div_iff₀ hM_pos (by positivity)]
    have h1 : (4 * sStar * W) * u ^ 2 ≤ (4 * (116 / 100 : ℝ) * (24 * u)) * u ^ 2 :=
      mul_le_mul_of_nonneg_right hnum_le (by positivity)
    have h2 : (4 * (116 / 100 : ℝ) * 144) * (u ^ 3 / 6) ≤ (4 * (116 / 100 : ℝ) * 144) * M :=
      mul_le_mul_of_nonneg_left hM_ge_cube (by norm_num)
    have h3 : (4 * (116 / 100 : ℝ) * (24 * u)) * u ^ 2 =
        (4 * (116 / 100 : ℝ) * 144) * (u ^ 3 / 6) := by ring
    linarith only [h1, h2, h3]
  have hu2_ge : (169 : ℝ) ≤ u ^ 2 := by nlinarith only [hu_ge13]
  have hfrac_lt4 : 4 * (116 / 100 : ℝ) * 144 / u ^ 2 < 4 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hu2_ge]
  have hRHS_gt10 : (10 : ℝ) < RStar * Real.log 12 := by
    nlinarith only [RStar_gt, log_twelve_gt]
  linarith only [hfrac_le, hfrac_lt4, hRHS_gt10]

private lemma section4_contradiction_estimates {A : ℤ} {x y p : ℕ}
    (hA : A ≠ 0) (hp : p.Prime) (hp13 : 13 ≤ p) (hx : 1 ≤ x) (hy : 2 ≤ y)
    (heq : (x : ℤ) ^ 2 = (y : ℤ) ^ p + A)
    (hH : (2144 / 100 : ℝ) * Real.log (A.natAbs : ℝ) + 160 ≤ (p : ℝ) * Real.log (y : ℝ)) :
    let g := Nat.gcd (y ^ p) A.natAbs
    let D := y ^ p / g
    let U := A.natAbs / g
    let N := x ^ 2 / g
    let H := (p : ℝ) * Real.log (y : ℝ)
    let M := ((D : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 12)
    4 < M ∧
    Real.log (D : ℝ) = H - Real.log (g : ℝ) ∧
    H - Real.log (g : ℝ) - 1 / (10 : ℝ) ^ 10 ≤ Real.log (N : ℝ) ∧
    Real.log (N : ℝ) ≤ H - Real.log (g : ℝ) + 1 / (10 : ℝ) ^ 10 ∧
    Real.log (1 + ((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 6)) ≤ 1 / (10 : ℝ) ^ 10 ∧
    RStar / 2 < activeWeightW N / 2 - sStar * (splitHeightHsp D U + Real.log 2 / 2) ∧
    4 * sStar * activeWeightW N / M < RStar * Real.log 12 := by
  intro g D U N H M
  obtain ⟨hg_pos, hD_pos, hU_pos, hN_pos, hDg, hUg, _hNg, hNU_D, _hDU, _hND, _hNU⟩ :=
    section4_basic_setup hA hx hy heq
  obtain ⟨_, _, _, hsimple_dvd, _, _, _⟩ := lemma_4_2_and_4_25 hA hp hp13 hx hy heq
  have hgR_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have hDR_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hUR_pos : (0 : ℝ) < (U : ℝ) := by positivity
  have hlogA_nn : 0 ≤ Real.log (A.natAbs : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Int.natAbs_pos.mpr hA))
  have hlogg_nn : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by exact_mod_cast hg_pos)
  have hlogg_le_A : Real.log (g : ℝ) ≤ Real.log (A.natAbs : ℝ) := by
    apply Real.log_le_log hgR_pos
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hA) (Nat.gcd_dvd_right _ _)
  have hlogyp : Real.log ((y ^ p : ℕ) : ℝ) = H := by
    rw [Nat.cast_pow, Real.log_pow]
  have hlogD : Real.log (D : ℝ) = H - Real.log (g : ℝ) := by
    have hmul : (D : ℝ) * (g : ℝ) = ((y ^ p : ℕ) : ℝ) := by exact_mod_cast hDg
    have h1 := congrArg Real.log hmul
    rw [Real.log_mul (ne_of_gt hDR_pos) (ne_of_gt hgR_pos), hlogyp] at h1
    linarith only [h1]
  have hlogU : Real.log (U : ℝ) = Real.log (A.natAbs : ℝ) - Real.log (g : ℝ) := by
    have hmul : (U : ℝ) * (g : ℝ) = (A.natAbs : ℝ) := by exact_mod_cast hUg
    have h1 := congrArg Real.log hmul
    rw [Real.log_mul (ne_of_gt hUR_pos) (ne_of_gt hgR_pos)] at h1
    linarith only [h1]
  change (2144 / 100 : ℝ) * Real.log (A.natAbs : ℝ) + 160 ≤ H at hH
  set t : ℝ := H - Real.log (A.natAbs : ℝ) with ht_def
  have ht_ge : (160 : ℝ) ≤ t := by linarith only [hH, hlogA_nn, ht_def]
  have hlogg_le_t : Real.log (g : ℝ) ≤ t / 20 := by
    linarith only [hH, hlogA_nn, hlogg_le_A, ht_def]
  have hH_le_t : H ≤ (21 / 20 : ℝ) * t := by
    linarith only [hH, hlogA_nn, ht_def]
  have hDU_ratio : (D : ℝ) / (U : ℝ) = Real.exp t := by
    rw [← Real.exp_log (div_pos hDR_pos hUR_pos),
      Real.log_div (ne_of_gt hDR_pos) (ne_of_gt hUR_pos), hlogD, hlogU]
    congr 1; linarith only [ht_def]
  have hUD_ratio : (U : ℝ) / (D : ℝ) = Real.exp (-t) := by
    rw [Real.exp_neg, ← hDU_ratio, inv_div]
  have hM_eq : M = Real.exp (t / 12) := by
    change ((D : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 12) = Real.exp (t / 12)
    rw [hDU_ratio, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp]
    congr 1; ring
  have hUD_rpow : ((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 6) = Real.exp (-(t / 6)) := by
    rw [hUD_ratio, Real.rpow_def_of_pos (Real.exp_pos (-t)), Real.log_exp]
    congr 1; ring
  obtain ⟨hexp13, hexp26_big⟩ := exp_bounds_13_26
  have hM_gt4 : 4 < M := by
    rw [hM_eq]
    have h1 : Real.exp 13 ≤ Real.exp (t / 12) := Real.exp_le_exp.mpr (by linarith only [ht_ge])
    linarith only [hexp13, h1]
  have hUD6_le : ((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 6) ≤ 1 / (10 : ℝ) ^ 10 := by
    rw [hUD_rpow, Real.exp_neg, one_div]
    have h1 : Real.exp 26 ≤ Real.exp (t / 6) := Real.exp_le_exp.mpr (by linarith only [ht_ge])
    exact inv_anti₀ (by positivity) (by linarith only [hexp26_big, h1])
  have hlog_M2 : Real.log (1 + ((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 6)) ≤ 1 / (10 : ℝ) ^ 10 := by
    have hpos : (0 : ℝ) < 1 + ((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 6) := by positivity
    linarith only [Real.log_le_sub_one_of_pos hpos, hUD6_le]
  have hUD_small : (U : ℝ) / (D : ℝ) ≤ 1 / (2 * (10 : ℝ) ^ 10) := by
    rw [hUD_ratio, Real.exp_neg, one_div]
    have h1 : Real.exp 26 ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith only [ht_ge])
    exact inv_anti₀ (by positivity) (by linarith only [hexp26_big, h1])
  have hlogN_bounds :
      H - Real.log (g : ℝ) - 1 / (10 : ℝ) ^ 10 ≤ Real.log (N : ℝ) ∧
      Real.log (N : ℝ) ≤ H - Real.log (g : ℝ) + 1 / (10 : ℝ) ^ 10 := by
    rw [← hlogD]
    have hu_pos : (0 : ℝ) < (U : ℝ) / (D : ℝ) := div_pos hUR_pos hDR_pos
    rcases hNU_D with h | h
    · have hNR : (N : ℝ) = (D : ℝ) * (1 + (U : ℝ) / (D : ℝ)) := by
        have h1 : (N : ℝ) = (D : ℝ) + (U : ℝ) := by exact_mod_cast h
        rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt hDR_pos), h1]
      have h1pos : (0 : ℝ) < 1 + (U : ℝ) / (D : ℝ) := by linarith only [hu_pos]
      have hlog : Real.log (N : ℝ) = Real.log (D : ℝ) + Real.log (1 + (U : ℝ) / (D : ℝ)) := by
        rw [hNR, Real.log_mul (ne_of_gt hDR_pos) (ne_of_gt h1pos)]
      have hlo : 0 ≤ Real.log (1 + (U : ℝ) / (D : ℝ)) := Real.log_nonneg (by linarith only [hu_pos])
      have hhi : Real.log (1 + (U : ℝ) / (D : ℝ)) ≤ (U : ℝ) / (D : ℝ) := by
        linarith only [Real.log_le_sub_one_of_pos h1pos]
      constructor <;> linarith only [hlog, hlo, hhi, hUD_small]
    · have hNR : (N : ℝ) = (D : ℝ) * (1 - (U : ℝ) / (D : ℝ)) := by
        have h1 : (N : ℝ) + (U : ℝ) = (D : ℝ) := by exact_mod_cast h
        rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hDR_pos)]
        linarith only [h1]
      have h1pos : (0 : ℝ) < 1 - (U : ℝ) / (D : ℝ) := by linarith only [hUD_small]
      have hlog : Real.log (N : ℝ) = Real.log (D : ℝ) + Real.log (1 - (U : ℝ) / (D : ℝ)) := by
        rw [hNR, Real.log_mul (ne_of_gt hDR_pos) (ne_of_gt h1pos)]
      have hhi : Real.log (1 - (U : ℝ) / (D : ℝ)) ≤ 0 :=
        Real.log_nonpos (le_of_lt h1pos) (by linarith only [hu_pos])
      have hlo : -(1 / (10 : ℝ) ^ 10) ≤ Real.log (1 - (U : ℝ) / (D : ℝ)) := by
        have hinv : -Real.log (1 - (U : ℝ) / (D : ℝ)) = Real.log ((1 - (U : ℝ) / (D : ℝ))⁻¹) :=
          (Real.log_inv _).symm
        have hbound : Real.log ((1 - (U : ℝ) / (D : ℝ))⁻¹) ≤ (1 - (U : ℝ) / (D : ℝ))⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr h1pos)
        have hinv_le : (1 - (U : ℝ) / (D : ℝ))⁻¹ - 1 ≤ 2 * ((U : ℝ) / (D : ℝ)) := by
          rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1pos]
          nlinarith only [hu_pos, hUD_small]
        linarith only [hinv, hbound, hinv_le, hUD_small]
      constructor <;> linarith only [hlog, hhi, hlo]
  have hsimple_pos : 0 < simplePrimesGt3 N := by
    unfold simplePrimesGt3
    exact Finset.prod_pos fun ℓ hℓ => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).pos
  have hlogP_le_g : Real.log (simplePrimesGt3 N : ℝ) ≤ Real.log (g : ℝ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.le_of_dvd hg_pos hsimple_dvd
  have hlogP_nn : 0 ≤ Real.log (simplePrimesGt3 N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hsimple_pos)
  have hd2_le4 : (delta2Loss (padicValNat 2 N) : ℝ) ≤ 4 := by
    unfold delta2Loss; split_ifs with h
    · exact_mod_cast h
    · norm_num
  have hd3_le2 : (delta3Loss (padicValNat 3 N) : ℝ) ≤ 2 := by
    unfold delta3Loss; split_ifs with h
    · exact_mod_cast h
    · norm_num
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith only [log_two_gt]
  have hlog3_pos : (0 : ℝ) < Real.log 3 := by linarith only [log_three_gt]
  have hW_ge : H - 2 * Real.log (g : ℝ) - 4 * Real.log 2 - 2 * Real.log 3 - 1 / (10 : ℝ) ^ 10 ≤
      activeWeightW N := by
    unfold activeWeightW
    nlinarith only [hlogN_bounds.1, hlogP_le_g, hd2_le4, hd3_le2, hlog2_pos, hlog3_pos]
  have hW_le : activeWeightW N ≤ Real.log (N : ℝ) := by
    unfold activeWeightW
    have hd2_nn : (0 : ℝ) ≤ (delta2Loss (padicValNat 2 N) : ℝ) := by positivity
    have hd3_nn : (0 : ℝ) ≤ (delta3Loss (padicValNat 3 N) : ℝ) := by positivity
    nlinarith only [hlogP_nn, hd2_nn, hd3_nn, hlog2_pos, hlog3_pos]
  have hhsp_le : splitHeightHsp D U ≤ (H - Real.log (g : ℝ)) / 12 + 1 / (2 * (10 : ℝ) ^ 10) := by
    unfold splitHeightHsp
    rw [hlogD]
    linarith only [hlog_M2]
  have hstab := stability_algebra ht_ge hlogg_le_t
    (by linarith only [hlogg_le_A, ht_def]) hW_ge hhsp_le
  have habsorb := absorb_algebra (W := activeWeightW N) ht_ge hM_eq
    (by linarith only [hW_le, hlogN_bounds.2, hH_le_t, hlogg_nn, ht_ge])
  exact ⟨hM_gt4, hlogD, hlogN_bounds.1, hlogN_bounds.2, hlog_M2, hstab, habsorb⟩

/-- Target 05 (UNCONDITIONAL; Section 4.1-4.4 paper-internal twelfth-root lemmas). -/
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
  refine ⟨?_, ⟨QStar_eq, QStar_sub_one_sixth_gt⟩, active_ratios.1, active_ratios.2.1,
    active_ratios.2.2⟩
  intro A x y p hA hp hp13 hx hy heq
  obtain ⟨hDU, hND, hNU, hsimple, hpt, hgcd, h425⟩ := lemma_4_2_and_4_25 hA hp hp13 hx hy heq
  refine ⟨hDU, hND, hNU, hsimple, hpt, hgcd, h425, fun hH => ?_⟩
  obtain ⟨_, _, _, _, _, hstab, habsorb⟩ :=
    section4_contradiction_estimates hA hp hp13 hx hy heq hH
  exact ⟨hstab, habsorb⟩

/-! ## 4. Proof of Target `t06` (Theorem 1.4 / Theorem 4.1) -/

private lemma primeFactors_six_mul {k : ℕ} (hk : k ≠ 0) :
    (6 * k).primeFactors = insert 2 (insert 3 (k.primeFactors.filter (fun ℓ => 3 < ℓ))) := by
  ext ℓ
  simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_filter, ne_eq,
    mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  constructor
  · rintro ⟨hpr, hdvd, _⟩
    by_cases h2 : ℓ = 2
    · exact Or.inl h2
    · by_cases h3 : ℓ = 3
      · exact Or.inr (Or.inl h3)
      · right; right
        have hgt3 : 3 < ℓ := by
          have := hpr.two_le
          omega
        have hcop : Nat.Coprime ℓ 6 := by
          rw [show (6 : ℕ) = 2 * 3 by norm_num]
          exact Nat.Coprime.mul_right ((Nat.coprime_primes hpr Nat.prime_two).mpr h2)
            ((Nat.coprime_primes hpr Nat.prime_three).mpr h3)
        exact ⟨⟨hpr, hcop.dvd_of_dvd_mul_left hdvd, hk⟩, hgt3⟩
  · rintro (rfl | rfl | ⟨⟨hpr, hdvd, _⟩, _⟩)
    · exact ⟨Nat.prime_two, dvd_mul_of_dvd_left (by decide) k, hk⟩
    · exact ⟨Nat.prime_three, dvd_mul_of_dvd_left (by decide) k, hk⟩
    · exact ⟨hpr, dvd_mul_of_dvd_right hdvd 6, hk⟩

private lemma L2_bound {D U N : ℕ} (hND : Nat.Coprime N D) (hNU : Nat.Coprime N U) :
    (QStar * (delta2Loss (padicValNat 2 N) : ℝ) + inactiveDefect D U N 2) * Real.log 2 <
      1966962 / 1000000 := by
  have hQ_gt := QStar_gt
  have hQ_lt := QStar_lt
  have hl2_pos : (0 : ℝ) < Real.log 2 := by linarith [log_two_gt]
  have hl2_lt := log_two_lt
  have hcoeff : QStar * (delta2Loss (padicValNat 2 N) : ℝ) + inactiveDefect D U N 2 ≤
      4 * QStar + 2 := by
    by_cases hm5 : 5 ≤ padicValNat 2 N
    · have hd2 : delta2Loss (padicValNat 2 N) = 2 := by unfold delta2Loss; split_ifs <;> omega
      have hdef : inactiveDefect D U N 2 = 0 := by
        unfold inactiveDefect
        simp only [↓reduceIte, hm5]
      rw [hd2, hdef]
      norm_num
      linarith
    · by_cases hm0 : padicValNat 2 N = 0
      · have hd2 : delta2Loss (padicValNat 2 N) = 0 := by unfold delta2Loss; simp [hm0]
        have hdef : inactiveDefect D U N 2 ≤ 5 / 2 := by
          unfold inactiveDefect
          simp only [↓reduceIte, hm5]
          split_ifs <;> norm_num
        rw [hd2]
        norm_num
        linarith
      · have hm_le4 : padicValNat 2 N ≤ 4 := by omega
        have h2N : 2 ∣ N := by
          by_contra hndvd
          have : padicValNat 2 N = 0 := padicValNat.eq_zero_of_not_dvd hndvd
          omega
        have hnotDU : ¬(2 ∣ D * U) := by
          intro h
          rcases Nat.prime_two.dvd_mul.mp h with hD | hU
          · exact Nat.prime_two.not_dvd_one (hND.gcd_eq_one ▸ Nat.dvd_gcd h2N hD)
          · exact Nat.prime_two.not_dvd_one (hNU.gcd_eq_one ▸ Nat.dvd_gcd h2N hU)
        have hd2 : (delta2Loss (padicValNat 2 N) : ℝ) ≤ 4 := by
          unfold delta2Loss
          simp only [hm_le4, ↓reduceIte]
          exact_mod_cast hm_le4
        have hdef : inactiveDefect D U N 2 = 2 := by
          unfold inactiveDefect
          simp only [↓reduceIte, hm5, hnotDU]
        rw [hdef]
        nlinarith
  have h1 : (QStar * (delta2Loss (padicValNat 2 N) : ℝ) + inactiveDefect D U N 2) * Real.log 2 ≤
      (4 * QStar + 2) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hcoeff (le_of_lt hl2_pos)
  nlinarith

private lemma L3_bound {D U N : ℕ} (hND : Nat.Coprime N D) (hNU : Nat.Coprime N U) :
    (QStar * (delta3Loss (padicValNat 3 N) : ℝ) + inactiveDefect D U N 3) * Real.log 3 <
      1647920 / 1000000 := by
  have hQ_gt := QStar_gt
  have hQ_lt := QStar_lt
  have hl3_pos : (0 : ℝ) < Real.log 3 := by linarith [log_three_gt]
  have hl3_lt := log_three_lt
  have hcoeff : QStar * (delta3Loss (padicValNat 3 N) : ℝ) + inactiveDefect D U N 3 ≤ 3 / 2 := by
    by_cases hm3 : 3 ≤ padicValNat 3 N
    · have hd3 : delta3Loss (padicValNat 3 N) = 1 := by unfold delta3Loss; split_ifs <;> omega
      have hdef : inactiveDefect D U N 3 = 0 := by
        unfold inactiveDefect
        simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hm3]
      rw [hd3, hdef]
      norm_num
      linarith
    · by_cases hm0 : padicValNat 3 N = 0
      · have hd3 : delta3Loss (padicValNat 3 N) = 0 := by unfold delta3Loss; simp [hm0]
        have hdef : inactiveDefect D U N 3 ≤ 3 / 2 := by
          unfold inactiveDefect
          simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hm3]
          split_ifs <;> norm_num
        rw [hd3]
        norm_num
        linarith
      · have hm_le2 : padicValNat 3 N ≤ 2 := by omega
        have h3N : 3 ∣ N := by
          by_contra hndvd
          have : padicValNat 3 N = 0 := padicValNat.eq_zero_of_not_dvd hndvd
          omega
        have hnotDU : ¬(3 ∣ D * U) := by
          intro h
          rcases Nat.prime_three.dvd_mul.mp h with hD | hU
          · exact Nat.prime_three.not_dvd_one (hND.gcd_eq_one ▸ Nat.dvd_gcd h3N hD)
          · exact Nat.prime_three.not_dvd_one (hNU.gcd_eq_one ▸ Nat.dvd_gcd h3N hU)
        have hd3 : (delta3Loss (padicValNat 3 N) : ℝ) ≤ 2 := by
          unfold delta3Loss
          simp only [hm_le2, ↓reduceIte]
          exact_mod_cast hm_le2
        have hdef : inactiveDefect D U N 3 = 1 := by
          unfold inactiveDefect
          simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hm3, hnotDU]
        rw [hdef]
        nlinarith
  have h1 : (QStar * (delta3Loss (padicValNat 3 N) : ℝ) + inactiveDefect D U N 3) * Real.log 3 ≤
      (3 / 2 : ℝ) * Real.log 3 :=
    mul_le_mul_of_nonneg_right hcoeff (le_of_lt hl3_pos)
  nlinarith

/-- Target 06 (`PROVED GIVEN EMWTwelfthRootInequality`; Theorem 1.4 / Theorem 4.1). -/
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
  intro hemw A x y p hA hp hp13 hx hy heq
  -- Part 1: H = p log y < 21.44 log |A| + 160
  have hH_lt : (p : ℝ) * Real.log (y : ℝ) < (2144 / 100 : ℝ) * Real.log (A.natAbs : ℝ) + 160 := by
    by_contra hge
    push Not at hge
    set g := Nat.gcd (y ^ p) A.natAbs
    set D := y ^ p / g
    set U := A.natAbs / g
    set N := x ^ 2 / g
    set W := activeWeightW N
    set hsp := splitHeightHsp D U
    set M := ((D : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 12)
    obtain ⟨_hg_pos, hD_pos, hU_pos, _hN_pos, _hDg, _hUg, _hNg, _hNU_D, _hDU, hND, hNU⟩ :=
      section4_basic_setup hA hx hy heq
    obtain ⟨_, _, _, _, _, _, h425⟩ := lemma_4_2_and_4_25 hA hp hp13 hx hy heq
    obtain ⟨hM_gt4, hlogD, hlogN_lo, _hlogN_hi, hlog_M2, hstab, habsorb⟩ :=
      section4_contradiction_estimates hA hp hp13 hx hy heq hge
    obtain ⟨d, eps, hd1, hd12, hd_ge2, hd_eq1, hineq⟩ :=
      hemw A x y p hA hp hp13 hx hy heq hM_gt4 hstab
    have hR_pos := RStar_pos
    have hW_pos : 0 < W := by
      have hhsp_pos : 0 ≤ hsp := by
        unfold hsp splitHeightHsp
        have h1 : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD_pos)
        have hUD_nn : (0 : ℝ) ≤ ((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 6) := by positivity
        have h2 : 0 ≤ Real.log (1 + ((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 6)) :=
          Real.log_nonneg (by linarith)
        linarith
      have hl2_pos : 0 < Real.log 2 := by linarith [log_two_gt]
      have hs_pos := sStar_pos
      nlinarith
    have hframe : RStar * Real.log ((12 * d : ℕ) : ℝ) + 2 * eps * sStar * W ≤
        RStar * Real.log 144 := by
      by_cases hd2 : 2 ≤ d
      · rw [hd_ge2 hd2]
        simp only [mul_zero, zero_mul, add_zero]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hR_pos)
        apply Real.log_le_log (by positivity)
        have : 12 * d ≤ 144 := by omega
        exact_mod_cast this
      · have hd1' : d = 1 := by omega
        subst hd1'
        obtain ⟨heps0, heps_le⟩ := hd_eq1 rfl
        have h144 : Real.log (144 : ℝ) = Real.log 12 + Real.log 12 := by
          have : (144 : ℝ) = 12 * 12 := by norm_num
          rw [this, Real.log_mul (by norm_num) (by norm_num)]
        have h12cast : ((12 * 1 : ℕ) : ℝ) = (12 : ℝ) := by norm_num
        rw [h12cast, h144, mul_add]
        have h2eps : 2 * eps * sStar * W ≤ 4 * sStar * W / M := by
          have h1 : 2 * eps * (sStar * W) ≤ 2 * (2 / M) * (sStar * W) := by
            have hsw : 0 ≤ sStar * W := mul_nonneg (le_of_lt sStar_pos) (le_of_lt hW_pos)
            nlinarith
          have h2 : 2 * (2 / M) * (sStar * W) = 4 * sStar * W / M := by ring
          linarith
        linarith
    have hdiv :
        QStar * W - ∑ ℓ ∈ (6 * D * U).primeFactors, inactiveDefect D U N ℓ * Real.log (ℓ : ℝ) ≤
        2 * hsp + Real.log 144 + BStar + 4 * ThetaStar := by
      have hcomb :
          RStar * (QStar * W -
            ∑ ℓ ∈ (6 * D * U).primeFactors, inactiveDefect D U N ℓ * Real.log (ℓ : ℝ)) ≤
          RStar * (2 * hsp + Real.log 144 + BStar + 4 * ThetaStar) := by
        linarith
      exact le_of_mul_le_mul_left hcomb hR_pos
    have hDU_ne : D * U ≠ 0 := mul_ne_zero (ne_of_gt hD_pos) (ne_of_gt hU_pos)
    have hsum_split :
        ∑ ℓ ∈ (6 * D * U).primeFactors, inactiveDefect D U N ℓ * Real.log (ℓ : ℝ) =
        inactiveDefect D U N 2 * Real.log 2 +
        inactiveDefect D U N 3 * Real.log 3 +
        ∑ ℓ ∈ (D * U).primeFactors.filter (fun ℓ => 3 < ℓ),
          inactiveDefect D U N ℓ * Real.log (ℓ : ℝ) := by
      rw [show 6 * D * U = 6 * (D * U) by ring, primeFactors_six_mul hDU_ne]
      have h2not : (2 : ℕ) ∉ insert 3 ((D * U).primeFactors.filter (fun ℓ => 3 < ℓ)) := by
        simp
      have h3not : (3 : ℕ) ∉ (D * U).primeFactors.filter (fun ℓ => 3 < ℓ) := by
        simp
      rw [Finset.sum_insert h2not, Finset.sum_insert h3not]
      norm_num
      ring
    have h2hsp : 2 * hsp = ((p : ℝ) * Real.log (y : ℝ) - Real.log (g : ℝ)) / 6 +
        Real.log (1 + ((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 6)) := by
      unfold hsp splitHeightHsp
      rw [hlogD]
      ring
    have hW_unfold : W = Real.log (N : ℝ) - Real.log (simplePrimesGt3 N : ℝ) -
        (delta2Loss (padicValNat 2 N) : ℝ) * Real.log 2 -
        (delta3Loss (padicValNat 3 N) : ℝ) * Real.log 3 := rfl
    have hL2 := L2_bound hND hNU
    have hL3 := L3_bound hND hNU
    have h144 := log_144_lt
    have hB := BStar_lt
    have hTheta : ThetaStar = -(9752 / 10000) := rfl
    have hQ_pos : 0 < QStar := by linarith [QStar_gt]
    have hQ_lt := QStar_lt
    have hQ_sub := QStar_sub_one_sixth_gt
    have hlogA_nn : 0 ≤ Real.log (A.natAbs : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Int.natAbs_pos.mpr hA))
    have hmain_upper :
        (QStar - 1 / 6) * ((p : ℝ) * Real.log (y : ℝ)) <
        (11 / 12 : ℝ) * Real.log (A.natAbs : ℝ) + 682981 / 100000 := by
      rw [hsum_split, h2hsp, hW_unfold] at hdiv
      have hQlogN :
          QStar * ((p : ℝ) * Real.log (y : ℝ) - Real.log (g : ℝ) - 1 / (10 : ℝ) ^ 10) ≤
          QStar * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_left hlogN_lo (le_of_lt hQ_pos)
      have hQeps : QStar * (1 / (10 : ℝ) ^ 10) < 1 / (10 : ℝ) ^ 10 := by linarith
      linarith
    have hmain_lower :
        (11 / 12 : ℝ) * Real.log (A.natAbs : ℝ) + 682981 / 100000 <
        (QStar - 1 / 6) * ((p : ℝ) * Real.log (y : ℝ)) := by
      have h1 : (QStar - 1 / 6) * ((2144 / 100 : ℝ) * Real.log (A.natAbs : ℝ) + 160) ≤
          (QStar - 1 / 6) * ((p : ℝ) * Real.log (y : ℝ)) :=
        mul_le_mul_of_nonneg_left hge (by linarith)
      nlinarith
    linarith
  -- Part 2: y^p < exp(160) * |A|^{21.44}
  have hyp_lt : ((y ^ p : ℕ) : ℝ) < Real.exp 160 * (A.natAbs : ℝ) ^ (2144 / 100 : ℝ) := by
    have hexp_lt := Real.exp_lt_exp.mpr hH_lt
    have hlhs : Real.exp ((p : ℝ) * Real.log (y : ℝ)) = ((y ^ p : ℕ) : ℝ) := by
      rw [← Real.log_pow, ← Nat.cast_pow, Real.exp_log (by positivity)]
    have hA_pos : (0 : ℝ) < (A.natAbs : ℝ) := by
      have : 0 < A.natAbs := Int.natAbs_pos.mpr hA
      positivity
    have hrhs : Real.exp ((2144 / 100 : ℝ) * Real.log (A.natAbs : ℝ) + 160) =
        Real.exp 160 * (A.natAbs : ℝ) ^ (2144 / 100 : ℝ) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hA_pos]
      ring_nf
    linarith
  -- Part 3: |A| ≤ 100, p ≥ 17
  refine ⟨hH_lt, hyp_lt, fun hA100 hp17 => ?_⟩
  have hA_pos : (0 : ℝ) < (A.natAbs : ℝ) := by
    have : 0 < A.natAbs := Int.natAbs_pos.mpr hA
    positivity
  have hlogA_le : Real.log (A.natAbs : ℝ) ≤ Real.log 100 :=
    Real.log_le_log hA_pos (by exact_mod_cast hA100)
  have h258 : (p : ℝ) * Real.log (y : ℝ) < 25874 / 100 := by
    linarith [hH_lt, hlogA_le, log_100_lt]
  have h300 : (p : ℝ) * Real.log (y : ℝ) < 300 := by linarith
  have hlogy_ge : Real.log 2 ≤ Real.log (y : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hy)
  have hp_le_373 : p ≤ 373 := by
    have h1 : (p : ℝ) * (693147 / 1000000 : ℝ) < (p : ℝ) * Real.log (y : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      exact mul_lt_mul_of_pos_left (lt_of_lt_of_le log_two_gt hlogy_ge) hp_pos
    have hpR : (p : ℝ) < 374 := by linarith only [h1, h258]
    have hpNat : p < 374 := by exact_mod_cast hpR
    omega
  have hp_le_431 : p ≤ 431 := by omega
  have hyp_lt_374 : y ^ p < 2 ^ 374 := by
    have hlog_yp : Real.log ((y : ℝ) ^ p) < Real.log ((2 : ℝ) ^ 374) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      linarith only [h258, log_two_gt]
    have hR : (y : ℝ) ^ p < (2 : ℝ) ^ 374 :=
      (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_yp
    have hR' : ((y ^ p : ℕ) : ℝ) < ((2 ^ 374 : ℕ) : ℝ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hR
    exact Nat.cast_lt.mp hR'
  have h374_le_433 : (374 : ℕ) ≤ 433 := by decide
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ 2 ^ b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih =>
      rw [Nat.pow_succ]
      exact le_trans ih (Nat.le_mul_of_pos_right _ (by decide))
  have hyp_lt_433 : y ^ p < 2 ^ 433 :=
    lt_of_lt_of_le hyp_lt_374 (hpow_mono h374_le_433)
  exact ⟨h258, h300, hp_le_373, hp_le_431, hyp_lt_374, hyp_lt_433⟩

end PillaiLebesgueNagell
