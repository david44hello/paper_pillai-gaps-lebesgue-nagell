-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PillaiLebesgueNagell.Definitions
public import PillaiLebesgueNagell.LogBounds
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace PillaiLebesgueNagell

open scoped BigOperators

/-!
# Section 3: Dihedral Structural Divisibility, Order-Five Gain, and Theorem 1.3

This module proves:
- `t03_dihedral_structural_divisibility_and_order5_gain` (UNCONDITIONAL, §§3.1, 3.2, 3.5);
- `t04_theorem_1_3_dihedral_height_bound` (`PROVED GIVEN DihedralLocalComparison`, Theorem 1.3).
-/

/-! ## Shared Valuation & Logarithm Utilities -/

lemma padicValNat_pow_eq {ℓ a k : ℕ} (hℓ : ℓ.Prime) :
    padicValNat ℓ (a ^ k) = k * padicValNat ℓ a := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [← Nat.factorization_def (a ^ k) hℓ, ← Nat.factorization_def a hℓ, Nat.factorization_pow]
  simp

lemma padicValNat_gcd_eq_min {ℓ a b : ℕ} (hℓ : ℓ.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat ℓ (Nat.gcd a b) = min (padicValNat ℓ a) (padicValNat ℓ b) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [← Nat.factorization_def (Nat.gcd a b) hℓ, ← Nat.factorization_def a hℓ,
    ← Nat.factorization_def b hℓ, Nat.factorization_gcd ha hb]
  simp

lemma padicValNat_gcd_pow_ge_three {x y p q ℓ : ℕ}
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hp5 : 5 ≤ p) (hq3 : 3 ≤ q)
    (hℓ : ℓ.Prime) (hdvd : ℓ ∣ Nat.gcd (x ^ p) (y ^ q)) :
    3 ≤ padicValNat ℓ (Nat.gcd (x ^ p) (y ^ q)) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hxp0 : x ^ p ≠ 0 := pow_ne_zero p hx0
  have hyq0 : y ^ q ≠ 0 := pow_ne_zero q hy0
  have hℓx : ℓ ∣ x := hℓ.dvd_of_dvd_pow (Nat.dvd_trans hdvd (Nat.gcd_dvd_left _ _))
  have hℓy : ℓ ∣ y := hℓ.dvd_of_dvd_pow (Nat.dvd_trans hdvd (Nat.gcd_dvd_right _ _))
  have hvx : 1 ≤ padicValNat ℓ x := one_le_padicValNat_of_dvd hx0 hℓx
  have hvy : 1 ≤ padicValNat ℓ y := one_le_padicValNat_of_dvd hy0 hℓy
  rw [padicValNat_gcd_eq_min hℓ hxp0 hyq0, padicValNat_pow_eq hℓ, padicValNat_pow_eq hℓ]
  exact le_min (by nlinarith) (by nlinarith)

lemma prod_primeFactors_pow_padicValNat {n : ℕ} (hn : n ≠ 0) :
    (∏ ℓ ∈ n.primeFactors, ℓ ^ padicValNat ℓ n) = n := by
  have hfac : n.factorization.prod (· ^ ·) = n := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  conv_rhs => rw [← hfac]
  refine Finset.prod_congr rfl ?_
  intro ℓ hℓ
  have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
  have : Fact ℓ.Prime := ⟨hℓp⟩
  rw [Nat.factorization_def n hℓp]

lemma log_nat_eq_sum_padicValNat {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) = ∑ ℓ ∈ n.primeFactors, (padicValNat ℓ n : ℝ) * Real.log (ℓ : ℝ) := by
  have hcast : (n : ℝ) = ∏ ℓ ∈ n.primeFactors, ((ℓ : ℝ) ^ (padicValNat ℓ n)) := by
    conv_lhs => rw [← prod_primeFactors_pow_padicValNat hn]
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl ?_
    intro ℓ _
    rw [Nat.cast_pow]
  rw [hcast, Real.log_prod]
  · refine Finset.sum_congr rfl ?_
    intro ℓ _
    rw [Real.log_pow]
  · intro ℓ hℓ
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).pos
    exact pow_ne_zero _ (ne_of_gt hℓpos)

lemma log_nat_eq_sum_padicValNat_of_subset {n : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (hSprime : ∀ ℓ ∈ S, ℓ.Prime) (hsub : n.primeFactors ⊆ S) :
    Real.log (n : ℝ) = ∑ ℓ ∈ S, (padicValNat ℓ n : ℝ) * Real.log (ℓ : ℝ) := by
  rw [log_nat_eq_sum_padicValNat hn]
  refine Finset.sum_subset hsub ?_
  intro ℓ hℓS hnot
  have hℓp : ℓ.Prime := hSprime ℓ hℓS
  have hndvd : ¬(ℓ ∣ n) := by
    intro hd
    exact hnot (Nat.mem_primeFactors.mpr ⟨hℓp, hd, hn⟩)
  rw [padicValNat.eq_zero_of_not_dvd hndvd]
  simp

lemma gcd_pow_dvd_natAbs_sub (x y p q : ℕ) :
    Nat.gcd (x ^ p) (y ^ q) ∣ Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)) := by
  have h1 : (Nat.gcd (x ^ p) (y ^ q) : ℤ) ∣ (x ^ p : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_left (x ^ p) (y ^ q)
  have h2 : (Nat.gcd (x ^ p) (y ^ q) : ℤ) ∣ (y ^ q : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_right (x ^ p) (y ^ q)
  have hsub : (Nat.gcd (x ^ p) (y ^ q) : ℤ) ∣ (x ^ p : ℤ) - (y ^ q : ℤ) := dvd_sub h1 h2
  exact Int.natCast_dvd.mp hsub

lemma prime_gt3_not_dvd_six {ℓ : ℕ} (hℓ : ℓ.Prime) (hgt : 3 < ℓ) : ¬(ℓ ∣ 6) := by
  intro hd
  have hle : ℓ ≤ 6 := Nat.le_of_dvd (by norm_num) hd
  have h456 : ℓ = 4 ∨ ℓ = 5 ∨ ℓ = 6 := by omega
  rcases h456 with rfl | rfl | rfl
  · exact absurd hℓ (by decide)
  · norm_num at hd
  · exact absurd hℓ (by decide)

/-! ## Section 3.1: Structural Divisibility and Cubic Root Bound -/

lemma structural_divisibility_small_gap {x y p q : ℕ}
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hq3 : 3 ≤ q)
    (hA1 : 1 ≤ Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)))
    (hA14 : Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)) ≤ 14)
    (hgcd : 1 < Nat.gcd x y) :
    q = 3 ∧
    padicValNat 2 y = 1 ∧
    Nat.gcd (x ^ p) (y ^ q) = 8 ∧
    Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)) = 8 ∧
    padicValNat 2 (x ^ p / 8) = p * padicValNat 2 x - 3 ∧
    2 ≤ padicValNat 2 (x ^ p / 8) ∧
    padicValNat 2 (x ^ p / 8) ≠ 3 ∧
    (7 ≤ p → 4 ≤ padicValNat 2 (x ^ p / 8)) := by
  set A := Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ))
  set g := Nat.gcd (x ^ p) (y ^ q)
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hxp0 : x ^ p ≠ 0 := pow_ne_zero p hx0
  have hyq0 : y ^ q ≠ 0 := pow_ne_zero q hy0
  have hg_dvd_A : g ∣ A := gcd_pow_dvd_natAbs_sub x y p q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hxp0)
  have hg_le_14 : g ≤ 14 := le_trans (Nat.le_of_dvd (by omega) hg_dvd_A) hA14
  have hprime_eq_two : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ g → ℓ = 2 := by
    intro ℓ hℓ hℓg
    have hv3 : 3 ≤ padicValNat ℓ g := padicValNat_gcd_pow_ge_three hx hy hp5 hq3 hℓ hℓg
    have hpow : ℓ ^ 3 ∣ g := by
      have : Fact ℓ.Prime := ⟨hℓ⟩
      exact Nat.dvd_trans (Nat.pow_dvd_pow ℓ hv3) pow_padicValNat_dvd
    have hle : ℓ ^ 3 ≤ 14 := le_trans (Nat.le_of_dvd hg_pos hpow) hg_le_14
    have hℓ2 : 2 ≤ ℓ := hℓ.two_le
    by_contra hne
    have hℓ3 : 3 ≤ ℓ := by omega
    have h27 : 27 ≤ ℓ ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ ℓ ^ 3 := Nat.pow_le_pow_left hℓ3 3
    omega
  obtain ⟨ℓ0, hℓ0p, hℓ0d⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd x y ≠ 1)
  have hℓ0x : ℓ0 ∣ x := Nat.dvd_trans hℓ0d (Nat.gcd_dvd_left x y)
  have hℓ0y : ℓ0 ∣ y := Nat.dvd_trans hℓ0d (Nat.gcd_dvd_right x y)
  have hℓ0g : ℓ0 ∣ g := Nat.dvd_gcd (dvd_pow hℓ0x hp.ne_zero) (dvd_pow hℓ0y hq.ne_zero)
  have hℓ0_eq : ℓ0 = 2 := hprime_eq_two ℓ0 hℓ0p hℓ0g
  subst hℓ0_eq
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv2g_ge3 : 3 ≤ padicValNat 2 g :=
    padicValNat_gcd_pow_ge_three hx hy hp5 hq3 Nat.prime_two hℓ0g
  have hv2g_lt4 : padicValNat 2 g < 4 := by
    by_contra hge
    have hge4 : 4 ≤ padicValNat 2 g := by omega
    have h16 : 2 ^ 4 ∣ g := Nat.dvd_trans (Nat.pow_dvd_pow 2 hge4) pow_padicValNat_dvd
    have : 16 ≤ g := Nat.le_of_dvd hg_pos h16
    omega
  have hv2g : padicValNat 2 g = 3 := by omega
  have hpf_g : g.primeFactors = {2} := by
    ext ℓ
    simp only [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hℓp, hℓd, _⟩
      exact hprime_eq_two ℓ hℓp hℓd
    · rintro rfl
      exact ⟨Nat.prime_two, hℓ0g, Nat.ne_of_gt hg_pos⟩
  have hg_eq : g = 8 := by
    have hfac := prod_primeFactors_pow_padicValNat (Nat.ne_of_gt hg_pos)
    rw [hpf_g, Finset.prod_singleton, hv2g] at hfac
    omega
  have hA_eq : A = 8 := by
    rw [hg_eq] at hg_dvd_A
    obtain ⟨m, hm⟩ := hg_dvd_A
    omega
  have hvx : 1 ≤ padicValNat 2 x := one_le_padicValNat_of_dvd hx0 hℓ0x
  have hvy : 1 ≤ padicValNat 2 y := one_le_padicValNat_of_dvd hy0 hℓ0y
  have hmin : min (p * padicValNat 2 x) (q * padicValNat 2 y) = 3 := by
    have h := padicValNat_gcd_eq_min Nat.prime_two hxp0 hyq0
    rw [padicValNat_pow_eq Nat.prime_two, padicValNat_pow_eq Nat.prime_two] at h
    have hg_val : padicValNat 2 (Nat.gcd (x ^ p) (y ^ q)) = 3 := hv2g
    omega
  have hpx_ge5 : 5 ≤ p * padicValNat 2 x := by nlinarith
  have hqy_eq3 : q * padicValNat 2 y = 3 := by omega
  have hq_eq3 : q = 3 := by nlinarith
  have hvy_eq1 : padicValNat 2 y = 1 := by nlinarith
  have h8_dvd_xp : 8 ∣ x ^ p := by
    rw [← hg_eq]
    exact Nat.gcd_dvd_left (x ^ p) (y ^ q)
  have hdiv_val : padicValNat 2 (x ^ p / 8) = p * padicValNat 2 x - 3 := by
    have hmul : 8 * (x ^ p / 8) = x ^ p := Nat.mul_div_cancel' h8_dvd_xp
    have hne : x ^ p / 8 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact hxp0 hmul.symm
    have hval := padicValNat.mul (p := 2) (by norm_num : (8 : ℕ) ≠ 0) hne
    rw [hmul, padicValNat_pow_eq Nat.prime_two] at hval
    have h8v : padicValNat 2 8 = 3 := by
      have : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [this, padicValNat.prime_pow]
    omega
  have hne3 : padicValNat 2 (x ^ p / 8) ≠ 3 := by
    rw [hdiv_val]
    intro heq
    have h6 : p * padicValNat 2 x = 6 := by omega
    have hd6 : p ∣ 6 := ⟨padicValNat 2 x, h6.symm⟩
    have hle6 : p ≤ 6 := Nat.le_of_dvd (by norm_num) hd6
    have hp_eq : p = 5 ∨ p = 6 := by omega
    rcases hp_eq with rfl | rfl
    · omega
    · exact absurd hp (by decide)
  refine ⟨hq_eq3, hvy_eq1, hg_eq, hA_eq, hdiv_val, by omega, hne3, ?_⟩
  intro hp7
  rw [hdiv_val]
  have hpx7 : 7 ≤ p * padicValNat 2 x := by nlinarith
  omega

lemma dihedral_cubic_root_bound {α Z : ℝ} (hα0 : 0 < α) (hα : α ≤ (2 : ℝ) ^ (-13 : ℤ))
    (hroot : IsDihedralRoot α Z) :
    Z < 1589 / 1000 ∧ Real.log Z / 2 < 232 / 1000 := by
  rcases hroot with ⟨hZpos, hZeq⟩
  have hα_le : α ≤ 1 / 8192 := by
    have h2 : (2 : ℝ) ^ (-13 : ℤ) = 1 / 8192 := by norm_num
    rw [h2] at hα
    exact hα
  have hα23 : α ^ ((2 : ℝ) / 3) < 25 / 10000 := by
    have hpow3 : (α ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = α ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hα0)]
      norm_num
    have hsq : α ^ (2 : ℕ) < (25 / 10000 : ℝ) ^ (3 : ℕ) := by
      have h1 : α ^ (2 : ℕ) ≤ (1 / 8192 : ℝ) ^ (2 : ℕ) := by nlinarith
      have h2 : (1 / 8192 : ℝ) ^ (2 : ℕ) < (25 / 10000 : ℝ) ^ (3 : ℕ) := by norm_num
      linarith
    by_contra hge
    have hge' : (25 / 10000 : ℝ) ≤ α ^ ((2 : ℝ) / 3) := by linarith
    have hcube : (25 / 10000 : ℝ) ^ (3 : ℕ) ≤ (α ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
      gcongr
    linarith
  have hZlt : Z < 1589 / 1000 := by
    by_contra hge
    have hge' : 1589 / 1000 ≤ Z := by linarith
    set u : ℝ := Z - 1589 / 1000
    have hu : 0 ≤ u := by dsimp only [u]; linarith
    have hZ : Z = 1589 / 1000 + u := by dsimp only [u]; ring
    have hpoly : 3 * (25 / 10000 : ℝ) * Z + 4 < Z ^ 3 := by
      rw [hZ]
      have hcu : 0 ≤ u ^ 3 := pow_nonneg hu 3
      have hsq : 0 ≤ u ^ 2 := sq_nonneg u
      have hexp :
          (1589 / 1000 + u) ^ 3 - (3 * (25 / 10000 : ℝ) * (1589 / 1000 + u) + 4) =
            181969 / 1000000000 + (7567263 / 1000000) * u + (4767 / 1000) * u ^ 2 + u ^ 3 := by
        ring
      have hpos_rhs :
          0 < 181969 / 1000000000 + (7567263 / 1000000) * u + (4767 / 1000) * u ^ 2 + u ^ 3 := by
        nlinarith
      linarith
    have hmul : 3 * α ^ ((2 : ℝ) / 3) * Z < 3 * (25 / 10000 : ℝ) * Z := by
      nlinarith
    linarith
  refine ⟨hZlt, ?_⟩
  have hlog : Real.log Z < Real.log (1589 / 1000 : ℝ) := Real.log_lt_log hZpos hZlt
  have h1589 := log_1589_div_1000_lt
  linarith

/-! ## Section 3.2: Order-Five Short-Flag Exact Gain `(3.4)` -/

lemma order5_short_flag_log_pos :
    0 < Real.log (500 / 147 : ℝ) - Real.log 10 / 2 - Real.log (2 / Real.sqrt 3) / 2 := by
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hA : 4 * Real.log (500 / 147 : ℝ) = Real.log ((500 / 147 : ℝ) ^ 4) := by
    rw [Real.log_pow]; norm_num
  have hB : 2 * Real.log (10 : ℝ) = Real.log ((10 : ℝ) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have hC : 2 * Real.log (2 / Real.sqrt 3) = Real.log ((2 / Real.sqrt 3) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have hcomb :
      4 * (Real.log (500 / 147 : ℝ) - Real.log 10 / 2 - Real.log (2 / Real.sqrt 3) / 2) =
        Real.log ((500 / 147 : ℝ) ^ 4) - Real.log ((10 : ℝ) ^ 2) -
          Real.log ((2 / Real.sqrt 3) ^ 2) := by
    rw [← hA, ← hB, ← hC]
    ring
  have hratio :
      ((500 / 147 : ℝ) ^ 4 / (10 : ℝ) ^ 2) / (2 / Real.sqrt 3) ^ 2 =
        (3 * 500 ^ 4 : ℝ) / (400 * 147 ^ 4 : ℝ) := by
    have hsq3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hsqrt3_pos
    field_simp
    rw [hsq3]
    ring
  have h1 : 4 * (Real.log (500 / 147 : ℝ) - Real.log 10 / 2 - Real.log (2 / Real.sqrt 3) / 2) =
      Real.log ((3 * 500 ^ 4 : ℝ) / (400 * 147 ^ 4 : ℝ)) := by
    rw [hcomb, ← Real.log_div (by positivity) (by positivity),
      ← Real.log_div (by positivity) (by positivity), hratio]
  have hpos : 0 < Real.log ((3 * 500 ^ 4 : ℝ) / (400 * 147 ^ 4 : ℝ)) := by
    apply Real.log_pos
    norm_num
  linarith

/-! ## Target 03 (UNCONDITIONAL) -/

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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y p q hx hy hp hq hp5 hq3 hA1 hA14 hgcd
    exact structural_divisibility_small_gap hx hy hp hq hp5 hq3 hA1 hA14 hgcd
  · intro α Z hα0 hα hroot
    exact dihedral_cubic_root_bound hα0 hα hroot
  · refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
    have hlog := order5_short_flag_log_pos
    linarith
  · refine ⟨?_, by norm_num⟩
    intro x y p q ℓ hx hy _ _ hp5 hq3 hℓ hdvd
    exact padicValNat_gcd_pow_ge_three hx hy hp5 hq3 hℓ hdvd

/-! ## Sections 3.4 & 3.5: Assembly of Theorem 1.3 (`t04`) -/

/-- Derivation of eq. (3.3) from `DihedralLocalComparison` when `2^13 * A ≤ M`. -/
lemma dihedral_eq_3_3 {x y p q : ℕ} {row : Fin 3}
    (hcomp : DihedralLocalComparison)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hq3 : 3 ≤ q)
    (hne : x ^ p ≠ y ^ q) (hvalid : DihedralRowValid row p q)
    (hM_big : 2 ^ 13 * Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)) ≤ max (x ^ p) (y ^ q)) :
    let A : ℕ := Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ))
    let M : ℕ := max (x ^ p) (y ^ q)
    let g : ℕ := Nat.gcd (x ^ p) (y ^ q)
    let a : ℕ := A / g
    let B0 : ℕ := x ^ p / g
    ∃ lam : ℕ → ℝ,
      (dihedralRateS row + dihedralRateT row - 1 / 6) * Real.log ((M : ℝ) / (g : ℝ)) <
        252 / 1000 + ∑ ℓ ∈ (6 * a * g).primeFactors, lam ℓ * Real.log (ℓ : ℝ) ∧
      (∀ ℓ ∈ (6 * a * g).primeFactors,
        (ℓ ∣ a →
          (ℓ > 3 → lam ℓ ≤ 10 / 39) ∧
          (ℓ = 3 → lam ℓ ≤ 27 / 78) ∧
          (ℓ = 2 → lam ℓ ≤ 1 / 39)) ∧
        (¬(ℓ ∣ a) →
          (ℓ > 3 →
            (¬(ℓ ∣ g) → lam ℓ ≤ 0) ∧
            (ℓ ∣ g → row = 0 → lam ℓ ≤ 70 / 100)) ∧
          (ℓ = 3 →
            (¬(ℓ ∣ g) → lam ℓ ≤ 110 / 1000) ∧
            (ℓ ∣ g → row = 0 → lam ℓ ≤ 70 / 100)) ∧
          (ℓ = 2 →
            (¬(ℓ ∣ g) → lam ℓ ≤ -(28 / 100)) ∧
            (ℓ ∣ g → padicValNat 2 B0 = 2 → lam ℓ ≤ 2 * (13530 / 100000)) ∧
            (ℓ ∣ g → 4 ≤ padicValNat 2 B0 → lam ℓ ≤ 0) ∧
            (ℓ ∣ g → row = 0 → lam ℓ ≤ 70 / 100)))) := by
  set A : ℕ := Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ))
  set M : ℕ := max (x ^ p) (y ^ q)
  set g : ℕ := Nat.gcd (x ^ p) (y ^ q)
  set a : ℕ := A / g
  set B0 : ℕ := x ^ p / g
  set C0 : ℕ := y ^ q / g
  obtain ⟨Z, lam, hroot, hineq, hlam⟩ :=
    hcomp x y p q row hx hy hp hq hp5 hq3 hne hvalid hM_big
  refine ⟨lam, ?_, hlam⟩
  have hA_pos : 0 < A := by
    apply Int.natAbs_pos.mpr
    intro h0
    apply hne
    have : (x ^ p : ℤ) = (y ^ q : ℤ) := sub_eq_zero.mp h0
    exact_mod_cast this
  have hM_pos : 0 < M := lt_of_lt_of_le (by omega : 0 < 2 ^ 13 * A) hM_big
  have hxp_pos : 0 < x ^ p := pow_pos (by omega) p
  have hyq_pos : 0 < y ^ q := pow_pos (by omega) q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hxp_pos
  have hg_dvd_xp : g ∣ x ^ p := Nat.gcd_dvd_left _ _
  have hg_dvd_yq : g ∣ y ^ q := Nat.gcd_dvd_right _ _
  set α : ℝ := (A : ℝ) / (M : ℝ)
  have hα_pos : 0 < α := div_pos (by exact_mod_cast hA_pos) (by exact_mod_cast hM_pos)
  have hα_frac : α ≤ 1 / 8192 := by
    have hM_real : (8192 : ℝ) * (A : ℝ) ≤ (M : ℝ) := by
      have h1 : 8192 * A ≤ M := by simpa using hM_big
      exact_mod_cast h1
    rw [div_le_iff₀ (by exact_mod_cast hM_pos)]
    linarith
  have hα_le : α ≤ (2 : ℝ) ^ (-13 : ℤ) := by
    have : (2 : ℝ) ^ (-13 : ℤ) = 1 / 8192 := by norm_num
    rw [this]; exact hα_frac
  have hRD : Real.log Z / 2 < 232 / 1000 := (dihedral_cubic_root_bound hα_pos hα_le hroot).2
  have h1mα_pos : 0 < 1 - α := by linarith
  have hlog_1mα : -(1 / 1000 : ℝ) < Real.log (1 - α) := by
    have hinv : Real.log ((1 - α)⁻¹) ≤ (1 - α)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1mα_pos)
    rw [Real.log_inv] at hinv
    have hfrac : (1 - α)⁻¹ - 1 = α / (1 - α) := by
      have hne1 : 1 - α ≠ 0 := ne_of_gt h1mα_pos
      field_simp
      ring
    rw [hfrac] at hinv
    have hsmall : α / (1 - α) < 1 / 1000 := by
      rw [div_lt_iff₀ h1mα_pos]
      linarith
    linarith
  have hMA_int : (M : ℤ) - (A : ℤ) ≤ (x ^ p : ℤ) ∧ (M : ℤ) - (A : ℤ) ≤ (y ^ q : ℤ) := by
    dsimp only [M, A]
    rcases le_total (x ^ p) (y ^ q) with hle | hle
    · rw [max_eq_right hle]
      have hle_z : (x ^ p : ℤ) ≤ (y ^ q : ℤ) := by exact_mod_cast hle
      have habs : ((Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)) : ℕ) : ℤ) =
          (y ^ q : ℤ) - (x ^ p : ℤ) := by
        rw [← Int.natAbs_neg, neg_sub, Int.natAbs_of_nonneg (by linarith)]
      rw [habs]
      push_cast
      constructor <;> linarith
    · rw [max_eq_left hle]
      have hle_z : (y ^ q : ℤ) ≤ (x ^ p : ℤ) := by exact_mod_cast hle
      have habs : ((Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)) : ℕ) : ℤ) =
          (x ^ p : ℤ) - (y ^ q : ℤ) := by
        rw [Int.natAbs_of_nonneg (by linarith)]
      rw [habs]
      push_cast
      constructor <;> linarith
  have hB0_ge : ((M : ℝ) / (g : ℝ)) * (1 - α) ≤ (B0 : ℝ) := by
    have hB0_eq : (B0 : ℝ) = (x ^ p : ℝ) / (g : ℝ) := by
      rw [Nat.cast_div hg_dvd_xp (by exact_mod_cast Nat.ne_of_gt hg_pos)]
      push_cast; rfl
    rw [hB0_eq]
    have hMA : (M : ℝ) - (A : ℝ) ≤ (x ^ p : ℝ) := by exact_mod_cast hMA_int.1
    have hEq : ((M : ℝ) / (g : ℝ)) * (1 - α) = ((M : ℝ) - (A : ℝ)) / (g : ℝ) := by
      dsimp only [α]
      have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM_pos
      field_simp
    rw [hEq]
    exact div_le_div_of_nonneg_right hMA (by positivity)
  have hC0_ge : ((M : ℝ) / (g : ℝ)) * (1 - α) ≤ (C0 : ℝ) := by
    have hC0_eq : (C0 : ℝ) = (y ^ q : ℝ) / (g : ℝ) := by
      rw [Nat.cast_div hg_dvd_yq (by exact_mod_cast Nat.ne_of_gt hg_pos)]
      push_cast; rfl
    rw [hC0_eq]
    have hMA : (M : ℝ) - (A : ℝ) ≤ (y ^ q : ℝ) := by exact_mod_cast hMA_int.2
    have hEq : ((M : ℝ) / (g : ℝ)) * (1 - α) = ((M : ℝ) - (A : ℝ)) / (g : ℝ) := by
      dsimp only [α]
      have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM_pos
      field_simp
    rw [hEq]
    exact div_le_div_of_nonneg_right hMA (by positivity)
  have hMg_pos : (0 : ℝ) < (M : ℝ) / (g : ℝ) :=
    div_pos (by exact_mod_cast hM_pos) (by exact_mod_cast hg_pos)
  have hlogB0 : Real.log ((M : ℝ) / (g : ℝ)) - 1 / 1000 < Real.log (B0 : ℝ) := by
    have hle := Real.log_le_log (mul_pos hMg_pos h1mα_pos) hB0_ge
    rw [Real.log_mul (ne_of_gt hMg_pos) (ne_of_gt h1mα_pos)] at hle
    linarith
  have hlogC0 : Real.log ((M : ℝ) / (g : ℝ)) - 1 / 1000 < Real.log (C0 : ℝ) := by
    have hle := Real.log_le_log (mul_pos hMg_pos h1mα_pos) hC0_ge
    rw [Real.log_mul (ne_of_gt hMg_pos) (ne_of_gt h1mα_pos)] at hle
    linarith
  have hst : 0 < dihedralRateS row ∧ 0 < dihedralRateT row ∧
      dihedralRateS row + dihedralRateT row < 1 := by
    fin_cases row <;> dsimp [dihedralRateS, dihedralRateT] <;>
      refine ⟨by norm_num, by norm_num, by norm_num⟩
  have hlhs :
      (dihedralRateS row + dihedralRateT row) * Real.log ((M : ℝ) / (g : ℝ)) - 1 / 1000 <
        dihedralRateS row * Real.log (B0 : ℝ) + dihedralRateT row * Real.log (C0 : ℝ) := by
    nlinarith
  have hlog3 := log_three_lt
  linarith

lemma primeFactors_48 : (6 * 1 * 8 : ℕ).primeFactors = {2, 3} := by
  ext ℓ
  simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hℓp, hℓd, _⟩
    have h48 : ℓ ∣ 2 ^ 4 * 3 := by simpa using hℓd
    rcases hℓp.dvd_mul.mp h48 with h2p | h3d
    · left; exact (Nat.prime_dvd_prime_iff_eq hℓp Nat.prime_two).mp (hℓp.dvd_of_dvd_pow h2p)
    · right; exact (Nat.prime_dvd_prime_iff_eq hℓp Nat.prime_three).mp h3d
  · rintro (rfl | rfl)
    · exact ⟨Nat.prime_two, by norm_num, by norm_num⟩
    · exact ⟨Nat.prime_three, by norm_num, by norm_num⟩

/-- General polynomial bound `M < 2^89 * A^43` (eq. (1.4), Section 3.5 without coprimality). -/
lemma t04_general_bound
    (hcomp : DihedralLocalComparison)
    {x y p q : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hq3 : 3 ≤ q) (hne : x ^ p ≠ y ^ q) :
    max (x ^ p) (y ^ q) < 2 ^ 89 * Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)) ^ 43 := by
  set A : ℕ := Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ))
  set M : ℕ := max (x ^ p) (y ^ q)
  set g : ℕ := Nat.gcd (x ^ p) (y ^ q)
  set a : ℕ := A / g
  have hA_pos : 0 < A := by
    apply Int.natAbs_pos.mpr
    intro h0
    apply hne
    have : (x ^ p : ℤ) = (y ^ q : ℤ) := sub_eq_zero.mp h0
    exact_mod_cast this
  have hxp_pos : 0 < x ^ p := pow_pos (by omega) p
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hxp_pos
  have hg_dvd_A : g ∣ A := gcd_pow_dvd_natAbs_sub x y p q
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hA_pos hg_dvd_A) hg_pos
  have hM_pos : 0 < M := lt_of_lt_of_le hxp_pos (le_max_left _ _)
  have hA_eq_ag : a * g = A := Nat.div_mul_cancel hg_dvd_A
  have h6ag_ne : 6 * a * g ≠ 0 := by positivity
  by_cases hbig : 2 ^ 13 * A ≤ M
  · obtain ⟨lam, hineq, hlam⟩ :=
      dihedral_eq_3_3 hcomp hx hy hp hq hp5 hq3 hne (row := 0) ⟨hp5, hq3⟩ hbig
    have hrate : dihedralRateS 0 + dihedralRateT 0 - 1 / 6 = (1831 / 300000 : ℝ) := by
      dsimp [dihedralRateS, dihedralRateT]; norm_num
    rw [hrate] at hineq
    set S := (6 * a * g).primeFactors
    have hSprime : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
    have h3_mem : 3 ∈ S := by
      rw [Nat.mem_primeFactors]
      exact ⟨Nat.prime_three, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) a) g, h6ag_ne⟩
    have hpt : ∀ ℓ ∈ S,
        lam ℓ * Real.log (ℓ : ℝ) ≤
          (if ℓ = 3 then (110 / 1000 : ℝ) * Real.log 3 else 0) +
          (10 / 39 : ℝ) * (padicValNat ℓ a : ℝ) * Real.log (ℓ : ℝ) +
          ((70 / 100 : ℝ) / 3) * (padicValNat ℓ g : ℝ) * Real.log (ℓ : ℝ) := by
      intro ℓ hℓ
      have hℓp : ℓ.Prime := hSprime ℓ hℓ
      have hlogℓ_pos : 0 ≤ Real.log (ℓ : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hℓp.one_le)
      have hspec := hlam ℓ hℓ
      have hva_nonneg : (0 : ℝ) ≤ (padicValNat ℓ a : ℝ) := Nat.cast_nonneg _
      have hvg_nonneg : (0 : ℝ) ≤ (padicValNat ℓ g : ℝ) := Nat.cast_nonneg _
      by_cases hda : ℓ ∣ a
      · have : Fact ℓ.Prime := ⟨hℓp⟩
        have hva1 : (1 : ℝ) ≤ (padicValNat ℓ a : ℝ) := by
          exact_mod_cast one_le_padicValNat_of_dvd (Nat.ne_of_gt ha_pos) hda
        have ha_bounds := hspec.1 hda
        by_cases h3 : ℓ = 3
        · subst h3
          have hlam3 := ha_bounds.2.1 rfl
          have hlog3_pos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
          simp only [ite_true, Nat.cast_ofNat]
          nlinarith
        · simp only [h3, ite_false, zero_add]
          by_cases h2 : ℓ = 2
          · subst h2
            have hlam2 := ha_bounds.2.2 rfl
            simp only [Nat.cast_ofNat] at hlogℓ_pos ⊢
            nlinarith
          · have hgt3 : ℓ > 3 := by have := hℓp.two_le; omega
            have hlam_gt := ha_bounds.1 hgt3
            nlinarith
      · have hna_bounds := hspec.2 hda
        by_cases hdg : ℓ ∣ g
        · have hvg3 : (3 : ℝ) ≤ (padicValNat ℓ g : ℝ) := by
            exact_mod_cast padicValNat_gcd_pow_ge_three hx hy hp5 hq3 hℓp hdg
          by_cases h3 : ℓ = 3
          · subst h3
            have hlam3 := (hna_bounds.2.1 rfl).2 hdg rfl
            simp only [ite_true, Nat.cast_ofNat] at hlogℓ_pos ⊢
            nlinarith
          · simp only [h3, ite_false, zero_add]
            by_cases h2 : ℓ = 2
            · subst h2
              have hlam2 := (hna_bounds.2.2 rfl).2.2.2 hdg rfl
              simp only [Nat.cast_ofNat] at hlogℓ_pos ⊢
              nlinarith
            · have hgt3 : ℓ > 3 := by have := hℓp.two_le; omega
              have hlam_gt := (hna_bounds.1 hgt3).2 hdg rfl
              nlinarith
        · by_cases h3 : ℓ = 3
          · subst h3
            have hlam3 := (hna_bounds.2.1 rfl).1 hdg
            simp only [ite_true, Nat.cast_ofNat] at hlogℓ_pos ⊢
            nlinarith
          · simp only [h3, ite_false, zero_add]
            by_cases h2 : ℓ = 2
            · subst h2
              have hlam2 := (hna_bounds.2.2 rfl).1 hdg
              simp only [Nat.cast_ofNat] at hlogℓ_pos ⊢
              nlinarith
            · have hgt3 : ℓ > 3 := by have := hℓp.two_le; omega
              have hlam_gt := (hna_bounds.1 hgt3).1 hdg
              nlinarith
    have hsum_le := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_le
    have hsum3 : (∑ ℓ ∈ S, if ℓ = 3 then (110 / 1000 : ℝ) * Real.log 3 else 0) =
        (110 / 1000 : ℝ) * Real.log 3 := by
      rw [Finset.sum_ite_eq' S 3]
      simp [h3_mem]
    have hsub_a : a.primeFactors ⊆ S := by
      intro ℓ hℓ
      rw [Nat.mem_primeFactors] at hℓ ⊢
      exact ⟨hℓ.1, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓ.2.1 6) g, h6ag_ne⟩
    have hsub_g : g.primeFactors ⊆ S := by
      intro ℓ hℓ
      rw [Nat.mem_primeFactors] at hℓ ⊢
      exact ⟨hℓ.1, dvd_mul_of_dvd_right hℓ.2.1 (6 * a), h6ag_ne⟩
    have hsum_a :
        (∑ ℓ ∈ S, (10 / 39 : ℝ) * (padicValNat ℓ a : ℝ) * Real.log (ℓ : ℝ)) =
          (10 / 39 : ℝ) * Real.log (a : ℝ) := by
      rw [log_nat_eq_sum_padicValNat_of_subset (Nat.ne_of_gt ha_pos) hSprime hsub_a,
        Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro ℓ _; ring
    have hsum_g :
        (∑ ℓ ∈ S, ((70 / 100 : ℝ) / 3) * (padicValNat ℓ g : ℝ) * Real.log (ℓ : ℝ)) =
          ((70 / 100 : ℝ) / 3) * Real.log (g : ℝ) := by
      rw [log_nat_eq_sum_padicValNat_of_subset (Nat.ne_of_gt hg_pos) hSprime hsub_g,
        Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro ℓ _; ring
    rw [hsum3, hsum_a, hsum_g] at hsum_le
    rw [Real.log_div (by exact_mod_cast Nat.ne_of_gt hM_pos)
      (by exact_mod_cast Nat.ne_of_gt hg_pos)] at hineq
    have hlogA : Real.log (A : ℝ) = Real.log (a : ℝ) + Real.log (g : ℝ) := by
      rw [← hA_eq_ag, Nat.cast_mul, Real.log_mul (by exact_mod_cast Nat.ne_of_gt ha_pos)
        (by exact_mod_cast Nat.ne_of_gt hg_pos)]
    have hlog_g_nonneg : 0 ≤ Real.log (g : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hg_pos)
    have hlog_A_nonneg : 0 ≤ Real.log (A : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hA_pos)
    have hlog2 := log_two_gt
    have hlog3 := log_three_lt
    have hlogM_lt : Real.log (M : ℝ) < Real.log ((2 ^ 89 * A ^ 43 : ℕ) : ℝ) := by
      have hrhs : Real.log ((2 ^ 89 * A ^ 43 : ℕ) : ℝ) =
          89 * Real.log 2 + 43 * Real.log (A : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        norm_num
      rw [hrhs]
      nlinarith
    have hreal : (M : ℝ) < ((2 ^ 89 * A ^ 43 : ℕ) : ℝ) :=
      (Real.log_lt_log_iff (by exact_mod_cast hM_pos) (by positivity)).mp hlogM_lt
    exact_mod_cast hreal
  · have hlt : M < 2 ^ 13 * A := by omega
    have hA1 : 1 ≤ A := hA_pos
    have hA42 : 1 ≤ A ^ 42 := one_le_pow₀ hA1
    have hpow : 2 ^ 13 * A ≤ 2 ^ 89 * A ^ 43 := by
      calc 2 ^ 13 * A ≤ 2 ^ 89 * A := by omega
        _ = 2 ^ 89 * (A * 1) := by ring
        _ ≤ 2 ^ 89 * (A * A ^ 42) := by gcongr
        _ = 2 ^ 89 * A ^ 43 := by ring
    omega

/-- Section 3.4 coprime small-gap inequality (`0.892` upper bound across all 3 rows). -/
lemma t04_coprime_small_gap_row
    (hcomp : DihedralLocalComparison)
    {x y p q : ℕ} {row : Fin 3}
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hq3 : 3 ≤ q)
    (hne : x ^ p ≠ y ^ q) (hA14 : Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)) ≤ 14)
    (hcop : Nat.gcd x y = 1) (hvalid : DihedralRowValid row p q)
    (hbig : 2 ^ 13 * Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)) ≤ max (x ^ p) (y ^ q)) :
    (dihedralRateS row + dihedralRateT row - 1 / 6) * Real.log ((max (x ^ p) (y ^ q) : ℕ) : ℝ) <
      892 / 1000 := by
  set A : ℕ := Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ))
  set M : ℕ := max (x ^ p) (y ^ q)
  have hA_pos : 0 < A := by
    apply Int.natAbs_pos.mpr
    intro h0
    apply hne
    have : (x ^ p : ℤ) = (y ^ q : ℤ) := sub_eq_zero.mp h0
    exact_mod_cast this
  have hg1 : Nat.gcd (x ^ p) (y ^ q) = 1 :=
    Nat.Coprime.pow_right q (Nat.Coprime.pow_left p hcop)
  obtain ⟨lam, hineq, hlam⟩ :=
    dihedral_eq_3_3 hcomp hx hy hp hq hp5 hq3 hne hvalid hbig
  change (dihedralRateS row + dihedralRateT row - 1 / 6) *
      Real.log ((M : ℝ) / ((Nat.gcd (x ^ p) (y ^ q) : ℕ) : ℝ)) <
    252 / 1000 +
      ∑ ℓ ∈ (6 * (A / Nat.gcd (x ^ p) (y ^ q)) * Nat.gcd (x ^ p) (y ^ q)).primeFactors,
        lam ℓ * Real.log (ℓ : ℝ) at hineq
  rw [hg1, Nat.div_one, mul_one, Nat.cast_one, div_one] at hineq
  set S := (6 * A).primeFactors
  have h6A_ne : 6 * A ≠ 0 := by positivity
  have h2_mem : 2 ∈ S := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, dvd_mul_of_dvd_left (by norm_num) A, h6A_ne⟩
  have h3_mem : 3 ∈ S := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_three, dvd_mul_of_dvd_left (by norm_num) A, h6A_ne⟩
  have hlam' : ∀ ℓ ∈ S,
      (ℓ ∣ A →
        (ℓ > 3 → lam ℓ ≤ 10 / 39) ∧
        (ℓ = 3 → lam ℓ ≤ 27 / 78) ∧
        (ℓ = 2 → lam ℓ ≤ 1 / 39)) ∧
      (¬(ℓ ∣ A) →
        (ℓ > 3 → lam ℓ ≤ 0) ∧
        (ℓ = 3 → lam ℓ ≤ 110 / 1000) ∧
        (ℓ = 2 → lam ℓ ≤ -(28 / 100))) := by
    intro ℓ hℓ
    have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
    have hng : ¬(ℓ ∣ Nat.gcd (x ^ p) (y ^ q)) := by
      rw [hg1]; exact hℓp.not_dvd_one
    have hℓ' : ℓ ∈ (6 * (A / Nat.gcd (x ^ p) (y ^ q)) * Nat.gcd (x ^ p) (y ^ q)).primeFactors := by
      rwa [hg1, Nat.div_one, mul_one]
    have hs := hlam ℓ hℓ'
    change (ℓ ∣ A / Nat.gcd (x ^ p) (y ^ q) → _) ∧ (¬(ℓ ∣ A / Nat.gcd (x ^ p) (y ^ q)) → _) at hs
    rw [hg1, Nat.div_one] at hs
    exact ⟨hs.1, fun hna =>
      ⟨fun hgt => (hs.2 hna |>.1 hgt).1 hℓp.not_dvd_one,
       fun h3 => (hs.2 hna |>.2.1 h3).1 hℓp.not_dvd_one,
       fun h2 => (hs.2 hna |>.2.2 h2).1 hℓp.not_dvd_one⟩⟩
  have hS_split : ∑ ℓ ∈ S, lam ℓ * Real.log (ℓ : ℝ) =
      lam 2 * Real.log 2 + lam 3 * Real.log 3 +
        ∑ ℓ ∈ S.filter (fun ℓ => 3 < ℓ), lam ℓ * Real.log (ℓ : ℝ) := by
    have hdisj : Disjoint ({2, 3} : Finset ℕ) (S.filter (fun ℓ => 3 < ℓ)) := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at h1 h2
      omega
    have hunion : S = ({2, 3} : Finset ℕ) ∪ S.filter (fun ℓ => 3 < ℓ) := by
      ext ℓ
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · intro hℓ
        have hℓp := Nat.prime_of_mem_primeFactors hℓ
        have := hℓp.two_le
        by_cases h2 : ℓ = 2
        · left; left; exact h2
        · by_cases h3 : ℓ = 3
          · left; right; exact h3
          · right; exact ⟨hℓ, by omega⟩
      · rintro ((rfl | rfl) | ⟨hℓ, _⟩)
        · exact h2_mem
        · exact h3_mem
        · exact hℓ
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3)]
    norm_num
  rw [hS_split] at hineq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2_gt := log_two_gt
  have hlog2_lt := log_two_lt
  have hlog3_lt := log_three_lt
  have hlog7_lt := log_seven_lt
  have hlog13_lt := log_thirteen_lt
  have hmem_dvd_A : ∀ ℓ ∈ S.filter (fun ℓ => 3 < ℓ), ℓ ∣ A := by
    intro ℓ hℓf
    simp only [Finset.mem_filter] at hℓf
    have hℓp := Nat.prime_of_mem_primeFactors hℓf.1
    rcases hℓp.dvd_mul.mp (Nat.mem_primeFactors.mp hℓf.1).2.1 with h6 | hA
    · exact absurd h6 (prime_gt3_not_dvd_six hℓp hℓf.2)
    · exact hA
  have hgt3_empty_if_3 : 3 ∣ A → S.filter (fun ℓ => 3 < ℓ) = ∅ := by
    intro h3A
    rw [Finset.filter_eq_empty_iff]
    intro ℓ hℓ hgt3
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hℓA := hmem_dvd_A ℓ (Finset.mem_filter.mpr ⟨hℓ, hgt3⟩)
    have h3ℓ : 3 * ℓ ∣ A := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by rw [Nat.coprime_primes Nat.prime_three hℓp]; omega) h3A hℓA
    have hle : 3 * ℓ ≤ A := Nat.le_of_dvd hA_pos h3ℓ
    have hℓ5 : 5 ≤ ℓ := by
      by_contra hlt5
      have : ℓ = 4 := by omega
      subst this
      exact absurd hℓp (by decide)
    omega
  have hgt3_card_le1 : (S.filter (fun ℓ => 3 < ℓ)).card ≤ 1 := by
    by_contra hgt
    have h1lt : 1 < (S.filter (fun ℓ => 3 < ℓ)).card := by omega
    obtain ⟨ℓ1, h1, ℓ2, h2, hne12⟩ := Finset.one_lt_card.mp h1lt
    have h1A := hmem_dvd_A ℓ1 h1
    have h2A := hmem_dvd_A ℓ2 h2
    simp only [Finset.mem_filter] at h1 h2
    have h1p := Nat.prime_of_mem_primeFactors h1.1
    have h2p := Nat.prime_of_mem_primeFactors h2.1
    have hmul : ℓ1 * ℓ2 ∣ A :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes h1p h2p).mpr hne12) h1A h2A
    have hle : ℓ1 * ℓ2 ≤ 14 := le_trans (Nat.le_of_dvd hA_pos hmul) hA14
    nlinarith [h1.2, h2.2]
  by_cases h3A : 3 ∣ A
  · have hempty := hgt3_empty_if_3 h3A
    rw [hempty, Finset.sum_empty] at hineq
    have hlam3 : lam 3 ≤ 27 / 78 := (hlam' 3 h3_mem).1 h3A |>.2.1 rfl
    have hlam2 : lam 2 ≤ 1 / 39 := by
      by_cases h2A : 2 ∣ A
      · exact (hlam' 2 h2_mem).1 h2A |>.2.2 rfl
      · linarith [(hlam' 2 h2_mem).2 h2A |>.2.2 rfl]
    nlinarith
  · have hlam3 : lam 3 ≤ 110 / 1000 := (hlam' 3 h3_mem).2 h3A |>.2.1 rfl
    by_cases h2A : 2 ∣ A
    · have hlam2 : lam 2 ≤ 1 / 39 := (hlam' 2 h2_mem).1 h2A |>.2.2 rfl
      have hgt3_sum : ∑ ℓ ∈ S.filter (fun ℓ => 3 < ℓ), lam ℓ * Real.log (ℓ : ℝ) ≤
          (10 / 39 : ℝ) * Real.log 7 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hgt3_card_le1 with h0 | h1
        · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
          have : (0 : ℝ) ≤ Real.log 7 := Real.log_nonneg (by norm_num)
          positivity
        · obtain ⟨ℓ, hℓeq⟩ := Finset.card_eq_one.mp h1
          have hℓf : ℓ ∈ S.filter (fun ℓ => 3 < ℓ) := by rw [hℓeq]; simp
          rw [hℓeq, Finset.sum_singleton]
          have hℓA := hmem_dvd_A ℓ hℓf
          simp only [Finset.mem_filter] at hℓf
          have hℓp := Nat.prime_of_mem_primeFactors hℓf.1
          have h2ℓ : 2 * ℓ ∣ A :=
            Nat.Coprime.mul_dvd_of_dvd_of_dvd
              (by rw [Nat.coprime_primes Nat.prime_two hℓp]; omega) h2A hℓA
          have hℓle7 : ℓ ≤ 7 := by
            have := le_trans (Nat.le_of_dvd hA_pos h2ℓ) hA14
            omega
          have hlamℓ : lam ℓ ≤ 10 / 39 := (hlam' ℓ hℓf.1).1 hℓA |>.1 hℓf.2
          have hlogℓ_nonneg : 0 ≤ Real.log (ℓ : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hℓp.one_le)
          have hlogℓ_le : Real.log (ℓ : ℝ) ≤ Real.log 7 :=
            Real.log_le_log (by exact_mod_cast hℓp.pos) (by exact_mod_cast hℓle7)
          nlinarith
      nlinarith
    · have hlam2 : lam 2 ≤ -(28 / 100) := (hlam' 2 h2_mem).2 h2A |>.2.2 rfl
      have hgt3_sum : ∑ ℓ ∈ S.filter (fun ℓ => 3 < ℓ), lam ℓ * Real.log (ℓ : ℝ) ≤
          (10 / 39 : ℝ) * Real.log 13 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hgt3_card_le1 with h0 | h1
        · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
          have : (0 : ℝ) ≤ Real.log 13 := Real.log_nonneg (by norm_num)
          positivity
        · obtain ⟨ℓ, hℓeq⟩ := Finset.card_eq_one.mp h1
          have hℓf : ℓ ∈ S.filter (fun ℓ => 3 < ℓ) := by rw [hℓeq]; simp
          rw [hℓeq, Finset.sum_singleton]
          have hℓA := hmem_dvd_A ℓ hℓf
          simp only [Finset.mem_filter] at hℓf
          have hℓp := Nat.prime_of_mem_primeFactors hℓf.1
          have hℓle13 : ℓ ≤ 13 := by
            have hle14 := le_trans (Nat.le_of_dvd hA_pos hℓA) hA14
            by_contra hgt13
            have : ℓ = 14 := by omega
            subst this
            exact absurd hℓp (by decide)
          have hlamℓ : lam ℓ ≤ 10 / 39 := (hlam' ℓ hℓf.1).1 hℓA |>.1 hℓf.2
          have hlogℓ_nonneg : 0 ≤ Real.log (ℓ : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hℓp.one_le)
          have hlogℓ_le : Real.log (ℓ : ℝ) ≤ Real.log 13 :=
            Real.log_le_log (by exact_mod_cast hℓp.pos) (by exact_mod_cast hℓle13)
          nlinarith
      nlinarith

/-- Section 3.4 noncoprime small-gap bounds (`A = g = 8, q = 3, M < 2^136`, `p ≥ 7 → M < 2^80`). -/
lemma t04_noncoprime_small_gap
    (hcomp : DihedralLocalComparison)
    {x y p q : ℕ}
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hq3 : 3 ≤ q)
    (hne : x ^ p ≠ y ^ q) (hA14 : Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)) ≤ 14)
    (hgcd : 1 < Nat.gcd x y) :
    Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ)) = 8 ∧
    Nat.gcd (x ^ p) (y ^ q) = 8 ∧
    q = 3 ∧
    max (x ^ p) (y ^ q) < 2 ^ 136 ∧
    (7 ≤ p → max (x ^ p) (y ^ q) < 2 ^ 80) := by
  set A : ℕ := Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ))
  set M : ℕ := max (x ^ p) (y ^ q)
  have hA_pos : 0 < A := by
    apply Int.natAbs_pos.mpr
    intro h0
    apply hne
    have : (x ^ p : ℤ) = (y ^ q : ℤ) := sub_eq_zero.mp h0
    exact_mod_cast this
  have hM_pos : 0 < M := lt_of_lt_of_le (pow_pos (by omega) p) (le_max_left _ _)
  obtain ⟨hq3', _, hg8, hA8, _, hv2ge2, hv2ne3, _⟩ :=
    structural_divisibility_small_gap hx hy hp hq hp5 hq3 hA_pos hA14 hgcd
  have hrow_g8 : ∀ row : Fin 3, DihedralRowValid row p q → 2 ^ 13 * A ≤ M →
      (dihedralRateS row + dihedralRateT row - 1 / 6) * Real.log ((M : ℝ) / 8) < 562 / 1000 := by
    intro row hvalid hbig
    obtain ⟨lam, hineq, hlam⟩ :=
      dihedral_eq_3_3 hcomp hx hy hp hq hp5 hq3 hne hvalid hbig
    change (dihedralRateS row + dihedralRateT row - 1 / 6) *
        Real.log ((M : ℝ) / ((Nat.gcd (x ^ p) (y ^ q) : ℕ) : ℝ)) <
      252 / 1000 +
        ∑ ℓ ∈ (6 * (A / Nat.gcd (x ^ p) (y ^ q)) * Nat.gcd (x ^ p) (y ^ q)).primeFactors,
          lam ℓ * Real.log (ℓ : ℝ) at hineq
    have ha1 : A / Nat.gcd (x ^ p) (y ^ q) = 1 := by dsimp only [A]; rw [hA8, hg8]
    rw [ha1, hg8, primeFactors_48, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3)] at hineq
    have h2m : 2 ∈ (6 * (A / Nat.gcd (x ^ p) (y ^ q)) * Nat.gcd (x ^ p) (y ^ q)).primeFactors := by
      rw [ha1, hg8, primeFactors_48]; simp
    have h3m : 3 ∈ (6 * (A / Nat.gcd (x ^ p) (y ^ q)) * Nat.gcd (x ^ p) (y ^ q)).primeFactors := by
      rw [ha1, hg8, primeFactors_48]; simp
    have h2na : ¬(2 ∣ A / Nat.gcd (x ^ p) (y ^ q)) := by rw [ha1]; decide
    have h3na : ¬(3 ∣ A / Nat.gcd (x ^ p) (y ^ q)) := by rw [ha1]; decide
    have h2dg : 2 ∣ Nat.gcd (x ^ p) (y ^ q) := by rw [hg8]; decide
    have h3ng : ¬(3 ∣ Nat.gcd (x ^ p) (y ^ q)) := by rw [hg8]; decide
    have hlam3 : lam 3 ≤ 110 / 1000 := ((hlam 3 h3m).2 h3na |>.2.1 rfl).1 h3ng
    have hlam2 : lam 2 ≤ 2 * (13530 / 100000) := by
      by_cases hv2 : padicValNat 2 (x ^ p / 8) = 2
      · have hv2' : padicValNat 2 (x ^ p / Nat.gcd (x ^ p) (y ^ q)) = 2 := by rwa [hg8]
        exact ((hlam 2 h2m).2 h2na |>.2.2 rfl).2.1 h2dg hv2'
      · have hv4 : 4 ≤ padicValNat 2 (x ^ p / Nat.gcd (x ^ p) (y ^ q)) := by rw [hg8]; omega
        have hle := ((hlam 2 h2m).2 h2na |>.2.2 rfl).2.2.1 h2dg hv4
        linarith
    have hlog2_lt := log_two_lt
    have hlog3_lt := log_three_lt
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    norm_num at hineq ⊢
    nlinarith
  have hlog2 := log_two_gt
  have hM136 : M < 2 ^ 136 := by
    by_cases hbig : 2 ^ 13 * A ≤ M
    · have h := hrow_g8 0 ⟨hp5, hq3⟩ hbig
      have hrate : dihedralRateS 0 + dihedralRateT 0 - 1 / 6 = (1831 / 300000 : ℝ) := by
        dsimp [dihedralRateS, dihedralRateT]; norm_num
      rw [hrate] at h
      have hlogM : Real.log ((M : ℝ) / 8) < Real.log ((2 : ℝ) ^ (133 : ℕ)) := by
        rw [Real.log_pow]; norm_num; nlinarith
      have hdiv : (M : ℝ) / 8 < (2 : ℝ) ^ (133 : ℕ) :=
        (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlogM
      have hreal : (M : ℝ) < (2 : ℝ) ^ (136 : ℕ) := by
        have hpow : (2 : ℝ) ^ (136 : ℕ) = 8 * (2 : ℝ) ^ (133 : ℕ) := by norm_num
        linarith
      exact_mod_cast hreal
    · omega
  have hM80 : 7 ≤ p → M < 2 ^ 80 := by
    intro hp7
    by_cases hbig : 2 ^ 13 * A ≤ M
    · have h := hrow_g8 1 ⟨hp7, hq3⟩ hbig
      have hrate : dihedralRateS 1 + dihedralRateT 1 - 1 / 6 = (3196 / 300000 : ℝ) := by
        dsimp [dihedralRateS, dihedralRateT]; norm_num
      rw [hrate] at h
      have hlogM : Real.log ((M : ℝ) / 8) < Real.log ((2 : ℝ) ^ (77 : ℕ)) := by
        rw [Real.log_pow]; norm_num; nlinarith
      have hdiv : (M : ℝ) / 8 < (2 : ℝ) ^ (77 : ℕ) :=
        (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlogM
      have hreal : (M : ℝ) < (2 : ℝ) ^ (80 : ℕ) := by
        have hpow : (2 : ℝ) ^ (80 : ℕ) = 8 * (2 : ℝ) ^ (77 : ℕ) := by norm_num
        linarith
      exact_mod_cast hreal
    · omega
  exact ⟨hA8, hg8, hq3', hM136, hM80⟩

/-- Target 04 (`PROVED GIVEN DihedralLocalComparison`; Theorem 1.3). -/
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
  intro hcomp x y p q hx hy hp hq hp5 hq3 hne
  refine ⟨t04_general_bound hcomp hx hy hp hq hp5 hq3 hne, ?_⟩
  intro hA14
  set A : ℕ := Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ))
  set M : ℕ := max (x ^ p) (y ^ q)
  have hM_pos : 0 < M := lt_of_lt_of_le (pow_pos (by omega) p) (le_max_left _ _)
  have hlog2 := log_two_gt
  refine ⟨?_, ?_, ?_, fun hgcd => t04_noncoprime_small_gap hcomp hx hy hp hq hp5 hq3 hne hA14 hgcd⟩
  · by_cases hgcd : 1 < Nat.gcd x y
    · exact lt_trans (t04_noncoprime_small_gap hcomp hx hy hp hq hp5 hq3 hne hA14 hgcd).2.2.2.1
        (by norm_num)
    · have hcop : Nat.gcd x y = 1 := by
        have hpos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left _ (by omega)
        omega
      by_cases hbig : 2 ^ 13 * A ≤ M
      · have h := t04_coprime_small_gap_row hcomp hx hy hp hq hp5 hq3 hne hA14 hcop (row := 0)
          ⟨hp5, hq3⟩ hbig
        have hrate : dihedralRateS 0 + dihedralRateT 0 - 1 / 6 = (1831 / 300000 : ℝ) := by
          dsimp [dihedralRateS, dihedralRateT]; norm_num
        rw [hrate] at h
        have hlogM : Real.log (M : ℝ) < Real.log ((2 : ℝ) ^ (215 : ℕ)) := by
          rw [Real.log_pow]; norm_num; nlinarith
        have hreal : (M : ℝ) < (2 : ℝ) ^ (215 : ℕ) :=
          (Real.log_lt_log_iff (by exact_mod_cast hM_pos) (by positivity)).mp hlogM
        exact_mod_cast hreal
      · omega
  · intro hp7
    by_cases hgcd : 1 < Nat.gcd x y
    · exact lt_trans ((t04_noncoprime_small_gap hcomp hx hy hp hq hp5 hq3 hne hA14 hgcd).2.2.2.2 hp7)
        (by norm_num)
    · have hcop : Nat.gcd x y = 1 := by
        have hpos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left _ (by omega)
        omega
      by_cases hbig : 2 ^ 13 * A ≤ M
      · have h := t04_coprime_small_gap_row hcomp hx hy hp hq hp5 hq3 hne hA14 hcop (row := 1)
          ⟨hp7, hq3⟩ hbig
        have hrate : dihedralRateS 1 + dihedralRateT 1 - 1 / 6 = (3196 / 300000 : ℝ) := by
          dsimp [dihedralRateS, dihedralRateT]; norm_num
        rw [hrate] at h
        have hlogM : Real.log (M : ℝ) < Real.log ((2 : ℝ) ^ (126 : ℕ)) := by
          rw [Real.log_pow]; norm_num; nlinarith
        have hreal : (M : ℝ) < (2 : ℝ) ^ (126 : ℕ) :=
          (Real.log_lt_log_iff (by exact_mod_cast hM_pos) (by positivity)).mp hlogM
        exact_mod_cast hreal
      · omega
  · intro hq5
    by_cases hgcd : 1 < Nat.gcd x y
    · have hq3' := (t04_noncoprime_small_gap hcomp hx hy hp hq hp5 hq3 hne hA14 hgcd).2.2.1
      omega
    · have hcop : Nat.gcd x y = 1 := by
        have hpos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left _ (by omega)
        omega
      by_cases hbig : 2 ^ 13 * A ≤ M
      · have h := t04_coprime_small_gap_row hcomp hx hy hp hq hp5 hq3 hne hA14 hcop (row := 2)
          ⟨hp5, hq5⟩ hbig
        have hrate : dihedralRateS 2 + dihedralRateT 2 - 1 / 6 = (4561 / 300000 : ℝ) := by
          dsimp [dihedralRateS, dihedralRateT]; norm_num
        rw [hrate] at h
        have hlogM : Real.log (M : ℝ) < Real.log ((2 : ℝ) ^ (90 : ℕ)) := by
          rw [Real.log_pow]; norm_num; nlinarith
        have hreal : (M : ℝ) < (2 : ℝ) ^ (90 : ℕ) :=
          (Real.log_lt_log_iff (by exact_mod_cast hM_pos) (by positivity)).mp hlogM
        exact_mod_cast hreal
      · omega

end PillaiLebesgueNagell
