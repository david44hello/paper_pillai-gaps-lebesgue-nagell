-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PillaiLebesgueNagell.Definitions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace PillaiLebesgueNagell

/-!
# Shared Elementary Numerical Bounds on `Real.log`, `Real.exp`, and `Real.sqrt`

Pure-Mathlib verified rational bounds used by both Section 3 (`Section3Dihedral.lean`) and
Section 4 (`Section4TwelfthRoot.lean`).
-/

/-- Lower bound on `Real.exp x` via the 8-term Taylor polynomial for `x ≥ 0`. -/
lemma exp_ge_poly8 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 ≤
      Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 8
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at h
  linarith

/-- Upper bound on `Real.exp x` for `0 ≤ x ≤ 1` via `Real.exp_bound` (`n = 7`). -/
lemma exp_le_poly7 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
        x ^ 7 * (8 / 35280) := by
  have habs : |x| ≤ 1 := by rwa [abs_of_nonneg hx0]
  have h := Real.exp_bound habs (n := 7) (by omega)
  rw [abs_le] at h
  have h2 := h.2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, zero_add,
    abs_of_nonneg hx0] at h2
  norm_num at h2 ⊢
  linarith

lemma log_two_gt : (693147 / 1000000 : ℝ) < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

lemma log_two_lt : Real.log 2 < (693148 / 1000000 : ℝ) := by
  have h := Real.log_two_lt_d9
  linarith

lemma log_three_gt : (109861 / 100000 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp (109861 / 200000 : ℝ) < 173205 / 100000 := by
    have hb := exp_le_poly7 (x := (109861 / 200000 : ℝ)) (by norm_num) (by norm_num)
    norm_num at hb
    linarith
  have hsq : Real.exp (109861 / 100000 : ℝ) = Real.exp (109861 / 200000 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [hsq]
  have hpos : (0 : ℝ) ≤ Real.exp (109861 / 200000 : ℝ) := Real.exp_nonneg _
  nlinarith

lemma log_three_lt : Real.log 3 < (1098613 / 1000000 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (1732051 / 1000000 : ℝ) < Real.exp (1098613 / 2000000 : ℝ) := by
    have hb := exp_ge_poly8 (x := (1098613 / 2000000 : ℝ)) (by norm_num)
    norm_num at hb
    linarith
  have hsq : Real.exp (1098613 / 1000000 : ℝ) = Real.exp (1098613 / 2000000 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [hsq]
  nlinarith

lemma log_seven_lt : Real.log 7 < (194592 / 100000 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (162658 / 100000 : ℝ) < Real.exp (194592 / 400000 : ℝ) := by
    have hb := exp_ge_poly8 (x := (194592 / 400000 : ℝ)) (by norm_num)
    norm_num at hb
    linarith
  have h4 : Real.exp (194592 / 100000 : ℝ) = Real.exp (194592 / 400000 : ℝ) ^ 4 := by
    rw [show (194592 / 100000 : ℝ) = (4 : ℕ) * (194592 / 400000 : ℝ) by norm_num, Real.exp_nat_mul]
  rw [h4]
  have hsq : (162658 / 100000 : ℝ) ^ 2 < Real.exp (194592 / 400000 : ℝ) ^ 2 := by nlinarith
  nlinarith

lemma log_thirteen_lt : Real.log 13 < (2565 / 1000 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (189883 / 100000 : ℝ) < Real.exp (2565 / 4000 : ℝ) := by
    have hb := exp_ge_poly8 (x := (2565 / 4000 : ℝ)) (by norm_num)
    norm_num at hb
    linarith
  have h4 : Real.exp (2565 / 1000 : ℝ) = Real.exp (2565 / 4000 : ℝ) ^ 4 := by
    rw [show (2565 / 1000 : ℝ) = (4 : ℕ) * (2565 / 4000 : ℝ) by norm_num, Real.exp_nat_mul]
  rw [h4]
  have hsq : (189883 / 100000 : ℝ) ^ 2 < Real.exp (2565 / 4000 : ℝ) ^ 2 := by nlinarith
  nlinarith

lemma log_1589_div_1000_lt : Real.log (1589 / 1000 : ℝ) < (464 / 1000 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hb := exp_ge_poly8 (x := (464 / 1000 : ℝ)) (by norm_num)
  norm_num at hb
  linarith

lemma log_twelve_gt : (248490 / 100000 : ℝ) < Real.log 12 := by
  have h12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
    have : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h2 := log_two_gt
  have h3 := log_three_gt
  linarith

lemma log_144_lt : Real.log 144 < (4969818 / 1000000 : ℝ) := by
  have h144 : Real.log (144 : ℝ) = 4 * Real.log 2 + 2 * Real.log 3 := by
    have : (144 : ℝ) = 2 ^ 4 * 3 ^ 2 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have h2 := log_two_lt
  have h3 := log_three_lt
  linarith

lemma log_100_lt : Real.log 100 < (46052 / 10000 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (177828 / 100000 : ℝ) < Real.exp (11513 / 20000 : ℝ) := by
    have hb := exp_ge_poly8 (x := (11513 / 20000 : ℝ)) (by norm_num)
    norm_num at hb
    linarith
  have h8 : Real.exp (46052 / 10000 : ℝ) = Real.exp (11513 / 20000 : ℝ) ^ 8 := by
    rw [show (46052 / 10000 : ℝ) = (8 : ℕ) * (11513 / 20000 : ℝ) by norm_num, Real.exp_nat_mul]
  rw [h8]
  have h2 : (177828 / 100000 : ℝ) ^ 2 < Real.exp (11513 / 20000 : ℝ) ^ 2 := by nlinarith
  have h4 : (177828 / 100000 : ℝ) ^ 4 < Real.exp (11513 / 20000 : ℝ) ^ 4 := by nlinarith
  nlinarith

lemma sqrt_five_eighths_gt : (7905694 / 10000000 : ℝ) < Real.sqrt (5 / 8) := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma sqrt_five_eighths_lt : Real.sqrt (5 / 8) < (7905695 / 10000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma sqrt_three_gt : (1732050 / 1000000 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma sqrt_three_lt : Real.sqrt 3 < (1732051 / 1000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma BStar_lt : BStar < (214590 / 100000 : ℝ) := by
  unfold BStar bStar
  have hs := sqrt_five_eighths_lt
  have hsq : Real.sqrt (5 / 8) ^ 2 = 5 / 8 := Real.sq_sqrt (by norm_num)
  have harg : 8 * (1 + Real.sqrt (5 / 8)) ^ 2 / 3 < 8549705 / 1000000 := by
    nlinarith
  have hpos : (0 : ℝ) < 8 * (1 + Real.sqrt (5 / 8)) ^ 2 / 3 := by positivity
  calc Real.log (8 * (1 + Real.sqrt (5 / 8)) ^ 2 / 3)
      < Real.log (8549705 / 1000000 : ℝ) := Real.log_lt_log hpos harg
    _ < 214590 / 100000 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h1 : (1709968 / 1000000 : ℝ) < Real.exp (21459 / 40000 : ℝ) := by
        have hb := exp_ge_poly8 (x := (21459 / 40000 : ℝ)) (by norm_num)
        norm_num at hb
        linarith
      have h4 : Real.exp (214590 / 100000 : ℝ) = Real.exp (21459 / 40000 : ℝ) ^ 4 := by
        rw [show (214590 / 100000 : ℝ) = (4 : ℕ) * (21459 / 40000 : ℝ) by norm_num,
          Real.exp_nat_mul]
      rw [h4]
      have h2 : (1709968 / 1000000 : ℝ) ^ 2 < Real.exp (21459 / 40000 : ℝ) ^ 2 := by nlinarith
      nlinarith

end PillaiLebesgueNagell
