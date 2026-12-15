-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PillaiLebesgueNagell.Definitions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

namespace PillaiLebesgueNagell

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
  have hbStar_gt_one : (1 : ℝ) < bStar := by
    unfold bStar
    have hsqrt : (0 : ℝ) < Real.sqrt (5 / 8) := by positivity
    linarith
  have hRStar_pos : (0 : ℝ) < RStar := by
    unfold RStar
    have hinv : 1 / bStar < 1 := by
      rw [div_lt_one (by linarith)]
      exact hbStar_gt_one
    linarith
  have hYStar_pos : (0 : ℝ) < YStar := by
    unfold YStar
    have hinv : 2 / bStar < 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    linarith
  have hQStar_pos : (0 : ℝ) < QStar := by
    unfold QStar
    exact div_pos hYStar_pos hRStar_pos
  have hsStar_pos : (0 : ℝ) < sStar := by
    unfold sStar
    positivity
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    hRStar_pos, hQStar_pos, hsStar_pos⟩
  intro row
  fin_cases row <;> dsimp [dihedralRateS, dihedralRateT] <;> constructor <;> norm_num

end PillaiLebesgueNagell
