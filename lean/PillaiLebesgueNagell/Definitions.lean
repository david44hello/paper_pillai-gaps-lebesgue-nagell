-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace PillaiLebesgueNagell

open scoped BigOperators

/-!
# Frozen Core Definitions and External-Input Predicates (`Definitions.lean`)

This module defines:
1. Proper powers, perfect powers with unit `1`, and the exact value-pair tables of Theorem 1.1,
   Proposition 6.3, and `[Bar10, Tables 1.1-1.2]`;
2. Exact Section 3 dihedral constants (`dihedralRateS`, `dihedralRateT`, `IsDihedralRoot`) and
   the localized `[OAI26beal]` comparison predicate `DihedralLocalComparison`;
3. Exact Section 4 twelfth-root constants (`bStar`, `aStar`, `BStar`, `RStar`, `ThetaStar`,
   `YStar`, `sStar`, `QStar`), `simplePrimesGt3`, `delta2Loss`, `delta3Loss`, `inactiveDefect`,
   `activeWeightW`, `splitHeightHsp`, and the localized `[OAI26emw]` spectral inequality predicate
   `EMWTwelfthRootInequality`;
4. Exact Section 5 bounded computer-search predicates (`CertSearch1_HighPowers`,
   `CertSearch2_CubesVsGe7`, `CertSearch3_FifthVsCubes`, `CertSearch4_SquareVsGe17`) matching
   `pillai_cert_156.cpp --verify`;
5. Exact Section 6 cited literature predicates (`BMS06Classification`,
   `BarrosLowExponentClassification`, `BBGMOS23SuperellipticBound`).
-/

/-! ## 1. Proper Powers and Classification Tables -/

/-- A positive proper power `m ^ e` with integers `m ≥ 2` and `e ≥ 2` (Section 1). -/
def IsProperPower (n : ℕ) : Prop :=
  ∃ m e : ℕ, 2 ≤ m ∧ 2 ≤ e ∧ m ^ e = n

/-- A perfect power permitting the unit `1 = 1^e` (Theorem 1.1(3)). -/
def IsPerfectPowerWithUnit (n : ℕ) : Prop :=
  n = 1 ∨ IsProperPower n

/-- A proper square `x ^ 2` with integer `x ≥ 2` (Section 2). -/
def IsSquareProper (n : ℕ) : Prop :=
  ∃ x : ℕ, 2 ≤ x ∧ x ^ 2 = n

/-- The 28 proper-power value pairs `(u, v)` with `1 ≤ v - u ≤ 14` of Table (1.2). -/
def table12Pairs : Finset (ℕ × ℕ) :=
  { (8, 9),
    (25, 27),
    (125, 128),
    (4, 8), (32, 36), (121, 125),
    (4, 9), (27, 32),
    (9, 16), (25, 32), (121, 128), (32761, 32768),
    (8, 16), (97336, 97344),
    (16, 25), (27, 36), (216, 225), (64000, 64009),
    (2187, 2197),
    (16, 27), (25, 36), (3125, 3136), (3364, 3375),
    (4, 16), (2197, 2209),
    (36, 49), (243, 256), (4900, 4913) }

/-- The 3 additional value pairs when `u = 1` is permitted (Theorem 1.1(3)). -/
def unitExtraPairs : Finset (ℕ × ℕ) :=
  { (1, 4), (1, 8), (1, 9) }

/-- The 31 value pairs of Theorem 1.1(3) including `u = 1`. -/
def table12WithUnitPairs : Finset (ℕ × ℕ) :=
  table12Pairs ∪ unitExtraPairs

/-- The 3 non-square proper-power value pairs with `1 ≤ v - u ≤ 14` (Section 5, (5.1) & (5.3)). -/
def nonSquarePairs : Finset (ℕ × ℕ) :=
  { (27, 32), (125, 128), (2187, 2197) }

/-- The 25 square-present proper-power value pairs of Proposition 6.3 (`u ≥ 4`). -/
def prop63Pairs : Finset (ℕ × ℕ) :=
  table12Pairs \ nonSquarePairs

/-- All 8 square-vs-square value pairs `(y^2, x^2)` with `x > y ≥ 1` and `1 ≤ x^2 - y^2 ≤ 14`
    (Section 6.2, Case 1, eq. (6.3)). -/
def case1SquarePairsWithUnit : Finset (ℕ × ℕ) :=
  { (1, 4), (4, 9), (9, 16), (1, 9), (16, 25), (25, 36), (4, 16), (36, 49) }

/-- All 12 value pairs `(x^2, y^n)` from `[BMS06, Thm 1 & §16]` for `x^2 + k = y^n`,
    `1 ≤ k ≤ 14`, `x ≥ 1`, `y ≥ 2`, `n ≥ 3` (Proposition 6.3, Case 2). -/
def case2BMSPairsWithUnit : Finset (ℕ × ℕ) :=
  { (25, 27), (4, 8), (121, 125), (1, 8), (9, 16), (25, 32),
    (121, 128), (32761, 32768), (16, 27), (3364, 3375), (4, 16), (4900, 4913) }

/-- All 10 value pairs `(y^p, x^2)` from `[Bar10, Thm 1.1 & Tables A.1-A.2]` and `[BG15d]`
    for `x^2 - k = y^p`, `1 ≤ k ≤ 14`, `x ≥ 1`, `y ≥ 2`, odd prime `p ∈ {3, 5, 7, 11, 13}`
    (Proposition 6.3, Case 3). -/
def case3BarrosLowPairs : Finset (ℕ × ℕ) :=
  { (8, 9), (32, 36), (8, 16), (97336, 97344), (27, 36),
    (216, 225), (64000, 64009), (3125, 3136), (2197, 2209), (243, 256) }

/-- The 26 negative shifts `D ∈ [1, 100]` left open in `[Bar10, Tables 1.1 & 1.2]`
    (8 shifts in Table 1.1 and 18 shifts in Table 1.2; Theorem 1.2(2)). -/
def barros26Shifts : Finset ℕ :=
  { 33, 41, 57, 68, 73, 90, 97, 98,
    2, 3, 5, 8, 10, 15, 17, 24, 26, 35, 37, 48, 50, 63, 65, 80, 82, 99 }

/-! ## 2. Section 3 Dihedral Constants and Localized `[OAI26beal]` Input -/

/-- Target rate `s` on `B` in Table (3.2): row 0 (`p ≥ 5, q ≥ 3`), row 1 (`p ≥ 7, q ≥ 3`),
    row 2 (`p ≥ 5, q ≥ 5`). -/
noncomputable def dihedralRateS : Fin 3 → ℝ
  | ⟨0, _⟩ => 13075 / 100000
  | ⟨1, _⟩ => 13530 / 100000
  | ⟨2, _⟩ => 13075 / 100000

/-- Target rate `t` on `C` in Table (3.2). -/
noncomputable def dihedralRateT : Fin 3 → ℝ
  | ⟨0, _⟩ => 4202 / 100000
  | ⟨1, _⟩ => 4202 / 100000
  | ⟨2, _⟩ => 5112 / 100000

/-- Exponent validity condition for row `r` of Table (3.2) (no `p ≥ q` assumption). -/
def DihedralRowValid : Fin 3 → ℕ → ℕ → Prop
  | ⟨0, _⟩, p, q => 5 ≤ p ∧ 3 ≤ q
  | ⟨1, _⟩, p, q => 7 ≤ p ∧ 3 ≤ q
  | ⟨2, _⟩, p, q => 5 ≤ p ∧ 5 ≤ q

/-- Positive root defining `R_D = (1/2) log Z` in `[OAI26beal, (3.4)]` (Section 3.1). -/
def IsDihedralRoot (α Z : ℝ) : Prop :=
  0 < Z ∧ Z ^ 3 = 3 * α ^ ((2 : ℝ) / 3) * Z + 4 - 2 * α

/-- Explicit dihedral projective-approximation hypothesis combining `[OAI26beal, (4.4), (4.6), §§5-6]`
    with the unformalized local-gain estimates of Sections 3.2, 3.3, and 3.5.
    (Section 3.1's structural divisibility, cubic root bound `R_D < 0.232`, Section 3.2's
    order-5 short-flag scaled-gain inequality `(3.4)`, and Sections 3.4-3.5's global assembly
    `(1.4)`, `(1.5)`, `(3.10)` are deduced in Lean given this hypothesis.) -/
def DihedralLocalComparison : Prop :=
  ∀ (x y p q : ℕ) (row : Fin 3),
    2 ≤ x → 2 ≤ y → p.Prime → q.Prime → 5 ≤ p → 3 ≤ q →
    x ^ p ≠ y ^ q →
    DihedralRowValid row p q →
    let A : ℕ := Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ))
    let M : ℕ := max (x ^ p) (y ^ q)
    2 ^ 13 * A ≤ M →
    let g : ℕ := Nat.gcd (x ^ p) (y ^ q)
    let a : ℕ := A / g
    let B0 : ℕ := x ^ p / g
    let C0 : ℕ := y ^ q / g
    ∃ (Z : ℝ) (lam : ℕ → ℝ),
      IsDihedralRoot ((A : ℝ) / (M : ℝ)) Z ∧
      dihedralRateS row * Real.log (B0 : ℝ) + dihedralRateT row * Real.log (C0 : ℝ) <
        Real.log ((M : ℝ) / (g : ℝ)) / 6 + Real.log Z / 2 +
          Real.log 3 / 4 - (256040 / 1000000 : ℝ) +
          ∑ ℓ ∈ (6 * a * g).primeFactors, lam ℓ * Real.log (ℓ : ℝ) ∧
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
            (ℓ ∣ g → row = 0 → lam ℓ ≤ 70 / 100))))

/-! ## 3. Section 4 Twelfth-Root Constants and Localized `[OAI26emw]` Input -/

/-- Second quadratic interval upper endpoint `b_* = 1 + √(5/8)` (eq. (4.13)). -/
noncomputable def bStar : ℝ :=
  1 + Real.sqrt (5 / 8)

/-- Second quadratic interval lower endpoint `a_* = 3 / (8 b_*)` (eq. (4.13)). -/
noncomputable def aStar : ℝ :=
  3 / (8 * bStar)

/-- Archimedean constant `B_* = log(8 b_*^2 / 3)` (eq. (4.13)). -/
noncomputable def BStar : ℝ :=
  Real.log (8 * bStar ^ 2 / 3)

/-- Normalization factor `R_* = 8 b_* / 3 - 1 / b_*` (eq. (4.13)). -/
noncomputable def RStar : ℝ :=
  8 * bStar / 3 - 1 / bStar

/-- Spectral constant `Θ_* = -0.9752` (eq. (4.13)). -/
noncomputable def ThetaStar : ℝ :=
  -(9752 / 10000)

/-- Active-place slope `Y_* = 2 - 2 / b_*` (Section 4.3). -/
noncomputable def YStar : ℝ :=
  2 - 2 / bStar

/-- Weight ratio upper bound `s_* = 2 / √3` (Section 4.3). -/
noncomputable def sStar : ℝ :=
  2 / Real.sqrt 3

/-- Normalized active gain `Q = Y_* / R_*` (eq. (4.14), proved equal to `1 - √(5/8)`). -/
noncomputable def QStar : ℝ :=
  YStar / RStar

/-- Product `P_{>3}(N)` of simple primes `ℓ > 3` with `v_ℓ(N) = 1` (Section 4.1). -/
def simplePrimesGt3 (N : ℕ) : ℕ :=
  ∏ ℓ ∈ N.primeFactors.filter (fun ℓ => 3 < ℓ ∧ padicValNat ℓ N = 1), ℓ

/-- Active-weight deduction `δ_2` at `ℓ = 2` (eq. (4.19)): `m_2` if `m_2 ≤ 4`, else `2`. -/
def delta2Loss (m2 : ℕ) : ℕ :=
  if m2 ≤ 4 then m2 else 2

/-- Active-weight deduction `δ_3` at `ℓ = 3` (eq. (4.19)): `m_3` if `m_3 ≤ 2`, else `1`. -/
def delta3Loss (m3 : ℕ) : ℕ :=
  if m3 ≤ 2 then m3 else 1

/-- Active-place sum `W = log N - log P_{>3}(N) - δ_2 log 2 - δ_3 log 3` (eq. (4.19)). -/
noncomputable def activeWeightW (N : ℕ) : ℝ :=
  Real.log (N : ℝ) - Real.log (simplePrimesGt3 N : ℝ) -
    (delta2Loss (padicValNat 2 N) : ℝ) * Real.log 2 -
    (delta3Loss (padicValNat 3 N) : ℝ) * Real.log 3

/-- Split height `h_sp = (1/12) log D + (1/2) log(1 + (U/D)^{1/6})` (eq. (4.12)). -/
noncomputable def splitHeightHsp (D U : ℕ) : ℝ :=
  Real.log (D : ℝ) / 12 +
    Real.log (1 + ((U : ℝ) / (D : ℝ)) ^ ((1 : ℝ) / 6)) / 2

/-- Inactive-place defect `Δ_ℓ` of Lemma 4.5 (vanishing at active places and at `ℓ > 3, ℓ ∤ DU`). -/
noncomputable def inactiveDefect (D U N ℓ : ℕ) : ℝ :=
  if ℓ = 2 then
    if 5 ≤ padicValNat 2 N then 0
    else if 2 ∣ D * U then 5 / 2 else 2
  else if ℓ = 3 then
    if 3 ≤ padicValNat 3 N then 0
    else if 3 ∣ D * U then 3 / 2 else 1
  else if 3 < ℓ then
    if ℓ ∣ D then max 0 (1 - (padicValNat ℓ D : ℝ) / 12)
    else if ℓ ∣ U then max 0 (1 - (padicValNat ℓ U : ℝ) / 12)
    else 0
  else 0

/-- Explicit cyclic twelfth-root spectral hypothesis combining `[OAI26emw, Theorem 3.5, Lemmas
    15.8-15.10, Definition 15.11, and Lemma 15.12]` with the unformalized local estimates of
    Lemmas 4.4 and 4.5 (eqs. (4.21) & (4.23)) on the domain `4 < M` (`M = (D/U)^{1/12}`, ensuring
    `D > U` and `ε ≤ 2/M < 1/2` when `d = 1`) together with the stability condition `ρ > R_*/2`.
    (Lemma 4.2, exact `Q = 1 - √(5/8)`, stability verification `ρ > R_*/2`, `d = 1` frame-error
    absorption, `L_2`/`L_3` bounds, prime-by-prime summation `(4.25)`, and the contradiction
    yielding Theorem 1.4 are deduced in Lean given this hypothesis.) -/
def EMWTwelfthRootInequality : Prop :=
  ∀ (A : ℤ) (x y p : ℕ),
    A ≠ 0 → p.Prime → 13 ≤ p → 1 ≤ x → 2 ≤ y →
    (x : ℤ) ^ 2 = (y : ℤ) ^ p + A →
    let X : ℕ := y ^ p
    let g : ℕ := Nat.gcd X A.natAbs
    let D : ℕ := X / g
    let U : ℕ := A.natAbs / g
    let N : ℕ := x ^ 2 / g
    let W : ℝ := activeWeightW N
    let hsp : ℝ := splitHeightHsp D U
    let M : ℝ := ((D : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 12)
    4 < M →
    RStar / 2 < W / 2 - sStar * (hsp + Real.log 2 / 2) →
    ∃ (d : ℕ) (eps : ℝ),
      1 ≤ d ∧ d ≤ 12 ∧
      (2 ≤ d → eps = 0) ∧
      (d = 1 → 0 ≤ eps ∧ eps ≤ 2 / M) ∧
      RStar * (QStar * W -
        ∑ ℓ ∈ (6 * D * U).primeFactors, inactiveDefect D U N ℓ * Real.log (ℓ : ℝ)) ≤
        RStar * (2 * hsp + Real.log ((12 * d : ℕ) : ℝ) + BStar + 4 * ThetaStar) +
          2 * eps * sStar * W

/-! ## 4. Section 5 Exact Finite-Search Certificate Predicates (`pillai_cert_156.cpp`) -/

/-- Search 1 (`high_pairs(90, 14) = ∅`, Section 5.1(1)): no distinct powers `x^p, y^q < 2^90`
    with prime exponents `p, q ≥ 5` and bases `x, y ≥ 2` differ by at most `14`. -/
def CertSearch1_HighPowers : Prop :=
  ∀ x y p q : ℕ, 2 ≤ x → 2 ≤ y → p.Prime → q.Prime → 5 ≤ p → 5 ≤ q →
    x ^ p < 2 ^ 90 → y ^ q < 2 ^ 90 → x ^ p ≠ y ^ q →
    14 < Int.natAbs ((x ^ p : ℤ) - (y ^ q : ℤ))

/-- Search 2 (`scan({"cube", 126, 7, 3, 14})`, Section 5.1(2), eq. (5.1)): for prime `e ≥ 7`,
    `z ≥ 2`, `z^e < 2^126`, and `y ≥ 2` with `1 ≤ |z^e - y^3| ≤ 14`, the sorted value pair is
    `(125, 128)` or `(2187, 2197)`. -/
def CertSearch2_CubesVsGe7 : Prop :=
  ∀ z e y : ℕ, 2 ≤ z → 2 ≤ y → e.Prime → 7 ≤ e →
    z ^ e < 2 ^ 126 →
    1 ≤ Int.natAbs ((z ^ e : ℤ) - (y ^ 3 : ℤ)) →
    Int.natAbs ((z ^ e : ℤ) - (y ^ 3 : ℤ)) ≤ 14 →
    (min (z ^ e) (y ^ 3), max (z ^ e) (y ^ 3)) = (125, 128) ∨
    (min (z ^ e) (y ^ 3), max (z ^ e) (y ^ 3)) = (2187, 2197)

/-- Search 3 (`fifth_pairs(2^43, δ)` for `1 ≤ |δ| ≤ 14`, Section 5.2, eq. (5.3)): for
    `2 ≤ z < 2^43` and `y ≥ 2` with `1 ≤ |z^5 - y^3| ≤ 14` (no coprimality restriction),
    the sorted value pair is `(27, 32)`. -/
def CertSearch3_FifthVsCubes : Prop :=
  ∀ z y : ℕ, 2 ≤ z → z < 2 ^ 43 → 2 ≤ y →
    1 ≤ Int.natAbs ((z ^ 5 : ℤ) - (y ^ 3 : ℤ)) →
    Int.natAbs ((z ^ 5 : ℤ) - (y ^ 3 : ℤ)) ≤ 14 →
    (min (z ^ 5) (y ^ 3), max (z ^ 5) (y ^ 3)) = (27, 32)

/-- Search 4 (`scan({"square", 433, 17, 2, 100})`, Section 5.1(4), eq. (5.2)): for prime
    `17 ≤ p ≤ 431`, `y ≥ 2`, `y^p < 2^433`, and `x ∈ ℤ` with `1 ≤ |x^2 - y^p| ≤ 100`, the sorted
    value pair is `(131044, 131072)`. -/
def CertSearch4_SquareVsGe17 : Prop :=
  ∀ (x : ℤ) (y p : ℕ), p.Prime → 17 ≤ p → p ≤ 431 → 2 ≤ y →
    y ^ p < 2 ^ 433 →
    1 ≤ Int.natAbs (x ^ 2 - (y : ℤ) ^ p) →
    Int.natAbs (x ^ 2 - (y : ℤ) ^ p) ≤ 100 →
    (min (x.natAbs ^ 2) (y ^ p), max (x.natAbs ^ 2) (y ^ p)) = (131044, 131072)

/-! ## 5. Section 6 External Literature Predicates -/

/-- Positive-shift Lebesgue–Nagell classification `[BMS06, Theorem 1 & §16]` for `1 ≤ k ≤ 14`
    (Proposition 6.3, Case 2). -/
def BMS06Classification : Prop :=
  ∀ k x y n : ℕ, 1 ≤ k → k ≤ 14 → 1 ≤ x → 2 ≤ y → 3 ≤ n →
    x ^ 2 + k = y ^ n → (x ^ 2, y ^ n) ∈ case2BMSPairsWithUnit

/-- Low-exponent negative-shift Lebesgue–Nagell classification from `[Bar10, Theorem 1.1 &
    Tables 1.2, A.1, A.2]` and `[BG15, BG15d]` for `1 ≤ k ≤ 14` and odd primes `p ≤ 13`
    (Proposition 6.3, Case 3; primes `p ≥ 17` are proved inside Lean via Theorem 1.2). -/
def BarrosLowExponentClassification : Prop :=
  ∀ k x y p : ℕ, 1 ≤ k → k ≤ 14 → 1 ≤ x → 2 ≤ y →
    p.Prime → 3 ≤ p → p ≤ 13 →
    x ^ 2 = y ^ p + k → (y ^ p, x ^ 2) ∈ case3BarrosLowPairs

/-- Explicit superelliptic bound `[BBGMOS23, Theorem 2.1(ii), (2.9)]` for the four fixed
    exponents `p ∈ {3, 5, 7, 11}` (Corollary 1.5(4), eq. (6.4)). -/
def BBGMOS23SuperellipticBound : Prop :=
  ∀ k X Y p : ℕ, 1 ≤ k → 2 ≤ X → 2 ≤ Y →
    p ∈ ({3, 5, 7, 11} : Finset ℕ) →
    (X ^ 2 + k = Y ^ p ∨ X ^ 2 = Y ^ p + k) →
    Real.log (X : ℝ) ≤ (12 : ℝ) ^ (112 * p ^ 3) * (k : ℝ) ^ (64 * p ^ 2)

end PillaiLebesgueNagell
