import Kepler.Analytic.Cells.OpenQ13Base

/-!
# (Q13): the cell entries of `OXLZLEZ 6346351218 i n` as inequalities for `g`

Written by `gen/gen_q13.py`. The body of each of the 184 cell entries is one of six texts for `γ₄` (the
`β`-cell `i = 1`, with the bump terms, or a quarter `i = 2, 3, 4`; the spine `y₁` and, for the `β`-cell, the
opposite edge `y₄` below or above `2 h₀ = 2.52`) followed by the linear tail
`p dih + q √x₁ + r₂ √x₂ + r₃ √x₃ + r₅ √x₅ + r₆ √x₆ + s`. The lemmas below take the body for `xᵢ = yᵢ²` with
the coefficients as variables and give `p dih + q y₁ + … + s < γ₄/2 + β` (`β`-cell) or `< γ₄` (quarter).
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-- A cell entry of type `oxB_LH`. -/
theorem oxB_LH {y1 y2 y3 y4 y5 y6 P Q R2 R3 R5 R6 S : ℝ} (n1 : 0 ≤ y1) (n2 : 0 ≤ y2) (n3 : 0 ≤ y3)
    (n4 : 0 ≤ y4) (n5 : 0 ≤ y5) (n6 : 0 ≤ y6) (c1 : y1 ≤ 2 * 1.26) (c4 : 2 * 1.26 ≤ y4) (c2 : y2 ≤ 2 * 1.26)
    (c3 : y3 ≤ 2 * 1.26) (c5 : y5 ≤ 2 * 1.26) (c6 : y6 ≤ 2 * 1.26)
    (H : (((((((((((vol_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (-((1 : ℝ) / (2 : ℝ)))) + (((((((unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (8 : ℝ)) * Real.pi) * (sol0 / Real.pi)) * sqrt8) * ((1 : ℝ) / (((4 : ℝ) * Real.pi) + (((20 : ℝ) * Real.pi) * (-(sol0 / Real.pi)))))) * (-((1 : ℝ) / (2 : ℝ))))) + (((gchi (Real.sqrt (y1 ^ 2))) * (dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y2 ^ 2))) * (dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y3 ^ 2))) * (dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + ((((((((dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (4 : ℝ)) * Real.pi) * (sol0 / Real.pi)) * sqrt8) * ((1 : ℝ) / (((4 : ℝ) * Real.pi) + (((20 : ℝ) * Real.pi) * (-(sol0 / Real.pi)))))) * ((1 : ℝ) / Real.pi)) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y5 ^ 2))) * (dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y6 ^ 2))) * (dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + ((halfbump_x1 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (-(1 : ℝ)))) + (halfbump_x4 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) + dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * P + sqrt_x1 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * Q + sqrt_x2 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R2 + sqrt_x3 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R3 + sqrt_x5 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R5 + sqrt_x6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R6 + unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * S < 0) :
    dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * P + y1 * Q + y2 * R2 + y3 * R3 + y5 * R5 + y6 * R6 + S <
      gamma4 y1 y2 y3 y4 y5 y6 / 2 + (bump (y1 / 2) - bump (y4 / 2)) := by
  simp only [unit6, sqrt_x1, sqrt_x2, sqrt_x3, sqrt_x5, sqrt_x6, halfbump_x1, halfbump_x4,
    ox8h, ox4h, Real.sqrt_sq n1, Real.sqrt_sq n2, Real.sqrt_sq n3, Real.sqrt_sq n4, Real.sqrt_sq n5, Real.sqrt_sq n6] at H
  rw [← cf_low c1, ← cf_low c2, ← cf_low c3, ← cf_low c5, ← cf_low c6] at H
  rw [gamma4_eq, cf_high c4]
  linarith

/-- A cell entry of type `oxB_LL`. -/
theorem oxB_LL {y1 y2 y3 y4 y5 y6 P Q R2 R3 R5 R6 S : ℝ} (n1 : 0 ≤ y1) (n2 : 0 ≤ y2) (n3 : 0 ≤ y3)
    (n4 : 0 ≤ y4) (n5 : 0 ≤ y5) (n6 : 0 ≤ y6) (c1 : y1 ≤ 2 * 1.26) (c4 : y4 ≤ 2 * 1.26) (c2 : y2 ≤ 2 * 1.26)
    (c3 : y3 ≤ 2 * 1.26) (c5 : y5 ≤ 2 * 1.26) (c6 : y6 ≤ 2 * 1.26)
    (H : (((((((((((vol_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (-((1 : ℝ) / (2 : ℝ)))) + (((((((unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (8 : ℝ)) * Real.pi) * (sol0 / Real.pi)) * sqrt8) * ((1 : ℝ) / (((4 : ℝ) * Real.pi) + (((20 : ℝ) * Real.pi) * (-(sol0 / Real.pi)))))) * (-((1 : ℝ) / (2 : ℝ))))) + (((gchi (Real.sqrt (y1 ^ 2))) * (dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y2 ^ 2))) * (dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y3 ^ 2))) * (dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y4 ^ 2))) * (dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y5 ^ 2))) * (dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y6 ^ 2))) * (dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + ((halfbump_x1 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (-(1 : ℝ)))) + (halfbump_x4 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) + dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * P + sqrt_x1 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * Q + sqrt_x2 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R2 + sqrt_x3 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R3 + sqrt_x5 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R5 + sqrt_x6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R6 + unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * S < 0) :
    dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * P + y1 * Q + y2 * R2 + y3 * R3 + y5 * R5 + y6 * R6 + S <
      gamma4 y1 y2 y3 y4 y5 y6 / 2 + (bump (y1 / 2) - bump (y4 / 2)) := by
  simp only [unit6, sqrt_x1, sqrt_x2, sqrt_x3, sqrt_x5, sqrt_x6, halfbump_x1, halfbump_x4,
    ox8h, Real.sqrt_sq n1, Real.sqrt_sq n2, Real.sqrt_sq n3, Real.sqrt_sq n4, Real.sqrt_sq n5, Real.sqrt_sq n6] at H
  rw [← cf_low c1, ← cf_low c2, ← cf_low c3, ← cf_low c5, ← cf_low c6, ← cf_low c4] at H
  rw [gamma4_eq]
  linarith

/-- A cell entry of type `oxB_HH`. -/
theorem oxB_HH {y1 y2 y3 y4 y5 y6 P Q R2 R3 R5 R6 S : ℝ} (n1 : 0 ≤ y1) (n2 : 0 ≤ y2) (n3 : 0 ≤ y3)
    (n4 : 0 ≤ y4) (n5 : 0 ≤ y5) (n6 : 0 ≤ y6) (c1 : 2 * 1.26 ≤ y1) (c4 : 2 * 1.26 ≤ y4) (c2 : y2 ≤ 2 * 1.26)
    (c3 : y3 ≤ 2 * 1.26) (c5 : y5 ≤ 2 * 1.26) (c6 : y6 ≤ 2 * 1.26)
    (H : (((((((((((vol_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (-((1 : ℝ) / (2 : ℝ)))) + (((((((unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (8 : ℝ)) * Real.pi) * (sol0 / Real.pi)) * sqrt8) * ((1 : ℝ) / (((4 : ℝ) * Real.pi) + (((20 : ℝ) * Real.pi) * (-(sol0 / Real.pi)))))) * (-((1 : ℝ) / (2 : ℝ))))) + ((((((((dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (4 : ℝ)) * Real.pi) * (sol0 / Real.pi)) * sqrt8) * ((1 : ℝ) / (((4 : ℝ) * Real.pi) + (((20 : ℝ) * Real.pi) * (-(sol0 / Real.pi)))))) * ((1 : ℝ) / Real.pi)) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y2 ^ 2))) * (dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y3 ^ 2))) * (dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + ((((((((dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (4 : ℝ)) * Real.pi) * (sol0 / Real.pi)) * sqrt8) * ((1 : ℝ) / (((4 : ℝ) * Real.pi) + (((20 : ℝ) * Real.pi) * (-(sol0 / Real.pi)))))) * ((1 : ℝ) / Real.pi)) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y5 ^ 2))) * (dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y6 ^ 2))) * (dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + ((halfbump_x1 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (-(1 : ℝ)))) + (halfbump_x4 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) + dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * P + sqrt_x1 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * Q + sqrt_x2 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R2 + sqrt_x3 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R3 + sqrt_x5 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R5 + sqrt_x6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R6 + unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * S < 0) :
    dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * P + y1 * Q + y2 * R2 + y3 * R3 + y5 * R5 + y6 * R6 + S <
      gamma4 y1 y2 y3 y4 y5 y6 / 2 + (bump (y1 / 2) - bump (y4 / 2)) := by
  simp only [unit6, sqrt_x1, sqrt_x2, sqrt_x3, sqrt_x5, sqrt_x6, halfbump_x1, halfbump_x4,
    ox8h, ox4h, Real.sqrt_sq n1, Real.sqrt_sq n2, Real.sqrt_sq n3, Real.sqrt_sq n4, Real.sqrt_sq n5, Real.sqrt_sq n6] at H
  rw [← cf_low c2, ← cf_low c3, ← cf_low c5, ← cf_low c6] at H
  rw [gamma4_eq, cf_high c1, cf_high c4]
  linarith

/-- A cell entry of type `oxB_HL`. -/
theorem oxB_HL {y1 y2 y3 y4 y5 y6 P Q R2 R3 R5 R6 S : ℝ} (n1 : 0 ≤ y1) (n2 : 0 ≤ y2) (n3 : 0 ≤ y3)
    (n4 : 0 ≤ y4) (n5 : 0 ≤ y5) (n6 : 0 ≤ y6) (c1 : 2 * 1.26 ≤ y1) (c4 : y4 ≤ 2 * 1.26) (c2 : y2 ≤ 2 * 1.26)
    (c3 : y3 ≤ 2 * 1.26) (c5 : y5 ≤ 2 * 1.26) (c6 : y6 ≤ 2 * 1.26)
    (H : (((((((((((vol_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (-((1 : ℝ) / (2 : ℝ)))) + (((((((unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (8 : ℝ)) * Real.pi) * (sol0 / Real.pi)) * sqrt8) * ((1 : ℝ) / (((4 : ℝ) * Real.pi) + (((20 : ℝ) * Real.pi) * (-(sol0 / Real.pi)))))) * (-((1 : ℝ) / (2 : ℝ))))) + ((((((((dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (4 : ℝ)) * Real.pi) * (sol0 / Real.pi)) * sqrt8) * ((1 : ℝ) / (((4 : ℝ) * Real.pi) + (((20 : ℝ) * Real.pi) * (-(sol0 / Real.pi)))))) * ((1 : ℝ) / Real.pi)) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y2 ^ 2))) * (dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y3 ^ 2))) * (dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y4 ^ 2))) * (dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y5 ^ 2))) * (dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + (((gchi (Real.sqrt (y6 ^ 2))) * (dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) * ((1 : ℝ) / (2 : ℝ)))) + ((halfbump_x1 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (-(1 : ℝ)))) + (halfbump_x4 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) + dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * P + sqrt_x1 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * Q + sqrt_x2 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R2 + sqrt_x3 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R3 + sqrt_x5 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R5 + sqrt_x6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R6 + unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * S < 0) :
    dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * P + y1 * Q + y2 * R2 + y3 * R3 + y5 * R5 + y6 * R6 + S <
      gamma4 y1 y2 y3 y4 y5 y6 / 2 + (bump (y1 / 2) - bump (y4 / 2)) := by
  simp only [unit6, sqrt_x1, sqrt_x2, sqrt_x3, sqrt_x5, sqrt_x6, halfbump_x1, halfbump_x4,
    ox8h, ox4h, Real.sqrt_sq n1, Real.sqrt_sq n2, Real.sqrt_sq n3, Real.sqrt_sq n4, Real.sqrt_sq n5, Real.sqrt_sq n6] at H
  rw [← cf_low c2, ← cf_low c3, ← cf_low c5, ← cf_low c6, ← cf_low c4] at H
  rw [gamma4_eq, cf_high c1]
  linarith

/-- A cell entry of type `oxQ_L`. -/
theorem oxQ_L {y1 y2 y3 y4 y5 y6 P Q R2 R3 R5 R6 S : ℝ} (n1 : 0 ≤ y1) (n2 : 0 ≤ y2) (n3 : 0 ≤ y3)
    (n4 : 0 ≤ y4) (n5 : 0 ≤ y5) (n6 : 0 ≤ y6) (c1 : y1 ≤ 2 * 1.26) (c4 : y4 ≤ 2 * 1.26) (c2 : y2 ≤ 2 * 1.26)
    (c3 : y3 ≤ 2 * 1.26) (c5 : y5 ≤ 2 * 1.26) (c6 : y6 ≤ 2 * 1.26)
    (H : (((((((((vol_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (-(1 : ℝ))) + ((((((unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (8 : ℝ)) * Real.pi) * (sol0 / Real.pi)) * sqrt8) * (-((1 : ℝ) / (((4 : ℝ) * Real.pi) + (((20 : ℝ) * Real.pi) * (-(sol0 / Real.pi)))))))) + ((gchi (Real.sqrt (y1 ^ 2))) * (dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)))) + ((gchi (Real.sqrt (y2 ^ 2))) * (dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)))) + ((gchi (Real.sqrt (y3 ^ 2))) * (dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)))) + ((gchi (Real.sqrt (y4 ^ 2))) * (dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)))) + ((gchi (Real.sqrt (y5 ^ 2))) * (dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)))) + ((gchi (Real.sqrt (y6 ^ 2))) * (dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)))) + dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * P + sqrt_x1 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * Q + sqrt_x2 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R2 + sqrt_x3 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R3 + sqrt_x5 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R5 + sqrt_x6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R6 + unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * S < 0) :
    dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * P + y1 * Q + y2 * R2 + y3 * R3 + y5 * R5 + y6 * R6 + S <
      gamma4 y1 y2 y3 y4 y5 y6 := by
  simp only [unit6, sqrt_x1, sqrt_x2, sqrt_x3, sqrt_x5, sqrt_x6, ox8q, Real.sqrt_sq n1,
    Real.sqrt_sq n2, Real.sqrt_sq n3, Real.sqrt_sq n4, Real.sqrt_sq n5, Real.sqrt_sq n6] at H
  rw [← cf_low c1, ← cf_low c2, ← cf_low c3, ← cf_low c5, ← cf_low c6, ← cf_low c4] at H
  rw [gamma4_eq]
  linarith

/-- A cell entry of type `oxQ_H`. -/
theorem oxQ_H {y1 y2 y3 y4 y5 y6 P Q R2 R3 R5 R6 S : ℝ} (n1 : 0 ≤ y1) (n2 : 0 ≤ y2) (n3 : 0 ≤ y3)
    (n4 : 0 ≤ y4) (n5 : 0 ≤ y5) (n6 : 0 ≤ y6) (c1 : 2 * 1.26 ≤ y1) (c4 : y4 ≤ 2 * 1.26) (c2 : y2 ≤ 2 * 1.26)
    (c3 : y3 ≤ 2 * 1.26) (c5 : y5 ≤ 2 * 1.26) (c6 : y6 ≤ 2 * 1.26)
    (H : (((((((((vol_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (-(1 : ℝ))) + ((((((unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (8 : ℝ)) * Real.pi) * (sol0 / Real.pi)) * sqrt8) * (-((1 : ℝ) / (((4 : ℝ) * Real.pi) + (((20 : ℝ) * Real.pi) * (-(sol0 / Real.pi)))))))) + (((((((dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) * (4 : ℝ)) * Real.pi) * (sol0 / Real.pi)) * sqrt8) * ((1 : ℝ) / (((4 : ℝ) * Real.pi) + (((20 : ℝ) * Real.pi) * (-(sol0 / Real.pi)))))) * ((1 : ℝ) / Real.pi))) + ((gchi (Real.sqrt (y2 ^ 2))) * (dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)))) + ((gchi (Real.sqrt (y3 ^ 2))) * (dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)))) + ((gchi (Real.sqrt (y4 ^ 2))) * (dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)))) + ((gchi (Real.sqrt (y5 ^ 2))) * (dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)))) + ((gchi (Real.sqrt (y6 ^ 2))) * (dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)))) + dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * P + sqrt_x1 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * Q + sqrt_x2 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R2 + sqrt_x3 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R3 + sqrt_x5 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R5 + sqrt_x6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * R6 + unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * S < 0) :
    dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * P + y1 * Q + y2 * R2 + y3 * R3 + y5 * R5 + y6 * R6 + S <
      gamma4 y1 y2 y3 y4 y5 y6 := by
  simp only [unit6, sqrt_x1, sqrt_x2, sqrt_x3, sqrt_x5, sqrt_x6, ox8q, ox4q,
    Real.sqrt_sq n1, Real.sqrt_sq n2, Real.sqrt_sq n3, Real.sqrt_sq n4, Real.sqrt_sq n5, Real.sqrt_sq n6] at H
  rw [← cf_low c2, ← cf_low c3, ← cf_low c5, ← cf_low c6, ← cf_low c4] at H
  rw [gamma4_eq, cf_high c1]
  linarith

end Cells

end Kepler
