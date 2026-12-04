import Kepler.Analytic.Cells.EntryLemmas
import Kepler.Ineq.Statements

/-!
# Lemmas for the generated derivations from families of entries

The disjuncts of the entries that do not contain `γ₄`, in the form in which the entries state them (for
`xᵢ = yᵢ²`): the circumradius alternative `R² > 2` (`rad_contra`, `rad_contra'`), the alternative of
`GLFVCVK4` that all edges other than the spine are close to `2` (`quarter_of_norm`), and the `η`-alternatives.
Also `e8p`, the term `8 m₁` in the weighted form of the entries.
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-- The alternative `R² > 2` of an entry contradicts `R² < 2`. -/
theorem rad_contra {y1 y2 y3 y4 y5 y6 : ℝ} (hR : rad2 y1 y2 y3 y4 y5 y6 < 2)
    (H : unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * 2 +
      rad2_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * -1 < 0) : False := by
  unfold rad2 at hR
  simp only [unit6] at H
  linarith

/-- The alternative of `GLFVCVK4`: `(y₁ - h₋ - h₊)² + Σ_{j ≥ 2} (y_j - 2)² < (h₊ - h₋)²` makes all edges other than
the spine shorter than `2 + (h₊ - h₋) < 2 h₋`. -/
theorem quarter_of_norm {y1 y2 y3 y4 y5 y6 : ℝ} (n1 : 0 ≤ y1) (n2 : 0 ≤ y2) (n3 : 0 ≤ y3) (n4 : 0 ≤ y4)
    (n5 : 0 ≤ y5) (n6 : 0 ≤ y6) (a2 : 2 ≤ y2) (a3 : 2 ≤ y3) (a4 : 2 ≤ y4) (a5 : 2 ≤ y5) (a6 : 2 ≤ y6)
    (H : norm2hh_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
        unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * 1.3254 * -1.3254 +
        unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * 1.3254 * hminus +
        unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * hminus * 1.3254 +
        unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * hminus * -hminus < 0) :
    Quarter y2 y3 y4 y5 y6 := by
  simp only [norm2hh_x, unit6, Real.sqrt_sq n1, Real.sqrt_sq n2, Real.sqrt_sq n3, Real.sqrt_sq n4,
    Real.sqrt_sq n5, Real.sqrt_sq n6] at H
  have hmb := hm_bounds
  have h0 : 0 ≤ (y1 - hminus - 1.3254) ^ 2 := sq_nonneg _
  have k2 := sq_nonneg (y2 - 2)
  have k3 := sq_nonneg (y3 - 2)
  have k4 := sq_nonneg (y4 - 2)
  have k5 := sq_nonneg (y5 - 2)
  have k6 := sq_nonneg (y6 - 2)
  have hd : (1.3254 - hminus) ^ 2 < 0.0937 ^ 2 := by
    have : 1.3254 - hminus < 0.0937 := by linarith
    have : 0 < 1.3254 - hminus := by linarith
    nlinarith
  have bound : ∀ y : ℝ, 2 ≤ y → (y - 2) ^ 2 < 0.0937 ^ 2 → y < 2 * hm := by
    intro y hy h
    have : y - 2 < 0.0937 := by nlinarith
    linarith
  refine ⟨bound y2 a2 (by nlinarith), bound y3 a3 (by nlinarith), bound y4 a4 (by nlinarith),
    bound y5 a5 (by nlinarith), bound y6 a6 (by nlinarith)⟩

/-- The term `8 m₁` in the weighted form of the entries. -/
theorem e8p (u : ℝ) :
    u * 8 * π * const1 * Ineq.sqrt8 * (1 / (4 * π + 20 * π * -const1)) = 8 * Ineq.mm1 * u := by
  rw [tau0_eq']
  have ht : Ineq.tau0 ≠ 0 := tau0_pos'.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold const1 Ineq.mm1
  field_simp

end Cells

end Kepler
