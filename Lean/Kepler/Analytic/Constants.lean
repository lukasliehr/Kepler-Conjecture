import Kepler.Ineq.Functions
import Kepler.Nonlinear.AtanReal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# The constants of the text (Section 1)

`h₀ = 1.26`, the function `L`, and the constants `σ₀ = sol0`, `τ₀ = tau0`, `m₁ = mm1`, `m₂ = mm2` of the list
(`Kepler/Ineq/Functions.lean`), with the facts that the text uses: `τ₀ > 0`, `m₂ > 0` (that is `6 σ₀ > π`) and
`8 m₁ - 96 m₂ = 4 √2` (equation `m1m2`).
-/

namespace Kepler

open scoped Real
open Ineq

/-- `h₀ = 1.26`. -/
noncomputable def h0 : ℝ := 1.26

/-- `L(h) = (h₀ - h) / (h₀ - 1)` for `h ≤ h₀`, and `0` for `h ≥ h₀`. -/
noncomputable def Lfun (h : ℝ) : ℝ := if h ≤ h0 then (h0 - h) / (h0 - 1) else 0

theorem Lfun_of_le {h : ℝ} (hh : h ≤ h0) : Lfun h = (h0 - h) / (h0 - 1) := if_pos hh

theorem Lfun_of_ge {h : ℝ} (hh : h0 ≤ h) : Lfun h = 0 := by
  unfold Lfun
  split_ifs with h1
  · have : h = h0 := le_antisymm h1 hh
    rw [this, sub_self, zero_div]
  · rfl

theorem Lfun_nonneg (h : ℝ) : 0 ≤ Lfun h := by
  unfold Lfun h0
  split_ifs with h1
  · apply div_nonneg
    · norm_num
      linarith
    · norm_num
  · exact le_rfl

theorem Lfun_le_one {h : ℝ} (hh : 1 ≤ h) : Lfun h ≤ 1 := by
  unfold Lfun h0
  split_ifs with h1
  · rw [div_le_one (by norm_num)]
    linarith
  · norm_num

/-! ## `σ₀`, `τ₀`, `m₁`, `m₂` -/

private theorem sqrt8_pos' : 0 < sqrt8 := Real.sqrt_pos.mpr (by norm_num)

private theorem sqrt8_mul_self' : sqrt8 * sqrt8 = 8 := Real.mul_self_sqrt (by norm_num)

private theorem arctan_inv_sqrt8' : Real.arctan sqrt8⁻¹ = π / 2 - Real.arctan sqrt8 :=
  Real.arctan_inv_of_pos sqrt8_pos'

/-- Bounds for `arctan (1 / √8)`: `w - w³/3 ≤ arctan w ≤ w - w³/3 + w⁵/5` with `w² = 1/8`. -/
private theorem arctan_w_bounds :
    sqrt8⁻¹ * (1 - 1 / 24) - sqrt8⁻¹ * (1 / 320) ≤ Real.arctan sqrt8⁻¹ ∧
      Real.arctan sqrt8⁻¹ ≤ sqrt8⁻¹ * (1 - 1 / 24 + 1 / 320) := by
  set w := sqrt8⁻¹ with hw
  have hwpos : 0 < w := inv_pos.mpr sqrt8_pos'
  have hw2 : w * w = 1 / 8 := by
    rw [hw, ← mul_inv, sqrt8_mul_self']
    norm_num
  have h := Kepler.Nonlinear.arctan_sub_atanPoly_le 1 hwpos.le
  have hp : Kepler.Nonlinear.atanPoly 1 w = w - w ^ 3 / 3 := by
    simp [Kepler.Nonlinear.atanPoly, Finset.sum_range_succ]
    ring
  rw [hp] at h
  have h3 : w ^ 3 = w * (1 / 8) := by rw [pow_succ, sq, hw2]; ring
  have h5 : w ^ (2 * 1 + 3) = w * (1 / 64) := by
    rw [show 2 * 1 + 3 = 1 + 2 + 2 by norm_num, pow_add, pow_add, pow_one, sq, hw2]
    ring
  rw [h3, h5] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> push_cast at hl hu <;> nlinarith

/-- `w = 1/√8 < 0.3536`. -/
private theorem w_lt : sqrt8⁻¹ < 0.3536 := by
  have hwpos : 0 < sqrt8⁻¹ := inv_pos.mpr sqrt8_pos'
  have hw2 : sqrt8⁻¹ * sqrt8⁻¹ = 1 / 8 := by
    rw [← mul_inv, sqrt8_mul_self']
    norm_num
  nlinarith

private theorem w_gt : 0.3535 < sqrt8⁻¹ := by
  have hwpos : 0 < sqrt8⁻¹ := inv_pos.mpr sqrt8_pos'
  have hw2 : sqrt8⁻¹ * sqrt8⁻¹ = 1 / 8 := by
    rw [← mul_inv, sqrt8_mul_self']
    norm_num
  nlinarith

/-- `σ₀ = π/2 - 3 arctan (1/√8)`. -/
theorem sol0_eq : sol0 = π / 2 - 3 * Real.arctan sqrt8⁻¹ := by
  unfold sol0
  rw [arctan_inv_sqrt8']
  ring

/-- `0.55 < σ₀ < 0.558`. -/
theorem sol0_bounds : 0.55 < sol0 ∧ sol0 < 0.558 := by
  obtain ⟨hl, hu⟩ := arctan_w_bounds
  have h1 := w_lt
  have h2 := w_gt
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  rw [sol0_eq]
  constructor <;> nlinarith

/-- **`τ₀ = 4π - 20 σ₀ > 0`.** -/
theorem tau0_pos' : 0 < tau0 := by
  obtain ⟨h1, h2⟩ := sol0_bounds
  have hp := Real.pi_gt_d2
  unfold tau0
  linarith

/-- **`m₂ > 0`**, that is `6 σ₀ > π`. -/
theorem mm2_pos : 0 < mm2 := by
  obtain ⟨h1, h2⟩ := sol0_bounds
  have hp := Real.pi_lt_d2
  have ht := tau0_pos'
  unfold mm2
  apply div_pos
  · apply mul_pos
    · linarith
    · exact Real.sqrt_pos.mpr (by norm_num)
  · linarith

/-- **`8 m₁ - 96 m₂ = 4 √2`** (equation `m1m2` of the text). -/
theorem mm1_mm2 : 8 * mm1 - 96 * mm2 = 4 * Real.sqrt 2 := by
  have ht := tau0_pos'
  have h8 : sqrt8 = 2 * sqrt2 := by
    unfold sqrt8 sqrt2
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  unfold mm1 mm2
  rw [h8]
  unfold sqrt2
  have ht' : tau0 = 4 * π - 20 * sol0 := rfl
  field_simp
  rw [ht']
  ring

end Kepler
