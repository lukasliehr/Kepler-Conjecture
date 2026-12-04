import Kepler.Analytic.Local.QuadM6

/-!
# Rotations about an axis (Section 7, Lemma `lateral motions` (3))

* `rvRot a σ s`: the rotation about the axis `ℝ a` with the rational parameter `s` (`σ = ±1` the sense), the map
  `latU` of `Local/QuadDeform.lean` applied to all points: it preserves the inner products (`rv_inner`), fixes the
  axis (`rv_axis`), is continuous in `s` and the identity at `s = 0`; `rv_dir`: if `σ det(a, x, b) > 0`, then
  `|R_s x - b|` decreases for small `s > 0`.

The monotonicity "684" used with these rotations is in `Local/Lat134.lean`.
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

/-- The rotation about the axis `ℝ a`. -/
noncomputable def rvRot (a : R3) (σ s : ℝ) (x : R3) : R3 := latU x (perpTo a x) ((σ / ‖a‖) • cross a x) s

theorem rv_zero (a : R3) (σ : ℝ) (x : R3) : rvRot a σ 0 x = x := by simp [rvRot, latU]

theorem rv_cont (a : R3) (σ : ℝ) (x : R3) : Continuous fun s => rvRot a σ s x := by
  have h1 : Continuous fun s : ℝ => -(2 * s ^ 2) / (1 + s ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun s => by positivity)
  have h2 : Continuous fun s : ℝ => 2 * s / (1 + s ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun s => by positivity)
  exact (continuous_const.add (h1.smul continuous_const)).add (h2.smul continuous_const)

/-- **The rotation preserves the inner products.** -/
theorem rv_inner {a : R3} (ha : a ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (s : ℝ) (x y : R3) :
    ⟪rvRot a σ s x, rvRot a σ s y⟫ = ⟪x, y⟫ := by
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have h1s : (1 + s ^ 2) ≠ 0 := by positivity
  have e1 : ⟪x, perpTo a y⟫ = (‖a‖ ^ 2 * ⟪x, y⟫ - ⟪a, x⟫ * ⟪a, y⟫) / ‖a‖ ^ 2 := by
    simp only [perpTo, inner_sub_right, real_inner_smul_right, real_inner_comm a x]
    field_simp
  have e2 : ⟪perpTo a x, y⟫ = (‖a‖ ^ 2 * ⟪x, y⟫ - ⟪a, x⟫ * ⟪a, y⟫) / ‖a‖ ^ 2 := by
    simp only [perpTo, inner_sub_left, real_inner_smul_left]
    field_simp
  have e3 := inner_perpTo a x y ha
  have e4 : ⟪x, cross a y⟫ = det3 a y x := (det3_eq_inner_cross a y x).symm
  have e5 : ⟪cross a x, y⟫ = -det3 a y x := by
    rw [real_inner_comm, ← det3_eq_inner_cross, det3_swap23]
  have e6 : ⟪perpTo a x, cross a y⟫ = det3 a y x := by
    simp only [perpTo, inner_sub_left, real_inner_smul_left, inner_cross_left, mul_zero, sub_zero]
    exact e4
  have e7 : ⟪cross a x, perpTo a y⟫ = -det3 a y x := by
    have h0 : ⟪cross a x, a⟫ = 0 := by rw [real_inner_comm]; exact inner_cross_left a x
    simp only [perpTo, inner_sub_right, real_inner_smul_right, h0, mul_zero, sub_zero]
    exact e5
  have e8 : ⟪cross a x, cross a y⟫ = ‖a‖ ^ 2 * ⟪x, y⟫ - ⟪a, x⟫ * ⟪a, y⟫ := by
    rw [inner_cross_cross, real_inner_self_eq_norm_sq, real_inner_comm x a]
    ring
  simp only [rvRot, latU, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, e1, e2, e3,
    e4, e5, e6, e7, e8]
  rcases hσ with rfl | rfl
  · field_simp
    ring
  · field_simp
    ring

/-- **The rotation fixes the axis.** -/
theorem rv_axis {a : R3} (ha : a ≠ 0) (σ s : ℝ) (x : R3) : ⟪a, rvRot a σ s x⟫ = ⟪a, x⟫ := by
  simp only [rvRot, latU, inner_add_right, real_inner_smul_right, inner_perpTo_self a x ha, inner_cross_left]
  ring

theorem rv_norm {a : R3} (ha : a ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (s : ℝ) (x : R3) :
    ‖rvRot a σ s x‖ = ‖x‖ := by
  have h := rv_inner ha hσ s x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  rw [← Real.sqrt_sq (norm_nonneg (rvRot a σ s x)), h, Real.sqrt_sq (norm_nonneg x)]

theorem rv_dist {a : R3} (ha : a ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (s : ℝ) (x y : R3) :
    dist (rvRot a σ s x) (rvRot a σ s y) = dist x y := by
  have h : dist (rvRot a σ s x) (rvRot a σ s y) ^ 2 = dist x y ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, rv_norm ha hσ, rv_norm ha hσ,
      rv_inner ha hσ]
  rw [← Real.sqrt_sq dist_nonneg, h, Real.sqrt_sq dist_nonneg]

theorem rv_dist_axis {a : R3} (ha : a ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (s : ℝ) (x : R3) :
    dist a (rvRot a σ s x) = dist a x := by
  have h : dist a (rvRot a σ s x) ^ 2 = dist a x ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, rv_norm ha hσ, rv_axis ha]
  rw [← Real.sqrt_sq dist_nonneg, h, Real.sqrt_sq dist_nonneg]

/-- **The direction of the rotation**: if `σ det(a, x, b) > 0`, then `|R_s x - b|` decreases for small `s > 0`. -/
theorem rv_dir {a x b : R3} (ha : a ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσd : 0 < σ * det3 a x b) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (rvRot a σ s x) b < dist x b := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hrb : 0 < ⟪(σ / ‖a‖) • cross a x, b⟫ := by
    rw [real_inner_smul_left, real_inner_comm, ← det3_eq_inner_cross, div_mul_eq_mul_div]
    exact div_pos hσd hna
  have hcont : Continuous fun s : ℝ => ⟪(σ / ‖a‖) • cross a x, b⟫ - s * ⟪perpTo a x, b⟫ := by fun_prop
  have h0 : (0 : ℝ) < (fun s : ℝ => ⟪(σ / ‖a‖) • cross a x, b⟫ - s * ⟪perpTo a x, b⟫) 0 := by
    simpa using hrb
  filter_upwards [q4_evF nhdsWithin_le_nhds hcont h0, self_mem_nhdsWithin] with s hs1 hs2
  have hs : 0 < s := hs2
  have h1s : (1 + s ^ 2) ≠ 0 := by positivity
  have hsq : dist (rvRot a σ s x) b ^ 2 = dist x b ^ 2 -
      2 * ((2 * s / (1 + s ^ 2)) * (⟪(σ / ‖a‖) • cross a x, b⟫ - s * ⟪perpTo a x, b⟫)) := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, rv_norm ha hσ]
    simp only [rvRot, latU, inner_add_left, real_inner_smul_left]
    field_simp
    ring
  have hp : 0 < (2 * s / (1 + s ^ 2)) * (⟪(σ / ‖a‖) • cross a x, b⟫ - s * ⟪perpTo a x, b⟫) :=
    mul_pos (by positivity) hs1
  have h2 : dist (rvRot a σ s x) b ^ 2 < dist x b ^ 2 := by rw [hsq]; linarith
  nlinarith [dist_nonneg (x := rvRot a σ s x) (y := b), dist_nonneg (x := x) (y := b)]

end Kepler

#print axioms Kepler.rv_inner
#print axioms Kepler.rv_dir
