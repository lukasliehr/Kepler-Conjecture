import Kepler.Nonlinear.AtanReal
import Kepler.Analytic.Tame.Corner

/-!
# Arc tangents for Lemma `quadtab`

* Lemma `CM` (3) in the form used in the proof of Lemma `quadtab`: if `Δ₄ > 0` and `4 x₁ Δ < b Δ₄²`, then the
  dihedral angle is `< arctan √b` (`dihatn_lt_arctan_sqrt`); if `Δ₄ < 0` and `4 x₁ Δ < b Δ₄²`, then
  `π - dih < arctan √b` (`pi_sub_dihatn_lt_arctan_sqrt`).
* The constants `arctan √b < c` of the text (`(b, c) = (396.09, π - 1.621)`, `(3.418, 1.075)`, `(38, 1.41)`,
  `(4.05, 1.11)`, `(2.9, 1.04)`, `(1.914, 0.945)`, `(6.8158, 1.205)`, `(0.833, 0.74)`), from the series of the arc
  tangent with its remainder (`Kepler.Nonlinear.arctan_sub_atanPoly_le`) after the reductions
  `arctan s = π/2 - arctan s⁻¹` and `arctan s = π/4 + arctan ((s - 1)/(s + 1))`.
-/

namespace Kepler

open Real Kepler.Nonlinear

/-! ## Lemma `CM` (3) -/

theorem dihatn_lt_arctan_sqrt {x1 x2 x3 x4 x5 x6 b : ℝ} (hx1 : 0 < x1)
    (hΔ : 0 < Ineq.delta_x x1 x2 x3 x4 x5 x6) (hD4 : 0 < Ineq.delta_x4 x1 x2 x3 x4 x5 x6)
    (hb : 4 * Ineq.x1_delta_x x1 x2 x3 x4 x5 x6 < b * Ineq.delta4_squared_x x1 x2 x3 x4 x5 x6) :
    Ineq.dihatn_x x1 x2 x3 x4 x5 x6 < arctan √b := by
  unfold Ineq.x1_delta_x Ineq.delta4_squared_x at hb
  set D4 := Ineq.delta_x4 x1 x2 x3 x4 x5 x6 with hD4def
  set D := Ineq.delta_x x1 x2 x3 x4 x5 x6 with hDdef
  have hq : 0 < √(4 * x1 * D) := Real.sqrt_pos.mpr (by positivity)
  have e : Ineq.dihatn_x x1 x2 x3 x4 x5 x6 = arctan (√(4 * x1 * D) / D4) := by
    unfold Ineq.dihatn_x
    rw [← hD4def, ← hDdef, neg_div, Real.arctan_neg]
    have := Real.arctan_inv_of_pos (div_pos hD4 hq)
    rw [inv_div] at this
    linarith
  rw [e]
  apply Real.arctan_strictMono
  rw [div_lt_iff₀ hD4]
  have hb0 : 0 < b := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg D4]
  calc √(4 * x1 * D) < √(b * D4 ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    _ = √b * D4 := by rw [Real.sqrt_mul hb0.le, Real.sqrt_sq hD4.le]

theorem pi_sub_dihatn_lt_arctan_sqrt {x1 x2 x3 x4 x5 x6 b : ℝ} (hx1 : 0 < x1)
    (hΔ : 0 < Ineq.delta_x x1 x2 x3 x4 x5 x6) (hD4 : Ineq.delta_x4 x1 x2 x3 x4 x5 x6 < 0)
    (hb : 4 * Ineq.x1_delta_x x1 x2 x3 x4 x5 x6 < b * Ineq.delta4_squared_x x1 x2 x3 x4 x5 x6) :
    π - Ineq.dihatn_x x1 x2 x3 x4 x5 x6 < arctan √b := by
  unfold Ineq.x1_delta_x Ineq.delta4_squared_x at hb
  set D4 := Ineq.delta_x4 x1 x2 x3 x4 x5 x6 with hD4def
  set D := Ineq.delta_x x1 x2 x3 x4 x5 x6 with hDdef
  have hq : 0 < √(4 * x1 * D) := Real.sqrt_pos.mpr (by positivity)
  have hD4' : 0 < -D4 := by linarith
  have e : π - Ineq.dihatn_x x1 x2 x3 x4 x5 x6 = arctan (√(4 * x1 * D) / -D4) := by
    unfold Ineq.dihatn_x
    rw [← hD4def, ← hDdef]
    have := Real.arctan_inv_of_pos (div_pos hD4' hq)
    rw [inv_div] at this
    linarith
  rw [e]
  apply Real.arctan_strictMono
  rw [div_lt_iff₀ hD4']
  have hb0 : 0 < b := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg D4]
  calc √(4 * x1 * D) < √(b * (-D4) ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    _ = √b * -D4 := by rw [Real.sqrt_mul hb0.le, Real.sqrt_sq hD4'.le]

/-! ## Series bounds and reductions -/

theorem arctan_le_poly (K : ℕ) {t : ℝ} (ht : 0 ≤ t) : arctan t ≤ atanPoly K t + t ^ (2 * K + 3) / (2 * K + 3) := by
  have := arctan_sub_atanPoly_le K ht
  rw [abs_le] at this
  linarith [this.2]

theorem poly_le_arctan (K : ℕ) {t : ℝ} (ht : 0 ≤ t) : atanPoly K t - t ^ (2 * K + 3) / (2 * K + 3) ≤ arctan t := by
  have := arctan_sub_atanPoly_le K ht
  rw [abs_le] at this
  linarith [this.1]

theorem arctan_eq_pi_div_two_sub {s : ℝ} (hs : 0 < s) : arctan s = π / 2 - arctan s⁻¹ := by
  have := Real.arctan_inv_of_pos hs
  linarith

theorem arctan_eq_pi_div_four_add {s : ℝ} (hs : 0 < s) : arctan s = π / 4 + arctan ((s - 1) / (s + 1)) := by
  have h := Real.arctan_add (x := (s - 1) / (s + 1)) (y := 1)
    (by rw [mul_one, div_lt_one (by linarith)]; linarith)
  rw [Real.arctan_one] at h
  have e : ((s - 1) / (s + 1) + 1) / (1 - (s - 1) / (s + 1) * 1) = s := by
    field_simp
    ring
  rw [e] at h
  linarith

theorem arctan_mono_sqrt {b s : ℝ} (hs : 0 ≤ s) (h : b ≤ s ^ 2) : arctan √b ≤ arctan s :=
  Real.arctan_strictMono.monotone ((Real.sqrt_le_left hs).mpr h)

/-! ## The constants -/

theorem arctan_sqrt_396 : arctan √396.09 < π - 1.621 := by
  have h1 := arctan_mono_sqrt (b := 396.09) (s := 19902011 / 1000000) (by norm_num) (by norm_num)
  rw [arctan_eq_pi_div_two_sub (s := 19902011 / 1000000) (by norm_num),
    show (19902011 / 1000000 : ℝ)⁻¹ = 1000000 / 19902011 by norm_num] at h1
  have h2 := poly_le_arctan 1 (t := (1000000 / 19902011 : ℝ)) (by norm_num)
  simp only [atanPoly, Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num at h2
  have hπ := Real.pi_gt_d20
  linarith

theorem arctan_sqrt_38 : arctan √38 < 1.41 := by
  have h1 := arctan_mono_sqrt (b := 38) (s := 1232883 / 200000) (by norm_num) (by norm_num)
  rw [arctan_eq_pi_div_two_sub (s := 1232883 / 200000) (by norm_num)] at h1
  norm_num at h1
  have h2 := poly_le_arctan 2 (t := (1232883 / 200000 : ℝ)⁻¹) (by norm_num)
  simp only [atanPoly, Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num at h2
  have hπ := Real.pi_lt_d20
  linarith

theorem arctan_sqrt_mid {b s c : ℝ} (K : ℕ) (hs : 1 < s) (hb : b ≤ s ^ 2)
    (hc : π / 4 + (atanPoly K ((s - 1) / (s + 1)) + ((s - 1) / (s + 1)) ^ (2 * K + 3) / (2 * K + 3)) < c) :
    arctan √b < c := by
  have h1 := arctan_mono_sqrt (b := b) (s := s) (by linarith) hb
  rw [arctan_eq_pi_div_four_add (s := s) (by linarith)] at h1
  have h2 := arctan_le_poly K (t := (s - 1) / (s + 1)) (div_nonneg (by linarith) (by linarith))
  linarith

theorem arctan_sqrt_3418 : arctan √3.418 < 1.075 := by
  apply arctan_sqrt_mid (s := 115549 / 62500) 1 (by norm_num) (by norm_num)
  simp only [atanPoly, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  linarith [Real.pi_lt_d20]

theorem arctan_sqrt_405 : arctan √4.05 < 1.11 := by
  apply arctan_sqrt_mid (s := 1006231 / 500000) 1 (by norm_num) (by norm_num)
  simp only [atanPoly, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  linarith [Real.pi_lt_d20]

theorem arctan_sqrt_29 : arctan √2.9 < 1.04 := by
  apply arctan_sqrt_mid (s := 85147 / 50000) 1 (by norm_num) (by norm_num)
  simp only [atanPoly, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  linarith [Real.pi_lt_d20]

theorem arctan_sqrt_1914 : arctan √1.914 < 0.945 := by
  apply arctan_sqrt_mid (s := 55339 / 40000) 1 (by norm_num) (by norm_num)
  simp only [atanPoly, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  linarith [Real.pi_lt_d20]

theorem arctan_sqrt_68158 : arctan √6.8158 < 1.205 := by
  apply arctan_sqrt_mid (s := 261071 / 100000) 5 (by norm_num) (by norm_num)
  simp only [atanPoly, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  linarith [Real.pi_lt_d20]

theorem arctan_sqrt_0833 : arctan √0.833 < 0.74 := by
  have h1 := arctan_mono_sqrt (b := 0.833) (s := 912689 / 1000000) (by norm_num) (by norm_num)
  rw [arctan_eq_pi_div_four_add (s := 912689 / 1000000) (by norm_num)] at h1
  have e : ((912689 / 1000000 : ℝ) - 1) / (912689 / 1000000 + 1) = -(87311 / 1912689) := by norm_num
  rw [e, Real.arctan_neg] at h1
  have h2 := poly_le_arctan 1 (t := (87311 / 1912689 : ℝ)) (by norm_num)
  simp only [atanPoly, Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num at h2
  have hπ := Real.pi_lt_d20
  linarith

end Kepler

#print axioms Kepler.dihatn_lt_arctan_sqrt
#print axioms Kepler.pi_sub_dihatn_lt_arctan_sqrt
#print axioms Kepler.arctan_sqrt_396
#print axioms Kepler.arctan_sqrt_68158
#print axioms Kepler.arctan_sqrt_0833
