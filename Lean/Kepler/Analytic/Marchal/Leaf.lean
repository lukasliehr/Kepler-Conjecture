import Kepler.Analytic.Marchal.FirstHit

/-!
# Leaves: the cells on the two sides of a small triangle

`leaf_wedge`: let `u, w, v ∈ V` and let `c ∈ Ω(u)` be equidistant from `u, w, v` with `|c - u| < √2`. Then `c`
lies in the dihedral wedge (along `u w`) of a 3-cell `tetra u w v ξ` or of a 4-cell `tetra u w v z`: walking from the
circumcentre `q` of the triangle along its Voronoi edge through `c`, either the point `ξ` at distance `√2` is
reached inside the Voronoi edge (a 3-cell), or the edge is cut earlier by a point `z` of `V`, and the cut point is
the circumcentre of the small tetrahedron `u w v z` (a 4-cell).
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

theorem foot_eq_cc3' {u v w P : R3} (hc : cross (v - u) (w - u) ≠ 0) (hv : dist P v = dist P u)
    (hw : dist P w = dist P u) : foot u v w P = cc3 u v w := by
  have e0 := foot_dist_sq (ξ := P) hc (Or.inl rfl)
  have e1 := foot_dist_sq (ξ := P) hc (Or.inr (Or.inl rfl))
  have e2 := foot_dist_sq (ξ := P) hc (Or.inr (Or.inr rfl))
  apply cc3_unique ((gram_ne_zero_iff _ _).mpr hc)
  · apply dist_eq_of_sq_eq'; rw [e1, e0, hv]
  · apply dist_eq_of_sq_eq'; rw [e2, e0, hw]
  · set n := cross (v - u) (w - u) with hn
    have hnn : 0 < ‖n‖ ^ 2 := by positivity
    have e : foot u v w P - u = (P - u) - (⟪P - u, n⟫ / ‖n‖ ^ 2) • n := by
      unfold foot; rw [← hn]; abel
    rw [e, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
    ring

/-- `cross a b = 0` with `a ≠ 0` makes `b` a multiple of `a`. -/
theorem eq_smul_of_cross_eq_zero {a b : R3} (ha : a ≠ 0) (h : cross a b = 0) :
    b = (⟪a, b⟫ / ‖a‖ ^ 2) • a := by
  have hn : 0 < ‖a‖ ^ 2 := by positivity
  have hl := norm_cross_sq a b
  rw [h, norm_zero] at hl
  have hl' : ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 = 0 := by linarith
  set t := ⟪a, b⟫ / ‖a‖ ^ 2 with htdef
  have ht : t * ‖a‖ ^ 2 = ⟪a, b⟫ := by rw [htdef]; field_simp
  have e1 : ‖b - t • a‖ ^ 2 = ‖b‖ ^ 2 - 2 * (t * ⟪a, b⟫) + t ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm b a]
  have e2 : ‖a‖ ^ 2 * ‖b - t • a‖ ^ 2 = 0 := by
    rw [e1]
    linear_combination (t * ‖a‖ ^ 2 - ⟪a, b⟫) * ht + hl'
  have : ‖b - t • a‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp e2 with h' | h'
    · linarith
    · exact h'
  rw [← sub_eq_zero]
  exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)

/-- Three points with a point equidistant from them are not collinear. -/
theorem cross_ne_of_equidist {u w v c : R3} (huw : u ≠ w) (huv : u ≠ v) (hwv : w ≠ v)
    (hw : dist c w = dist c u) (hv : dist c v = dist c u) : cross (w - u) (v - u) ≠ 0 := by
  intro h0
  have ha : w - u ≠ 0 := sub_ne_zero.mpr huw.symm
  have hb := eq_smul_of_cross_eq_zero ha h0
  set lam := ⟪w - u, v - u⟫ / ‖w - u‖ ^ 2
  have i1 := inner_of_dist_eq hw
  have i2 := inner_of_dist_eq hv
  rw [hb, real_inner_smul_right, i1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at i2
  have hn : 0 < ‖w - u‖ ^ 2 := by positivity
  have : lam * (lam - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h | h
  · apply huv
    have : v - u = 0 := by rw [hb, h, zero_smul]
    exact (sub_eq_zero.mp this).symm
  · apply hwv
    have : v - u = w - u := by rw [hb, show lam = 1 by linarith, one_smul]
    exact (sub_left_inj.mp this).symm

/-- Points far from `u` do not matter for `Ω(u)` near `u`. -/
theorem far_ok {u x z : R3} (hx : dist x u < Real.sqrt 2) (hz : 4 < dist z u) : dist x u < dist x z := by
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have := dist_triangle z x u
  rw [dist_comm z x] at this
  linarith

end Kepler.Marchal
