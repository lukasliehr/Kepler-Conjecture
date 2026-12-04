import Kepler.Analytic.Marchal.Cap4

/-!
# The covering lemma for 4-cells

`cap_sub_triCone4`: a direction of the closed double cone of the edge `u w` whose ray lies in the wedge of the
4-cell `tetra u w v z` lies in the tangent cone of the cell at `u` (the two halves of the wedge, split at the
circumcentre, are `cap4_half` for `(v, z)` and for `(z, v)`).
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

theorem cc4_swap34_eq {V : Set R3} {u w v z : R3} (h : IsSmall4 V u w v z) : cc4 u w z v = cc4 u w v z := by
  have hD := h.2.2.2.2.1
  have hD' : det3 (w - u) (z - u) (v - u) ≠ 0 := by
    intro h0; apply hD; simp only [det3, PiLp.sub_apply] at h0 ⊢; linarith
  apply cc4_unique hD
  · exact dist_cc4 hD' (Or.inl rfl)
  · exact dist_cc4 hD' (Or.inr (Or.inr rfl))
  · exact dist_cc4 hD' (Or.inr (Or.inl rfl))

/-- **(G1) for 4-cells.** -/
theorem cap_sub_triCone4 {V : Set R3} (hV : IsPacking V) {u w v z d : R3} (h : IsSmall4 V u w v z)
    (hd : d ∈ rcone (w - u) (dist u w / Real.sqrt 8)) (hW : u + d ∈ wedge u w v z) :
    d ∈ triCone (w - u) (v - u) (z - u) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨?_, ?_, ?_⟩ <;> simp [det3]
  obtain ⟨n1, -, -, -, -, -⟩ := ne_of_det3_ne h.2.2.2.2.1
  obtain ⟨hg0, hyn⟩ := rcone_scale n1 hd hd0
  set s := ‖w - u‖ ^ 2 / (2 * ⟪d, w - u⟫) with hs
  have hE : 0 < ‖w - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr n1.symm)
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hye : ⟪s • d, w - u⟫ = ‖w - u‖ ^ 2 / 2 := by rw [real_inner_smul_left, hs]; field_simp
  have hy2 : ‖s • d‖ ^ 2 ≤ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hyn 2
    rwa [hs2] at this
  have hWy := wedge_homothety (u := u) (w := w) (p := v) (q := z) 0 s hs0 hW
  rw [zero_smul, add_zero, add_sub_cancel_left] at hWy
  have key : s • d ∈ triCone (w - u) (v - u) (z - u) := by
    by_cases hK : 0 ≤ det3 (w - u) (s • d) (z - u) * det3 (w - u) (v - u) (cc4 u w v z - u) -
        det3 (w - u) (v - u) (s • d) * det3 (w - u) (cc4 u w v z - u) (z - u)
    · exact cap4_half hV h hye hy2 hWy hK
    · push Not at hK
      have hWy' : u + s • d ∈ wedge u w z v := by rw [wedge_swap34]; exact hWy
      have hK' : 0 ≤ det3 (w - u) (s • d) (v - u) * det3 (w - u) (z - u) (cc4 u w z v - u) -
          det3 (w - u) (z - u) (s • d) * det3 (w - u) (cc4 u w z v - u) (v - u) := by
        rw [cc4_swap34_eq h]
        have e1 : det3 (w - u) (s • d) (v - u) = -det3 (w - u) (v - u) (s • d) := by simp only [det3]; ring
        have e2 : det3 (w - u) (z - u) (cc4 u w v z - u) = -det3 (w - u) (cc4 u w v z - u) (z - u) := by
          simp only [det3]; ring
        have e3 : det3 (w - u) (z - u) (s • d) = -det3 (w - u) (s • d) (z - u) := by simp only [det3]; ring
        have e4 : det3 (w - u) (cc4 u w v z - u) (v - u) = -det3 (w - u) (v - u) (cc4 u w v z - u) := by
          simp only [det3]; ring
        rw [e1, e2, e3, e4, neg_mul_neg, neg_mul_neg]
        linarith
      have := cap4_half hV h.swap34 hye hy2 hWy' hK'
      rwa [triCone_swap23] at this
  have := triCone_smul key (k := s⁻¹) (by positivity)
  rwa [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul] at this

end Kepler.Marchal
