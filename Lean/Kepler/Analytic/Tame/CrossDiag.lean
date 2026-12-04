import Kepler.Analytic.Tame.Corner

/-!
# The inequality `crossdiag` (Section 9, (L4))

At an end `v` of the diagonal `v₁v₃` of a quadrilateral cut into two super-flat triangles (`√8 ≤ d₁₃ ≤ min(d₂₄, 3)`),
the interior angle, the dihedral angle of the simplex `{0, v, v₊, v₋}` whose edge opposite to `0v` is the other
diagonal `d₂₄ ≥ d₁₃`, satisfies
`∠ ≥ 1.903 + 0.4 (|v| - 2) - 0.49688 (|v₊| + |v₋| + |v - v₊| + |v - v₋| - 8) + (d₁₃ - √8)`.

`crossdiag_core`: the inequality for the squared edge lengths `x₁, …, x₆` of the simplex (`x₄ = d₂₄²`). If `x₄ ≤ 9`,
the entry `1085358243` (`x₄ ∈ [8, 9]`) gives it with `d₂₄ ≥ d₁₃`. If `x₄ > 9`, replace the edge by `3`: the angle
`arccos(Δ₄/√(υυ))` decreases (Lemma `CM` (4), `delta4_anti`), `Δ > 0` at `x₄ = 9` (`crossdiag delta`), and the entry
applies with `3 ≥ d₁₃`.
-/

namespace Kepler

open Real

/-- **`crossdiag`** for a simplex. -/
theorem crossdiag_core (h001 : Ineq.Entry0001) (h813 : Ineq.Entry0813) {x1 x2 x3 x4 x5 x6 d : ℝ}
    (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504)
    (b5 : 4 ≤ x5 ∧ x5 ≤ 6.3504) (b6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) (hd8 : √8 ≤ d) (hd3 : d ≤ 3) (hdx : d ^ 2 ≤ x4)
    (hΔ : 0 < Ineq.delta_x x1 x2 x3 x4 x5 x6) :
    1.903 + 0.4 * (√x1 - 2) - 0.49688 * (√x2 + √x3 + √x5 + √x6 - 8) + (d - √8) ≤
      Ineq.dihatn_x x1 x2 x3 x4 x5 x6 := by
  have hd0 : 0 ≤ d := le_trans (Real.sqrt_nonneg 8) hd8
  have h8 : 8 ≤ d ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
    nlinarith [Real.sqrt_nonneg 8]
  rcases le_or_gt x4 9 with hx4 | hx4
  · have e := h001 x1 x2 x3 x4 x5 x6 b1 b2 b3 ⟨by linarith, by norm_num; linarith⟩ b5 b6
    simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6,
      Ineq.sqrt8] at e
    have hs : d ≤ √x4 := by
      rw [show d = √(d ^ 2) from (Real.sqrt_sq hd0).symm]
      exact Real.sqrt_le_sqrt hdx
    linarith
  · -- the comparison simplex with the edge `3`
    have hΔ' := h813 x1 x2 x3 9 x5 x6 b1 b2 b3 ⟨le_rfl, le_rfl⟩ b5 b6
    have e := h001 x1 x2 x3 9 x5 x6 b1 b2 b3 ⟨by norm_num, by norm_num⟩ b5 b6
    simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x4, Ineq.sqrt_x5, Ineq.sqrt_x6,
      Ineq.sqrt8] at e hΔ'
    have hx1 : 0 < x1 := by linarith
    rw [dihatn_eq_arccos hx1 hΔ]
    rw [dihatn_eq_arccos hx1 (by linarith)] at e
    have hmono := delta4_anti (x2 := x2) (x3 := x3) (x5 := x5) (x6 := x6) hx1.le hx4.le
    have := Real.arccos_le_arccos (div_le_div_of_nonneg_right hmono (Real.sqrt_nonneg
      (ups x1 x2 x6 * ups x1 x3 x5)))
    have h9 : √9 = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9] at e
    linarith

end Kepler

#print axioms Kepler.crossdiag_core
