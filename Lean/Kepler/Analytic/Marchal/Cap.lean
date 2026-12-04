import Kepler.Analytic.Marchal.Disjoint2

/-!
# The double cone near a vertex is covered by the cells on its edge (3-cells)

`cap_core` (algebraic core): let `e = w - u` (`4 ≤ |e|² < 8`), `f = v - u` with `|f|² ≥ 4`, `|f - e|² ≥ 4` and
`⟨f, e⟩ > 0`, and `x = P - u` with `|x|² = 2`, `⟨x, e⟩ = |e|²/2`, `⟨x, f⟩ = |f|²/2` (`P` at distance `√2` from
`u, w, v`), `det(e, f, x) ≠ 0`. Then every `y` with `⟨y, e⟩ = |e|²/2`, `|y|² ≤ 2` in the wedge along `e` spanned by
`f, x` is a nonnegative combination of `e, f, x`. (In the bisector plane: the disk of radius `√(2 - |e|²/4)` meets
the sector spanned by `r_v` and `P` inside the triangle `m r_v P`; the key inequality is `|e|²|f|² ≥ 8 ⟨e, f⟩`,
from `(|e|² - 4)(|f|² - 4) ≥ 0` and `|v - w| ≥ 2`.)

`cap_sub_triCone3`: for a 3-cell `tetra u w v ξ` and a direction `d` in the closed cone `rc(u, w, a)` whose ray lies
in the wedge of the cell along `u w`, `d` lies in the tangent cone of the cell at `u`.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

theorem det3_alt12 (a b : R3) : det3 a a b = 0 := by simp only [det3]; ring
theorem det3_alt13 (a b : R3) : det3 a b a = 0 := by simp only [det3]; ring
theorem det3_alt23' (a b : R3) : det3 a b b = 0 := by simp only [det3]; ring

/-- A nonnegative combination of `A, B, C` lies in `triCone A B C`. -/
theorem triCone_of_comb {A B C : R3} {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    α • A + β • B + γ • C ∈ triCone A B C := by
  refine ⟨?_, ?_, ?_⟩
  · rw [det3_lin1]; nlinarith [sq_nonneg (det3 A B C)]
  · rw [det3_lin2]; nlinarith [sq_nonneg (det3 A B C)]
  · rw [det3_lin3]; nlinarith [sq_nonneg (det3 A B C)]

set_option maxHeartbeats 1000000 in
/-- **The algebraic core.** -/
theorem cap_core {e f x y : R3} (hE4 : 4 ≤ ‖e‖ ^ 2) (hE8 : ‖e‖ ^ 2 < 8) (hF : 4 ≤ ‖f‖ ^ 2)
    (hfe : 4 ≤ ‖f - e‖ ^ 2) (hg : 0 < ⟪f, e⟫) (hx2 : ‖x‖ ^ 2 = 2) (hxe : ⟪x, e⟫ = ‖e‖ ^ 2 / 2)
    (hxf : ⟪x, f⟫ = ‖f‖ ^ 2 / 2) (hD : det3 e f x ≠ 0) (hye : ⟪y, e⟫ = ‖e‖ ^ 2 / 2) (hy2 : ‖y‖ ^ 2 ≤ 2)
    (hw1 : 0 ≤ det3 e f x * det3 e y x) (hw2 : 0 ≤ det3 e f x * det3 e f y) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ y = α • e + β • f + γ • x := by
  set E := ‖e‖ ^ 2 with hEdef
  set F := ‖f‖ ^ 2 with hFdef
  set g := ⟪f, e⟫ with hgdef
  set D := det3 e f x with hDdef
  set ρv := E / (2 * g) with hρv
  have hρv0 : 0 < ρv := by positivity
  set a := ρv • f - (1 / 2 : ℝ) • e with ha
  set b := x - (1 / 2 : ℝ) • e with hb
  -- the basis `e, a, b`
  have hDa : det3 e a b = ρv * D := by
    rw [ha, hb]; simp only [det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hDdef]; ring
  have hD' : det3 e a b ≠ 0 := by rw [hDa]; exact mul_ne_zero hρv0.ne' hD
  have hc := cramer' hD' y
  set κ0 := det3 y a b / det3 e a b
  set κ1 := det3 e y b / det3 e a b
  set κ2 := det3 e a y / det3 e a b
  -- inner products
  have hae : ⟪a, e⟫ = 0 := by
    rw [ha, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← hgdef,
      hρv]
    field_simp; ring
  have hbe : ⟪b, e⟫ = 0 := by
    rw [hb, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hxe]; ring
  have hκ0 : κ0 = 1 / 2 := by
    have h1 : ⟪y, e⟫ = κ0 * E + κ1 * ⟪a, e⟫ + κ2 * ⟪b, e⟫ := by
      conv_lhs => rw [hc]
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    rw [hae, hbe, hye] at h1
    have hE0 : 0 < E := by linarith
    have h2 : (κ0 - 1 / 2) * E = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · linarith
  -- signs from the wedge
  have e1 : det3 e y x = κ1 * ρv * D := by
    have : det3 e y x = det3 e (κ0 • e + κ1 • a + κ2 • b) x := by rw [← hc]
    rw [this, ha, hb]
    simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hDdef]; ring
  have e2 : det3 e f y = κ2 * D := by
    have : det3 e f y = det3 e f (κ0 • e + κ1 • a + κ2 • b) := by rw [← hc]
    rw [this, ha, hb]
    simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hDdef]; ring
  have hD2 : 0 < D ^ 2 := by positivity
  have hκ1 : 0 ≤ κ1 := by
    rw [e1] at hw1
    have h1 : 0 ≤ κ1 * (ρv * D ^ 2) := by nlinarith
    have hc' : 0 < ρv * D ^ 2 := by positivity
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hc'
    linarith
  have hκ2 : 0 ≤ κ2 := by
    rw [e2] at hw2
    have h1 : 0 ≤ κ2 * D ^ 2 := by nlinarith
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hD2
    linarith
  -- the key inequality `κ1 + κ2 ≤ 1`
  set ρ2 := 2 - E / 4 with hρ2
  have hρ0 : 0 < ρ2 := by rw [hρ2]; linarith
  have hb2 : ‖b‖ ^ 2 = ρ2 := by
    rw [hb, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, hx2, hxe, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← hEdef]
    rw [hρ2]; ring
  have hfe' : ‖f - e‖ ^ 2 = F - 2 * g + E := by
    rw [norm_sub_sq_real, ← hFdef, ← hEdef, ← hgdef]
  have hab : ⟪a, b⟫ = ρv * F / 2 - E / 4 := by
    have i1 : ⟪f, x⟫ = F / 2 := by rw [real_inner_comm]; exact hxf
    have i2 : ⟪e, x⟫ = E / 2 := by rw [real_inner_comm]; exact hxe
    have i3 : ⟪e, e⟫ = E := real_inner_self_eq_norm_sq e
    simp only [ha, hb, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, i1, i2, i3]
    rw [← hgdef, hρv]
    field_simp
    ring
  have hkey : ρ2 ≤ ⟪a, b⟫ := by
    rw [hab, hρv, hρ2]
    -- `E F ≥ 8 g`
    have h1 : g ≤ (E + F - 4) / 2 := by linarith
    have h2 : 8 * g ≤ E * F := by nlinarith
    rw [div_mul_eq_mul_div, div_div, div_sub_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith
  have ha2 : ρ2 ≤ ‖a‖ ^ 2 := by
    have cs := real_inner_le_norm a b
    have h0 : 0 ≤ ⟪a, b⟫ := le_trans hρ0.le hkey
    have hbn : ‖b‖ = Real.sqrt ρ2 := by rw [← hb2, Real.sqrt_sq (norm_nonneg _)]
    have h3 : ⟪a, b⟫ ^ 2 ≤ ‖a‖ ^ 2 * ρ2 := by
      have := mul_self_le_mul_self h0 cs
      calc ⟪a, b⟫ ^ 2 = ⟪a, b⟫ * ⟪a, b⟫ := sq _
        _ ≤ ‖a‖ * ‖b‖ * (‖a‖ * ‖b‖) := this
        _ = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by ring
        _ = ‖a‖ ^ 2 * ρ2 := by rw [hb2]
    have h4 : ρ2 ^ 2 ≤ ⟪a, b⟫ ^ 2 := pow_le_pow_left₀ hρ0.le hkey 2
    nlinarith
  have hyab : y - (1 / 2 : ℝ) • e = κ1 • a + κ2 • b := by
    conv_lhs => rw [hc, hκ0]
    abel
  have hyn : ‖y - (1 / 2 : ℝ) • e‖ ^ 2 ≤ ρ2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hye, norm_smul, mul_pow, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← hEdef, hρ2]
    nlinarith
  rw [hyab] at hyn
  have hexp : ‖κ1 • a + κ2 • b‖ ^ 2 = κ1 ^ 2 * ‖a‖ ^ 2 + 2 * (κ1 * κ2) * ⟪a, b⟫ + κ2 ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  rw [hexp] at hyn
  have hsum : κ1 + κ2 ≤ 1 := by
    have h1 : (κ1 + κ2) ^ 2 * ρ2 ≤ ρ2 := by
      have := mul_le_mul_of_nonneg_left ha2 (sq_nonneg κ1)
      have := mul_le_mul_of_nonneg_left hkey (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ1) hκ2)
      rw [hb2] at hyn
      nlinarith
    have h2 : (κ1 + κ2) ^ 2 ≤ 1 := by
      by_contra hc'
      push Not at hc'
      nlinarith
    nlinarith
  refine ⟨(1 - κ1 - κ2) / 2, κ1 * ρv, κ2, by linarith, by positivity, hκ2, ?_⟩
  conv_lhs => rw [hc, hκ0]
  rw [ha, hb]
  module

end Kepler.Marchal

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

/-- The ray of a direction of the closed double cone meets the bisector plane within `√2` of `u`. -/
theorem rcone_scale {u w d : R3} (huw : u ≠ w) (hd : d ∈ rcone (w - u) (dist u w / Real.sqrt 8)) (hd0 : d ≠ 0) :
    0 < ⟪d, w - u⟫ ∧ ‖(‖w - u‖ ^ 2 / (2 * ⟪d, w - u⟫)) • d‖ ≤ Real.sqrt 2 := by
  have hE : 0 < ‖w - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huw.symm)
  have hX : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  have hs8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hduw : dist u w = ‖w - u‖ := by rw [dist_comm, dist_eq_norm]
  simp only [rcone, Set.mem_setOf_eq] at hd
  rw [hduw] at hd
  have hg0 : 0 < ⟪d, w - u⟫ := lt_of_lt_of_le (by positivity) hd
  refine ⟨hg0, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : ‖w - u‖ * (‖d‖ * ‖w - u‖) ≤ Real.sqrt 8 * ⟪d, w - u⟫ := by
    have := mul_le_mul_of_nonneg_left hd hs8.le
    rw [show Real.sqrt 8 * (‖w - u‖ / Real.sqrt 8 * (‖d‖ * ‖w - u‖)) = ‖w - u‖ * (‖d‖ * ‖w - u‖) by
      field_simp] at this
    exact this
  calc ‖w - u‖ ^ 2 * ‖d‖ = ‖w - u‖ * (‖d‖ * ‖w - u‖) := by ring
    _ ≤ Real.sqrt 8 * ⟪d, w - u⟫ := this
    _ = Real.sqrt 2 * (2 * ⟪d, w - u⟫) := by rw [sqrt8_eq]; ring

set_option maxHeartbeats 1000000 in
/-- **(G1) for 3-cells**: a direction of the closed double cone of the edge `u w` whose ray lies in the wedge of
the 3-cell `tetra u w v ξ` lies in the tangent cone of the cell at `u`. -/
theorem cap_sub_triCone3 {V : Set R3} (hV : IsPacking V) {u w v ξ d : R3} (h : IsApex V u w v ξ)
    (hd : d ∈ rcone (w - u) (dist u w / Real.sqrt 8)) (hW : u + d ∈ wedge u w v ξ) :
    d ∈ triCone (w - u) (v - u) (ξ - u) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨?_, ?_, ?_⟩ <;> simp [det3]
  have hG := h.gram_ne
  have hr := h.r3_lt
  obtain ⟨hu, hw, hv, du, dw, dv, hD, -⟩ := h
  obtain ⟨n1, n2, -, n4, -, -⟩ := ne_of_det3_ne hD
  have d1 := hV u hu w hw n1
  have d2 := hV u hu v hv n2
  have d3 := hV w hw v hv n4
  obtain ⟨-, -, hg⟩ := cc3_coeffs hG hr d1 d2 d3
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- the edge is shorter than `√8`
  have hE8 : ‖w - u‖ ^ 2 < 8 := by
    have := dist_le_two_r (q := cc3 u w v) (x := u) (y := w) rfl (dist_cc3_v hG)
    rw [dist_comm, dist_eq_norm] at this
    have h0 : 0 ≤ r3 u w v := dist_nonneg
    have h1 : ‖w - u‖ ^ 2 ≤ (2 * r3 u w v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    have h2 := pow_lt_pow_left₀ hr h0 (by norm_num : (2 : ℕ) ≠ 0)
    rw [hs2] at h2
    nlinarith
  have hE4 : 4 ≤ ‖w - u‖ ^ 2 := by rw [← dist_eq_norm, dist_comm]; nlinarith
  have hF4 : 4 ≤ ‖v - u‖ ^ 2 := by rw [← dist_eq_norm, dist_comm]; nlinarith
  have hfe : 4 ≤ ‖v - u - (w - u)‖ ^ 2 := by
    rw [show v - u - (w - u) = v - w by abel, ← dist_eq_norm, dist_comm]; nlinarith
  have hx2 : ‖ξ - u‖ ^ 2 = 2 := by rw [← dist_eq_norm, du, hs2]
  have hxe : ⟪ξ - u, w - u⟫ = ‖w - u‖ ^ 2 / 2 := inner_of_dist_eq (by rw [dw, du])
  have hxf : ⟪ξ - u, v - u⟫ = ‖v - u‖ ^ 2 / 2 := inner_of_dist_eq (by rw [dv, du])
  obtain ⟨hg0, hyn⟩ := rcone_scale n1 hd hd0
  set s := ‖w - u‖ ^ 2 / (2 * ⟪d, w - u⟫) with hs
  have hs0 : 0 < s := by positivity
  have hye : ⟪s • d, w - u⟫ = ‖w - u‖ ^ 2 / 2 := by
    rw [real_inner_smul_left, hs]; field_simp
  have hy2 : ‖s • d‖ ^ 2 ≤ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hyn 2
    rwa [hs2] at this
  have hWy := wedge_homothety (u := u) (w := w) (p := v) (q := ξ) 0 s hs0 hW
  rw [zero_smul, add_zero, add_sub_cancel_left] at hWy
  obtain ⟨w1, w2⟩ := hWy
  rw [add_sub_cancel_left] at w1 w2
  obtain ⟨α, β, γ, hα, hβ, hγ, hy⟩ := cap_core hE4 hE8 hF4 hfe (by rw [real_inner_comm]; exact hg) hx2 hxe hxf
    hD hye hy2 w1 w2
  have hT : s • d ∈ triCone (w - u) (v - u) (ξ - u) := by rw [hy]; exact triCone_of_comb hα hβ hγ
  have := triCone_smul hT (k := s⁻¹) (by positivity)
  rwa [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul] at this

end Kepler.Marchal
