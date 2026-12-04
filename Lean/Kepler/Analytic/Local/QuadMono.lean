import Kepler.Analytic.Local.Tri

/-!
# Lateral motion at a vertex of a quadrilateral (Section 7, Lemma `lateral motions` (1))

Slice a quadrilateral along the diagonal `v_{p-1} v_{p+1}` and move `v_p` with `|v_p|` and `|v_p - v_{p-1}|` fixed:
only the edge `|v_p - v_{p+1}|` of the triangle `v_{p-1}, v_p, v_{p+1}` changes. In the notation of `Local/Tri.lean`
(`τ_tri = latG ∘ latPr - (π + σ₀)`, `triLoc_tau_eq`) the moving edge is `x₄`, the fixed edge `x₅`, and the diagonal
`x₆`.

* `q4_latG_mono`: by the entry `4828966562` (Computation `deform`), `num1 > 0` when the projected diagonal is
  `≥ 2.38²`, so `latG` increases strictly in the moving projected edge (mean value theorem; `Δ > 0` along the motion
  since `Δ` is concave in the edge).
* `q4_latPr_le`, `q4_latPr_diag`, `q4_latPr_le16`: the bounds on the projected squared lengths (`latPr`): standard
  edges stay standard, a diagonal `≥ 3` projects to `≥ 2.38²`.
* **`q4_mono`**: `τ_tri ⟨x₁, …, x₆⟩` increases strictly in the edge `x₄ ∈ [4, 6.3504]` when `x₅` is a standard edge and
  `x₆ ≥ 9` a diagonal.
-/

namespace Kepler

open Set Filter
open scoped Real

/-! ## The projected lengths -/

/-- The projection to the sphere of radius `2` shortens the chords of points of norm `≥ 2`. -/
theorem q4_latPr_le {a b c : ℝ} (ha : 4 ≤ a) (hb : 4 ≤ b) (hc : 0 ≤ c) : latPr a b c ≤ c := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ s ^ 2 = a := ⟨√a, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ t ^ 2 = b := ⟨√b, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
  have hs2 : 2 ≤ s := by nlinarith
  have ht2 : 2 ≤ t := by nlinarith
  have hst : 0 < s * t := by positivity
  unfold latPr
  rw [Real.sqrt_sq hs, Real.sqrt_sq ht]
  have key : (8 - c) / 4 ≤ (s ^ 2 + t ^ 2 - c) / (s * t) := by
    rw [div_le_div_iff₀ (by norm_num) hst]
    nlinarith [sq_nonneg (s - t), mul_nonneg hc (by nlinarith : (0 : ℝ) ≤ s * t - 4)]
  linarith

/-- A diagonal `≥ 3` between points of norms in `[2, 2h₀]` projects to a chord `≥ 2.38`. -/
theorem q4_latPr_diag {a b c : ℝ} (ha : 4 ≤ a ∧ a ≤ 6.3504) (hb : 4 ≤ b ∧ b ≤ 6.3504) (hc : 9 ≤ c) :
    2.38 * 2.38 ≤ latPr a b c := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ s ^ 2 = a :=
    ⟨√a, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith [ha.1])⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ t ^ 2 = b :=
    ⟨√b, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith [hb.1])⟩
  have hs2 : 2 ≤ s := by nlinarith [ha.1]
  have ht2 : 2 ≤ t := by nlinarith [hb.1]
  have hs3 : s ≤ 2.52 := by nlinarith [ha.2]
  have ht3 : t ≤ 2.52 := by nlinarith [hb.2]
  have hst : 0 < s * t := by positivity
  unfold latPr
  rw [Real.sqrt_sq hs, Real.sqrt_sq ht]
  have key : (s ^ 2 + t ^ 2 - c) / (s * t) ≤ (8 - 2.38 * 2.38) / 4 := by
    rw [div_le_div_iff₀ hst (by norm_num)]
    nlinarith [mul_nonneg (sub_nonneg.2 hs3) (sub_nonneg.2 ht3), mul_nonneg (sub_nonneg.2 hs2) (sub_nonneg.2 hs3),
      mul_nonneg (sub_nonneg.2 ht2) (sub_nonneg.2 ht3)]
  linarith

/-- The projected chord is at most `4` (if the chord is at most the sum of the norms). -/
theorem q4_latPr_le16 {a b c : ℝ} (ha : 4 ≤ a) (hb : 4 ≤ b) (hc : c ≤ (√a + √b) ^ 2) : latPr a b c ≤ 16 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ s ^ 2 = a := ⟨√a, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ t ^ 2 = b := ⟨√b, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
  have hs2 : 2 ≤ s := by nlinarith
  have ht2 : 2 ≤ t := by nlinarith
  have hst : 0 < s * t := by positivity
  rw [Real.sqrt_sq hs, Real.sqrt_sq ht] at hc
  unfold latPr
  rw [Real.sqrt_sq hs, Real.sqrt_sq ht]
  have key : -2 ≤ (s ^ 2 + t ^ 2 - c) / (s * t) := by
    rw [le_div_iff₀ hst]
    nlinarith
  linarith

/-! ## Monotonicity -/

/-- **`latG` increases strictly in the moving edge** (entry `4828966562`). -/
theorem q4_latG_mono (h087 : Ineq.Entry0087) {r1 r2 r3 y5 y6 t t' : ℝ}
    (hr1 : 1 ≤ r1 ∧ r1 ≤ 1 + Ineq.const1) (hr2 : 1 ≤ r2 ∧ r2 ≤ 1 + Ineq.const1)
    (hr3 : 1 ≤ r3 ∧ r3 ≤ 1 + Ineq.const1)
    (hy5 : 2 / 1.26 * (2 / 1.26) ≤ y5 ∧ y5 ≤ 3.01 * 3.01) (hy6 : 2.38 * 2.38 ≤ y6 ∧ y6 ≤ 16)
    (ht : 2 / 1.26 * (2 / 1.26) ≤ t) (htt : t < t') (ht' : t' ≤ 6.3504)
    (hD : 0 < Ineq.delta_x 4 4 4 t y5 y6) (hD' : 0 < Ineq.delta_x 4 4 4 t' y5 y6) :
    latG r1 r2 r3 y5 y6 t < latG r1 r2 r3 y5 y6 t' := by
  -- `Δ > 0` along `[t, t']`: `Δ` is concave in the moving edge
  have hDs : ∀ s ∈ Icc t t', 0 < Ineq.delta_x 4 4 4 s y5 y6 := by
    intro s hs
    have key : (t' - t) * Ineq.delta_x 4 4 4 s y5 y6 = (t' - s) * Ineq.delta_x 4 4 4 t y5 y6 +
        (s - t) * Ineq.delta_x 4 4 4 t' y5 y6 + 4 * ((s - t) * (t' - s)) * (t' - t) := by
      unfold Ineq.delta_x
      ring
    have hm : 0 < min (Ineq.delta_x 4 4 4 t y5 y6) (Ineq.delta_x 4 4 4 t' y5 y6) := lt_min hD hD'
    have h1 : (t' - s) * min (Ineq.delta_x 4 4 4 t y5 y6) (Ineq.delta_x 4 4 4 t' y5 y6) ≤
        (t' - s) * Ineq.delta_x 4 4 4 t y5 y6 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith [hs.2])
    have h2 : (s - t) * min (Ineq.delta_x 4 4 4 t y5 y6) (Ineq.delta_x 4 4 4 t' y5 y6) ≤
        (s - t) * Ineq.delta_x 4 4 4 t' y5 y6 := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith [hs.1])
    have h3 : 0 ≤ 4 * ((s - t) * (t' - s)) * (t' - t) :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith [hs.1]) (by linarith [hs.2]))) (by linarith)
    have h5 : 0 < (t' - t) * Ineq.delta_x 4 4 4 s y5 y6 := by
      nlinarith [mul_pos (sub_pos.2 htt) hm]
    exact (pos_iff_pos_of_mul_pos h5).mp (sub_pos.2 htt)
  -- the mean value theorem
  have hder : ∀ s ∈ Icc t t', HasDerivAt (latG r1 r2 r3 y5 y6)
      (Ineq.num1 r1 r2 r3 s y5 y6 / (2 * √(Ineq.delta_x 4 4 4 s y5 y6) * (16 - s) * s)) s :=
    fun s hs => latG_hasDerivAt r1 r2 r3 y5 y6 (hDs s hs)
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (latG r1 r2 r3 y5 y6)
    (fun s => Ineq.num1 r1 r2 r3 s y5 y6 / (2 * √(Ineq.delta_x 4 4 4 s y5 y6) * (16 - s) * s)) htt
    (fun s hs => (hder s hs).continuousAt.continuousWithinAt) (fun s hs => hder s (Ioo_subset_Icc_self hs))
  have hξ' := Ioo_subset_Icc_self hξ
  -- `num1 > 0` (entry `4828966562`)
  have hc : π * Ineq.const1 / π = Ineq.const1 := mul_div_cancel_left₀ Ineq.const1 Real.pi_ne_zero
  have hbr : ∀ r : ℝ, 1 ≤ r ∧ r ≤ 1 + Ineq.const1 → 1 ≤ r ∧ r ≤ 1 + π * Ineq.const1 / π := by
    intro r hr
    rw [hc]
    exact hr
  have hn := h087 r1 r2 r3 ξ y5 y6 (hbr r1 hr1) (hbr r2 hr2) (hbr r3 hr3)
    ⟨by linarith [hξ'.1], by linarith [hξ'.2]⟩ hy5 hy6
  have hden : 0 < 2 * √(Ineq.delta_x 4 4 4 ξ y5 y6) * (16 - ξ) * ξ := by
    have h1 := Real.sqrt_pos.mpr (hDs ξ hξ')
    have h2 : (0 : ℝ) < 2 / 1.26 * (2 / 1.26) := by norm_num
    have h3 : 0 < 16 - ξ := by linarith [hξ'.2]
    have h4 : 0 < ξ := by linarith [hξ'.1]
    positivity
  have hpos : 0 < (latG r1 r2 r3 y5 y6 t' - latG r1 r2 r3 y5 y6 t) / (t' - t) := by
    rw [← hξe]
    exact div_pos (by linarith) hden
  have := mul_pos hpos (sub_pos.mpr htt)
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr htt.ne')] at this
  linarith

/-- **Lateral motion**: `τ_tri ⟨x₁, …, x₆⟩` increases strictly with the edge `x₄` (between the second and the third
vertex) when `x₅` is a standard edge and `x₆` a diagonal `≥ 3` (entry `4828966562`). -/
theorem q4_mono (h087 : Ineq.Entry0087) {x1 x2 x3 x4 x4' x5 x6 : ℝ}
    (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504)
    (b4 : 4 ≤ x4) (h44 : x4 < x4') (b4' : x4' ≤ 6.3504) (b5 : 4 ≤ x5 ∧ x5 ≤ 6.3504) (b6 : 9 ≤ x6)
    (b6' : x6 ≤ (√x1 + √x2) ^ 2)
    (hΔ : 0 < Ineq.delta_x x1 x2 x3 x4 x5 x6) (hΔ' : 0 < Ineq.delta_x x1 x2 x3 x4' x5 x6) :
    tauTri ⟨x1, x2, x3, x4, x5, x6⟩ < tauTri ⟨x1, x2, x3, x4', x5, x6⟩ := by
  have h1 : 0 < x1 := by linarith [b1.1]
  have h2 : 0 < x2 := by linarith [b2.1]
  have h3 : 0 < x3 := by linarith [b3.1]
  rw [triLoc_tau_eq h1 h2 h3, triLoc_tau_eq h1 h2 h3]
  refine sub_lt_sub_right ?_ _
  have hs : 0 < √x2 * √x3 := mul_pos (Real.sqrt_pos.mpr h2) (Real.sqrt_pos.mpr h3)
  have htt : latPr x2 x3 x4 < latPr x2 x3 x4' := by
    unfold latPr
    have : (x2 + x3 - x4') / (√x2 * √x3) < (x2 + x3 - x4) / (√x2 * √x3) :=
      (div_lt_div_iff_of_pos_right hs).mpr (by linarith)
    linarith
  have hpos : 0 < x1 * x2 * x3 := by positivity
  have hD : 0 < Ineq.delta_x 4 4 4 (latPr x2 x3 x4) (latPr x1 x3 x5) (latPr x1 x2 x6) := by
    have e := lat_delta_scale h1 h2 h3 x4 x5 x6
    have h' : 0 < Ineq.delta_x 4 4 4 (latPr x2 x3 x4) (latPr x1 x3 x5) (latPr x1 x2 x6) * (x1 * x2 * x3) := by
      rw [e]
      linarith
    exact (pos_iff_pos_of_mul_pos h').mpr hpos
  have hD' : 0 < Ineq.delta_x 4 4 4 (latPr x2 x3 x4') (latPr x1 x3 x5) (latPr x1 x2 x6) := by
    have e := lat_delta_scale h1 h2 h3 x4' x5 x6
    have h' : 0 < Ineq.delta_x 4 4 4 (latPr x2 x3 x4') (latPr x1 x3 x5) (latPr x1 x2 x6) * (x1 * x2 * x3) := by
      rw [e]
      linarith
    exact (pos_iff_pos_of_mul_pos h').mpr hpos
  have hy5 := latPr_bounds b1 b3 b5
  exact q4_latG_mono h087 (lat_rho_box b1) (lat_rho_box b2) (lat_rho_box b3) ⟨hy5.1, by linarith [hy5.2]⟩
    ⟨q4_latPr_diag b1 b2 b6, q4_latPr_le16 b1.1 b2.1 b6'⟩ (latPr_bounds b2 b3 ⟨b4, by linarith⟩).1 htt
    (le_trans (q4_latPr_le b2.1 b3.1 (by linarith)) b4') hD hD'

end Kepler

#print axioms Kepler.q4_latG_mono
#print axioms Kepler.q4_mono
