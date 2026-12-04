import Kepler.Analytic.Local.QuadMono

/-!
# Lateral motion with two long edges at the fixed vertex (Section 7, entry `6843920790`, "684")

The analogue of `q4_latG_mono` / `q4_mono` (`Local/QuadMono.lean`, entry `4828966562`) for the entry
`6843920790` (`Ineq.Entry0134`: `num1 > 0` for a projected moving edge in `[(2/h₀)², 3.01²]` and the two other
projected edges in `[2.38², 15.53]`).

* `lat134_latG_mono`: `latG` increases strictly in the moving projected edge `t < t'` in `[(2/h₀)², 3.01²]` when the
  projected edges `y₅`, `y₆` lie in `[2.38², 15.53]` and `Δ > 0` at both ends.
* **`lat134_mono_pr`**: `τ_tri ⟨x₁, …, x₆⟩` increases strictly with the edge `x₄ ∈ [4, 3.01²]` (between the second
  and the third vertex), for norms in `[2, 2h₀]`, given the bounds `[2.38², 15.53]` for the projected edges
  `latPr x₁ x₃ x₅` and `latPr x₁ x₂ x₆` (the edges at the first vertex).
* `lat134_mono`: the same with `x₅`, `x₆ ∈ [9, 15.53]` (then the projected bounds hold by `q4_latPr_diag`,
  `q4_latPr_le`); `latPr_le_1553`: `latPr a b c ≤ 15.53` iff `c ≤ a + b + 1.8825 √a √b`.
-/

namespace Kepler

open Set Filter
open scoped Real

/-- **`latG` increases strictly in the moving edge** when the other two projected edges are long (entry
`6843920790`). -/
theorem lat134_latG_mono (h134 : Ineq.Entry0134) {r1 r2 r3 y5 y6 t t' : ℝ}
    (hr1 : 1 ≤ r1 ∧ r1 ≤ 1 + Ineq.const1) (hr2 : 1 ≤ r2 ∧ r2 ≤ 1 + Ineq.const1)
    (hr3 : 1 ≤ r3 ∧ r3 ≤ 1 + Ineq.const1)
    (hy5 : 2.38 * 2.38 ≤ y5 ∧ y5 ≤ 15.53) (hy6 : 2.38 * 2.38 ≤ y6 ∧ y6 ≤ 15.53)
    (ht : 2 / 1.26 * (2 / 1.26) ≤ t) (htt : t < t') (ht' : t' ≤ 3.01 * 3.01)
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
  -- `num1 > 0` (entry `6843920790`)
  have hc : π * Ineq.const1 / π = Ineq.const1 := mul_div_cancel_left₀ Ineq.const1 Real.pi_ne_zero
  have hbr : ∀ r : ℝ, 1 ≤ r ∧ r ≤ 1 + Ineq.const1 → 1 ≤ r ∧ r ≤ 1 + π * Ineq.const1 / π := by
    intro r hr
    rw [hc]
    exact hr
  have hn := h134 r1 r2 r3 ξ y5 y6 (hbr r1 hr1) (hbr r2 hr2) (hbr r3 hr3)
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

/-- **"684"**: `τ_tri ⟨x₁, …, x₆⟩` increases strictly with the edge `x₄ ∈ [4, 3.01²]` (between the second and the
third vertex) when the projected edges at the first vertex, `latPr x₁ x₃ x₅` and `latPr x₁ x₂ x₆`, lie in
`[2.38², 15.53]` (entry `6843920790`). -/
theorem lat134_mono_pr (h134 : Ineq.Entry0134) {x1 x2 x3 x4 x4' x5 x6 : ℝ}
    (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504)
    (b4 : 4 ≤ x4) (h44 : x4 < x4') (b4' : x4' ≤ 3.01 * 3.01)
    (hy5 : 2.38 * 2.38 ≤ latPr x1 x3 x5 ∧ latPr x1 x3 x5 ≤ 15.53)
    (hy6 : 2.38 * 2.38 ≤ latPr x1 x2 x6 ∧ latPr x1 x2 x6 ≤ 15.53)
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
  have ht : 2 / 1.26 * (2 / 1.26) ≤ latPr x2 x3 x4 := by
    have hl := (latPr_bounds b2 b3 ⟨le_refl 4, by norm_num⟩).1
    have hm : latPr x2 x3 4 ≤ latPr x2 x3 x4 := by
      unfold latPr
      have : (x2 + x3 - x4) / (√x2 * √x3) ≤ (x2 + x3 - 4) / (√x2 * √x3) :=
        div_le_div_of_nonneg_right (by linarith) hs.le
      linarith
    linarith
  exact lat134_latG_mono h134 (lat_rho_box b1) (lat_rho_box b2) (lat_rho_box b3) hy5 hy6 ht htt
    (le_trans (q4_latPr_le b2.1 b3.1 (by linarith)) b4') hD hD'

/-- `latPr a b c ≤ 15.53` if `c ≤ a + b + 1.8825 √a √b` (the projected chord is `≤ √15.53`). -/
theorem latPr_le_1553 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c ≤ a + b + 1.8825 * (√a * √b)) :
    latPr a b c ≤ 15.53 := by
  have hs : 0 < √a * √b := mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)
  unfold latPr
  have : -1.8825 ≤ (a + b - c) / (√a * √b) := by
    rw [le_div_iff₀ hs]
    linarith
  linarith

/-- **"684"** with the edges at the first vertex given as squared lengths `x₅`, `x₆ ∈ [9, 15.53]`. -/
theorem lat134_mono (h134 : Ineq.Entry0134) {x1 x2 x3 x4 x4' x5 x6 : ℝ}
    (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504)
    (b4 : 4 ≤ x4) (h44 : x4 < x4') (b4' : x4' ≤ 3.01 * 3.01) (b5 : 9 ≤ x5 ∧ x5 ≤ 15.53)
    (b6 : 9 ≤ x6 ∧ x6 ≤ 15.53)
    (hΔ : 0 < Ineq.delta_x x1 x2 x3 x4 x5 x6) (hΔ' : 0 < Ineq.delta_x x1 x2 x3 x4' x5 x6) :
    tauTri ⟨x1, x2, x3, x4, x5, x6⟩ < tauTri ⟨x1, x2, x3, x4', x5, x6⟩ :=
  lat134_mono_pr h134 b1 b2 b3 b4 h44 b4'
    ⟨q4_latPr_diag b1 b3 b5.1, le_trans (q4_latPr_le b1.1 b3.1 (by linarith [b5.1])) b5.2⟩
    ⟨q4_latPr_diag b1 b2 b6.1, le_trans (q4_latPr_le b1.1 b2.1 (by linarith [b6.1])) b6.2⟩ hΔ hΔ'

end Kepler

#print axioms Kepler.lat134_mono_pr
#print axioms Kepler.lat134_mono
