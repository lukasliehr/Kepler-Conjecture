import Kepler.Analytic.Local.QuadMono

/-!
# No interior local minimum along a lateral motion (Section 7, Lemma `lateral motions` (2), entry `1834976363`)

The analytic core of Lemma `lateral motions` (2) ("1834"), used for the edges that are not standard (e.g. the
distinguished edge of `4M6`): along a lateral motion the first derivative of `τ_tri` is `num1 / (2 √Δ (16 - t) t)`
(`latG_hasDerivAt`), and at a zero of `num1` the entry `1834976363` gives `dnum1 < 0`, i.e. `num1` changes sign from
`+` to `-`. Hence a critical point is a strict local maximum, never a local minimum.

* `q4_latG_no_min`: `latG` has no local minimum at an interior point of `((2/h₀)², 15.53)` where `Δ > 0`.
* **`q4_no_min`**: in the coordinates of `q4_mono`, `τ_tri ⟨x₁, …, x₆⟩` has no local minimum in the edge `x₄` on
  `(4, 15.53)` (for norms and the edge `x₅` in `[2, 2h₀]`, any `x₆ ≥ 4` with `√x₆ ≤ √x₁ + √x₂`, and `Δ > 0`).
-/

namespace Kepler

open Set Filter Topology
open scoped Real

/-- **No interior local minimum of `latG`** (entry `1834976363`). -/
theorem q4_latG_no_min (h019 : Ineq.Entry0019) {r1 r2 r3 y5 y6 t0 : ℝ}
    (hr1 : 1 ≤ r1 ∧ r1 ≤ 1 + Ineq.const1) (hr2 : 1 ≤ r2 ∧ r2 ≤ 1 + Ineq.const1)
    (hr3 : 1 ≤ r3 ∧ r3 ≤ 1 + Ineq.const1)
    (hy5 : 2 / 1.26 * (2 / 1.26) ≤ y5 ∧ y5 ≤ 4 * 4) (hy6 : 2 / 1.26 * (2 / 1.26) ≤ y6 ∧ y6 ≤ 4 * 4)
    (ht0 : 2 / 1.26 * (2 / 1.26) < t0) (ht1 : t0 < 15.53) (hD : 0 < Ineq.delta_x 4 4 4 t0 y5 y6)
    (hmin : IsLocalMin (latG r1 r2 r3 y5 y6) t0) : False := by
  have hc : π * Ineq.const1 / π = Ineq.const1 := mul_div_cancel_left₀ Ineq.const1 Real.pi_ne_zero
  have hbr : ∀ r : ℝ, 1 ≤ r ∧ r ≤ 1 + Ineq.const1 → 1 ≤ r ∧ r ≤ 1 + π * Ineq.const1 / π := by
    intro r hr
    rw [hc]
    exact hr
  have hden : ∀ t, 0 < Ineq.delta_x 4 4 4 t y5 y6 → 2 / 1.26 * (2 / 1.26) < t → t < 15.53 →
      0 < 2 * √(Ineq.delta_x 4 4 4 t y5 y6) * (16 - t) * t := by
    intro t h1 h2 h3
    have hs := Real.sqrt_pos.mpr h1
    have h4 : (0 : ℝ) < 2 / 1.26 * (2 / 1.26) := by norm_num
    have h5 : 0 < 16 - t := by linarith
    have h6 : 0 < t := by linarith
    positivity
  -- the conditions near `t0`
  have hDc : Continuous fun t => Ineq.delta_x 4 4 4 t y5 y6 := by
    unfold Ineq.delta_x
    fun_prop
  have hev : ∀ᶠ t in 𝓝 t0, 0 < Ineq.delta_x 4 4 4 t y5 y6 ∧ 2 / 1.26 * (2 / 1.26) < t ∧ t < 15.53 :=
    (hDc.continuousAt.eventually (lt_mem_nhds hD)).and ((lt_mem_nhds ht0).and (gt_mem_nhds ht1))
  -- the first derivative vanishes at `t0`
  have h0 := hmin.hasDerivAt_eq_zero (latG_hasDerivAt r1 r2 r3 y5 y6 hD)
  have hn0 : Ineq.num1 r1 r2 r3 t0 y5 y6 = 0 := by
    rcases div_eq_zero_iff.mp h0 with h | h
    · exact h
    · exact absurd h (hden t0 hD ht0 ht1).ne'
  -- the second derivative is negative there (entry `1834976363`)
  have hdn : Ineq.dnum1 r1 r2 r3 t0 y5 y6 < 0 := by
    rcases h019 r1 r2 r3 t0 y5 y6 (hbr r1 hr1) (hbr r2 hr2) (hbr r3 hr3) ⟨ht0.le, ht1.le⟩ hy5 hy6 with
      h | h | h
    · linarith
    · linarith
    · exact h
  -- so `num1 < 0` just after `t0`
  have hnd := lat_hasDerivAt_num1 r1 r2 r3 y5 y6 t0
  have hsub' : Ioi t0 ⊆ {t0}ᶜ := fun s hs => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact (Set.mem_Ioi.mp hs).ne'
  have hsl : ∀ᶠ s in 𝓝[>] t0, slope (fun t => Ineq.num1 r1 r2 r3 t y5 y6) t0 s < 0 :=
    ((hasDerivAt_iff_tendsto_slope.mp hnd).mono_left (nhdsWithin_mono t0 hsub')).eventually
      (eventually_lt_nhds (by linarith))
  have hneg : ∀ᶠ s in 𝓝[>] t0, Ineq.num1 r1 r2 r3 s y5 y6 < 0 := by
    filter_upwards [hsl, self_mem_nhdsWithin] with s hs hcs
    have hcs' : t0 < s := hcs
    rw [slope_def_field, hn0, sub_zero] at hs
    by_contra hns
    push Not at hns
    have := div_nonneg hns (sub_pos.mpr hcs').le
    linarith
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hneg.and (hev.filter_mono nhdsWithin_le_nhds))
  have hu' : t0 < u := hu
  -- a point `s ∈ (t0, u)` with `latG t0 ≤ latG s`
  have hmin' : ∀ᶠ s in 𝓝 t0, latG r1 r2 r3 y5 y6 t0 ≤ latG r1 r2 r3 y5 y6 s := hmin
  obtain ⟨s, hs1, hs2, hs3⟩ := ((hmin'.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hu')).exists
  -- the mean value theorem on `[t0, s]`: `latG s < latG t0`
  have hder : ∀ t ∈ Icc t0 s, HasDerivAt (latG r1 r2 r3 y5 y6)
      (Ineq.num1 r1 r2 r3 t y5 y6 / (2 * √(Ineq.delta_x 4 4 4 t y5 y6) * (16 - t) * t)) t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]
      exact latG_hasDerivAt r1 r2 r3 y5 y6 hD
    · exact latG_hasDerivAt r1 r2 r3 y5 y6 (hsub ⟨h, lt_of_le_of_lt ht.2 hs3⟩).2.1
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (latG r1 r2 r3 y5 y6)
    (fun t => Ineq.num1 r1 r2 r3 t y5 y6 / (2 * √(Ineq.delta_x 4 4 4 t y5 y6) * (16 - t) * t)) hs2
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt) (fun t ht => hder t (Ioo_subset_Icc_self ht))
  have hξu : ξ ∈ Ioo t0 u := ⟨hξ.1, lt_trans hξ.2 hs3⟩
  obtain ⟨hn, hD', hl, hr⟩ := hsub hξu
  have hneg' : (latG r1 r2 r3 y5 y6 s - latG r1 r2 r3 y5 y6 t0) / (s - t0) < 0 := by
    rw [← hξe]
    exact div_neg_of_neg_of_pos hn (hden ξ hD' hl hr)
  have := mul_neg_of_neg_of_pos hneg' (sub_pos.mpr hs2)
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hs2.ne')] at this
  linarith

/-- **No interior local minimum along a lateral motion**: `τ_tri ⟨x₁, …, x₆⟩` has no local minimum in the edge
`x₄ ∈ (4, 15.53)` (entry `1834976363`). -/
theorem q4_no_min (h019 : Ineq.Entry0019) {x1 x2 x3 x4 x5 x6 : ℝ}
    (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504)
    (b4 : 4 < x4) (b4' : x4 < 15.53) (b5 : 4 ≤ x5 ∧ x5 ≤ 6.3504) (b6 : 4 ≤ x6) (b6' : x6 ≤ (√x1 + √x2) ^ 2)
    (hΔ : 0 < Ineq.delta_x x1 x2 x3 x4 x5 x6)
    (hmin : ∀ᶠ t in 𝓝 x4, tauTri ⟨x1, x2, x3, x4, x5, x6⟩ ≤ tauTri ⟨x1, x2, x3, t, x5, x6⟩) : False := by
  have h1 : 0 < x1 := by linarith [b1.1]
  have h2 : 0 < x2 := by linarith [b2.1]
  have h3 : 0 < x3 := by linarith [b3.1]
  have hs : 0 < √x2 * √x3 := mul_pos (Real.sqrt_pos.mpr h2) (Real.sqrt_pos.mpr h3)
  set k := 4 / (√x2 * √x3) with hk
  have hk0 : 0 < k := div_pos (by norm_num) hs
  -- `latPr x₂ x₃` is affine with slope `k`
  have hlin : ∀ t, latPr x2 x3 t = latPr x2 x3 x4 + k * (t - x4) := by
    intro t
    simp only [latPr, hk]
    field_simp
    ring
  -- `latG` has a local minimum at the projected edge
  set t0 := latPr x2 x3 x4 with ht0
  have hψ : Continuous fun t' : ℝ => x4 + (t' - t0) / k := by fun_prop
  have hmin' : IsLocalMin (latG (Ineq.rho_fun √x1) (Ineq.rho_fun √x2) (Ineq.rho_fun √x3) (latPr x1 x3 x5)
      (latPr x1 x2 x6)) t0 := by
    have ht : Tendsto (fun t' : ℝ => x4 + (t' - t0) / k) (𝓝 t0) (𝓝 x4) := by
      convert hψ.tendsto t0 using 2
      simp
    filter_upwards [ht.eventually hmin] with t' h
    rw [triLoc_tau_eq h1 h2 h3, triLoc_tau_eq h1 h2 h3, hlin (x4 + (t' - t0) / k)] at h
    have e : t0 + k * (x4 + (t' - t0) / k - x4) = t' := by field_simp; ring
    rw [e] at h
    linarith
  -- the bounds of the entry
  have hy5 := latPr_bounds b1 b3 b5
  have hy6l : 2 / 1.26 * (2 / 1.26) ≤ latPr x1 x2 x6 := by
    have hl := (latPr_bounds b1 b2 ⟨le_refl 4, by norm_num⟩).1
    have hm : latPr x1 x2 4 ≤ latPr x1 x2 x6 := by
      unfold latPr
      have : (x1 + x2 - x6) / (√x1 * √x2) ≤ (x1 + x2 - 4) / (√x1 * √x2) :=
        div_le_div_of_nonneg_right (by linarith) (mul_pos (Real.sqrt_pos.mpr h1) (Real.sqrt_pos.mpr h2)).le
      linarith
    linarith
  have ht0l : 2 / 1.26 * (2 / 1.26) < t0 := by
    have hl := (latPr_bounds b2 b3 ⟨le_refl 4, by norm_num⟩).1
    have : latPr x2 x3 4 < t0 := by
      rw [ht0, hlin 4]
      nlinarith
    linarith
  have ht0r : t0 < 15.53 := lt_of_le_of_lt (q4_latPr_le b2.1 b3.1 (by linarith)) b4'
  have hD : 0 < Ineq.delta_x 4 4 4 t0 (latPr x1 x3 x5) (latPr x1 x2 x6) := by
    have e := lat_delta_scale h1 h2 h3 x4 x5 x6
    have hpos : 0 < x1 * x2 * x3 := by positivity
    have h' : 0 < Ineq.delta_x 4 4 4 t0 (latPr x1 x3 x5) (latPr x1 x2 x6) * (x1 * x2 * x3) := by
      rw [ht0, e]
      linarith
    exact (pos_iff_pos_of_mul_pos h').mpr hpos
  exact q4_latG_no_min h019 (lat_rho_box b1) (lat_rho_box b2) (lat_rho_box b3) ⟨hy5.1, by linarith [hy5.2]⟩
    ⟨hy6l, by linarith [q4_latPr_le16 b1.1 b2.1 b6']⟩ ht0l ht0r hD hmin'

end Kepler

#print axioms Kepler.q4_latG_no_min
#print axioms Kepler.q4_no_min
