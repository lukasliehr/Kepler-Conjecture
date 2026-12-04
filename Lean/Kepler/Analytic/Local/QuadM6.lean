import Kepler.Analytic.Local.QuadGen
import Kepler.Analytic.Local.QuadExt
import Kepler.Analytic.Local.QuadPro

/-!
# The system `4M6` (Section 7: Proposition `completeness`, quadrilaterals, and Lemma `lateral motions`)

`4M6`: four vertices, the distinguished edge `v 0 v 1 ∈ [2h₀, 3.01]`, the other edges standard, both diagonals
`≥ 3.01` (`QG lo6 hi6 3.01`). Following the text, at a minimizer `v` of `τ` (strictly convex):

* a diagonal equal to `3.01` gives `4T5` (`q4_T5`, `q4_T5'`);
* otherwise the three standard edges have length `2` (Lemma `lateral motions` (1), `qg_lat1` applied to the shifts of
  `v`; entry `4828966562`), and the distinguished edge is at an end of its range (Lemma `lateral motions` (2),
  `qg_ext`: a two-sided lateral motion and the absence of interior local minima, entry `1834976363`);
* the end `2h₀` is impossible (`q4_T2h0`, entry `8495326405`), the end `3.01` is the terminal system `4T3`.

**`q4M6_of`**: the claim `Q4M6` of `Local/QuadPro.lean` follows from `4T3` (`Q4T3`) and the absence of minimizers
with a straight vertex (`Q4M6str`: a minimizer of `τ` on `4M6` with a vanishing determinant has `τ ≥ 0.477`). Hence
**`main_local_quad4_of_T3`**: Theorem `main-local` (4) from `Q4T3` and `Q4M6str`.
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

/-! ## Tools -/

theorem q4_evF {F : Filter ℝ} (hF : F ≤ 𝓝 0) {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f) (h : c < f 0) :
    ∀ᶠ s in F, c < f s :=
  (hf.continuousAt.eventually (lt_mem_nhds h)).filter_mono hF

theorem q4_evF' {F : Filter ℝ} (hF : F ≤ 𝓝 0) {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f) (h : f 0 < c) :
    ∀ᶠ s in F, f s < c :=
  (hf.continuousAt.eventually (gt_mem_nhds h)).filter_mono hF

theorem q4_sq_ge4 {t : ℝ} (h : 2 ≤ t) : 4 ≤ t ^ 2 := by nlinarith
theorem q4_sq_gt4 {t : ℝ} (h : 2 < t) : 4 < t ^ 2 := by nlinarith
theorem q4_sq_ge9 {t : ℝ} (h : 3 ≤ t) : 9 ≤ t ^ 2 := by nlinarith
theorem q4_sq_le_std {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 2 * h0) : t ^ 2 ≤ 6.3504 := by
  have hh : h0 = 1.26 := rfl
  rw [hh] at h
  nlinarith
theorem q4_sq_le301 {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 3.01) : t ^ 2 ≤ 3.01 * 3.01 := by nlinarith
theorem q4_sq_lt39 {t : ℝ} (ht : 0 ≤ t) (h : t < 3.9) : t ^ 2 < 15.53 := by nlinarith
theorem q4_sq_lt_sq {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : a ^ 2 < b ^ 2 := by nlinarith
theorem q4_tri_sq (a b : R3) : ‖a - b‖ ^ 2 ≤ (√(‖b‖ ^ 2) + √(‖a‖ ^ 2)) ^ 2 := by
  rw [sqrt_norm_sq, sqrt_norm_sq]
  have h := norm_sub_le a b
  nlinarith [mul_le_mul h h (norm_nonneg _) (add_nonneg (norm_nonneg a) (norm_nonneg b)), norm_nonneg (a - b)]

/-- `q4_mono` with the fixed edge `x₅` up to `3.01²` (a distinguished edge). -/
theorem q4_mono' (h087 : Ineq.Entry0087) {x1 x2 x3 x4 x4' x5 x6 : ℝ}
    (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504)
    (b4 : 4 ≤ x4) (h44 : x4 < x4') (b4' : x4' ≤ 6.3504) (b5 : 4 ≤ x5 ∧ x5 ≤ 3.01 * 3.01) (b6 : 9 ≤ x6)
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
  have hy5 : 2 / 1.26 * (2 / 1.26) ≤ latPr x1 x3 x5 ∧ latPr x1 x3 x5 ≤ 3.01 * 3.01 := by
    constructor
    · have hl := (latPr_bounds b1 b3 ⟨le_refl 4, by norm_num⟩).1
      have hm : latPr x1 x3 4 ≤ latPr x1 x3 x5 := by
        unfold latPr
        have : (x1 + x3 - x5) / (√x1 * √x3) ≤ (x1 + x3 - 4) / (√x1 * √x3) :=
          div_le_div_of_nonneg_right (by linarith [b5.1])
            (mul_pos (Real.sqrt_pos.mpr h1) (Real.sqrt_pos.mpr h3)).le
        linarith
      linarith
    · exact le_trans (q4_latPr_le b1.1 b3.1 (by linarith [b5.1])) b5.2
  exact q4_latG_mono h087 (lat_rho_box b1) (lat_rho_box b2) (lat_rho_box b3) hy5
    ⟨q4_latPr_diag b1 b2 b6, q4_latPr_le16 b1.1 b2.1 b6'⟩ (latPr_bounds b2 b3 ⟨b4, by linarith⟩).1 htt
    (le_trans (q4_latPr_le b2.1 b3.1 (by linarith)) b4') hD hD'

/-- **The two-sided lateral motion**: `x` turns about the axis `ℝ a` with `|x|` and `|x - a|` fixed; `|x - b|`
decreases for `s > 0` and increases for `s < 0` (if `b` is not in the plane of `0, a, x`). -/
theorem q4_curve2 {a x b : R3} (ha : a ≠ 0) (hd : det3 a x b ≠ 0) :
    ∃ u : ℝ → R3, Continuous u ∧ u 0 = x ∧ (∀ s, ‖u s‖ = ‖x‖) ∧ (∀ s, dist (u s) a = dist x a) ∧
      (∀ᶠ s in 𝓝[>] (0 : ℝ), dist (u s) b < dist x b) ∧ (∀ᶠ s in 𝓝[<] (0 : ℝ), dist x b < dist (u s) b) := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  obtain ⟨σ, hσ2, hσd⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * det3 a x b := by
    rcases lt_or_gt_of_ne hd with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  set q := perpTo a x with hq
  set r : R3 := (σ / ‖a‖) • cross a x with hr
  have haq : ⟪a, q⟫ = 0 := inner_perpTo_self a x ha
  have hqa : ⟪q, a⟫ = 0 := by rw [real_inner_comm]; exact haq
  have har : ⟪a, r⟫ = 0 := by rw [hr, real_inner_smul_right, inner_cross_left, mul_zero]
  have hra : ⟪r, a⟫ = 0 := by rw [real_inner_comm]; exact har
  have hxr : ⟪x, r⟫ = 0 := by rw [hr, real_inner_smul_right, inner_cross_right, mul_zero]
  have hrx : ⟪r, x⟫ = 0 := by rw [real_inner_comm]; exact hxr
  have hqr : ⟪q, r⟫ = 0 := by
    rw [hq, perpTo, inner_sub_left, real_inner_smul_left, hxr, har, mul_zero, sub_zero]
  have hrq' : ⟪r, q⟫ = 0 := by rw [real_inner_comm]; exact hqr
  have hxq : ⟪x, q⟫ = ‖q‖ ^ 2 := by
    have e : x = q + (⟪a, x⟫ / ‖a‖ ^ 2) • a := by rw [hq, perpTo, sub_add_cancel]
    have : ⟪x, q⟫ = ⟪q, q⟫ + (⟪a, x⟫ / ‖a‖ ^ 2) * ⟪a, q⟫ := by
      conv_lhs => rw [e]
      rw [inner_add_left, real_inner_smul_left]
    rw [this, haq, real_inner_self_eq_norm_sq, mul_zero, add_zero]
  have hqx : ⟪q, x⟫ = ‖q‖ ^ 2 := by rw [real_inner_comm]; exact hxq
  have hrr : ‖r‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [hr, norm_smul, mul_pow, norm_cross_sq, hq, norm_perpTo_sq a x ha, Real.norm_eq_abs, sq_abs, div_pow,
      hσ2]
    ring
  have hrb : 0 < ⟪r, b⟫ := by
    rw [hr, real_inner_smul_left, real_inner_comm, ← det3_eq_inner_cross, div_mul_eq_mul_div]
    exact div_pos hσd hna
  have hnorm : ∀ s, ‖latU x q r s‖ ^ 2 = ‖x‖ ^ 2 := by
    intro s
    have h1 : (1 + s ^ 2) ≠ 0 := by positivity
    rw [← real_inner_self_eq_norm_sq (latU x q r s), latU]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hxq, hqx, hxr, hrx,
      hqr, hrq', real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq q, real_inner_self_eq_norm_sq r, hrr]
    field_simp
    ring
  have hinner : ∀ s (c : R3), ⟪latU x q r s, c⟫ =
      ⟪x, c⟫ + (-(2 * s ^ 2) / (1 + s ^ 2)) * ⟪q, c⟫ + (2 * s / (1 + s ^ 2)) * ⟪r, c⟫ := by
    intro s c
    rw [latU, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hsq : ∀ {y z : R3}, ‖y‖ ^ 2 = ‖z‖ ^ 2 → ‖y‖ = ‖z‖ := by
    intro y z h
    rw [← Real.sqrt_sq (norm_nonneg y), h, Real.sqrt_sq (norm_nonneg z)]
  have hfac : ∀ s, (-(2 * s ^ 2) / (1 + s ^ 2)) * ⟪q, b⟫ + (2 * s / (1 + s ^ 2)) * ⟪r, b⟫ =
      (2 * s / (1 + s ^ 2)) * (⟪r, b⟫ - s * ⟪q, b⟫) := by
    intro s
    have h1 : (1 + s ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  have hdsq : ∀ s, dist (latU x q r s) b ^ 2 =
      dist x b ^ 2 - 2 * ((2 * s / (1 + s ^ 2)) * (⟪r, b⟫ - s * ⟪q, b⟫)) := by
    intro s
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, hnorm s, hinner s b, ← hfac s]
    ring
  have hcont : Continuous fun s : ℝ => ⟪r, b⟫ - s * ⟪q, b⟫ := by fun_prop
  have h0 : (0 : ℝ) < (fun s : ℝ => ⟪r, b⟫ - s * ⟪q, b⟫) 0 := by simpa using hrb
  refine ⟨latU x q r, ?_, ?_, fun s => hsq (hnorm s), fun s => ?_, ?_, ?_⟩
  · have h1 : Continuous fun s : ℝ => -(2 * s ^ 2) / (1 + s ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun s => by positivity)
    have h2 : Continuous fun s : ℝ => 2 * s / (1 + s ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun s => by positivity)
    exact (continuous_const.add (h1.smul continuous_const)).add (h2.smul continuous_const)
  · simp [latU]
  · rw [dist_eq_norm, dist_eq_norm]
    apply hsq
    rw [norm_sub_sq_real, norm_sub_sq_real, hnorm s, hinner s a, hqa, hra, mul_zero, mul_zero, add_zero, add_zero]
  · filter_upwards [q4_evF nhdsWithin_le_nhds hcont h0, self_mem_nhdsWithin] with s hs1 hs2
    have hs : 0 < s := hs2
    have hp : 0 < (2 * s / (1 + s ^ 2)) * (⟪r, b⟫ - s * ⟪q, b⟫) := mul_pos (by positivity) hs1
    have h2 : dist (latU x q r s) b ^ 2 < dist x b ^ 2 := by rw [hdsq s]; linarith
    nlinarith [dist_nonneg (x := latU x q r s) (y := b), dist_nonneg (x := x) (y := b)]
  · filter_upwards [q4_evF nhdsWithin_le_nhds hcont h0, self_mem_nhdsWithin] with s hs1 hs2
    have hs : s < 0 := hs2
    have hn : (2 * s / (1 + s ^ 2)) * (⟪r, b⟫ - s * ⟪q, b⟫) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (by positivity)) hs1
    have h2 : dist x b ^ 2 < dist (latU x q r s) b ^ 2 := by rw [hdsq s]; linarith
    nlinarith [dist_nonneg (x := latU x q r s) (y := b), dist_nonneg (x := x) (y := b)]

/-! ## Lemma `lateral motions` in `QG` -/

set_option maxHeartbeats 1000000 in
/-- **Lateral motion of `v 1` about `ℝ v 0`** (Lemma `lateral motions` (1)): in a system with the edge `v 0 v 1` in
`[2, 3.01]`, the edge `v 1 v 2` standard and the diagonals `≥ 3`, if `|v 1 - v 3|` and `|v 1 - v 2|` exceed their
lower bounds, a strictly convex configuration of the system has a smaller `τ`. -/
theorem qg_lat1 (h087 : Ineq.Entry0087) {lo hi : ℕ → ℝ} {dl : ℝ} (hlo : ∀ n, lo (n + 4) = lo n)
    (hhi : ∀ n, hi (n + 4) = hi n) {v : ℕ → R3} (hv : v ∈ QG lo hi dl) (hc : ConvPoly v 4) (hdl : 3 ≤ dl)
    (h13 : dl < dist (v 1) (v 3)) (hl0 : 2 ≤ lo 0) (hh0 : hi 0 ≤ 3.01) (hl1 : 2 ≤ lo 1) (hh1 : hi 1 ≤ 2 * h0)
    (h12 : lo 1 < dist (v 1) (v 2)) : ∃ w ∈ QG lo hi dl, ConvPoly w 4 ∧ tauP w 4 < tauP v 4 := by
  have hh : h0 = 1.26 := rfl
  have hn := hv.2.1
  have he01 : lo 0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ hi 0 := hv.2.2.1 0
  have he12 : lo 1 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ hi 1 := hv.2.2.1 1
  have hd02 : dl ≤ dist (v 0) (v 2) := hv.2.2.2.1 0
  have d0 : 0 < det3 (v 0) (v 1) (v 2) := hc.convex 0 2 le_rfl (by norm_num)
  have ha : v 0 ≠ 0 := by
    intro h
    have := (hn 0).1
    rw [h, norm_zero] at this
    norm_num at this
  obtain ⟨u, hu, hu0, hun, hua, hub⟩ := q4_curve ha d0.ne'
  have hcd := q4_evF (F := 𝓝[>] 0) nhdsWithin_le_nhds (f := fun s => dist (u s) (v 2))
    (hu.dist continuous_const) (by simp only [hu0]; exact h12)
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), (lo 0 ≤ dist (v 0) (u s) ∧ dist (v 0) (u s) ≤ hi 0) ∧
      (lo 1 ≤ dist (u s) (v 2) ∧ dist (u s) (v 2) ≤ hi 1) := by
    filter_upwards [hub, hcd] with s hs1 hs2
    have hs2' : lo 1 < dist (u s) (v 2) := hs2
    refine ⟨?_, hs2'.le, by linarith [he12.2]⟩
    rw [dist_comm, hua s, dist_comm]
    exact he01
  obtain ⟨s, ⟨hwQ, hwc, hdet', hτ⟩, hs1, hs2⟩ :=
    ((qg_move hlo hhi hv hc h13 hu hu0 hun nhdsWithin_le_nhds hev).and (hub.and hcd)).exists
  have hs2' : lo 1 < dist (u s) (v 2) := hs2
  refine ⟨q4rep v (u s), hwQ, hwc, ?_⟩
  -- the edge `|v 1 - v 2|` decreases, the rest of the triangle `v 1, v 0, v 2` is unchanged
  have hlt : tauTri (sx (u s) (v 0) (v 2)) < tauTri (sx (v 1) (v 0) (v 2)) := by
    rw [q4_tauTri_cyc (u s), q4_tauTri_cyc (v 1)]
    have hus0 : ‖u s - v 0‖ = ‖v 1 - v 0‖ := by rw [← dist_eq_norm, ← dist_eq_norm, hua s]
    have hD : 0 < (sx (v 0) (v 2) (u s)).delta := by
      rw [delta_eq, det3_swap23, neg_sq]
      have : det3 (v 0) (u s) (v 2) ≠ 0 := hdet'.ne'
      positivity
    have hD' : 0 < (sx (v 0) (v 2) (v 1)).delta := by
      rw [delta_eq, det3_swap23, neg_sq]
      have : det3 (v 0) (v 1) (v 2) ≠ 0 := d0.ne'
      positivity
    simp only [SX.delta, sx, hun s, hus0] at hD hD' ⊢
    have h44 : ‖u s - v 2‖ ^ 2 < ‖v 1 - v 2‖ ^ 2 := by
      have h := hs1
      rw [dist_eq_norm, dist_eq_norm] at h
      exact q4_sq_lt_sq (norm_nonneg _) h
    have hb4 : 4 ≤ ‖u s - v 2‖ ^ 2 := q4_sq_ge4 (by rw [← dist_eq_norm]; linarith)
    have b4' : ‖v 1 - v 2‖ ^ 2 ≤ 6.3504 :=
      q4_sq_le_std (norm_nonneg _) (by rw [← dist_eq_norm]; linarith [he12.2])
    have b5 : 4 ≤ ‖v 1 - v 0‖ ^ 2 ∧ ‖v 1 - v 0‖ ^ 2 ≤ 3.01 * 3.01 :=
      ⟨q4_sq_ge4 (by rw [← dist_eq_norm, dist_comm]; linarith [he01.1]),
        q4_sq_le301 (norm_nonneg _) (by rw [← dist_eq_norm, dist_comm]; linarith [he01.2])⟩
    have b6 : 9 ≤ ‖v 2 - v 0‖ ^ 2 := q4_sq_ge9 (by rw [← dist_eq_norm, dist_comm]; linarith)
    have b6' := q4_tri_sq (v 2) (v 0)
    exact q4_mono' h087 (norm_sq_box (hn 0).1 (hn 0).2) (norm_sq_box (hn 2).1 (hn 2).2)
      (norm_sq_box (hn 1).1 (hn 1).2) hb4 h44 b4' b5 b6 b6' hD hD'
  rw [hτ]
  linarith

set_option maxHeartbeats 1000000 in
/-- **The distinguished edge is extremal** (Lemma `lateral motions` (2), entry `1834976363`): at a minimizer of `τ`
among the strictly convex configurations of the system, with `|v 1 - v 3|` above its lower bound, the edge `v 0 v 1`
(with the bounds in `[2, 3.9)`, the edge `v 1 v 2` standard, the diagonals `≥ 3`) is at one of its bounds. -/
theorem qg_ext (h019 : Ineq.Entry0019) {lo hi : ℕ → ℝ} {dl : ℝ} (hlo : ∀ n, lo (n + 4) = lo n)
    (hhi : ∀ n, hi (n + 4) = hi n) {v : ℕ → R3} (hv : v ∈ QG lo hi dl) (hc : ConvPoly v 4)
    (hmin : ∀ w ∈ QG lo hi dl, ConvPoly w 4 → tauP v 4 ≤ tauP w 4) (hdl : 3 ≤ dl) (h13 : dl < dist (v 1) (v 3))
    (hl0 : 2 ≤ lo 0) (hh0 : hi 0 < 3.9) (hl1 : 2 ≤ lo 1) (hh1 : hi 1 ≤ 2 * h0)
    (ha : lo 0 < dist (v 0) (v 1)) (hb : dist (v 0) (v 1) < hi 0) : False := by
  have hh : h0 = 1.26 := rfl
  have hn := hv.2.1
  have he12 : lo 1 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ hi 1 := hv.2.2.1 1
  have hd02 : dl ≤ dist (v 0) (v 2) := hv.2.2.2.1 0
  have d0 : 0 < det3 (v 0) (v 1) (v 2) := hc.convex 0 2 le_rfl (by norm_num)
  have e210 : det3 (v 2) (v 1) (v 0) = -det3 (v 0) (v 1) (v 2) := by simp only [det3]; ring
  have d0' : det3 (v 2) (v 1) (v 0) ≠ 0 := by rw [e210]; exact neg_ne_zero.mpr d0.ne'
  have hv2 : v 2 ≠ 0 := by
    intro h
    have := (hn 2).1
    rw [h, norm_zero] at this
    norm_num at this
  obtain ⟨u, hu, hu0, hun, hua, hpos, hneg⟩ := q4_curve2 hv2 d0'
  -- the triangle `v 1, v 0, v 2` in the coordinates of `q4_no_min`
  set g : ℝ → ℝ := fun t => tauTri ⟨‖v 2‖ ^ 2, ‖v 0‖ ^ 2, ‖v 1‖ ^ 2, t, ‖v 1 - v 2‖ ^ 2, ‖v 0 - v 2‖ ^ 2⟩ with hg
  have key : ∀ y : R3, ‖y‖ = ‖v 1‖ → ‖y - v 2‖ = ‖v 1 - v 2‖ →
      tauTri (sx y (v 0) (v 2)) = g (‖y - v 0‖ ^ 2) := by
    intro y hy1 hy2
    rw [tauTri_swap y (v 2) (v 0), q4_tauTri_cyc y (v 2) (v 0)]
    simp only [sx, hg, hy1, hy2]
  have hus2 : ∀ s, ‖u s - v 2‖ = ‖v 1 - v 2‖ := fun s => by rw [← dist_eq_norm, ← dist_eq_norm, hua s]
  -- near `s = 0` the moved configurations are admissible, so `τ_tri` does not decrease
  have hc1 : Continuous fun s => dist (v 0) (u s) := continuous_const.dist hu
  have e1 := q4_evF le_rfl hc1 (by simp only [hu0]; exact ha)
  have e2 := q4_evF' le_rfl hc1 (by simp only [hu0]; exact hb)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), (lo 0 ≤ dist (v 0) (u s) ∧ dist (v 0) (u s) ≤ hi 0) ∧
      (lo 1 ≤ dist (u s) (v 2) ∧ dist (u s) (v 2) ≤ hi 1) := by
    filter_upwards [e1, e2] with s h1 h2
    exact ⟨⟨le_of_lt h1, le_of_lt h2⟩, by rw [hua s]; exact he12⟩
  have hloc : ∀ᶠ s in 𝓝 (0 : ℝ), g (‖v 1 - v 0‖ ^ 2) ≤ g (‖u s - v 0‖ ^ 2) := by
    filter_upwards [qg_move hlo hhi hv hc h13 hu hu0 hun le_rfl hev] with s hs
    obtain ⟨hwQ, hwc, -, hτ⟩ := hs
    have h := hmin _ hwQ hwc
    rw [hτ, key (u s) (hun s) (hus2 s), key (v 1) rfl rfl] at h
    linarith
  -- the moving edge takes all values near `|v 1 - v 0|²`
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.mp hloc
  obtain ⟨s1, hs1a, hs1b⟩ := (hpos.and (Ioo_mem_nhdsGT hδ)).exists
  obtain ⟨s2, hs2a, hs2b⟩ := (hneg.and (Ioo_mem_nhdsLT (show -δ < 0 by linarith))).exists
  set φ : ℝ → ℝ := fun s => ‖u s - v 0‖ ^ 2 with hφ
  have hφc : Continuous φ := ((hu.sub continuous_const).norm).pow 2
  have hφ0 : φ 0 = ‖v 1 - v 0‖ ^ 2 := by simp only [hφ, hu0]
  have hφ1 : φ s1 < φ 0 := by
    rw [hφ0]
    simp only [hφ]
    rw [dist_eq_norm, dist_eq_norm] at hs1a
    exact q4_sq_lt_sq (norm_nonneg _) hs1a
  have hφ2 : φ 0 < φ s2 := by
    rw [hφ0]
    simp only [hφ]
    rw [dist_eq_norm, dist_eq_norm] at hs2a
    exact q4_sq_lt_sq (norm_nonneg _) hs2a
  have hs21 : s2 ≤ s1 := by linarith [hs1b.1, hs2b.2]
  have hivt := intermediate_value_Icc' hs21 hφc.continuousOn
  have hloc' : ∀ᶠ t in 𝓝 (‖v 1 - v 0‖ ^ 2), g (‖v 1 - v 0‖ ^ 2) ≤ g t := by
    rw [← hφ0]
    filter_upwards [Icc_mem_nhds hφ1 hφ2] with t ht
    obtain ⟨s, hs, rfl⟩ := hivt ht
    rw [hφ0]
    apply hδP
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hs.1, hs.2, hs1b.2, hs2b.1]
  -- no interior local minimum (entry `1834976363`)
  have hD : 0 < (sx (v 2) (v 0) (v 1)).delta := by
    have e : det3 (v 2) (v 0) (v 1) = det3 (v 0) (v 1) (v 2) := by simp only [det3]; ring
    rw [delta_eq, e]
    positivity
  simp only [SX.delta, sx] at hD
  have b4 : 4 < ‖v 1 - v 0‖ ^ 2 := q4_sq_gt4 (by rw [← dist_eq_norm, dist_comm]; linarith)
  have b4' : ‖v 1 - v 0‖ ^ 2 < 15.53 :=
    q4_sq_lt39 (norm_nonneg _) (by rw [← dist_eq_norm, dist_comm]; linarith)
  have b5 : 4 ≤ ‖v 1 - v 2‖ ^ 2 ∧ ‖v 1 - v 2‖ ^ 2 ≤ 6.3504 :=
    ⟨q4_sq_ge4 (by rw [← dist_eq_norm]; linarith [he12.1]),
      q4_sq_le_std (norm_nonneg _) (by rw [← dist_eq_norm]; linarith [he12.2])⟩
  have b6 : 4 ≤ ‖v 0 - v 2‖ ^ 2 := by
    have := q4_sq_ge9 (show 3 ≤ ‖v 0 - v 2‖ by rw [← dist_eq_norm]; linarith)
    linarith
  have b6' := q4_tri_sq (v 0) (v 2)
  exact q4_no_min h019 (norm_sq_box (hn 2).1 (hn 2).2) (norm_sq_box (hn 0).1 (hn 0).2)
    (norm_sq_box (hn 1).1 (hn 1).2) b4 b4' b5 b6 b6' hD hloc'

/-! ## The system `4M6` -/

/-- The lower bounds of the edges of `4M6`: `2h₀` for the distinguished edge `x 0 x 1`, `2` for the others. -/
noncomputable def lo6 (n : ℕ) : ℝ := if n % 4 = 0 then 2 * h0 else 2

/-- The upper bounds of the edges of `4M6`: `3.01` for the distinguished edge `x 0 x 1`, `2h₀` for the others. -/
noncomputable def hi6 (n : ℕ) : ℝ := if n % 4 = 0 then 3.01 else 2 * h0

theorem lo6_per (n : ℕ) : lo6 (n + 4) = lo6 n := by simp only [lo6, Nat.add_mod_right]
theorem hi6_per (n : ℕ) : hi6 (n + 4) = hi6 n := by simp only [hi6, Nat.add_mod_right]
theorem lo6_0 : lo6 0 = 2 * h0 := by simp [lo6]
theorem lo6_1 : lo6 1 = 2 := by simp [lo6]
theorem lo6_2 : lo6 2 = 2 := by simp [lo6]
theorem lo6_3 : lo6 3 = 2 := by simp [lo6]
theorem hi6_0 : hi6 0 = 3.01 := by simp [hi6]
theorem hi6_1 : hi6 1 = 2 * h0 := by simp [hi6]
theorem hi6_2 : hi6 2 = 2 * h0 := by simp [hi6]
theorem hi6_3 : hi6 3 = 2 * h0 := by simp [hi6]

/-- **`4T3`** (Lemma `4T3` of the text, with the constant `0.477`): a strictly convex quadrilateral with the edges
`3.01, 2, 2, 2` and both diagonals `> 3.01` has `τ ≥ 0.477` (the text proves `τ > 0.513`). -/
def Q4T3 : Prop :=
  ∀ v : ℕ → R3, ConvPoly v 4 → (∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0) → dist (v 0) (v 1) = 3.01 →
    dist (v 1) (v 2) = 2 → dist (v 2) (v 3) = 2 → dist (v 3) (v 0) = 2 → 3.01 < dist (v 0) (v 2) →
    3.01 < dist (v 1) (v 3) → 0.477 ≤ tauP v 4

/-- **No straight vertex at a minimizer of `4M6`**: a minimizer of `τ` on the configurations of `4M6` with a vanishing
determinant (a straight vertex) has `τ ≥ 0.477` (the text: Lemma `straight vertices` and the entries `6184614449`,
`1348932091`, `5557288534`, `2073661826`, `8405387449`, `9368433105`, `5550839403`). -/
def Q4M6str : Prop :=
  ∀ v ∈ QG lo6 hi6 3.01, (∀ w ∈ QG lo6 hi6 3.01, tauD v 4 ≤ tauD w 4) →
    (∃ n, det3 (v n) (v (n + 1)) (v (n + 2)) = 0) → 0.477 ≤ tauD v 4

set_option maxHeartbeats 1000000 in
/-- **`4M6 ⇒ {4T3, 4T5}`**: the claim `Q4M6` from `4T3` and the absence of straight vertices. -/
theorem q4M6_of (h087 : Ineq.Entry0087) (h019 : Ineq.Entry0019) (h212 : Ineq.Entry0212) (h034 : Ineq.Entry0034)
    (h203 : Ineq.Entry0203) (hT3 : Q4T3) (hstr : Q4M6str) : Q4M6 := by
  intro x hL h01 hE hD
  by_contra hlt
  push Not at hlt
  have hh : h0 = 1.26 := rfl
  -- `x` is a configuration of `4M6`
  have hx : x ∈ QG lo6 hi6 3.01 := by
    have hnn : ∀ m, 2 ≤ ‖x m‖ ∧ ‖x m‖ ≤ 2 * h0 := fun m => ⟨hL.norm_ge m, hL.norm_le m⟩
    have hdet : ∀ m, 0 ≤ det3 (x m) (x (m + 1)) (x (m + 2)) :=
      fun m => (hL.conv.convex m 2 le_rfl (by norm_num)).le
    have hdg : ∀ m, 3.01 ≤ dist (x m) (x (m + 2)) := fun m => lfan_diag2 hL hD m
    have x4 : x 4 = x 0 := hL.conv.x_k
    refine qg_mem_of lo6_per hi6_per hL.conv.per fun n hn => ?_
    interval_cases n
    · exact ⟨hnn 0, by rw [lo6_0, hi6_0]; exact h01, hdg 0, hdet 0⟩
    · exact ⟨hnn 1, by rw [lo6_1, hi6_1]; exact ⟨lfan_sep_mod hL (by norm_num), hE 1 le_rfl (by norm_num)⟩,
        hdg 1, hdet 1⟩
    · exact ⟨hnn 2, by rw [lo6_2, hi6_2]; exact ⟨lfan_sep_mod hL (by norm_num), hE 2 (by norm_num) (by norm_num)⟩,
        hdg 2, hdet 2⟩
    · exact ⟨hnn 3, by rw [lo6_3, hi6_3]; exact ⟨lfan_sep_mod hL (by norm_num), hE 3 (by norm_num) (by norm_num)⟩,
        hdg 3, hdet 3⟩
  -- a minimizer
  have hlo2 : ∀ n, 2 ≤ lo6 n := fun n => by unfold lo6; split_ifs <;> norm_num [hh]
  have hhi4 : ∀ n, hi6 n < 4 := fun n => by unfold hi6; split_ifs <;> norm_num [hh]
  obtain ⟨v, hv, hmin⟩ := qg_exists_min hlo2 hhi4 ⟨x, hx⟩
  have hvx : tauD v 4 ≤ tauP x 4 := by rw [← tauD_eq_tauP hL.conv]; exact hmin x hx
  -- it is strictly convex
  have hpos : ∀ n, 0 < det3 (v n) (v (n + 1)) (v (n + 2)) := by
    intro n
    refine lt_of_le_of_ne (hv.2.2.2.2 n) (Ne.symm fun h0 => ?_)
    have := hstr v hv hmin ⟨n, h0⟩
    linarith
  have hc := q4_conv_of_pos hv.1 hpos
  have hτv : tauP v 4 < 0.477 := by rw [← tauD_eq_tauP hc]; linarith
  have hminP : ∀ w ∈ QG lo6 hi6 3.01, ConvPoly w 4 → tauP v 4 ≤ tauP w 4 := fun w hw hwc => by
    rw [← tauD_eq_tauP hc, ← tauD_eq_tauP hwc]
    exact hmin w hw
  -- the data of `v`
  have hp := hv.1
  have hn := hv.2.1
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
  have e01 : 2 * h0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 3.01 := by
    have h := hv.2.2.1 0
    rwa [lo6_0, hi6_0] at h
  have e12 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0 := by
    have h := hv.2.2.1 1
    rwa [lo6_1, hi6_1] at h
  have e23 : 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 2 * h0 := by
    have h := hv.2.2.1 2
    rwa [lo6_2, hi6_2] at h
  have e30 : 2 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ 2 * h0 := by
    have h : lo6 3 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ hi6 3 := hv.2.2.1 3
    rwa [lo6_3, hi6_3, v4] at h
  have hd02 : 3.01 ≤ dist (v 0) (v 2) := hv.2.2.2.1 0
  have hd13 : 3.01 ≤ dist (v 1) (v 3) := hv.2.2.2.1 1
  -- a diagonal equal to `3.01` gives `4T5`
  have d13 : 3.01 < dist (v 1) (v 3) := by
    rcases eq_or_lt_of_le hd13 with h | h
    · have := q4_T5 h212 h034 hc hn e01 e12 e23 e30 h.symm
      linarith
    · exact h
  have d02 : 3.01 < dist (v 0) (v 2) := by
    rcases eq_or_lt_of_le hd02 with h | h
    · have := q4_T5' h212 h034 hc hn e01 e12 e23 e30 h.symm
      linarith
    · exact h
  -- the standard edges have length `2` (lateral motions of `v 1`, `v 2`, `v 3`)
  have shiftlat : ∀ m, m ≤ 4 → ∀ w' ∈ QG (fun n => lo6 (n + m)) (fun n => hi6 (n + m)) 3.01, ConvPoly w' 4 →
      tauP w' 4 < tauP v 4 → False := by
    intro m hm w' hw' hwc' hlt'
    have hw := qg_unshift lo6_per hi6_per hm hw'
    have hwc := hwc'.shift (4 - m)
    have h := hminP _ hw hwc
    rw [tauP_shift hwc' (4 - m)] at h
    linarith
  have plo : ∀ m n, (fun n => lo6 (n + m)) (n + 4) = (fun n => lo6 (n + m)) n := fun m n => by
    show lo6 (n + 4 + m) = lo6 (n + m)
    rw [show n + 4 + m = (n + m) + 4 by ring, lo6_per]
  have phi : ∀ m n, (fun n => hi6 (n + m)) (n + 4) = (fun n => hi6 (n + m)) n := fun m n => by
    show hi6 (n + 4 + m) = hi6 (n + m)
    rw [show n + 4 + m = (n + m) + 4 by ring, hi6_per]
  have s12 : dist (v 1) (v 2) = 2 := by
    by_contra hne
    have h12 : lo6 1 < dist (v 1) (v 2) := by rw [lo6_1]; exact lt_of_le_of_ne e12.1 (Ne.symm hne)
    obtain ⟨w, hw, hwc, hlt⟩ := qg_lat1 h087 lo6_per hi6_per hv hc (by norm_num) d13
      (by rw [lo6_0]; norm_num [hh]) (by rw [hi6_0]) (by rw [lo6_1]) (by rw [hi6_1]) h12
    linarith [hminP w hw hwc]
  have s23 : dist (v 2) (v 3) = 2 := by
    by_contra hne
    have h13' : (3.01 : ℝ) < dist (v (1 + 1)) (v (3 + 1)) := by
      show 3.01 < dist (v 2) (v 4)
      rw [v4, dist_comm]
      exact d02
    have h12' : lo6 (1 + 1) < dist (v (1 + 1)) (v (2 + 1)) := by
      show lo6 2 < dist (v 2) (v 3)
      rw [lo6_2]
      exact lt_of_le_of_ne e23.1 (Ne.symm hne)
    obtain ⟨w', hw', hwc', hlt'⟩ := qg_lat1 h087 (plo 1) (phi 1) (qg_shift hv 1) (hc.shift 1) (by norm_num) h13'
      (le_of_eq lo6_1.symm) (by show hi6 1 ≤ 3.01; rw [hi6_1]; norm_num [hh])
      (le_of_eq lo6_2.symm) (le_of_eq hi6_2) h12'
    rw [tauP_shift hc 1] at hlt'
    exact shiftlat 1 (by norm_num) w' hw' hwc' hlt'
  have s30 : dist (v 3) (v 0) = 2 := by
    by_contra hne
    have h13' : (3.01 : ℝ) < dist (v (1 + 2)) (v (3 + 2)) := by
      show 3.01 < dist (v 3) (v 5)
      rw [v5, dist_comm]
      exact d13
    have h12' : lo6 (1 + 2) < dist (v (1 + 2)) (v (2 + 2)) := by
      show lo6 3 < dist (v 3) (v 4)
      rw [lo6_3, v4]
      exact lt_of_le_of_ne e30.1 (Ne.symm hne)
    obtain ⟨w', hw', hwc', hlt'⟩ := qg_lat1 h087 (plo 2) (phi 2) (qg_shift hv 2) (hc.shift 2) (by norm_num) h13'
      (le_of_eq lo6_2.symm) (by show hi6 2 ≤ 3.01; rw [hi6_2]; norm_num [hh])
      (le_of_eq lo6_3.symm) (le_of_eq hi6_3) h12'
    rw [tauP_shift hc 2] at hlt'
    exact shiftlat 2 (by norm_num) w' hw' hwc' hlt'
  -- the distinguished edge is `2h₀` or `3.01`
  rcases eq_or_lt_of_le e01.1 with h | h
  · exact q4_T2h0 h203 h.symm s12 s23 s30 hd02 hd13
  rcases eq_or_lt_of_le e01.2 with h' | h'
  · have := hT3 v hc hn h' s12 s23 s30 d02 d13
    linarith
  · exact qg_ext h019 lo6_per hi6_per hv hc hminP (by norm_num) d13 (hlo2 0) (by rw [hi6_0]; norm_num)
      (hlo2 1) (by rw [hi6_1]) (by rw [lo6_0]; exact h) (by rw [hi6_0]; exact h')

/-- **Theorem `main-local` (4) from `4T3`** and the absence of straight vertices in `4M6`. -/
theorem main_local_quad4_of_T3 (h057 : Ineq.Entry0057) (h095 : Ineq.Entry0095) (h087 : Ineq.Entry0087)
    (h019 : Ineq.Entry0019) (h212 : Ineq.Entry0212) (h034 : Ineq.Entry0034) (h203 : Ineq.Entry0203)
    (hT3 : Q4T3) (hstr : Q4M6str) :
    ∀ x : ℕ → R3, LFan x 4 → EdgesPro x 4 → DiagGe x 4 √8 → 0.477 ≤ tauP x 4 :=
  main_local_quad4_of_4M6 h057 h095 (q4M6_of h087 h019 h212 h034 h203 hT3 hstr)

end Kepler

#print axioms Kepler.q4_curve2
#print axioms Kepler.qg_lat1
#print axioms Kepler.qg_ext
#print axioms Kepler.q4M6_of
#print axioms Kepler.main_local_quad4_of_T3
