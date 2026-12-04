import Kepler.Analytic.Local.M7Cop
import Kepler.Analytic.Local.Lat134

/-!
# Lateral motions with a long fixed edge (Section 7, Lemma `lateral motions` (2), (3))

The motions of a vertex `v 1` about the axis `ℝ v 0` where the fixed edge `v 0 v 1` is long (up to `3.01`), as needed
for the vertex between the two long edges of `4M7`.

* `m7_no_min`: `q4_no_min` (entry `1834976363`) with the fixed edge `x₅` up to `3.01²`.
* **`m7_tri684`** ("684", entry `6843920790`): moving `x` to `y` about `ℝ a` with the fixed edge `|x - a| ∈ [3, 3.01]`
  decreases `τ_tri` of the triangle `x, a, b` when `|y - b| < |x - b|` (in `[2, 3.01]`) and the diagonal `a b ≥ 3`
  projects to a chord `≤ √15.53`.
* **`m7_lat684`**: the corresponding motion of a strictly convex configuration (`qg_move`) decreases `τ`.
* **`m7_moveS`**: the analogue of `qg_move` with `v 3` straight (`v 3 = α v 2 + β v 0`, `α, β > 0`): moving `v 1`
  keeps `v 3` straight, the configuration stays in `QG`, and `τ` changes by the change of `τ_tri` of the triangle
  `v 1, v 0, v 2` (`qs_tau`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- **No interior local minimum along a lateral motion** with the fixed edge `x₅ ∈ [4, 3.01²]` (entry
`1834976363`). -/
theorem m7_no_min (h019 : Ineq.Entry0019) {x1 x2 x3 x4 x5 x6 : ℝ}
    (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504)
    (b4 : 4 < x4) (b4' : x4 < 15.53) (b5 : 4 ≤ x5 ∧ x5 ≤ 3.01 * 3.01) (b6 : 4 ≤ x6) (b6' : x6 ≤ (√x1 + √x2) ^ 2)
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
  have hy5l : 2 / 1.26 * (2 / 1.26) ≤ latPr x1 x3 x5 := by
    have hl := (latPr_bounds b1 b3 ⟨le_refl 4, by norm_num⟩).1
    have hm : latPr x1 x3 4 ≤ latPr x1 x3 x5 := by
      unfold latPr
      have : (x1 + x3 - x5) / (√x1 * √x3) ≤ (x1 + x3 - 4) / (√x1 * √x3) :=
        div_le_div_of_nonneg_right (by linarith [b5.1]) (mul_pos (Real.sqrt_pos.mpr h1) (Real.sqrt_pos.mpr h3)).le
      linarith
    linarith
  have hy5u : latPr x1 x3 x5 ≤ 4 * 4 :=
    le_trans (q4_latPr_le b1.1 b3.1 (by linarith [b5.1])) (by linarith [b5.2])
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
  exact q4_latG_no_min h019 (lat_rho_box b1) (lat_rho_box b2) (lat_rho_box b3) ⟨hy5l, hy5u⟩
    ⟨hy6l, by linarith [q4_latPr_le16 b1.1 b2.1 b6']⟩ ht0l ht0r hD hmin'

/-- **"684" for a triangle** (entry `6843920790`): `x` moves to `y` about `ℝ a` (`|y| = |x|`, `|y - a| = |x - a|`, the
fixed edge `|x - a| ∈ [3, 3.01]`), the edge to `b` decreases (`2 ≤ |y - b| < |x - b| ≤ 3.01`), the diagonal `a b ≥ 3`
projects to a chord `≤ √15.53`: then `τ_tri` of the triangle `x, a, b` decreases. -/
theorem m7_tri684 (h134 : Ineq.Entry0134) {a b x y : R3} (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 2 * h0)
    (nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 2 * h0) (nx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * h0) (hyn : ‖y‖ = ‖x‖)
    (hya : dist y a = dist x a) (hxa : 3 ≤ dist x a) (hxa' : dist x a ≤ 3.01)
    (hyb : dist y b < dist x b) (hyb2 : 2 ≤ dist y b) (hxb : dist x b ≤ 3.01) (hab : 3 ≤ dist a b)
    (hpr : latPr (‖a‖ ^ 2) (‖b‖ ^ 2) (‖b - a‖ ^ 2) ≤ 15.53)
    (hdy : det3 a y b ≠ 0) (hdx : det3 a x b ≠ 0) : tauTri (sx y a b) < tauTri (sx x a b) := by
  rw [q4_tauTri_cyc y, q4_tauTri_cyc x]
  have hya' : ‖y - a‖ = ‖x - a‖ := by rw [← dist_eq_norm, ← dist_eq_norm, hya]
  have hD : 0 < (sx a b y).delta := by
    rw [delta_eq, det3_swap23, neg_sq]
    positivity
  have hD' : 0 < (sx a b x).delta := by
    rw [delta_eq, det3_swap23, neg_sq]
    positivity
  simp only [SX.delta, sx, hyn, hya'] at hD hD' ⊢
  have h44 : ‖y - b‖ ^ 2 < ‖x - b‖ ^ 2 := by
    have h := hyb
    rw [dist_eq_norm, dist_eq_norm] at h
    exact q4_sq_lt_sq (norm_nonneg _) h
  have hb4 : 4 ≤ ‖y - b‖ ^ 2 := q4_sq_ge4 (by rw [← dist_eq_norm]; exact hyb2)
  have b4' : ‖x - b‖ ^ 2 ≤ 3.01 * 3.01 := q4_sq_le301 (norm_nonneg _) (by rw [← dist_eq_norm]; exact hxb)
  have h5 : 9 ≤ ‖x - a‖ ^ 2 := q4_sq_ge9 (by rw [← dist_eq_norm]; exact hxa)
  have h5' : ‖x - a‖ ^ 2 ≤ 3.01 * 3.01 := q4_sq_le301 (norm_nonneg _) (by rw [← dist_eq_norm]; exact hxa')
  have h6 : 9 ≤ ‖b - a‖ ^ 2 := q4_sq_ge9 (by rw [← dist_eq_norm, dist_comm]; exact hab)
  have b1 := norm_sq_box na.1 na.2
  have b2 := norm_sq_box nb.1 nb.2
  have b3 := norm_sq_box nx.1 nx.2
  exact lat134_mono_pr h134 b1 b2 b3 hb4 h44 b4'
    ⟨q4_latPr_diag b1 b3 h5, le_trans (q4_latPr_le b1.1 b3.1 (by linarith)) (by linarith)⟩
    ⟨q4_latPr_diag b1 b2 h6, hpr⟩ hD hD'

set_option maxHeartbeats 1000000 in
/-- **"684" in a strictly convex configuration**: if the fixed edge `v 0 v 1 ∈ [3, 3.01]`, the edge `v 1 v 2 ≤ 3.01`
exceeds its lower bound, `|v 1 - v 3| > dl ≥ 3` and the diagonal `v 0 v 2` projects to a chord `≤ √15.53`, a
strictly convex configuration of the system has a smaller `τ`. -/
theorem m7_lat684 (h134 : Ineq.Entry0134) {lo hi : ℕ → ℝ} {dl : ℝ} (hlo : ∀ n, lo (n + 4) = lo n)
    (hhi : ∀ n, hi (n + 4) = hi n) {v : ℕ → R3} (hv : v ∈ QG lo hi dl) (hc : ConvPoly v 4) (hdl : 3 ≤ dl)
    (h13 : dl < dist (v 1) (v 3)) (hl1 : 2 ≤ lo 1) (hh1 : hi 1 ≤ 3.01) (h01 : 3 ≤ dist (v 0) (v 1))
    (h01' : dist (v 0) (v 1) ≤ 3.01) (hpr : latPr (‖v 0‖ ^ 2) (‖v 2‖ ^ 2) (‖v 2 - v 0‖ ^ 2) ≤ 15.53)
    (h12 : lo 1 < dist (v 1) (v 2)) : ∃ w ∈ QG lo hi dl, ConvPoly w 4 ∧ tauP w 4 < tauP v 4 := by
  have hn := hv.2.1
  have he01 : lo 0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ hi 0 := hv.2.2.1 0
  have he12 : lo 1 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ hi 1 := hv.2.2.1 1
  have hd02 : dl ≤ dist (v 0) (v 2) := hv.2.2.2.1 0
  have d0 : 0 < det3 (v 0) (v 1) (v 2) := hc.convex 0 2 le_rfl (by norm_num)
  have ha : v 0 ≠ 0 := (indep_of_det12 d0.ne').ne_zero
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
  have hlt := m7_tri684 h134 (a := v 0) (b := v 2) (x := v 1) (y := u s) (hn 0) (hn 2) (hn 1) (hun s) (hua s)
    (by rw [dist_comm]; exact h01) (by rw [dist_comm]; exact h01') hs1 (by linarith) (by linarith [he12.2])
    (by linarith) hpr hdet'.ne' d0.ne'
  rw [hτ]
  linarith

set_option maxHeartbeats 1000000 in
/-- **Moving `v 1` with `v 3` straight** (`v 3 = α v 2 + β v 0`, `α, β > 0`): near `s = 0` (in a filter `F ≤ 𝓝 0`),
as long as the edges at `u s` satisfy their bounds, the configuration with `v 1` replaced by `u s` lies in `QG`, and
`τ` changes by the change of `τ_tri` of the triangle `v 1, v 0, v 2`. -/
theorem m7_moveS {lo hi : ℕ → ℝ} (hlo : ∀ n, lo (n + 4) = lo n) (hhi : ∀ n, hi (n + 4) = hi n)
    {v : ℕ → R3} (hv : v ∈ QG lo hi 3.01) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h3 : v 3 = α • v 2 + β • v 0) (hd : 0 < det3 (v 0) (v 1) (v 2)) (hi30 : Indep2 (v 3) (v 0))
    (h13 : 3.01 < dist (v 1) (v 3)) {u : ℝ → R3} (hu : Continuous u) (hu0 : u 0 = v 1)
    (hun : ∀ s, ‖u s‖ = ‖v 1‖) {F : Filter ℝ} (hF : F ≤ 𝓝 0)
    (hev : ∀ᶠ s in F, (lo 0 ≤ dist (v 0) (u s) ∧ dist (v 0) (u s) ≤ hi 0) ∧
      (lo 1 ≤ dist (u s) (v 2) ∧ dist (u s) (v 2) ≤ hi 1)) :
    ∀ᶠ s in F, q4rep v (u s) ∈ QG lo hi 3.01 ∧ 0 < det3 (v 0) (u s) (v 2) ∧
      tauD (q4rep v (u s)) 4 = tauD v 4 + (tauTri (sx (u s) (v 0) (v 2)) - tauTri (sx (v 1) (v 0) (v 2))) := by
  have hp := hv.1
  have hdet := hv.2.2.2.2
  have hn := hv.2.1
  have v4 : v 4 = v 0 := hp 0
  have e23 : lo 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ hi 2 := hv.2.2.1 2
  have e30 : lo 3 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ hi 3 := by
    have h : lo 3 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ hi 3 := hv.2.2.1 3
    rwa [v4] at h
  have d02 : 3.01 ≤ dist (v 0) (v 2) := hv.2.2.2.1 0
  have t2 : 0 ≤ det3 (v 2) (v 3) (v 0) := by
    have h : 0 ≤ det3 (v 2) (v 3) (v 4) := hdet 2
    rwa [v4] at h
  have ev0 := q4_evF hF (f := fun s => det3 (v 0) (u s) (v 2)) ((continuous_det3_2 (v 0) (v 2)).comp hu)
    (by simp only [hu0]; exact hd)
  have ev13 := q4_evF hF (f := fun s => dist (u s) (v 3)) (hu.dist continuous_const)
    (by simp only [hu0]; exact h13)
  filter_upwards [ev0, ev13, hev] with s hs0 hs13 hse
  have hdy : 0 < det3 (v 0) (u s) (v 2) := hs0
  have hy13 : 3.01 < dist (u s) (v 3) := hs13
  -- the moved configuration
  have w0 : q4rep v (u s) 0 = v 0 := by simp [q4rep]
  have w1 : q4rep v (u s) 1 = u s := by simp [q4rep]
  have w2 : q4rep v (u s) 2 = v 2 := by simp [q4rep]
  have w3 : q4rep v (u s) 3 = v 3 := by simp [q4rep]
  have w4 : q4rep v (u s) 4 = v 0 := by simp [q4rep, v4]
  have w5 : q4rep v (u s) 5 = u s := by simp [q4rep]
  have hwp : ∀ n, q4rep v (u s) (n + 4) = q4rep v (u s) n := by
    intro n
    simp only [q4rep, Nat.add_mod_right, hp]
  have dA : det3 (u s) (v 2) (v 3) = β * det3 (v 0) (u s) (v 2) := by
    rw [h3]
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have dB : det3 (v 3) (v 0) (u s) = α * det3 (v 0) (u s) (v 2) := by
    rw [h3]
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hwQ : q4rep v (u s) ∈ QG lo hi 3.01 := by
    refine qg_mem_of hlo hhi hwp fun n hn4 => ?_
    interval_cases n
    · show (2 ≤ ‖q4rep v (u s) 0‖ ∧ ‖q4rep v (u s) 0‖ ≤ 2 * h0) ∧
        (lo 0 ≤ dist (q4rep v (u s) 0) (q4rep v (u s) 1) ∧ dist (q4rep v (u s) 0) (q4rep v (u s) 1) ≤ hi 0) ∧
        3.01 ≤ dist (q4rep v (u s) 0) (q4rep v (u s) 2) ∧
        0 ≤ det3 (q4rep v (u s) 0) (q4rep v (u s) 1) (q4rep v (u s) 2)
      rw [w0, w1, w2]
      exact ⟨hn 0, hse.1, d02, hdy.le⟩
    · show (2 ≤ ‖q4rep v (u s) 1‖ ∧ ‖q4rep v (u s) 1‖ ≤ 2 * h0) ∧
        (lo 1 ≤ dist (q4rep v (u s) 1) (q4rep v (u s) 2) ∧ dist (q4rep v (u s) 1) (q4rep v (u s) 2) ≤ hi 1) ∧
        3.01 ≤ dist (q4rep v (u s) 1) (q4rep v (u s) 3) ∧
        0 ≤ det3 (q4rep v (u s) 1) (q4rep v (u s) 2) (q4rep v (u s) 3)
      rw [w1, w2, w3, hun s, dA]
      exact ⟨hn 1, hse.2, hy13.le, mul_nonneg hβ.le hdy.le⟩
    · show (2 ≤ ‖q4rep v (u s) 2‖ ∧ ‖q4rep v (u s) 2‖ ≤ 2 * h0) ∧
        (lo 2 ≤ dist (q4rep v (u s) 2) (q4rep v (u s) 3) ∧ dist (q4rep v (u s) 2) (q4rep v (u s) 3) ≤ hi 2) ∧
        3.01 ≤ dist (q4rep v (u s) 2) (q4rep v (u s) 4) ∧
        0 ≤ det3 (q4rep v (u s) 2) (q4rep v (u s) 3) (q4rep v (u s) 4)
      rw [w2, w3, w4, dist_comm (v 2) (v 0)]
      exact ⟨hn 2, e23, d02, t2⟩
    · show (2 ≤ ‖q4rep v (u s) 3‖ ∧ ‖q4rep v (u s) 3‖ ≤ 2 * h0) ∧
        (lo 3 ≤ dist (q4rep v (u s) 3) (q4rep v (u s) 4) ∧ dist (q4rep v (u s) 3) (q4rep v (u s) 4) ≤ hi 3) ∧
        3.01 ≤ dist (q4rep v (u s) 3) (q4rep v (u s) 5) ∧
        0 ≤ det3 (q4rep v (u s) 3) (q4rep v (u s) 4) (q4rep v (u s) 5)
      rw [w3, w4, w5, dist_comm (v 3) (u s), dB]
      exact ⟨hn 3, e30, hy13.le, mul_nonneg hα.le hdy.le⟩
  refine ⟨hwQ, hdy, ?_⟩
  rw [qs_tau hwp hα hβ (by rw [w3, w2, w0]; exact h3) (by rw [w0, w1, w2]; exact hdy.ne')
    (by rw [w3, w0]; exact hi30), qs_tau hp hα hβ h3 hd.ne' hi30, w0, w1, w2, w3]
  ring

end Kepler

#print axioms Kepler.m7_no_min
#print axioms Kepler.m7_tri684
#print axioms Kepler.m7_lat684
#print axioms Kepler.m7_moveS
