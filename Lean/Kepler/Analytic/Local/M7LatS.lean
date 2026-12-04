import Kepler.Analytic.Local.M7Lat

/-!
# Lateral motions with a straight vertex and a long fixed edge (Section 7, Lemma `lateral motions` (2), (3))

Let `v 3 = α v 2 + β v 0` (`α, β > 0`) be straight and move `v 1` about `ℝ v 0` (`m7_moveS`), which keeps `v 3`
straight; `τ` changes only through `τ_tri` of the triangle `v 1, v 0, v 2`.

* **`m7_lat684S`** ("684", entry `6843920790`): with the fixed edge `v 0 v 1 ∈ [3, 3.01]` and the diagonal `v 0 v 2`
  projecting to a chord `≤ √15.53`, decreasing `|v 1 - v 2|` decreases `τ`.
* **`m7_extS`** ("1834", entry `1834976363`): at a minimizer, the edge `v 1 v 2` is at one of its bounds (with the
  fixed edge `v 0 v 1 ≤ 3.01`): a two-sided motion and the absence of interior local minima.
* **`m7_wext`**: both, in the frame of `4M7` shifted by `3` (`w = (v 3, v 0, v 1, v 2)`, the straight vertex
  `w 3 = v 2` between the standard edges): the long edge `w 1 w 2` is `2h₀` or `3.01`, and it is `2h₀` if the other
  long edge `w 0 w 1` is `3.01` (the projected diagonal from `m7_cos`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 1000000 in
/-- **"684" with `v 3` straight**: a configuration of the system with a smaller `τ`. -/
theorem m7_lat684S (h134 : Ineq.Entry0134) {lo hi : ℕ → ℝ} (hlo : ∀ n, lo (n + 4) = lo n)
    (hhi : ∀ n, hi (n + 4) = hi n) {v : ℕ → R3} (hv : v ∈ QG lo hi 3.01) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h3 : v 3 = α • v 2 + β • v 0) (hd : 0 < det3 (v 0) (v 1) (v 2)) (hi30 : Indep2 (v 3) (v 0))
    (h13 : 3.01 < dist (v 1) (v 3)) (hl1 : 2 ≤ lo 1) (hh1 : hi 1 ≤ 3.01) (h01 : 3 ≤ dist (v 0) (v 1))
    (h01' : dist (v 0) (v 1) ≤ 3.01) (hpr : latPr (‖v 0‖ ^ 2) (‖v 2‖ ^ 2) (‖v 2 - v 0‖ ^ 2) ≤ 15.53)
    (h12 : lo 1 < dist (v 1) (v 2)) : ∃ w ∈ QG lo hi 3.01, tauD w 4 < tauD v 4 := by
  have hn := hv.2.1
  have he01 : lo 0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ hi 0 := hv.2.2.1 0
  have he12 : lo 1 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ hi 1 := hv.2.2.1 1
  have hd02 : 3.01 ≤ dist (v 0) (v 2) := hv.2.2.2.1 0
  have ha : v 0 ≠ 0 := (indep_of_det12 hd.ne').ne_zero
  obtain ⟨u, hu, hu0, hun, hua, hub⟩ := q4_curve ha hd.ne'
  have hcd := q4_evF (F := 𝓝[>] 0) nhdsWithin_le_nhds (f := fun s => dist (u s) (v 2))
    (hu.dist continuous_const) (by simp only [hu0]; exact h12)
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), (lo 0 ≤ dist (v 0) (u s) ∧ dist (v 0) (u s) ≤ hi 0) ∧
      (lo 1 ≤ dist (u s) (v 2) ∧ dist (u s) (v 2) ≤ hi 1) := by
    filter_upwards [hub, hcd] with s hs1 hs2
    have hs2' : lo 1 < dist (u s) (v 2) := hs2
    refine ⟨?_, hs2'.le, by linarith [he12.2]⟩
    rw [dist_comm, hua s, dist_comm]
    exact he01
  obtain ⟨s, ⟨hwQ, hdet', hτ⟩, hs1, hs2⟩ :=
    ((m7_moveS hlo hhi hv hα hβ h3 hd hi30 h13 hu hu0 hun nhdsWithin_le_nhds hev).and (hub.and hcd)).exists
  have hs2' : lo 1 < dist (u s) (v 2) := hs2
  refine ⟨q4rep v (u s), hwQ, ?_⟩
  have hlt := m7_tri684 h134 (a := v 0) (b := v 2) (x := v 1) (y := u s) (hn 0) (hn 2) (hn 1) (hun s) (hua s)
    (by rw [dist_comm]; exact h01) (by rw [dist_comm]; exact h01') hs1 (by linarith) (by linarith [he12.2])
    (by linarith) hpr hdet'.ne' hd.ne'
  rw [hτ]
  linarith

set_option maxHeartbeats 1000000 in
/-- **The edge `v 1 v 2` is extremal at a minimizer with `v 3` straight** (entry `1834976363`): the fixed edge
`v 0 v 1 ∈ [2, 3.01]`, the bounds of `v 1 v 2` in `[2, 3.9)`. -/
theorem m7_extS (h019 : Ineq.Entry0019) {lo hi : ℕ → ℝ} (hlo : ∀ n, lo (n + 4) = lo n)
    (hhi : ∀ n, hi (n + 4) = hi n) {v : ℕ → R3} (hv : v ∈ QG lo hi 3.01)
    (hmin : ∀ w ∈ QG lo hi 3.01, tauD v 4 ≤ tauD w 4) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h3 : v 3 = α • v 2 + β • v 0) (hd : 0 < det3 (v 0) (v 1) (v 2)) (hi30 : Indep2 (v 3) (v 0))
    (h13 : 3.01 < dist (v 1) (v 3)) (h01 : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 3.01) (hl1 : 2 ≤ lo 1)
    (hh1 : hi 1 < 3.9) (ha : lo 1 < dist (v 1) (v 2)) (hb : dist (v 1) (v 2) < hi 1) : False := by
  have hn := hv.2.1
  have he01 : lo 0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ hi 0 := hv.2.2.1 0
  have hd02 : 3.01 ≤ dist (v 0) (v 2) := hv.2.2.2.1 0
  have hv0 : v 0 ≠ 0 := (indep_of_det12 hd.ne').ne_zero
  obtain ⟨u, hu, hu0, hun, hua, hpos, hneg⟩ := q4_curve2 hv0 hd.ne'
  -- the triangle `v 1, v 0, v 2` in the coordinates of `m7_no_min` (the axis `v 0` first)
  set g : ℝ → ℝ := fun t => tauTri ⟨‖v 0‖ ^ 2, ‖v 2‖ ^ 2, ‖v 1‖ ^ 2, t, ‖v 1 - v 0‖ ^ 2, ‖v 2 - v 0‖ ^ 2⟩ with hg
  have key : ∀ y : R3, ‖y‖ = ‖v 1‖ → ‖y - v 0‖ = ‖v 1 - v 0‖ →
      tauTri (sx y (v 0) (v 2)) = g (‖y - v 2‖ ^ 2) := by
    intro y hy1 hy2
    rw [q4_tauTri_cyc y (v 0) (v 2)]
    simp only [sx, hg, hy1, hy2]
  have hus0 : ∀ s, ‖u s - v 0‖ = ‖v 1 - v 0‖ := fun s => by rw [← dist_eq_norm, ← dist_eq_norm, hua s]
  -- near `s = 0` the moved configurations are admissible, so `τ_tri` does not decrease
  have hc1 : Continuous fun s => dist (u s) (v 2) := hu.dist continuous_const
  have e1 := q4_evF le_rfl hc1 (by simp only [hu0]; exact ha)
  have e2 := q4_evF' le_rfl hc1 (by simp only [hu0]; exact hb)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), (lo 0 ≤ dist (v 0) (u s) ∧ dist (v 0) (u s) ≤ hi 0) ∧
      (lo 1 ≤ dist (u s) (v 2) ∧ dist (u s) (v 2) ≤ hi 1) := by
    filter_upwards [e1, e2] with s h1 h2
    exact ⟨by rw [dist_comm, hua s, dist_comm]; exact he01, ⟨le_of_lt h1, le_of_lt h2⟩⟩
  have hloc : ∀ᶠ s in 𝓝 (0 : ℝ), g (‖v 1 - v 2‖ ^ 2) ≤ g (‖u s - v 2‖ ^ 2) := by
    filter_upwards [m7_moveS hlo hhi hv hα hβ h3 hd hi30 h13 hu hu0 hun le_rfl hev] with s hs
    obtain ⟨hwQ, -, hτ⟩ := hs
    have h := hmin _ hwQ
    rw [hτ, key (u s) (hun s) (hus0 s), key (v 1) rfl rfl] at h
    linarith
  -- the moving edge takes all values near `|v 1 - v 2|²`
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.mp hloc
  obtain ⟨s1, hs1a, hs1b⟩ := (hpos.and (Ioo_mem_nhdsGT hδ)).exists
  obtain ⟨s2, hs2a, hs2b⟩ := (hneg.and (Ioo_mem_nhdsLT (show -δ < 0 by linarith))).exists
  set φ : ℝ → ℝ := fun s => ‖u s - v 2‖ ^ 2 with hφ
  have hφc : Continuous φ := ((hu.sub continuous_const).norm).pow 2
  have hφ0 : φ 0 = ‖v 1 - v 2‖ ^ 2 := by simp only [hφ, hu0]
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
  have hloc' : ∀ᶠ t in 𝓝 (‖v 1 - v 2‖ ^ 2), g (‖v 1 - v 2‖ ^ 2) ≤ g t := by
    rw [← hφ0]
    filter_upwards [Icc_mem_nhds hφ1 hφ2] with t ht
    obtain ⟨s, hs, rfl⟩ := hivt ht
    rw [hφ0]
    apply hδP
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hs.1, hs.2, hs1b.2, hs2b.1]
  -- no interior local minimum (entry `1834976363`)
  have hD : 0 < (sx (v 0) (v 2) (v 1)).delta := by
    rw [delta_eq, det3_swap23, neg_sq]
    have : det3 (v 0) (v 1) (v 2) ≠ 0 := hd.ne'
    positivity
  simp only [SX.delta, sx] at hD
  have b4 : 4 < ‖v 1 - v 2‖ ^ 2 := q4_sq_gt4 (by rw [← dist_eq_norm]; linarith)
  have b4' : ‖v 1 - v 2‖ ^ 2 < 15.53 := q4_sq_lt39 (norm_nonneg _) (by rw [← dist_eq_norm]; linarith)
  have b5 : 4 ≤ ‖v 1 - v 0‖ ^ 2 ∧ ‖v 1 - v 0‖ ^ 2 ≤ 3.01 * 3.01 :=
    ⟨q4_sq_ge4 (by rw [← dist_eq_norm, dist_comm]; exact h01.1),
      q4_sq_le301 (norm_nonneg _) (by rw [← dist_eq_norm, dist_comm]; exact h01.2)⟩
  have b6 : 4 ≤ ‖v 2 - v 0‖ ^ 2 := by
    have := q4_sq_ge9 (show 3 ≤ ‖v 2 - v 0‖ by rw [← dist_eq_norm, dist_comm]; linarith)
    linarith
  have b6' := q4_tri_sq (v 2) (v 0)
  exact m7_no_min h019 (norm_sq_box (hn 0).1 (hn 0).2) (norm_sq_box (hn 2).1 (hn 2).2)
    (norm_sq_box (hn 1).1 (hn 1).2) b4 b4' b5 b6 b6' hD hloc'

set_option maxHeartbeats 1000000 in
/-- **The long edges at a minimizer with a straight vertex between the standard edges** (`4M7` shifted by `3`:
`w = (v 3, v 0, v 1, v 2)`, the straight vertex `w 3 = α w 2 + β w 0`): `|w 1 - w 2| ∈ {2h₀, 3.01}`, and
`|w 1 - w 2| = 2h₀` if `|w 0 - w 1| = 3.01`. -/
theorem m7_wext (h019 : Ineq.Entry0019) (h134 : Ineq.Entry0134) {w : ℕ → R3}
    (hw : w ∈ QG (fun n => lo7 (n + 3)) (fun n => hi7 (n + 3)) 3.01)
    (hmin : ∀ u ∈ QG (fun n => lo7 (n + 3)) (fun n => hi7 (n + 3)) 3.01, tauD w 4 ≤ tauD u 4)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h3 : w 3 = α • w 2 + β • w 0) (hd : 0 < det3 (w 0) (w 1) (w 2))
    (h13 : 3.01 < dist (w 1) (w 3)) :
    (dist (w 1) (w 2) = 2 * h0 ∨ dist (w 1) (w 2) = 3.01) ∧
      (dist (w 0) (w 1) = 3.01 → dist (w 1) (w 2) = 2 * h0) := by
  have hh : h0 = 1.26 := rfl
  have hn := hw.2.1
  have w4 : w 4 = w 0 := hw.1 0
  have e01 : 2 * h0 ≤ dist (w 0) (w 1) ∧ dist (w 0) (w 1) ≤ 3.01 := by
    have h : lo7 3 ≤ dist (w 0) (w 1) ∧ dist (w 0) (w 1) ≤ hi7 3 := hw.2.2.1 0
    rwa [lo7_3, hi7_3] at h
  have e12 : 2 * h0 ≤ dist (w 1) (w 2) ∧ dist (w 1) (w 2) ≤ 3.01 := by
    have h : lo7 4 ≤ dist (w 1) (w 2) ∧ dist (w 1) (w 2) ≤ hi7 4 := hw.2.2.1 1
    rwa [m7_lo4, m7_hi4] at h
  have e23 : 2 ≤ dist (w 2) (w 3) ∧ dist (w 2) (w 3) ≤ 2 * h0 := by
    have h : lo7 5 ≤ dist (w 2) (w 3) ∧ dist (w 2) (w 3) ≤ hi7 5 := hw.2.2.1 2
    rwa [m7_lo5, m7_hi5] at h
  have e30 : 2 ≤ dist (w 3) (w 0) ∧ dist (w 3) (w 0) ≤ 2 * h0 := by
    have h : lo7 6 ≤ dist (w 3) (w 4) ∧ dist (w 3) (w 4) ≤ hi7 6 := hw.2.2.1 3
    rwa [m7_lo6, m7_hi6, w4] at h
  have hi30 : Indep2 (w 3) (w 0) :=
    SCS.indep_of_dist (hn 3).1 (hn 3).2 (hn 0).1 (hn 0).2 e30.1 (by rw [hh] at e30; linarith [e30.2])
  have hl1 : 2 ≤ (fun n => lo7 (n + 3)) 1 := by show 2 ≤ lo7 4; rw [m7_lo4]; norm_num [hh]
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le e12.1 with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le e12.2 with h' | h'
    · exact Or.inr h'
    exact (m7_extS h019 m7_per3 m7_hper3 hw hmin hα hβ h3 hd hi30 h13
      ⟨by rw [hh] at e01; linarith [e01.1], e01.2⟩ hl1 (by show hi7 4 < 3.9; rw [m7_hi4]; norm_num)
      (by show lo7 4 < dist (w 1) (w 2); rw [m7_lo4]; exact h)
      (by show dist (w 1) (w 2) < hi7 4; rw [m7_hi4]; exact h')).elim
  · intro h01
    by_contra hne
    have h12 : (fun n => lo7 (n + 3)) 1 < dist (w 1) (w 2) := by
      show lo7 4 < dist (w 1) (w 2)
      rw [m7_lo4]
      exact lt_of_le_of_ne e12.1 (Ne.symm hne)
    -- the diagonal `w 0 w 2` projects to a chord `≤ √15.53` (the straight vertex `w 3` between them)
    have hcos := m7_cos hα.le hβ.le h3 (hn 2) (hn 3) (hn 0) e23.2 e30.2
    have hpr : latPr (‖w 0‖ ^ 2) (‖w 2‖ ^ 2) (‖w 2 - w 0‖ ^ 2) ≤ 15.53 := by
      have h0p : 0 < ‖w 0‖ := by linarith [(hn 0).1]
      have h2p : 0 < ‖w 2‖ := by linarith [(hn 2).1]
      apply latPr_le_1553 (by positivity) (by positivity)
      rw [sqrt_norm_sq, sqrt_norm_sq, norm_sub_sq_real]
      have : 0 ≤ ‖w 0‖ * ‖w 2‖ := by positivity
      nlinarith
    obtain ⟨u, hu, hlt⟩ := m7_lat684S h134 m7_per3 m7_hper3 hw hα hβ h3 hd hi30 h13 hl1
      (by show hi7 4 ≤ 3.01; rw [m7_hi4]) (by rw [h01]; norm_num) h01.le hpr h12
    linarith [hmin u hu]

end Kepler

#print axioms Kepler.m7_lat684S
#print axioms Kepler.m7_extS
#print axioms Kepler.m7_wext
