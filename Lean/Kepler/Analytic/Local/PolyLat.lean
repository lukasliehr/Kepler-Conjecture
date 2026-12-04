import Kepler.Analytic.Local.PolyGen

/-!
# Lemma `lateral motions` in polygon systems (Section 7)

The proofs of `qg_lat1` and `qg_ext` (`Local/QuadM6.lean`, `k = 4`) for the systems `PG k lo hi dl` with `k ≥ 4`
(`pg_move` in place of `qg_move`):

* **`pg_lat1`** (Lemma `lateral motions` (1), entry `4828966562`): turning `v 1` about `ℝ v 0` (`|v 1|` and
  `|v 1 - v 0|` fixed) when the edge `v 0 v 1` is in `[2, 3.01]`, the edge `v 1 v 2` standard, the diagonals `≥ 3`
  and the diagonals at `v 1` above `dl`: if `|v 1 - v 2|` exceeds its lower bound, `τ` decreases.
* **`pg_ext`** (Lemma `lateral motions` (2), entry `1834976363`): at a minimizer among the strictly convex
  configurations, the edge `v 0 v 1` (bounds in `[2, 3.9)`) is at one of its bounds (turning `v 1` about `ℝ v 2`).
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 1000000 in
/-- **Lateral motion of `v 1` about `ℝ v 0`** in `PG`. -/
theorem pg_lat1 (h087 : Ineq.Entry0087) {k : ℕ} (hk : 4 ≤ k) {lo hi : ℕ → ℝ} {dl : ℝ}
    (hlo : ∀ n, lo (n + k) = lo n) (hhi : ∀ n, hi (n + k) = hi n) {v : ℕ → R3} (hv : v ∈ PG k lo hi dl)
    (hc : ConvPoly v k) (hdl : 3 ≤ dl) (hd1 : ∀ j, 3 ≤ j → j + 1 ≤ k → dl < dist (v 1) (v j))
    (hl0 : 2 ≤ lo 0) (hh0 : hi 0 ≤ 3.01) (hl1 : 2 ≤ lo 1) (hh1 : hi 1 ≤ 2 * h0)
    (h12 : lo 1 < dist (v 1) (v 2)) : ∃ w ∈ PG k lo hi dl, ConvPoly w k ∧ tauP w k < tauP v k := by
  have hh : h0 = 1.26 := rfl
  have hn := hv.2.1
  have he01 : lo 0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ hi 0 := hv.2.2.1 0
  have he12 : lo 1 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ hi 1 := hv.2.2.1 1
  have hd02 : dl ≤ dist (v 0) (v 2) := hv.2.2.2.1 0 2 le_rfl (by omega)
  have d0 : 0 < det3 (v 0) (v 1) (v 2) := hc.convex 0 2 le_rfl (by omega)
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
    ((pg_move hk hlo hhi hv hc hd1 hu hu0 hun nhdsWithin_le_nhds hev).and (hub.and hcd)).exists
  have hs2' : lo 1 < dist (u s) (v 2) := hs2
  refine ⟨prep k v (u s), hwQ, hwc, ?_⟩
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
/-- **The edge `v 0 v 1` is extremal** at a minimizer of `τ` among the strictly convex configurations of `PG`
(entry `1834976363`). -/
theorem pg_ext (h019 : Ineq.Entry0019) {k : ℕ} (hk : 4 ≤ k) {lo hi : ℕ → ℝ} {dl : ℝ}
    (hlo : ∀ n, lo (n + k) = lo n) (hhi : ∀ n, hi (n + k) = hi n) {v : ℕ → R3} (hv : v ∈ PG k lo hi dl)
    (hc : ConvPoly v k) (hmin : ∀ w ∈ PG k lo hi dl, ConvPoly w k → tauP v k ≤ tauP w k) (hdl : 3 ≤ dl)
    (hd1 : ∀ j, 3 ≤ j → j + 1 ≤ k → dl < dist (v 1) (v j))
    (hl0 : 2 ≤ lo 0) (hh0 : hi 0 < 3.9) (hl1 : 2 ≤ lo 1) (hh1 : hi 1 ≤ 2 * h0)
    (ha : lo 0 < dist (v 0) (v 1)) (hb : dist (v 0) (v 1) < hi 0) : False := by
  have hh : h0 = 1.26 := rfl
  have hn := hv.2.1
  have he12 : lo 1 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ hi 1 := hv.2.2.1 1
  have hd02 : dl ≤ dist (v 0) (v 2) := hv.2.2.2.1 0 2 le_rfl (by omega)
  have d0 : 0 < det3 (v 0) (v 1) (v 2) := hc.convex 0 2 le_rfl (by omega)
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
    filter_upwards [pg_move hk hlo hhi hv hc hd1 hu hu0 hun le_rfl hev] with s hs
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

end Kepler

#print axioms Kepler.pg_lat1
#print axioms Kepler.pg_ext
