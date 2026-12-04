import Kepler.Analytic.Local.M78Cop

/-!
# A straight vertex at a minimizer of a quadrilateral system (Section 7)

The argument of `qs_core` (`Local/QuadStr.lean`) for general edge bounds: in a system `QG lo hi 3.01` with the edges
`v 0 v 1`, `v 2 v 3`, `v 3 v 0` in `[2, 3.01]` and `v 1 v 2` in `[2, 2h₀]`, let `v` be a minimizer of `τ` with `v 3`
straight and `v 1` not straight. Then `v 3 = α v 2 + β v 0` with `α, β > 0` (the signs from the determinants of the
system), and

* if `|v 1 - v 3| = 3.01`, the slice along `v 1 v 3` (`qs_split`) gives two triangles (`hT`);
* if `|v 1 - v 2| = 2`, Lemma `G` (`qg_core`) gives `|v 1 - v 3| < 3.01`, a contradiction;
* otherwise the lateral motion of `v 1` about `ℝ v 0` (`m78_lat`, which keeps `v 3` straight) decreases `τ`
  (entry `4828966562`), contradicting minimality.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 1000000 in
/-- **Lateral motion of `v 1` with `v 3` straight** (general edge bounds): if `|v 1 - v 3| > 3.01` and
`|v 1 - v 2| > 2`, a configuration of the system with a smaller `τ` exists. -/
theorem m78_lat (h087 : Ineq.Entry0087) {lo hi : ℕ → ℝ} (hlo : ∀ n, lo (n + 4) = lo n)
    (hhi : ∀ n, hi (n + 4) = hi n) (hl0 : 2 ≤ lo 0) (hh0 : hi 0 ≤ 3.01) (hl1 : lo 1 ≤ 2) (hh1 : hi 1 ≤ 2 * h0)
    (hl3 : 2 ≤ lo 3) (hh3 : hi 3 ≤ 3.01) {v : ℕ → R3} (hv : v ∈ QG lo hi 3.01) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (h3 : v 3 = α • v 2 + β • v 0) (hd : 0 < det3 (v 0) (v 1) (v 2))
    (h13 : 3.01 < dist (v 1) (v 3)) (h12 : 2 < dist (v 1) (v 2)) :
    ∃ w ∈ QG lo hi 3.01, tauD w 4 < tauD v 4 := by
  have hh : h0 = 1.26 := rfl
  have hp := hv.1
  have hdet := hv.2.2.2.2
  have hn := hv.2.1
  have v4 : v 4 = v 0 := hp 0
  have e01 : lo 0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ hi 0 := hv.2.2.1 0
  have e12 : lo 1 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ hi 1 := hv.2.2.1 1
  have e23 : lo 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ hi 2 := hv.2.2.1 2
  have e30 : lo 3 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ hi 3 := by
    have h : lo 3 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ hi 3 := hv.2.2.1 3
    rwa [v4] at h
  have d02 : 3.01 ≤ dist (v 0) (v 2) := hv.2.2.2.1 0
  have ha : v 0 ≠ 0 := (indep_of_det12 hd.ne').ne_zero
  obtain ⟨u, hu, hu0, hun, hua, hub⟩ := q4_curve ha hd.ne'
  have ev0 := q4_evF (F := 𝓝[>] 0) nhdsWithin_le_nhds (f := fun s => det3 (v 0) (u s) (v 2))
    ((continuous_det3_2 (v 0) (v 2)).comp hu) (by simp only [hu0]; exact hd)
  have ev13 := q4_evF (F := 𝓝[>] 0) nhdsWithin_le_nhds (f := fun s => dist (u s) (v 3))
    (hu.dist continuous_const) (by simp only [hu0]; exact h13)
  have ev12 := q4_evF (F := 𝓝[>] 0) nhdsWithin_le_nhds (f := fun s => dist (u s) (v 2))
    (hu.dist continuous_const) (by simp only [hu0]; exact h12)
  obtain ⟨s, hs0, hs13, hs12, hsb⟩ := (ev0.and (ev13.and (ev12.and hub))).exists
  have hdy : 0 < det3 (v 0) (u s) (v 2) := hs0
  have hy13 : 3.01 < dist (u s) (v 3) := hs13
  have hy12 : 2 < dist (u s) (v 2) := hs12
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
  have t2 : 0 ≤ det3 (v 2) (v 3) (v 0) := by
    have h : 0 ≤ det3 (v 2) (v 3) (v 4) := hdet 2
    rwa [v4] at h
  have hus0 : dist (v 0) (u s) = dist (v 0) (v 1) := by rw [dist_comm, hua s, dist_comm]
  have hwQ : q4rep v (u s) ∈ QG lo hi 3.01 := by
    refine qg_mem_of hlo hhi hwp fun n hn4 => ?_
    interval_cases n
    · show (2 ≤ ‖q4rep v (u s) 0‖ ∧ ‖q4rep v (u s) 0‖ ≤ 2 * h0) ∧
        (lo 0 ≤ dist (q4rep v (u s) 0) (q4rep v (u s) 1) ∧ dist (q4rep v (u s) 0) (q4rep v (u s) 1) ≤ hi 0) ∧
        3.01 ≤ dist (q4rep v (u s) 0) (q4rep v (u s) 2) ∧
        0 ≤ det3 (q4rep v (u s) 0) (q4rep v (u s) 1) (q4rep v (u s) 2)
      rw [w0, w1, w2, hus0]
      exact ⟨hn 0, e01, d02, hdy.le⟩
    · show (2 ≤ ‖q4rep v (u s) 1‖ ∧ ‖q4rep v (u s) 1‖ ≤ 2 * h0) ∧
        (lo 1 ≤ dist (q4rep v (u s) 1) (q4rep v (u s) 2) ∧ dist (q4rep v (u s) 1) (q4rep v (u s) 2) ≤ hi 1) ∧
        3.01 ≤ dist (q4rep v (u s) 1) (q4rep v (u s) 3) ∧
        0 ≤ det3 (q4rep v (u s) 1) (q4rep v (u s) 2) (q4rep v (u s) 3)
      rw [w1, w2, w3, hun s, dA]
      exact ⟨hn 1, ⟨by linarith, by linarith [hsb, e12.2]⟩, hy13.le, mul_nonneg hβ.le hdy.le⟩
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
  refine ⟨q4rep v (u s), hwQ, ?_⟩
  -- `τ` of both configurations
  have hi30 : Indep2 (v 3) (v 0) :=
    SCS.indep_of_dist (hn 3).1 (hn 3).2 (hn 0).1 (hn 0).2 (by linarith [e30.1]) (by linarith [e30.2])
  rw [qs_tau hwp hα hβ (by rw [w3, w2, w0]; exact h3) (by rw [w0, w1, w2]; exact hdy.ne')
    (by rw [w3, w0]; exact hi30), qs_tau hp hα hβ h3 hd.ne' hi30, w0, w1, w2, w3]
  -- the edge `|v 1 - v 2|` decreases, the rest of the triangle `v 1, v 0, v 2` is unchanged
  have hlt : tauTri (sx (u s) (v 0) (v 2)) < tauTri (sx (v 1) (v 0) (v 2)) := by
    rw [q4_tauTri_cyc (u s), q4_tauTri_cyc (v 1)]
    have hus0' : ‖u s - v 0‖ = ‖v 1 - v 0‖ := by rw [← dist_eq_norm, ← dist_eq_norm, hua s]
    have hD : 0 < (sx (v 0) (v 2) (u s)).delta := by
      rw [delta_eq, det3_swap23, neg_sq]
      have : det3 (v 0) (u s) (v 2) ≠ 0 := hdy.ne'
      positivity
    have hD' : 0 < (sx (v 0) (v 2) (v 1)).delta := by
      rw [delta_eq, det3_swap23, neg_sq]
      have : det3 (v 0) (v 1) (v 2) ≠ 0 := hd.ne'
      positivity
    simp only [SX.delta, sx, hun s, hus0'] at hD hD' ⊢
    have h44 : ‖u s - v 2‖ ^ 2 < ‖v 1 - v 2‖ ^ 2 := by
      have h := hsb
      rw [dist_eq_norm, dist_eq_norm] at h
      exact q4_sq_lt_sq (norm_nonneg _) h
    have hb4 : 4 ≤ ‖u s - v 2‖ ^ 2 := q4_sq_ge4 (by rw [← dist_eq_norm]; linarith)
    have b4' : ‖v 1 - v 2‖ ^ 2 ≤ 6.3504 :=
      q4_sq_le_std (norm_nonneg _) (by rw [← dist_eq_norm]; linarith [e12.2])
    have b5 : 4 ≤ ‖v 1 - v 0‖ ^ 2 ∧ ‖v 1 - v 0‖ ^ 2 ≤ 3.01 * 3.01 :=
      ⟨q4_sq_ge4 (by rw [← dist_eq_norm, dist_comm]; linarith [e01.1]),
        q4_sq_le301 (norm_nonneg _) (by rw [← dist_eq_norm, dist_comm]; linarith [e01.2])⟩
    have b6 : 9 ≤ ‖v 2 - v 0‖ ^ 2 := q4_sq_ge9 (by rw [← dist_eq_norm, dist_comm]; linarith)
    have b6' := q4_tri_sq (v 2) (v 0)
    exact q4_mono' h087 (norm_sq_box (hn 0).1 (hn 0).2) (norm_sq_box (hn 2).1 (hn 2).2)
      (norm_sq_box (hn 1).1 (hn 1).2) hb4 h44 b4' b5 b6 b6' hD hD'
  linarith

/-- **A straight vertex `v 3` at a minimizer** (with `v 1` not straight) has `τ ≥ 0.513`, given the bound `hT` for
the slice along `v 1 v 3` when `|v 1 - v 3| = 3.01`. -/
theorem m78_str3 (h087 : Ineq.Entry0087) {lo hi : ℕ → ℝ} (hlo : ∀ n, lo (n + 4) = lo n)
    (hhi : ∀ n, hi (n + 4) = hi n) (hl0 : 2 ≤ lo 0) (hh0 : hi 0 ≤ 3.01) (hl1 : lo 1 = 2) (hh1 : hi 1 ≤ 2 * h0)
    (hl2 : 2 ≤ lo 2) (hh2 : hi 2 ≤ 3.01) (hl3 : 2 ≤ lo 3) (hh3 : hi 3 ≤ 3.01) {v : ℕ → R3}
    (hv : v ∈ QG lo hi 3.01) (hmin : ∀ w ∈ QG lo hi 3.01, tauD v 4 ≤ tauD w 4)
    (h3 : det3 (v 2) (v 3) (v 0) = 0) (hcop : det3 (v 0) (v 1) (v 2) ≠ 0)
    (hT : dist (v 1) (v 3) = 3.01 → 0.513 < tauTri (sx (v 2) (v 1) (v 3)) + tauTri (sx (v 0) (v 1) (v 3))) :
    0.513 ≤ tauD v 4 := by
  have hp := hv.1
  have hn := hv.2.1
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
  have e01 : lo 0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ hi 0 := hv.2.2.1 0
  have e12 : lo 1 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ hi 1 := hv.2.2.1 1
  have e23 : lo 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ hi 2 := hv.2.2.1 2
  have e30 : lo 3 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ hi 3 := by
    have h : lo 3 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ hi 3 := hv.2.2.1 3
    rwa [v4] at h
  have d13 : 3.01 ≤ dist (v 1) (v 3) := hv.2.2.2.1 1
  have t1 : 0 ≤ det3 (v 1) (v 2) (v 3) := hv.2.2.2.2 1
  have t3 : 0 ≤ det3 (v 3) (v 0) (v 1) := by
    have h : 0 ≤ det3 (v 3) (v 4) (v 5) := hv.2.2.2.2 3
    rwa [v4, v5] at h
  have hd : 0 < det3 (v 0) (v 1) (v 2) := lt_of_le_of_ne (hv.2.2.2.2 0) (Ne.symm hcop)
  have i02 : Indep2 (v 0) (v 2) := indep_of_det13 hd.ne'
  obtain ⟨α, β, hαβ⟩ := qs_span (a := v 2) (b := v 3) (c := v 0) h3 i02.symm
  -- the signs, from the determinants at `v 2` and `v 0`
  have eA : det3 (v 1) (v 2) (v 3) = β * det3 (v 0) (v 1) (v 2) := by
    rw [hαβ]
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have eB : det3 (v 3) (v 0) (v 1) = α * det3 (v 0) (v 1) (v 2) := by
    rw [hαβ]
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hβ0 : 0 ≤ β := by
    by_contra h
    push Not at h
    have := mul_neg_of_neg_of_pos h hd
    linarith
  have hα0 : 0 ≤ α := by
    by_contra h
    push Not at h
    have := mul_neg_of_neg_of_pos h hd
    linarith
  have i30 : Indep2 (v 3) (v 0) :=
    SCS.indep_of_dist (hn 3).1 (hn 3).2 (hn 0).1 (hn 0).2 (by linarith [e30.1]) (by linarith [e30.2])
  have i23 : Indep2 (v 2) (v 3) :=
    SCS.indep_of_dist (hn 2).1 (hn 2).2 (hn 3).1 (hn 3).2 (by linarith [e23.1]) (by linarith [e23.2])
  have hα : 0 < α := by
    refine lt_of_le_of_ne hα0 fun h => i30 ?_
    rw [hαβ, ← h, zero_smul, zero_add, norm_smul, real_inner_smul_left, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hβ : 0 < β := by
    refine lt_of_le_of_ne hβ0 fun h => i23 ?_
    rw [hαβ, ← h, zero_smul, add_zero, norm_smul, real_inner_smul_right, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  by_contra hlt
  push Not at hlt
  -- the diagonal `v 1 v 3 = 3.01`: the slice
  rcases eq_or_lt_of_le d13 with h13 | h13
  · have hi13 : Indep2 (v 1) (v 3) :=
      SCS.indep_of_dist (hn 1).1 (hn 1).2 (hn 3).1 (hn 3).2 (by linarith) (by linarith)
    have hs := qs_split hp hα hβ hαβ hd.ne' hi13 i30
    have := hT h13.symm
    linarith
  -- the edge `v 1 v 2 = 2`: Lemma `G`
  have e12' : 2 ≤ dist (v 1) (v 2) := by linarith [e12.1]
  rcases eq_or_lt_of_le e12' with h12 | h12
  · exact qg_core hβ.le hα.le (by rw [hαβ, add_comm]) (hn 1) (hn 0) (hn 3) (hn 2)
      (by rw [dist_comm]; linarith [e01.2]) (by rw [dist_comm]; linarith [e30.1]) d13
      (by rw [dist_comm]; exact h12.symm)
  -- otherwise the lateral motion of `v 1`
  obtain ⟨w, hw, hlt'⟩ := m78_lat h087 hlo hhi hl0 hh0 (le_of_eq hl1) hh1 hl3 hh3 hv hα hβ hαβ hd h13 h12
  have := hmin w hw
  linarith

end Kepler

#print axioms Kepler.m78_lat
#print axioms Kepler.m78_str3
