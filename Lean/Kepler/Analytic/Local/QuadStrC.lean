import Kepler.Analytic.Local.QuadStrB

/-!
# A straight vertex `v 3` in `4M6` (Section 7): `τ` and the lateral motion of `v 1`

Let `v 3 = α v 2 + β v 0` with `α, β > 0` (a straight vertex in the cone of its neighbours) and
`det(v 0, v 1, v 2) ≠ 0`. Then the dihedral angle at `v 3` is `π`, and those at `v 2`, `v 0` are those of the
triangle `v 0, v 1, v 2`:

* `qs_tau`: `τ(v) = τ_tri(v 1, v 0, v 2) + (ρ(|v 3|) - 1) π - σ₀`;
* `qs_split`: `τ(v) = τ_tri(v 2, v 1, v 3) + τ_tri(v 0, v 1, v 3)` (the slice along `v 1 v 3`; the angle at `v 1` splits
  since `v 3` is in the cone of `v 2`, `v 0`, and the straight angle at `v 3` splits into two supplementary ones);
* `q4_T5s`: `4T5` for such a slice with `|v 1 - v 3| = 3.01` (entries `9096461391`, `2445657182`, as in `q4_T5`);
* `qs_lat`: if `|v 1 - v 3| > 3.01` and `|v 1 - v 2| > 2`, the lateral motion of `v 1` about `ℝ v 0` (which keeps
  `v 3` straight) gives a configuration of `4M6` with a smaller `τ` (entry `4828966562`, via `q4_mono'`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- **`τ` with a straight vertex `v 3`**. -/
theorem qs_tau {w : ℕ → R3} (hp : ∀ n, w (n + 4) = w n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h3 : w 3 = α • w 2 + β • w 0) (hd : det3 (w 0) (w 1) (w 2) ≠ 0) (hi : Indep2 (w 3) (w 0)) :
    tauD w 4 = tauTri (sx (w 1) (w 0) (w 2)) + ((rho ‖w 3‖ - 1) * π - Ineq.sol0) := by
  have w4 : w 4 = w 0 := hp 0
  have w5 : w 5 = w 1 := hp 1
  have h0 : w 0 ≠ 0 := (indep_of_det12 hd).ne_zero
  have h2 : w 2 ≠ 0 := (indep_of_det13 hd).symm.ne_zero
  have a1 : dihV (w 2) (w 3) (w 1) = dihV (w 2) (w 0) (w 1) := by
    unfold dihV
    rw [h3, qs_perp_comb (w 0) α β h2, angle_smul_left_of_pos _ _ hβ]
  have a2 : dihV (w 3) (w 0) (w 2) = π := by
    rw [qs_dihV_comm]
    exact qs_dihV_pi hα hβ h3 hi.ne_zero (perpTo_ne_zero hi)
  have a3 : dihV (w 0) (w 1) (w 3) = dihV (w 0) (w 1) (w 2) := by
    unfold dihV
    rw [h3, add_comm, qs_perp_comb (w 2) β α h0, angle_smul_right_of_pos _ _ hα]
  have ht := qs_tri (a := w 1) (b := w 2) (c := w 0) (by rw [det3_cyc]; exact hd)
  rw [qs_tauD4, w4, w5, a1, a2, a3, tauTri_swap, ht]
  ring

/-- **The slice along `v 1 v 3`** with a straight vertex `v 3`. -/
theorem qs_split {w : ℕ → R3} (hp : ∀ n, w (n + 4) = w n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h3 : w 3 = α • w 2 + β • w 0) (hd : det3 (w 0) (w 1) (w 2) ≠ 0) (hi13 : Indep2 (w 1) (w 3))
    (hi30 : Indep2 (w 3) (w 0)) :
    tauD w 4 = tauTri (sx (w 2) (w 1) (w 3)) + tauTri (sx (w 0) (w 1) (w 3)) := by
  have w4 : w 4 = w 0 := hp 0
  have w5 : w 5 = w 1 := hp 1
  have h3' : w 3 ≠ 0 := hi30.ne_zero
  -- at `w 1` the angle splits along `w 3`
  have s1 : dihV (w 1) (w 2) (w 0) = dihV (w 1) (w 2) (w 3) + dihV (w 1) (w 3) (w 0) := by
    unfold dihV
    apply angle_eq_angle_add_add_angle_add_of_mem_span (perpTo_ne_zero hi13)
    rw [Submodule.mem_span_pair]
    refine ⟨α.toNNReal, β.toNNReal, ?_⟩
    rw [NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ hα.le, Real.coe_toNNReal _ hβ.le, h3, qs_perp_lin]
  -- at the straight vertex `w 3` the angles are supplementary
  have hneg : -β / α < 0 := by rw [neg_div]; exact neg_neg_of_pos (div_pos hβ hα)
  have s3 : dihV (w 3) (w 0) (w 1) + dihV (w 3) (w 1) (w 2) = π := by
    unfold dihV
    rw [qs_perp_straight hα.ne' h3 h3', angle_smul_right_of_neg _ _ hneg, angle_neg_right,
      angle_comm (perpTo (w 3) (w 0)) (perpTo (w 3) (w 1))]
    ring
  have a2 : dihV (w 3) (w 0) (w 2) = π := by
    rw [qs_dihV_comm]
    exact qs_dihV_pi hα hβ h3 h3' (perpTo_ne_zero hi30)
  -- the two triangles
  have d1 : det3 (w 1) (w 2) (w 3) ≠ 0 := by
    have e : det3 (w 1) (w 2) (w 3) = β * det3 (w 0) (w 1) (w 2) := by
      rw [h3]
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact mul_ne_zero hβ.ne' hd
  have d2 : det3 (w 3) (w 0) (w 1) ≠ 0 := by
    have e : det3 (w 3) (w 0) (w 1) = α * det3 (w 0) (w 1) (w 2) := by
      rw [h3]
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact mul_ne_zero hα.ne' hd
  have t1 := qs_tri d1
  have t2 := qs_tri d2
  rw [q4_tauTri_cyc (w 2) (w 1) (w 3), tauTri_swap (w 1) (w 2) (w 3), t1, ← q4_tauTri_cyc (w 3) (w 0) (w 1), t2,
    qs_tauD4, w4, w5, s1, a2]
  have e3 : rho ‖w 3‖ * π = rho ‖w 3‖ * dihV (w 3) (w 0) (w 1) + rho ‖w 3‖ * dihV (w 3) (w 1) (w 2) := by
    rw [← mul_add, s3]
  linarith

/-- **`4T5`** for a slice along `v 1 v 3` with `|v 1 - v 3| = 3.01` (entries `9096461391`, `2445657182`). -/
theorem q4_T5s (h212 : Ineq.Entry0212) (h034 : Ineq.Entry0034) {v : ℕ → R3} {T : ℝ}
    (hn : ∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0) (e01 : 2 * h0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 3.01)
    (e12 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0) (e23 : 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 2 * h0)
    (e30 : 2 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ 2 * h0) (hd : dist (v 1) (v 3) = 3.01)
    (hs : T = tauTri (sx (v 2) (v 1) (v 3)) + tauTri (sx (v 0) (v 1) (v 3))) : 0.513 < T := by
  have hh0 : h0 = 1.26 := rfl
  rw [hs, q4_tauTri_cyc (v 2), q4_tauTri_cyc (v 0)]
  have n1 := norm_sq_box (hn 1).1 (hn 1).2
  have n6 : ‖v 3 - v 1‖ ^ 2 = 3.01 * 3.01 := by rw [← dist_eq_norm, dist_comm, hd]; ring
  have b6 : 3.01 * 3.01 ≤ ‖v 3 - v 1‖ ^ 2 ∧ ‖v 3 - v 1‖ ^ 2 ≤ 3.01 * 3.01 := ⟨n6.ge, n6.le⟩
  have n05 : ‖v 0 - v 1‖ = dist (v 0) (v 1) := by rw [dist_eq_norm]
  have b5 : 6.3504 ≤ ‖v 0 - v 1‖ ^ 2 ∧ ‖v 0 - v 1‖ ^ 2 ≤ 3.01 * 3.01 := by
    rw [n05]
    constructor <;> nlinarith [dist_nonneg (x := v 0) (y := v 1)]
  have t1 := h212 (‖v 1‖ ^ 2) (‖v 3‖ ^ 2) (‖v 0‖ ^ 2) (‖v 0 - v 3‖ ^ 2) (‖v 0 - v 1‖ ^ 2) (‖v 3 - v 1‖ ^ 2) n1
    (norm_sq_box (hn 3).1 (hn 3).2) (norm_sq_box (hn 0).1 (hn 0).2) (sq_box e30.1 e30.2) b5 b6
  have t2 := h034 (‖v 1‖ ^ 2) (‖v 3‖ ^ 2) (‖v 2‖ ^ 2) (‖v 2 - v 3‖ ^ 2) (‖v 2 - v 1‖ ^ 2) (‖v 3 - v 1‖ ^ 2) n1
    (norm_sq_box (hn 3).1 (hn 3).2) (norm_sq_box (hn 2).1 (hn 2).2)
    (by rw [norm_sub_rev]; exact sq_box e23.1 e23.2) (sq_box e12.1 e12.2) b6
  simp only [Ineq.unit6, Ineq.sqrt_x1] at t1 t2
  simp only [tauTri, sx]
  linarith

set_option maxHeartbeats 1000000 in
/-- **Lateral motion of `v 1` with `v 3` straight**: if `|v 1 - v 3| > 3.01` and `|v 1 - v 2| > 2`, a configuration
of `4M6` with a smaller `τ` exists. -/
theorem qs_lat (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ QG lo6 hi6 3.01) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (h3 : v 3 = α • v 2 + β • v 0) (hd : 0 < det3 (v 0) (v 1) (v 2))
    (h13 : 3.01 < dist (v 1) (v 3)) (h12 : 2 < dist (v 1) (v 2)) :
    ∃ w ∈ QG lo6 hi6 3.01, tauD w 4 < tauD v 4 := by
  have hh : h0 = 1.26 := rfl
  have hp := hv.1
  have hdet := hv.2.2.2.2
  obtain ⟨hn, e01, e12, e23, e30, d02, d13⟩ := qs_data hv
  have v4 : v 4 = v 0 := hp 0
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
  have hwQ : q4rep v (u s) ∈ QG lo6 hi6 3.01 := by
    refine qg_mem_of lo6_per hi6_per hwp fun n hn4 => ?_
    interval_cases n
    · show (2 ≤ ‖q4rep v (u s) 0‖ ∧ ‖q4rep v (u s) 0‖ ≤ 2 * h0) ∧
        (lo6 0 ≤ dist (q4rep v (u s) 0) (q4rep v (u s) 1) ∧ dist (q4rep v (u s) 0) (q4rep v (u s) 1) ≤ hi6 0) ∧
        3.01 ≤ dist (q4rep v (u s) 0) (q4rep v (u s) 2) ∧
        0 ≤ det3 (q4rep v (u s) 0) (q4rep v (u s) 1) (q4rep v (u s) 2)
      rw [w0, w1, w2, lo6_0, hi6_0, hus0]
      exact ⟨hn 0, e01, d02, hdy.le⟩
    · show (2 ≤ ‖q4rep v (u s) 1‖ ∧ ‖q4rep v (u s) 1‖ ≤ 2 * h0) ∧
        (lo6 1 ≤ dist (q4rep v (u s) 1) (q4rep v (u s) 2) ∧ dist (q4rep v (u s) 1) (q4rep v (u s) 2) ≤ hi6 1) ∧
        3.01 ≤ dist (q4rep v (u s) 1) (q4rep v (u s) 3) ∧
        0 ≤ det3 (q4rep v (u s) 1) (q4rep v (u s) 2) (q4rep v (u s) 3)
      rw [w1, w2, w3, lo6_1, hi6_1, hun s, dA]
      exact ⟨hn 1, ⟨hy12.le, by linarith [hsb, e12.2]⟩, hy13.le, mul_nonneg hβ.le hdy.le⟩
    · show (2 ≤ ‖q4rep v (u s) 2‖ ∧ ‖q4rep v (u s) 2‖ ≤ 2 * h0) ∧
        (lo6 2 ≤ dist (q4rep v (u s) 2) (q4rep v (u s) 3) ∧ dist (q4rep v (u s) 2) (q4rep v (u s) 3) ≤ hi6 2) ∧
        3.01 ≤ dist (q4rep v (u s) 2) (q4rep v (u s) 4) ∧
        0 ≤ det3 (q4rep v (u s) 2) (q4rep v (u s) 3) (q4rep v (u s) 4)
      rw [w2, w3, w4, lo6_2, hi6_2, dist_comm (v 2) (v 0)]
      exact ⟨hn 2, e23, d02, t2⟩
    · show (2 ≤ ‖q4rep v (u s) 3‖ ∧ ‖q4rep v (u s) 3‖ ≤ 2 * h0) ∧
        (lo6 3 ≤ dist (q4rep v (u s) 3) (q4rep v (u s) 4) ∧ dist (q4rep v (u s) 3) (q4rep v (u s) 4) ≤ hi6 3) ∧
        3.01 ≤ dist (q4rep v (u s) 3) (q4rep v (u s) 5) ∧
        0 ≤ det3 (q4rep v (u s) 3) (q4rep v (u s) 4) (q4rep v (u s) 5)
      rw [w3, w4, w5, lo6_3, hi6_3, dist_comm (v 3) (u s), dB]
      exact ⟨hn 3, e30, hy13.le, mul_nonneg hα.le hdy.le⟩
  refine ⟨q4rep v (u s), hwQ, ?_⟩
  -- `τ` of both configurations
  have hi30 : Indep2 (v 3) (v 0) :=
    SCS.indep_of_dist (hn 3).1 (hn 3).2 (hn 0).1 (hn 0).2 e30.1 (by rw [hh] at e30; linarith [e30.2])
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
      ⟨q4_sq_ge4 (by rw [← dist_eq_norm, dist_comm]; rw [hh] at e01; linarith [e01.1]),
        q4_sq_le301 (norm_nonneg _) (by rw [← dist_eq_norm, dist_comm]; linarith [e01.2])⟩
    have b6 : 9 ≤ ‖v 2 - v 0‖ ^ 2 := q4_sq_ge9 (by rw [← dist_eq_norm, dist_comm]; linarith)
    have b6' := q4_tri_sq (v 2) (v 0)
    exact q4_mono' h087 (norm_sq_box (hn 0).1 (hn 0).2) (norm_sq_box (hn 2).1 (hn 2).2)
      (norm_sq_box (hn 1).1 (hn 1).2) hb4 h44 b4' b5 b6 b6' hD hD'
  linarith

end Kepler

#print axioms Kepler.qs_tau
#print axioms Kepler.qs_split
#print axioms Kepler.q4_T5s
#print axioms Kepler.qs_lat
