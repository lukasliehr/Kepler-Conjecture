import Kepler.Analytic.Local.P5NC

/-!
# `P5TwoR2`: shifts, the reflection about `v 1`, and straight vertices of large norm (Section 7)

* `p5n_shift_min`: a configuration of the shifted system has `τ` at least the minimum (`pg_unshift`);
* `p5n_refl`: the reflection about `v 1`, `n ↦ -v (2 - n)` (`pr5` shifted by `3`), maps `P5TN m v α β γ δ` to
  `P5TN (6 - m % 5 + 3) _ δ γ β α`, minimizers to minimizers and keeps `τ`; it exchanges `v 0 ↔ v 2`, `v 3 ↔ v 4`;
* `p5n_slide0'`: the rotation of a straight `v 0` towards `v 4`;
* **`p5n_Sbig0`**, **`p5n_Sbig2`**: at a minimizer in `P5TN` with all diagonals `> 3.01`, a straight vertex of norm
  `> 2` has both edges of length `2` (radial contraction, after a rotation step if one edge is `2`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

theorem p5n_hiS_ge (m n : ℕ) : 2 * h0 ≤ hiS m n := by
  have hh : h0 = 1.26 := rfl
  unfold hiS hiP5
  split_ifs <;> norm_num [hh]

theorem p5n_hi_eq {a b : ℕ} (h : a % 5 = 0 ↔ b % 5 = 0) : hiP5 a = hiP5 b := by
  unfold hiP5
  by_cases ha : a % 5 = 0
  · rw [if_pos ha, if_pos (h.mp ha)]
  · rw [if_neg ha, if_neg (fun hb => ha (h.mpr hb))]

/-- A configuration of the shifted system has `τ` at least the minimum. -/
theorem p5n_shift_min {m : ℕ} {v : ℕ → R3} (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5) {k : ℕ}
    (hk : k ≤ 5) {w : ℕ → R3} (hw : w ∈ PG 5 loP (hiS (m + k)) 3.01) : tauD v 5 ≤ tauD w 5 := by
  have eh : hiS (m + k) = fun n => hiS m (n + k) := by
    funext n; unfold hiS; rw [show n + k + m = n + (m + k) by ring]
  have hw2 : w ∈ PG 5 (fun n => loP (n + k)) (fun n => hiS m (n + k)) 3.01 := by rw [← eh]; exact hw
  have hu := pg_unshift (lo := loP) (fun n => rfl) (hiS_per m) hk hw2
  have h := hmin _ hu
  rwa [ps_tauD_shift hw.1] at h

/-- The reflection about `v 1`. -/
def p5nRf (v : ℕ → R3) : ℕ → R3 := fun n => pr5 v (n + 3)

section
variable {m : ℕ} {v : ℕ → R3}

theorem p5nRf_0 : p5nRf v 0 = -v 2 := pr5_3 v
theorem p5nRf_1 : p5nRf v 1 = -v 1 := pr5_4 v
theorem p5nRf_2 : p5nRf v 2 = -v 0 := pr5_5 v
theorem p5nRf_3 : p5nRf v 3 = -v 4 := pr5_6 v
theorem p5nRf_4 : p5nRf v 4 = -v 3 := pr5_7 v

theorem p5n_refl_mem (hv : v ∈ PG 5 loP (hiS m) 3.01) : p5nRf v ∈ PG 5 loP (hiS (6 - m % 5 + 3)) 3.01 :=
  p5t_shift (pr5_mem hv) 3

theorem p5n_refl_tau (hp : ∀ n, v (n + 5) = v n) : tauD (p5nRf v) 5 = tauD v 5 := by
  unfold p5nRf
  rw [ps_tauD_shift (pr5_per v) 3, pr5_tauD hp]

theorem p5n_refl_min (hv : v ∈ PG 5 loP (hiS m) 3.01) (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5) :
    ∀ w ∈ PG 5 loP (hiS (6 - m % 5 + 3)) 3.01, tauD (p5nRf v) 5 ≤ tauD w 5 := by
  intro w hw
  rw [p5n_refl_tau hv.1]
  have h := p5n_shift_min (pr5_min hv hmin) (k := 3) (by norm_num) hw
  rwa [pr5_tauD hv.1] at h

theorem p5n_refl_TN {α β γ δ : ℝ} (h : P5TN m v α β γ δ) : P5TN (6 - m % 5 + 3) (p5nRf v) δ γ β α := by
  refine ⟨p5n_refl_mem h.mem, h.hδ, h.hγ, h.hβ, h.hα, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p5nRf_0, p5nRf_4, p5nRf_1, h.s2]; module
  · rw [p5nRf_2, p5nRf_1, p5nRf_3, h.s0]; module
  · rw [p5nRf_0, p5nRf_1, p5nRf_2, p5t_det_neg, ps_det_rev, neg_neg]; exact h.p1
  · rw [p5nRf_2, p5nRf_3, p5nRf_4, p5t_det_neg]
    have e : -det3 (v 0) (v 4) (v 3) = det3 (v 3) (v 4) (v 0) := by simp only [det3]; ring
    rw [e]; exact h.p4
  · rw [p5nRf_3, p5nRf_4, p5nRf_0, p5t_det_neg]
    have e : -det3 (v 4) (v 3) (v 2) = det3 (v 2) (v 3) (v 4) := by simp only [det3]; ring
    rw [e]; exact h.p3

end

section
variable {m : ℕ} {v : ℕ → R3}

set_option maxHeartbeats 2000000 in
/-- **Rotation of a straight `v 0` in its plane towards `v 4`** (`|v 0|` fixed). -/
theorem p5n_slide0' {α β γ δ : ℝ} (h : P5TN m v α β γ δ) (g2 : 3.01 < dist (v 0) (v 2))
    (g3 : 3.01 < dist (v 0) (v 3)) (hA : 0 ≤ ⟪v 0, v 1⟫) (h40 : 2 < dist (v 4) (v 0))
    (h01 : dist (v 0) (v 1) < hiS m 0) :
    ∃ x : R3, ∃ a b : ℝ, P5TN m (rep0 v x) a b γ δ ∧ tauD (rep0 v x) 5 = tauD v 5 ∧ ‖x‖ = ‖v 0‖ ∧
      dist (v 0) (v 1) < dist x (v 1) ∧ dist (v 4) x < dist (v 4) (v 0) ∧ 2 < dist (v 4) x ∧
      3.01 < dist x (v 2) ∧ 3.01 < dist x (v 3) := by
  have hv := h.mem
  have hp := hv.1
  have hn := hv.2.1
  have he := hv.2.2.1
  have v5 : v 5 = v 0 := by simpa using hp 0
  have i04 : Indep2 (v 0) (v 4) := h.i04
  have hS : v 0 = β • v 1 + α • v 4 := by rw [h.s0, add_comm]
  obtain ⟨y, hy, hy0, hyn, hyA, hyB⟩ := p6s_rot_curve h.hβ h.hα hS i04 hA
  have hF : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have ev : ∀ {f : R3 → ℝ} {c : ℝ}, Continuous f → c < f (v 0) → ∀ᶠ t in 𝓝[>] (0 : ℝ), c < f (y t) :=
    fun hf hc => q4_evF hF (hf.comp hy) (by simp only [hy0]; exact hc)
  have ev' : ∀ {f : R3 → ℝ} {c : ℝ}, Continuous f → f (v 0) < c → ∀ᶠ t in 𝓝[>] (0 : ℝ), f (y t) < c :=
    fun hf hc => q4_evF' hF (hf.comp hy) (by simp only [hy0]; exact hc)
  have E4 := ev (f := fun z => dist (v 4) z) (continuous_const.dist continuous_id) h40
  have E2 := ev (f := fun z => dist z (v 2)) (continuous_id.dist continuous_const) g2
  have E3 := ev (f := fun z => dist z (v 3)) (continuous_id.dist continuous_const) g3
  have E1 := ev' (f := fun z => dist z (v 1)) (continuous_id.dist continuous_const) h01
  have Et : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ⟨hB, a, b, ha, hb, hab⟩, h4, h2, h3, h1⟩ := (Et.and (hyB.and (E4.and (E2.and (E3.and E1))))).exists
  have h4' : 2 < dist (v 4) (y t) := h4
  have h1' : dist (y t) (v 1) < hiS m 0 := h1
  have hyl : dist (v 0) (v 1) < dist (y t) (v 1) := by
    rw [dist_comm, dist_comm (y t)]
    exact p6s_dist_lt (hyn t).symm (hyA t ht)
  have hyr : dist (v 4) (y t) < dist (v 4) (v 0) := p6s_dist_lt (hyn t) hB
  have hab' : y t = b • v 4 + a • v 1 := by rw [hab, add_comm]
  have e01 : 2 ≤ dist (v 0) (v 1) := (he 0).1
  have e40 : dist (v 4) (v 0) ≤ hiS m 4 := by rw [← v5]; exact (he 4).2
  have hw := p5n_rep0_str hv h.hα h.hβ h.s0 hb ha hab' ⟨by rw [hyn t]; exact (hn 0).1, by rw [hyn t]; exact (hn 0).2⟩
    ⟨h4'.le, le_trans hyr.le e40⟩ ⟨by linarith, h1'.le⟩ (le_of_lt h2) (le_of_lt h3)
  have hτ : tauD (rep0 v (y t)) 5 = tauD v 5 := by
    rw [p5n_tau_str hv h.hα h.hβ h.s0 hb ha hab' hw, hyn t, sub_self, zero_mul, add_zero]
  have r1 : rep0 v (y t) 1 = v 1 := rep0_ne (by norm_num)
  have r2 : rep0 v (y t) 2 = v 2 := rep0_ne (by norm_num)
  have r3 : rep0 v (y t) 3 = v 3 := rep0_ne (by norm_num)
  have r4 : rep0 v (y t) 4 = v 4 := rep0_ne (by norm_num)
  have k412 : 0 < det3 (v 4) (v 1) (v 2) := by
    have h' := h.p1
    rw [h.s0, p5n_dl1, p5n_d0', mul_zero, add_zero] at h'
    exact pos_of_mul_pos_right h' h.hα.le
  have k341 : 0 < det3 (v 3) (v 4) (v 1) := by
    have h' := h.p4
    rw [h.s0, p5n_dl3, p5n_d0'', mul_zero, zero_add] at h'
    exact pos_of_mul_pos_right h' h.hβ.le
  refine ⟨y t, b, a, ⟨hw, hb, ha, h.hγ, h.hδ, ?_, ?_, ?_, ?_, ?_⟩, hτ, hyn t, hyl, hyr, h4', h2, h3⟩
  · show y t = b • rep0 v (y t) 4 + a • rep0 v (y t) 1
    rw [r4, r1]; exact hab'
  · rw [r2, r1, r3]; exact h.s2
  · show 0 < det3 (y t) (rep0 v (y t) 1) (rep0 v (y t) 2)
    rw [r1, r2, hab', p5n_dl1, p5n_d0', mul_zero, add_zero]
    exact mul_pos hb k412
  · rw [r2, r3, r4]; exact h.p3
  · show 0 < det3 (rep0 v (y t) 3) (rep0 v (y t) 4) (y t)
    rw [r3, r4, hab', p5n_dl3, p5n_d0'', mul_zero, zero_add]
    exact mul_pos ha k341

/-- `⟪a, b⟫ > 0` for norms in `[2, 2h₀]` and `|a - b| = 2`. -/
theorem p5n_inner_pos {a b : R3} (na : 2 ≤ ‖a‖) (nb : 2 ≤ ‖b‖) (hab : dist a b = 2) : 0 ≤ ⟪a, b⟫ := by
  have e : dist a b ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  rw [hab] at e
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **A straight `v 0` of norm `> 2`** at a minimizer has both edges of length `2`. -/
theorem p5n_Sbig0 {α β γ δ : ℝ} (h : P5TN m v α β γ δ)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (g2 : 3.01 < dist (v 0) (v 2)) (g3 : 3.01 < dist (v 0) (v 3)) (hN : 2 < ‖v 0‖) :
    dist (v 4) (v 0) = 2 ∧ dist (v 0) (v 1) = 2 := by
  have hv := h.mem
  have hn := hv.2.1
  have hr := p5n_rad0 hv hmin h.hα h.hβ h.s0 g2 g3
  have nN : ‖v 0‖ ≠ 2 := ne_of_gt hN
  have r1 : ∀ x : R3, rep0 v x 1 = v 1 := fun x => rep0_ne (by norm_num)
  have r2 : ∀ x : R3, rep0 v x 2 = v 2 := fun x => rep0_ne (by norm_num)
  have r3 : ∀ x : R3, rep0 v x 3 = v 3 := fun x => rep0_ne (by norm_num)
  have r4 : ∀ x : R3, rep0 v x 4 = v 4 := fun x => rep0_ne (by norm_num)
  -- the radial contraction at the rotated configuration
  have rad : ∀ (x : R3) (a b : ℝ), P5TN m (rep0 v x) a b γ δ → tauD (rep0 v x) 5 = tauD v 5 → ‖x‖ = ‖v 0‖ →
      2 < dist (v 4) x → 2 < dist x (v 1) → 3.01 < dist x (v 2) → 3.01 < dist x (v 3) → False := by
    intro x a b hT hτ hx h4 h1 hg2 hg3
    have hmin' : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD (rep0 v x) 5 ≤ tauD w 5 := fun w hw => by
      rw [hτ]; exact hmin w hw
    have hr' := p5n_rad0 hT.mem hmin' hT.hα hT.hβ hT.s0 (by rw [r2]; exact hg2) (by rw [r3]; exact hg3)
    rcases hr' with e | e | e
    · exact nN (by rw [← hx]; exact e)
    · rw [r4] at e
      exact absurd e (ne_of_gt h4)
    · rw [r1] at e
      exact absurd e (ne_of_gt h1)
  rcases hr with e | e | e
  · exact absurd e nN
  · refine ⟨e, ?_⟩
    by_contra e1
    have h01 : 2 < dist (v 0) (v 1) := lt_of_le_of_ne (h.edge 0).1 (Ne.symm e1)
    have hA : 0 ≤ ⟪v 0, v 4⟫ := p5n_inner_pos (hn 0).1 (hn 4).1 (by rw [dist_comm]; exact e)
    have h40 : dist (v 4) (v 0) < hiS m 4 := by
      rw [e]; have := p5n_hiS_ge m 4; have hh : h0 = 1.26 := rfl; rw [hh] at this; linarith
    obtain ⟨x, a, b, hT, hτ, hx, h4, h1, h1', hg2, hg3⟩ := p5n_slide0 h g2 g3 hA h01 h40
    exact rad x a b hT hτ hx (by rw [← e]; exact h4) h1' hg2 hg3
  · refine ⟨?_, e⟩
    by_contra e4
    have h40 : 2 < dist (v 4) (v 0) := lt_of_le_of_ne h.e40.1 (Ne.symm e4)
    have hA : 0 ≤ ⟪v 0, v 1⟫ := p5n_inner_pos (hn 0).1 (hn 1).1 e
    have h01 : dist (v 0) (v 1) < hiS m 0 := by
      rw [e]; have := p5n_hiS_ge m 0; have hh : h0 = 1.26 := rfl; rw [hh] at this; linarith
    obtain ⟨x, a, b, hT, hτ, hx, h1, h4, h4', hg2, hg3⟩ := p5n_slide0' h g2 g3 hA h40 h01
    exact rad x a b hT hτ hx h4' (by rw [← e]; exact h1) hg2 hg3

/-- **A straight `v 2` of norm `> 2`** at a minimizer has both edges of length `2` (the reflection). -/
theorem p5n_Sbig2 {α β γ δ : ℝ} (h : P5TN m v α β γ δ)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (g0 : 3.01 < dist (v 0) (v 2)) (g4 : 3.01 < dist (v 2) (v 4)) (hN : 2 < ‖v 2‖) :
    dist (v 1) (v 2) = 2 ∧ dist (v 2) (v 3) = 2 := by
  have hT := p5n_refl_TN h
  have hm := p5n_refl_min h.mem hmin
  have r := p5n_Sbig0 hT hm (by rw [p5nRf_0, p5nRf_2, pr5_dist, dist_comm]; exact g0)
    (by rw [p5nRf_0, p5nRf_3, pr5_dist]; exact g4) (by rw [p5nRf_0, norm_neg]; exact hN)
  rw [p5nRf_4, p5nRf_0, pr5_dist] at r
  rw [p5nRf_1, pr5_dist] at r
  exact ⟨by rw [dist_comm]; exact r.2, by rw [dist_comm]; exact r.1⟩

end

end Kepler

#print axioms Kepler.p5n_refl_TN
#print axioms Kepler.p5n_Sbig0
#print axioms Kepler.p5n_Sbig2
