import Kepler.Analytic.Local.P5NA

/-!
# `P5TwoR2`: the lateral motion at a weakly convex vertex of a pentagon (Section 7)

**`p5n_move1`** (Lemma `lateral motions` (1), entry `4828966562`): for a configuration `v` of
`PG 5 loP (hiS m) 3.01`, turning `v 1` about `ℝ v 0` (`|v 1|` and `|v 1 - v 0|` fixed) decreases `|v 1 - v 2|` and
`τ`, provided

* the edge `v 1 v 2` is standard and longer than `2`, the diagonals at `v 1` exceed `3.01`;
* the determinants containing `v 1` other than the corners at `v 0`, `v 2` are positive;
* the corner at `v 2` is positive, or the angle at `v 1` is obtuse
  (`|v 1|² ⟨v 0, v 2⟩ < ⟨v 1, v 0⟩ ⟨v 1, v 2⟩`): then a straight `v 2 = γ v 1 + δ v 3` becomes convex
  (`det(v 2, v 3, v 0 × v 1) = γ (⟨v 0, v 1⟩⟨v 1, v 3⟩ - |v 1|²⟨v 0, v 3⟩) > 0`).

A straight `v 0 = α v 4 + β v 1` becomes convex automatically (`det(v 4, v 0, v 0 × v 1) = αβ |v 4 × v 1|² > 0`).
This is `p6s_move1` (hexagons) for pentagons with a distinguished edge.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

variable {m : ℕ} {v : ℕ → R3}

set_option maxHeartbeats 2000000 in
/-- **Lateral motion of `v 1` about `ℝ v 0`** in `PG 5 loP (hiS m) 3.01`. -/
theorem p5n_move1 (h087 : Ineq.Entry0087) (hv : v ∈ PG 5 loP (hiS m) 3.01)
    (hc1 : 0 < det3 (v 0) (v 1) (v 2)) (p013 : 0 < det3 (v 0) (v 1) (v 3))
    (p124 : 0 < det3 (v 1) (v 2) (v 4)) (p341 : 0 < det3 (v 3) (v 4) (v 1))
    (hc2 : 0 < det3 (v 1) (v 2) (v 3) ∨ ‖v 1‖ ^ 2 * ⟪v 0, v 2⟫ < ⟪v 1, v 0⟫ * ⟪v 1, v 2⟫)
    (g13 : 3.01 < dist (v 1) (v 3)) (g41 : 3.01 < dist (v 4) (v 1)) (hs1 : hiS m 1 ≤ 2 * h0)
    (h12 : 2 < dist (v 1) (v 2)) : ∃ w ∈ PG 5 loP (hiS m) 3.01, tauD w 5 < tauD v 5 := by
  have hp := hv.1
  have hn := hv.2.1
  have he := hv.2.2.1
  have hd := hv.2.2.2.1
  have hdet := hv.2.2.2.2
  have v5 : v 5 = v 0 := by simpa using hp 0
  have v6 : v 6 = v 1 := by simpa using hp 1
  have E0 := p5n_edge hv 0
  have i01 : Indep2 (v 0) (v 1) := p5n_indep_edge hv 0
  have ha : v 0 ≠ 0 := i01.ne_zero
  have hcone : ∀ {s : ℕ}, det3 (v s) (v (s + 1)) (v (s + 2)) = 0 →
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ v (s + 1) = α • v s + β • v (s + 2) := fun h =>
    ps_cone (by norm_num) loP_two (hiS_le m) (hiS_std m) (le_refl _) hv h
  obtain ⟨u, hu, hu0, hun, hua, hub, hdu⟩ := p6s_curve ha hc1
  have evp : ∀ {f : R3 → ℝ}, Continuous f → 0 < f (v 1) → ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < f (u s) := by
    intro f hf h
    exact q4_evF nhdsWithin_le_nhds (hf.comp hu) (by simp only [hu0]; exact h)
  -- the corner at `v 0`
  have c0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < det3 (v 4) (v 0) (u s) := by
    have h40 : 0 ≤ det3 (v 4) (v 0) (v 1) := by
      have h := hdet 4 2 le_rfl (by norm_num)
      rwa [show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, v5, v6] at h
    rcases h40.lt_or_eq with h | h
    · exact evp (continuous_det3_3 _ _) h
    · have h' : det3 (v 4) (v (4 + 1)) (v (4 + 2)) = 0 := by
        rw [show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, v5, v6]; exact h.symm
      obtain ⟨α, β, hα, hβ, hab⟩ := hcone h'
      rw [show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, v5, v6] at hab
      have i41 : Indep2 (v 4) (v 1) := by
        have h2 := p5n_indep_diag hv 4
        rwa [show 4 + 2 = 6 from rfl, v6] at h2
      have hI : 0 < ‖v 4‖ ^ 2 * ‖v 1‖ ^ 2 - ⟪v 4, v 1⟫ ^ 2 := by
        have hcs := real_inner_mul_inner_self_le (v 4) (v 1)
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
        exact lt_of_le_of_ne (by nlinarith) (Ne.symm i41)
      refine hdu (v 4) (v 0) h.symm ?_
      rw [hab, p6s_det_cross1]
      exact mul_pos (mul_pos hα hβ) hI
  -- the corner at `v 2`
  have c2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < det3 (u s) (v 2) (v 3) := by
    have hc2' : 0 ≤ det3 (v 1) (v 2) (v 3) := hdet 1 2 le_rfl (by norm_num)
    rcases hc2'.lt_or_eq with h | h
    · exact evp (continuous_det3_1 _ _) h
    · have hob : ‖v 1‖ ^ 2 * ⟪v 0, v 2⟫ < ⟪v 1, v 0⟫ * ⟪v 1, v 2⟫ := by
        rcases hc2 with h' | h'
        · exact absurd h.symm (ne_of_gt h')
        · exact h'
      obtain ⟨γ, δ, hγ, hδ, hcd⟩ := hcone (s := 1) h.symm
      have hcd' : v 2 = γ • v 1 + δ • v 3 := hcd
      have hA : ‖v 1‖ ^ 2 * ⟪v 0, v 3⟫ < ⟪v 0, v 1⟫ * ⟪v 1, v 3⟫ := by
        rw [hcd'] at hob
        have e := p6s_obt (v 0) (v 1) (v 3) γ δ
        have h1 : δ * (‖v 1‖ ^ 2 * ⟪v 0, v 3⟫ - ⟪v 0, v 1⟫ * ⟪v 1, v 3⟫) < 0 := by linarith
        by_contra hc
        push Not at hc
        have := mul_nonneg hδ.le (sub_nonneg.2 hc)
        linarith
      have h0 : det3 (v 2) (v 3) (v 1) = 0 := by rw [det3_cyc]; exact h.symm
      have hpos : 0 < det3 (v 2) (v 3) (cross (v 0) (v 1)) := by
        rw [hcd', p6s_det_cross2]
        exact mul_pos hγ (by linarith)
      filter_upwards [hdu (v 2) (v 3) h0 hpos] with s hs
      rwa [det3_cyc] at hs
  -- the other determinants, distances and edges
  have d02 := evp (continuous_det3_2 (v 0) (v 2)) hc1
  have d03 := evp (continuous_det3_2 (v 0) (v 3)) p013
  have d24 := evp (continuous_det3_1 (v 2) (v 4)) p124
  have d34 := evp (continuous_det3_3 (v 3) (v 4)) p341
  have s3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < dist (u s) (v 3) - 3.01 :=
    evp (f := fun y => dist y (v 3) - 3.01) ((continuous_id.dist continuous_const).sub continuous_const)
      (show 0 < dist (v 1) (v 3) - 3.01 by linarith)
  have s4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < dist (v 4) (u s) - 3.01 :=
    evp (f := fun y => dist (v 4) y - 3.01) ((continuous_const.dist continuous_id).sub continuous_const)
      (show 0 < dist (v 4) (v 1) - 3.01 by linarith)
  have s2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < dist (u s) (v 2) - 2 :=
    evp (f := fun y => dist y (v 2) - 2) ((continuous_id.dist continuous_const).sub continuous_const)
      (show 0 < dist (v 1) (v 2) - 2 by linarith)
  obtain ⟨s, hs0, hs2, hd02, hd03, hd24, hd34, hs3, hs4, hse, hsb⟩ :=
    (c0.and (c2.and (d02.and (d03.and (d24.and (d34.and (s3.and (s4.and (s2.and hub))))))))).exists
  have ny : 2 ≤ ‖u s‖ ∧ ‖u s‖ ≤ 2 * h0 := by rw [hun s]; exact hn 1
  have e0 : 2 ≤ dist (v 0) (u s) ∧ dist (v 0) (u s) ≤ hiS m 0 := by
    rw [dist_comm, hua s, dist_comm]; exact he 0
  have e1 : 2 ≤ dist (u s) (v 2) ∧ dist (u s) (v 2) ≤ hiS m 1 := ⟨by linarith, by linarith [(he 1).2]⟩
  have D04 : 0 ≤ det3 (v 0) (u s) (v 4) := by rw [det3_cyc]; exact hs0.le
  have hw := p5n_prep_mem hv ny e0 e1 (by linarith) (by rw [dist_comm]; linarith) hd02.le hd03.le D04 hs2.le
    hd24.le hd34.le
  refine ⟨prep 5 v (u s), hw, ?_⟩
  rw [p5n_tau_prep hv hw]
  have hdy : det3 (u s) (v 0) (v 2) ≠ 0 := by
    have e : det3 (u s) (v 0) (v 2) = -det3 (v 0) (u s) (v 2) := by simp only [det3]; ring
    rw [e]; linarith
  have hdx : det3 (v 1) (v 0) (v 2) ≠ 0 := by
    have e : det3 (v 1) (v 0) (v 2) = -det3 (v 0) (v 1) (v 2) := by simp only [det3]; ring
    rw [e]; linarith
  rw [← w6G_eq hdy, ← w6G_eq hdx]
  have hlt := p6s_tri_lt h087 (hn 0) (hn 2) (hn 1) (hun s) (hua s) hsb (by linarith)
    (le_trans (he 1).2 hs1) ⟨by rw [dist_comm]; exact E0.1, by rw [dist_comm]; exact E0.2⟩
    (by have := hd 0 2 le_rfl (by norm_num); linarith) hd02.ne' hc1.ne'
  linarith

end Kepler

#print axioms Kepler.p5n_move1
