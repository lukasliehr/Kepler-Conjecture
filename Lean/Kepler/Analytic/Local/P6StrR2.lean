import Kepler.Analytic.Local.P6StrR1

/-!
# Straight vertices of hexagons (Section 7): the lateral motion near straight pairs

**`p6s_move1g`**: `p6s_move1` (turning `v 1` about `ℝ v 0` decreases `|v 1 - v 2|` and `τ`) when some of the
determinants containing `v 1` vanish because of a straight pair:

* if `v 2`, `v 3` are straight, `det(v 1, v 2, v 4) = det(v 3, v 4, v 1) = 0`, and their derivatives along the motion
  are positive multiples of `⟨v 0, v 1⟩⟨v 1, v 3⟩ - |v 1|²⟨v 0, v 3⟩ > 0` (the obtuse angle at `v 1`);
* if `v 5`, `v 0` are straight, `det(v 0, v 1, v 4) = det(v 4, v 5, v 1) = 0`, and their derivatives are positive
  multiples of `|v 5|²|v 1|² - ⟨v 5, v 1⟩² > 0`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 2000000 in
/-- **Lateral motion of `v 1` about `ℝ v 0`**, allowing straight pairs `v 2, v 3` and `v 5, v 0`. -/
theorem p6s_move1g (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hc1 : 0 < det3 (v 0) (v 1) (v 2))
    (p125 : 0 < det3 (v 1) (v 2) (v 5)) (p013 : 0 < det3 (v 0) (v 1) (v 3))
    (pA : (0 < det3 (v 1) (v 2) (v 4) ∧ 0 < det3 (v 3) (v 4) (v 1)) ∨ (p6sZ v 1 ∧ p6sZ v 2))
    (pB : (0 < det3 (v 0) (v 1) (v 4) ∧ 0 < det3 (v 4) (v 5) (v 1)) ∨ (p6sZ v 4 ∧ p6sZ v 5))
    (hc2 : 0 < det3 (v 1) (v 2) (v 3) ∨ ‖v 1‖ ^ 2 * ⟪v 0, v 2⟫ < ⟪v 1, v 0⟫ * ⟪v 1, v 2⟫)
    (g13 : 3.01 < dist (v 1) (v 3)) (g14 : 3.01 < dist (v 1) (v 4)) (g51 : 3.01 < dist (v 5) (v 1))
    (h12 : 2 < dist (v 1) (v 2)) : ∃ w ∈ PG 6 loP hiP6 3.01, tauD w 6 < tauD v 6 := by
  have hp := hv.1
  have hn := hv.2.1
  have hd := hv.2.2.2.1
  have hdet := hv.2.2.2.2
  have hh : h0 = 1.26 := rfl
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v7 : v 7 = v 1 := by simpa using hp 1
  have E0 := p6s_edge hv 0
  have E1 := p6s_edge hv 1
  have i01 : Indep2 (v 0) (v 1) := p6s_indep_edge hv 0
  have ha : v 0 ≠ 0 := i01.ne_zero
  have hcone : ∀ {s : ℕ}, det3 (v s) (v (s + 1)) (v (s + 2)) = 0 →
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ v (s + 1) = α • v s + β • v (s + 2) := fun h =>
    ps_cone (by norm_num) (fun _ => le_refl (2 : ℝ)) p6s_hi301 (fun _ => Or.inl le_rfl) (le_refl (3.01 : ℝ)) hv h
  obtain ⟨u, hu, hu0, hun, hua, hub, hdu⟩ := p6s_curve ha hc1
  have evp : ∀ {f : R3 → ℝ}, Continuous f → 0 < f (v 1) → ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < f (u s) := by
    intro f hf h
    exact q4_evF nhdsWithin_le_nhds (hf.comp hu) (by simp only [hu0]; exact h)
  have i51 : Indep2 (v 5) (v 1) := by
    have h2 := p6s_indep_diag hv 5
    rwa [show 5 + 2 = 7 from rfl, v7] at h2
  have hI : 0 < ‖v 5‖ ^ 2 * ‖v 1‖ ^ 2 - ⟪v 5, v 1⟫ ^ 2 := by
    have hcs := real_inner_mul_inner_self_le (v 5) (v 1)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
    exact lt_of_le_of_ne (by nlinarith) (Ne.symm i51)
  -- the corner at `v 0`
  have c0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < det3 (v 5) (v 0) (u s) := by
    have h50 : 0 ≤ det3 (v 5) (v 0) (v 1) := by
      have h := hdet 5 2 le_rfl (by norm_num)
      rwa [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h
    rcases h50.lt_or_eq with h | h
    · exact evp (continuous_det3_3 _ _) h
    · have h' : det3 (v 5) (v (5 + 1)) (v (5 + 2)) = 0 := by
        rw [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7]; exact h.symm
      obtain ⟨α, β, hα, hβ, hab⟩ := hcone h'
      rw [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at hab
      refine hdu (v 5) (v 0) h.symm ?_
      rw [hab, p6s_det_cross1]
      exact mul_pos (mul_pos hα hβ) hI
  -- the obtuse angle at `v 1` when `v 2` is straight
  have hA : det3 (v 1) (v 2) (v 3) = 0 → ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ v 2 = γ • v 1 + δ • v 3 ∧
      ‖v 1‖ ^ 2 * ⟪v 0, v 3⟫ < ⟪v 0, v 1⟫ * ⟪v 1, v 3⟫ := by
    intro h
    have hob : ‖v 1‖ ^ 2 * ⟪v 0, v 2⟫ < ⟪v 1, v 0⟫ * ⟪v 1, v 2⟫ := by
      rcases hc2 with h' | h'
      · exact absurd h (ne_of_gt h')
      · exact h'
    obtain ⟨γ, δ, hγ, hδ, hcd⟩ := hcone (s := 1) h
    have hcd' : v 2 = γ • v 1 + δ • v 3 := hcd
    refine ⟨γ, δ, hγ, hδ, hcd', ?_⟩
    rw [hcd'] at hob
    have e := p6s_obt (v 0) (v 1) (v 3) γ δ
    have h1 : δ * (‖v 1‖ ^ 2 * ⟪v 0, v 3⟫ - ⟪v 0, v 1⟫ * ⟪v 1, v 3⟫) < 0 := by linarith
    by_contra hc
    push Not at hc
    have := mul_nonneg hδ.le (sub_nonneg.2 hc)
    linarith
  -- the corner at `v 2`
  have c2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < det3 (u s) (v 2) (v 3) := by
    have hc2' : 0 ≤ det3 (v 1) (v 2) (v 3) := hdet 1 2 le_rfl (by norm_num)
    rcases hc2'.lt_or_eq with h | h
    · exact evp (continuous_det3_1 _ _) h
    · obtain ⟨γ, δ, hγ, hδ, hcd', hA'⟩ := hA h.symm
      have h0 : det3 (v 2) (v 3) (v 1) = 0 := by rw [det3_cyc]; exact h.symm
      have hpos : 0 < det3 (v 2) (v 3) (cross (v 0) (v 1)) := by
        rw [hcd', p6s_det_cross2]
        exact mul_pos hγ (by linarith)
      filter_upwards [hdu (v 2) (v 3) h0 hpos] with s hs
      rwa [det3_cyc] at hs
  -- the determinants with `v 4` near the pair `v 2, v 3`
  have dA : (∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < det3 (u s) (v 2) (v 4)) ∧
      (∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < det3 (v 3) (v 4) (u s)) := by
    rcases pA with ⟨q1, q2⟩ | ⟨z1, z2⟩
    · exact ⟨evp (continuous_det3_1 (v 2) (v 4)) q1, evp (continuous_det3_3 (v 3) (v 4)) q2⟩
    · obtain ⟨γ, δ, hγ, hδ, hcd', hA'⟩ := hA z1
      obtain ⟨ε, ζ, hε, hζ, hef⟩ := hcone (s := 2) z2
      have hef' : v 3 = ε • v 2 + ζ • v 4 := hef
      have z1' : det3 (v 1) (v 2) (v 3) = 0 := z1
      have e1 : det3 (v 1) (v 2) (v 3) = ζ * det3 (v 1) (v 2) (v 4) := by
        rw [hef']; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have z124 : det3 (v 1) (v 2) (v 4) = 0 := by
        rw [e1] at z1'
        rcases mul_eq_zero.mp z1' with h | h
        · exact absurd h hζ.ne'
        · exact h
      have e2 : det3 (v 2) (v 3) (cross (v 0) (v 1)) = ζ * det3 (v 2) (v 4) (cross (v 0) (v 1)) := by
        rw [hef']; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hpos2 : 0 < det3 (v 2) (v 3) (cross (v 0) (v 1)) := by
        rw [hcd', p6s_det_cross2]
        exact mul_pos hγ (by linarith)
      have hposA : 0 < det3 (v 2) (v 4) (cross (v 0) (v 1)) := by
        rw [e2] at hpos2; exact p6s_pos_of_mul hζ hpos2
      have z241 : det3 (v 2) (v 4) (v 1) = 0 := by rw [det3_cyc]; exact z124
      have e3 : det3 (v 3) (v 4) (v 1) = ε * det3 (v 2) (v 4) (v 1) := by
        rw [hef']; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have z341 : det3 (v 3) (v 4) (v 1) = 0 := by rw [e3, z241, mul_zero]
      have e4 : det3 (v 3) (v 4) (cross (v 0) (v 1)) = ε * det3 (v 2) (v 4) (cross (v 0) (v 1)) := by
        rw [hef']; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hpos3 : 0 < det3 (v 3) (v 4) (cross (v 0) (v 1)) := by rw [e4]; exact mul_pos hε hposA
      refine ⟨?_, hdu (v 3) (v 4) z341 hpos3⟩
      filter_upwards [hdu (v 2) (v 4) z241 hposA] with s hs
      rwa [det3_cyc] at hs
  -- the determinants with `v 4` near the pair `v 5, v 0`
  have dB : (∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < det3 (v 0) (u s) (v 4)) ∧
      (∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < det3 (v 4) (v 5) (u s)) := by
    rcases pB with ⟨q1, q2⟩ | ⟨z4, z5⟩
    · exact ⟨evp (continuous_det3_2 (v 0) (v 4)) q1, evp (continuous_det3_3 (v 4) (v 5)) q2⟩
    · obtain ⟨γ, δ, hγ, hδ, h5⟩ := hcone (s := 4) z4
      rw [show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, v6] at h5
      obtain ⟨α, β, hα, hβ, h0'⟩ := hcone (s := 5) z5
      rw [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h0'
      have e1 : γ * β * det3 (v 4) (v 0) (v 1) = det3 (γ • v 4) (v 0) (β • v 1) := by
        simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
      have g4 : γ • v 4 = v 5 - δ • v 0 := by rw [h5]; abel
      have b1 : β • v 1 = v 0 - α • v 5 := by rw [h0']; abel
      have e2 : det3 (v 5 - δ • v 0) (v 0) (v 0 - α • v 5) = 0 := by
        simp only [det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have z401 : det3 (v 4) (v 0) (v 1) = 0 := by
        have : γ * β * det3 (v 4) (v 0) (v 1) = 0 := by rw [e1, g4, b1, e2]
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h (mul_pos hγ hβ).ne'
        · exact h
      have e3 : γ * det3 (v 4) (v 0) (cross (v 0) (v 1)) = det3 (v 5) (v 0) (cross (v 0) (v 1)) := by
        have : det3 (v 5) (v 0) (cross (v 0) (v 1)) = det3 (γ • v 4 + δ • v 0) (v 0) (cross (v 0) (v 1)) := by
          rw [← h5]
        rw [this]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have e4 : det3 (v 5) (v 0) (cross (v 0) (v 1)) = α * β * (‖v 5‖ ^ 2 * ‖v 1‖ ^ 2 - ⟪v 5, v 1⟫ ^ 2) := by
        conv_lhs => rw [h0']
        exact p6s_det_cross1 (v 5) (v 1) α β
      have hpos4 : 0 < det3 (v 4) (v 0) (cross (v 0) (v 1)) := by
        have : 0 < γ * det3 (v 4) (v 0) (cross (v 0) (v 1)) := by
          rw [e3, e4]; exact mul_pos (mul_pos hα hβ) hI
        exact p6s_pos_of_mul hγ this
      have e5 : det3 (v 4) (v 5) (v 1) = δ * det3 (v 4) (v 0) (v 1) := by
        rw [h5]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have z451 : det3 (v 4) (v 5) (v 1) = 0 := by rw [e5, z401, mul_zero]
      have e6 : det3 (v 4) (v 5) (cross (v 0) (v 1)) = δ * det3 (v 4) (v 0) (cross (v 0) (v 1)) := by
        rw [h5]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hpos5 : 0 < det3 (v 4) (v 5) (cross (v 0) (v 1)) := by rw [e6]; exact mul_pos hδ hpos4
      refine ⟨?_, hdu (v 4) (v 5) z451 hpos5⟩
      filter_upwards [hdu (v 4) (v 0) z401 hpos4] with s hs
      rwa [← det3_cyc] at hs
  -- the other determinants, distances and edges
  have d3 := evp (continuous_det3_1 (v 2) (v 5)) p125
  have d5 := evp (continuous_det3_2 (v 0) (v 2)) hc1
  have d6 := evp (continuous_det3_2 (v 0) (v 3)) p013
  have s3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < dist (u s) (v 3) - 3.01 :=
    evp (f := fun y => dist y (v 3) - 3.01) ((continuous_id.dist continuous_const).sub continuous_const)
      (show 0 < dist (v 1) (v 3) - 3.01 by linarith)
  have s4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < dist (u s) (v 4) - 3.01 :=
    evp (f := fun y => dist y (v 4) - 3.01) ((continuous_id.dist continuous_const).sub continuous_const)
      (show 0 < dist (v 1) (v 4) - 3.01 by linarith)
  have s5 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < dist (v 5) (u s) - 3.01 :=
    evp (f := fun y => dist (v 5) y - 3.01) ((continuous_const.dist continuous_id).sub continuous_const)
      (show 0 < dist (v 5) (v 1) - 3.01 by linarith)
  have s2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < dist (u s) (v 2) - 2 :=
    evp (f := fun y => dist y (v 2) - 2) ((continuous_id.dist continuous_const).sub continuous_const)
      (show 0 < dist (v 1) (v 2) - 2 by linarith)
  obtain ⟨s, hs0, hs2, hd2, hd3, hd5, hd6, hd7, hd10, hd11, hs3, hs4, hs5, hse, hsb⟩ :=
    (c0.and (c2.and (dA.1.and (d3.and (d5.and (d6.and (dB.1.and (dB.2.and (dA.2.and (s3.and (s4.and
      (s5.and (s2.and hub))))))))))))).exists
  have ny : 2 ≤ ‖u s‖ ∧ ‖u s‖ ≤ 2 * h0 := by rw [hun s]; exact hn 1
  have e0 : 2 ≤ dist (v 0) (u s) ∧ dist (v 0) (u s) ≤ 2 * h0 := by
    rw [dist_comm, hua s]; rw [dist_comm]; exact E0
  have e2 : 2 ≤ dist (u s) (v 2) ∧ dist (u s) (v 2) ≤ 2 * h0 := ⟨by linarith, by linarith [E1.2]⟩
  have hw := p6s_prep_mem hv ny e0 e2 (by linarith) (by linarith) (by linarith) hs2.le hd2.le hd3.le hd5.le hd6.le
    hd7.le hs0.le hd10.le hd11.le
  refine ⟨prep 6 v (u s), hw, ?_⟩
  rw [p6s_tau_prep hv hw]
  have hdy : det3 (u s) (v 0) (v 2) ≠ 0 := by
    have e : det3 (u s) (v 0) (v 2) = -det3 (v 0) (u s) (v 2) := by simp only [det3]; ring
    rw [e]; linarith
  have hdx : det3 (v 1) (v 0) (v 2) ≠ 0 := by
    have e : det3 (v 1) (v 0) (v 2) = -det3 (v 0) (v 1) (v 2) := by simp only [det3]; ring
    rw [e]; linarith
  rw [← w6G_eq hdy, ← w6G_eq hdx]
  have hlt := p6s_tri_lt h087 (hn 0) (hn 2) (hn 1) (hun s) (hua s) hsb (by linarith) E1.2
    ⟨by rw [dist_comm]; exact E0.1, by rw [dist_comm]; linarith [E0.2]⟩
    (by have := hd 0 2 le_rfl (by norm_num); linarith) hd5.ne' hc1.ne'
  linarith

end Kepler

#print axioms Kepler.p6s_move1g
