import Kepler.Analytic.Local.P6StrLat

/-!
# Straight vertices of hexagons (Section 7): Lemma `lateral motions` (1) at a weakly convex vertex

**`p6s_move1`**: for a configuration `v` of the closed hexagon system, turning `v 1` about `ℝ v 0` (`|v 1|` and
`|v 1 - v 0|` fixed) decreases `|v 1 - v 2|` and `τ` (entry `4828966562`), provided

* `v 1` is not straight and the six determinants of `v` containing `v 1`, other than the corners at `v 0`, `v 1`,
  `v 2`, are positive;
* the diagonals at `v 1` exceed `3.01` and `|v 1 - v 2| > 2`;
* the corner at `v 2` is positive, or the angle at `v 1` is obtuse (`|v 1|² ⟨v 0, v 2⟩ < ⟨v 1, v 0⟩ ⟨v 1, v 2⟩`):
  then a straight `v 2` becomes convex (`det(v 2, v 3, v 0 × v 1) = γ (⟨v 0, v 1⟩⟨v 1, v 3⟩ - |v 1|²⟨v 0, v 3⟩) > 0`).

A straight `v 0 = α v 5 + β v 1` becomes convex automatically (`det(v 5, v 0, v 0 × v 1) = αβ |v 5 × v 1|² > 0`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- `det(a, α a + β b, (α a + β b) × b) = αβ (|a|²|b|² - ⟨a, b⟩²)`. -/
theorem p6s_det_cross1 (a b : R3) (α β : ℝ) :
    det3 a (α • a + β • b) (cross (α • a + β • b) b) = α * β * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) := by
  rw [norm_sq_eq, norm_sq_eq, inner_eq]
  simp only [det3, cross_apply0, cross_apply1, cross_apply2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `det(γ b + δ c, c, a × b) = γ (⟨a, b⟩⟨b, c⟩ - |b|²⟨a, c⟩)`. -/
theorem p6s_det_cross2 (a b c : R3) (γ δ : ℝ) :
    det3 (γ • b + δ • c) c (cross a b) = γ * (⟪a, b⟫ * ⟪b, c⟫ - ‖b‖ ^ 2 * ⟪a, c⟫) := by
  rw [norm_sq_eq, inner_eq, inner_eq, inner_eq]
  simp only [det3, cross_apply0, cross_apply1, cross_apply2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The obtuse angle condition at `b` for `γ b + δ c`. -/
theorem p6s_obt (a b c : R3) (γ δ : ℝ) :
    ‖b‖ ^ 2 * ⟪a, γ • b + δ • c⟫ - ⟪b, a⟫ * ⟪b, γ • b + δ • c⟫ = δ * (‖b‖ ^ 2 * ⟪a, c⟫ - ⟪a, b⟫ * ⟪b, c⟫) := by
  simp only [norm_sq_eq, inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
/-- **Lateral motion of `v 1` about `ℝ v 0`** in the closed hexagon system. -/
theorem p6s_move1 (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hc1 : 0 < det3 (v 0) (v 1) (v 2))
    (p124 : 0 < det3 (v 1) (v 2) (v 4)) (p125 : 0 < det3 (v 1) (v 2) (v 5)) (p013 : 0 < det3 (v 0) (v 1) (v 3))
    (p014 : 0 < det3 (v 0) (v 1) (v 4)) (p451 : 0 < det3 (v 4) (v 5) (v 1)) (p341 : 0 < det3 (v 3) (v 4) (v 1))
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
      have i51 : Indep2 (v 5) (v 1) := by
        have h2 := p6s_indep_diag hv 5
        rwa [show 5 + 2 = 7 from rfl, v7] at h2
      have hI : 0 < ‖v 5‖ ^ 2 * ‖v 1‖ ^ 2 - ⟪v 5, v 1⟫ ^ 2 := by
        have hcs := real_inner_mul_inner_self_le (v 5) (v 1)
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
        exact lt_of_le_of_ne (by nlinarith) (Ne.symm i51)
      refine hdu (v 5) (v 0) h.symm ?_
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
  have d2 := evp (continuous_det3_1 (v 2) (v 4)) p124
  have d3 := evp (continuous_det3_1 (v 2) (v 5)) p125
  have d5 := evp (continuous_det3_2 (v 0) (v 2)) hc1
  have d6 := evp (continuous_det3_2 (v 0) (v 3)) p013
  have d7 := evp (continuous_det3_2 (v 0) (v 4)) p014
  have d10 := evp (continuous_det3_3 (v 4) (v 5)) p451
  have d11 := evp (continuous_det3_3 (v 3) (v 4)) p341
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
    (c0.and (c2.and (d2.and (d3.and (d5.and (d6.and (d7.and (d10.and (d11.and (s3.and (s4.and
      (s5.and (s2.and hub))))))))))))).exists
  have ny : 2 ≤ ‖u s‖ ∧ ‖u s‖ ≤ 2 * h0 := by rw [hun s]; exact hn 1
  have e0 : 2 ≤ dist (v 0) (u s) ∧ dist (v 0) (u s) ≤ 2 * h0 := by rw [dist_comm, hua s]; rw [dist_comm]; exact E0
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

#print axioms Kepler.p6s_move1
