import Kepler.Analytic.Marchal.Power

/-!
# The 3- and 4-cells overlap in null sets: the cases

* `same_apex`: two 3-cells with the same apex `ξ` and different triangles overlap in a null set (the points of `V`
  on the sphere `|x - ξ| = √2` are pairwise at angle `≥ π/2` from `ξ`; a positive dependence argument);
* `tet_cells_aedisjoint`: two different 3- or 4-cells overlap in a null set.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

/-! ## Positive dependences of pairwise non-acute vectors -/

/-- If `Σ κ_p e_p = 0` for pairwise non-acute vectors `e_p`, then the positive part already sums to `0`. -/
theorem pos_part_sum_zero {P : Finset R3} {e : R3 → R3} {κ : R3 → ℝ}
    (he : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ⟪e p, e p'⟫ ≤ 0) (hsum : ∑ p ∈ P, κ p • e p = 0) :
    ∑ p ∈ P, max (κ p) 0 • e p = 0 := by
  have hsplit : ∀ p, κ p = max (κ p) 0 - max (-κ p) 0 := by
    intro p
    rcases le_total 0 (κ p) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hZ2 : ∑ p ∈ P, max (κ p) 0 • e p = ∑ p ∈ P, max (-κ p) 0 • e p := by
    have : ∑ p ∈ P, κ p • e p = ∑ p ∈ P, max (κ p) 0 • e p - ∑ p ∈ P, max (-κ p) 0 • e p := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← sub_smul, ← hsplit]
    rw [hsum] at this
    exact (sub_eq_zero.mp this.symm)
  have hnn : ⟪∑ p ∈ P, max (κ p) 0 • e p, ∑ p ∈ P, max (κ p) 0 • e p⟫ ≤ 0 := by
    calc ⟪∑ p ∈ P, max (κ p) 0 • e p, ∑ p ∈ P, max (κ p) 0 • e p⟫
        = ⟪∑ p ∈ P, max (κ p) 0 • e p, ∑ p ∈ P, max (-κ p) 0 • e p⟫ := by rw [← hZ2]
      _ ≤ 0 := by
        rw [sum_inner]
        refine Finset.sum_nonpos fun p hp => ?_
        rw [inner_sum]
        refine Finset.sum_nonpos fun p' hp' => ?_
        rw [real_inner_smul_left, real_inner_smul_right]
        by_cases hpp : p = p'
        · subst hpp
          rcases le_total 0 (κ p) with h | h
          · rw [max_eq_right (by linarith : -κ p ≤ 0)]; simp
          · rw [max_eq_right h]; simp
        · have h1 : 0 ≤ max (κ p) 0 := le_max_right _ _
          have h2 : 0 ≤ max (-κ p') 0 := le_max_right _ _
          have h3 := he p hp p' hp' hpp
          have : 0 ≤ max (κ p) 0 * max (-κ p') 0 := mul_nonneg h1 h2
          nlinarith
  rw [real_inner_self_eq_norm_sq] at hnn
  have : ‖∑ p ∈ P, max (κ p) 0 • e p‖ = 0 := by nlinarith [norm_nonneg (∑ p ∈ P, max (κ p) 0 • e p)]
  exact norm_eq_zero.mp this

/-- Three independent vectors with a nonnegative dependence: the coefficients vanish. -/
theorem coeffs_zero_of_indep {A B C : R3} (hD : det3 A B C ≠ 0) {a b c : ℝ} (h : a • A + b • B + c • C = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 := det3_lin1 A B C a b c
  have h2 := det3_lin2 A B C a b c
  have h3 := det3_lin3 A B C a b c
  have z1 : det3 0 B C = 0 := by simp [det3]
  have z2 : det3 A 0 C = 0 := by simp [det3]
  have z3 : det3 A B 0 = 0 := by simp [det3]
  rw [h, z1] at h1
  rw [h, z2] at h2
  rw [h, z3] at h3
  refine ⟨?_, ?_, ?_⟩
  · rcases mul_eq_zero.mp h1.symm with h' | h'
    · exact h'
    · exact absurd h' hD
  · rcases mul_eq_zero.mp h2.symm with h' | h'
    · exact h'
    · exact absurd h' hD
  · rcases mul_eq_zero.mp h3.symm with h' | h'
    · exact h'
    · exact absurd h' hD

/-! ## The same apex -/

theorem det3_apex_base (u v w ξ : R3) :
    det3 (u - ξ) (v - ξ) (w - ξ) = -det3 (v - u) (w - u) (ξ - u) := by
  simp only [det3, PiLp.sub_apply]
  ring

/-- The coefficient function of a point of `tetra u v w ξ` (as a combination of `u - ξ, v - ξ, w - ξ`). -/
noncomputable def coefFun (u v w : R3) (l0 l1 l2 : ℝ) (p : R3) : ℝ := by
  classical
  exact (if p = u then l0 else 0) + (if p = v then l1 else 0) + (if p = w then l2 else 0)

theorem coefFun_sum {u v w ξ : R3} {l0 l1 l2 : ℝ} {P : Finset R3} (hu : u ∈ P) (hv : v ∈ P) (hw : w ∈ P) :
    ∑ p ∈ P, coefFun u v w l0 l1 l2 p • (p - ξ) = l0 • (u - ξ) + l1 • (v - ξ) + l2 • (w - ξ) := by
  classical
  simp only [coefFun, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', hu, hv, hw,
    if_true]

theorem coefFun_nonneg {u v w : R3} {l0 l1 l2 : ℝ} (h0 : 0 ≤ l0) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (p : R3) :
    0 ≤ coefFun u v w l0 l1 l2 p := by
  classical
  unfold coefFun
  split_ifs <;> linarith

theorem coefFun_eq_zero {u v w : R3} {l0 l1 l2 : ℝ} {p : R3} (hu : p ≠ u) (hv : p ≠ v) (hw : p ≠ w) :
    coefFun u v w l0 l1 l2 p = 0 := by
  classical
  simp [coefFun, hu, hv, hw]

theorem coefFun_u {u v w : R3} {l0 l1 l2 : ℝ} (huv : u ≠ v) (huw : u ≠ w) : coefFun u v w l0 l1 l2 u = l0 := by
  classical
  simp [coefFun, huv, huw]

theorem coefFun_v {u v w : R3} {l0 l1 l2 : ℝ} (huv : u ≠ v) (hvw : v ≠ w) : coefFun u v w l0 l1 l2 v = l1 := by
  classical
  simp [coefFun, huv.symm, hvw]

theorem coefFun_w {u v w : R3} {l0 l1 l2 : ℝ} (huw : u ≠ w) (hvw : v ≠ w) : coefFun u v w l0 l1 l2 w = l2 := by
  classical
  simp [coefFun, huw.symm, hvw.symm]

/-- The positive part of `κ = f - g` is supported on `{u, v, w}` and vanishes there by independence. -/
theorem pos_part_vanish {u v w ξ : R3} {P : Finset R3} (hu : u ∈ P) (hv : v ∈ P) (hw : w ∈ P)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hD : det3 (u - ξ) (v - ξ) (w - ξ) ≠ 0) {κ : R3 → ℝ}
    (hsupp : ∀ p, p ≠ u → p ≠ v → p ≠ w → κ p ≤ 0) (h : ∑ p ∈ P, max (κ p) 0 • (p - ξ) = 0) :
    κ u ≤ 0 ∧ κ v ≤ 0 ∧ κ w ≤ 0 := by
  classical
  have hsub : ({u, v, w} : Finset R3) ⊆ P := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have e : ∑ p ∈ P, max (κ p) 0 • (p - ξ) = ∑ p ∈ ({u, v, w} : Finset R3), max (κ p) 0 • (p - ξ) := by
    symm
    apply Finset.sum_subset hsub
    intro p _ hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    rw [max_eq_right (hsupp p hp.1 hp.2.1 hp.2.2), zero_smul]
  rw [e, Finset.sum_insert (by simp [huv, huw]), Finset.sum_insert (by simp [hvw]), Finset.sum_singleton,
    ← add_assoc] at h
  obtain ⟨a, b, c⟩ := coeffs_zero_of_indep hD h
  exact ⟨max_eq_right_iff.mp a, max_eq_right_iff.mp b, max_eq_right_iff.mp c⟩

/-- **Two 3-cells with the same apex and different triangles overlap in a null set.** -/
theorem same_apex {V : Set R3} (hV : IsPacking V) {u v w u' v' w' ξ : R3} (h : IsApex V u v w ξ)
    (h' : IsApex V u' v' w' ξ) (hne : tetra u v w ξ ≠ tetra u' v' w' ξ) :
    volume (tetra u v w ξ ∩ tetra u' v' w' ξ) = 0 := by
  classical
  obtain ⟨hu, hv, hw, du, dv, dw, hD, -⟩ := h
  obtain ⟨hu', hv', hw', du', dv', dw', hD', -⟩ := h'
  -- distinctness of the vertices
  have huv : u ≠ v := by rintro rfl; apply hD; simp only [det3, PiLp.sub_apply]; ring
  have huw : u ≠ w := by rintro rfl; apply hD; simp only [det3, PiLp.sub_apply]; ring
  have hvw : v ≠ w := by rintro rfl; apply hD; simp only [det3, PiLp.sub_apply]; ring
  have huv' : u' ≠ v' := by rintro rfl; apply hD'; simp only [det3, PiLp.sub_apply]; ring
  have huw' : u' ≠ w' := by rintro rfl; apply hD'; simp only [det3, PiLp.sub_apply]; ring
  have hvw' : v' ≠ w' := by rintro rfl; apply hD'; simp only [det3, PiLp.sub_apply]; ring
  have hI : det3 (u - ξ) (v - ξ) (w - ξ) ≠ 0 := by rw [det3_apex_base]; exact neg_ne_zero.mpr hD
  have hI' : det3 (u' - ξ) (v' - ξ) (w' - ξ) ≠ 0 := by rw [det3_apex_base]; exact neg_ne_zero.mpr hD'
  -- the points of `V` at distance `√2` from `ξ` are pairwise non-acute from `ξ`
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have nonac : ∀ p q : R3, p ∈ V → q ∈ V → dist p ξ = Real.sqrt 2 → dist q ξ = Real.sqrt 2 → p ≠ q →
      ⟪p - ξ, q - ξ⟫ ≤ 0 := by
    intro p q hp hq dp dq hpq
    have h2 := hV p hp q hq hpq
    rw [inner_eq_half, show p - ξ - (q - ξ) = p - q by abel, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
      dp, dq, hs]
    nlinarith
  set P : Finset R3 := {u, v, w, u', v', w'} with hP
  have memP : ∀ p ∈ P, p ∈ V ∧ dist p ξ = Real.sqrt 2 := by
    intro p hp
    simp only [hP, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hu, by rw [dist_comm]; exact du⟩
    · exact ⟨hv, by rw [dist_comm]; exact dv⟩
    · exact ⟨hw, by rw [dist_comm]; exact dw⟩
    · exact ⟨hu', by rw [dist_comm]; exact du'⟩
    · exact ⟨hv', by rw [dist_comm]; exact dv'⟩
    · exact ⟨hw', by rw [dist_comm]; exact dw'⟩
  have heP : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ⟪p - ξ, p' - ξ⟫ ≤ 0 := fun p hp p' hp' hpp =>
    nonac p p' (memP p hp).1 (memP p' hp').1 (memP p hp).2 (memP p' hp').2 hpp
  have uP : u ∈ P := by simp [hP]
  have vP : v ∈ P := by simp [hP]
  have wP : w ∈ P := by simp [hP]
  have uP' : u' ∈ P := by simp [hP]
  have vP' : v' ∈ P := by simp [hP]
  have wP' : w' ∈ P := by simp [hP]
  -- the key claim: positive coefficients in both cells force equal vertex sets
  have key : ∀ l0 l1 l2 m0 m1 m2 : ℝ, 0 < l0 → 0 < l1 → 0 < l2 → 0 < m0 → 0 < m1 → 0 < m2 →
      l0 • (u - ξ) + l1 • (v - ξ) + l2 • (w - ξ) = m0 • (u' - ξ) + m1 • (v' - ξ) + m2 • (w' - ξ) →
      tetra u v w ξ = tetra u' v' w' ξ := by
    intro l0 l1 l2 m0 m1 m2 hl0 hl1 hl2 hm0 hm1 hm2 heq
    set f := coefFun u v w l0 l1 l2
    set g := coefFun u' v' w' m0 m1 m2
    have hsum : ∑ p ∈ P, (f p - g p) • (p - ξ) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [coefFun_sum uP vP wP, coefFun_sum uP' vP' wP', heq, sub_self]
    have hsum' : ∑ p ∈ P, (g p - f p) • (p - ξ) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib] at hsum ⊢
      rw [← neg_sub, hsum, neg_zero]
    have A := pos_part_vanish uP vP wP huv huw hvw hI (κ := fun p => f p - g p)
      (fun p h1 h2 h3 => by
        simp only [f, coefFun_eq_zero h1 h2 h3, zero_sub]
        linarith [coefFun_nonneg hm0.le hm1.le hm2.le (u := u') (v := v') (w := w') p])
      (pos_part_sum_zero heP hsum)
    have B := pos_part_vanish uP' vP' wP' huv' huw' hvw' hI' (κ := fun p => g p - f p)
      (fun p h1 h2 h3 => by
        simp only [g, coefFun_eq_zero h1 h2 h3, zero_sub]
        linarith [coefFun_nonneg hl0.le hl1.le hl2.le (u := u) (v := v) (w := w) p])
      (pos_part_sum_zero heP hsum')
    -- each vertex of one triangle is a vertex of the other
    have inT' : ∀ p, 0 < g p → p = u' ∨ p = v' ∨ p = w' := by
      intro p hp
      by_contra hc
      push Not at hc
      have : g p = 0 := coefFun_eq_zero hc.1 hc.2.1 hc.2.2
      rw [this] at hp
      exact lt_irrefl _ hp
    have inT : ∀ p, 0 < f p → p = u ∨ p = v ∨ p = w := by
      intro p hp
      by_contra hc
      push Not at hc
      have : f p = 0 := coefFun_eq_zero hc.1 hc.2.1 hc.2.2
      rw [this] at hp
      exact lt_irrefl _ hp
    have fu : f u = l0 := coefFun_u huv huw
    have fv : f v = l1 := coefFun_v huv hvw
    have fw : f w = l2 := coefFun_w huw hvw
    have gu : g u' = m0 := coefFun_u huv' huw'
    have gv : g v' = m1 := coefFun_v huv' hvw'
    have gw : g w' = m2 := coefFun_w huw' hvw'
    have su := inT' u (by linarith)
    have sv := inT' v (by linarith)
    have sw := inT' w (by linarith)
    have su' := inT u' (by linarith)
    have sv' := inT v' (by linarith)
    have sw' := inT w' (by linarith)
    have mem' : ∀ p, (p = u' ∨ p = v' ∨ p = w') → p ∈ tetra u' v' w' ξ := by
      rintro p (rfl | rfl | rfl)
      · exact mem_tetra_a _ _ _ _
      · exact mem_tetra_b _ _ _ _
      · exact mem_tetra_c _ _ _ _
    have mem : ∀ p, (p = u ∨ p = v ∨ p = w) → p ∈ tetra u v w ξ := by
      rintro p (rfl | rfl | rfl)
      · exact mem_tetra_a _ _ _ _
      · exact mem_tetra_b _ _ _ _
      · exact mem_tetra_c _ _ _ _
    apply Set.Subset.antisymm
    · exact tetra_subset (convex_tetra _ _ _ _) (mem' u su) (mem' v sv) (mem' w sw) (mem_tetra_d _ _ _ _)
    · exact tetra_subset (convex_tetra _ _ _ _) (mem u' su') (mem v' sv') (mem w' sw') (mem_tetra_d _ _ _ _)
  -- the intersection lies in the face planes
  have pl : ∀ p1 p2 p3 p4 : R3, det3 (p2 - p1) (p3 - p1) (p4 - p1) ≠ 0 →
      cross (p2 - p1) (p3 - p1) ≠ 0 := by
    intro p1 p2 p3 p4 hd hc
    apply hd
    rw [det3_eq_inner_cross, hc, inner_zero_right]
  set F : Set R3 := {x | ⟪x - u, cross (v - u) (w - u)⟫ = 0} ∪ {x | ⟪x - v, cross (w - v) (ξ - v)⟫ = 0} ∪
    {x | ⟪x - u, cross (w - u) (ξ - u)⟫ = 0} ∪ {x | ⟪x - u, cross (v - u) (ξ - u)⟫ = 0} ∪
    ({x | ⟪x - u', cross (v' - u') (w' - u')⟫ = 0} ∪ {x | ⟪x - v', cross (w' - v') (ξ - v')⟫ = 0} ∪
    {x | ⟪x - u', cross (w' - u') (ξ - u')⟫ = 0} ∪ {x | ⟪x - u', cross (v' - u') (ξ - u')⟫ = 0}) with hF
  have d1 : det3 (w - v) (ξ - v) (u - v) ≠ 0 := by
    intro h0; apply hD; simp only [det3, PiLp.sub_apply] at h0 ⊢; linarith
  have d2 : det3 (w - u) (ξ - u) (v - u) ≠ 0 := by
    intro h0; apply hD; simp only [det3, PiLp.sub_apply] at h0 ⊢; linarith
  have d3 : det3 (v - u) (ξ - u) (w - u) ≠ 0 := by
    intro h0; apply hD; simp only [det3, PiLp.sub_apply] at h0 ⊢; linarith
  have d1' : det3 (w' - v') (ξ - v') (u' - v') ≠ 0 := by
    intro h0; apply hD'; simp only [det3, PiLp.sub_apply] at h0 ⊢; linarith
  have d2' : det3 (w' - u') (ξ - u') (v' - u') ≠ 0 := by
    intro h0; apply hD'; simp only [det3, PiLp.sub_apply] at h0 ⊢; linarith
  have d3' : det3 (v' - u') (ξ - u') (w' - u') ≠ 0 := by
    intro h0; apply hD'; simp only [det3, PiLp.sub_apply] at h0 ⊢; linarith
  have hF0 : volume F = 0 := by
    simp only [hF, measure_union_null_iff]
    refine ⟨⟨⟨⟨volume_plane3 (pl _ _ _ _ hD), volume_plane3 (pl _ _ _ _ d1)⟩, volume_plane3 (pl _ _ _ _ d2)⟩,
      volume_plane3 (pl _ _ _ _ d3)⟩, ⟨⟨⟨volume_plane3 (pl _ _ _ _ hD'), volume_plane3 (pl _ _ _ _ d1')⟩,
      volume_plane3 (pl _ _ _ _ d2')⟩, volume_plane3 (pl _ _ _ _ d3')⟩⟩
  refine measure_mono_null (fun x hx => ?_) hF0
  obtain ⟨⟨l0, l1, l2, l3, h0, h1, h2, h3, hs1, rfl⟩, hx2⟩ := hx
  obtain ⟨m0, m1, m2, m3, k0, k1, k2, k3, ks, hxm⟩ := hx2
  have ex : l0 • u + l1 • v + l2 • w + l3 • ξ - ξ = l0 • (u - ξ) + l1 • (v - ξ) + l2 • (w - ξ) := by
    rw [show l3 = 1 - l0 - l1 - l2 by linarith]
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have ex' : m0 • u' + m1 • v' + m2 • w' + m3 • ξ - ξ = m0 • (u' - ξ) + m1 • (v' - ξ) + m2 • (w' - ξ) := by
    rw [show m3 = 1 - m0 - m1 - m2 by linarith]
    simp only [sub_smul, one_smul, smul_sub]
    abel
  -- a zero coefficient puts the point on a face plane
  have face : ∀ (a b c d : R3) (k0 k1 k2 k3 : ℝ), k0 + k1 + k2 + k3 = 1 →
      (k3 = 0 → ⟪k0 • a + k1 • b + k2 • c + k3 • d - a, cross (b - a) (c - a)⟫ = 0) ∧
      (k0 = 0 → ⟪k0 • a + k1 • b + k2 • c + k3 • d - b, cross (c - b) (d - b)⟫ = 0) ∧
      (k1 = 0 → ⟪k0 • a + k1 • b + k2 • c + k3 • d - a, cross (c - a) (d - a)⟫ = 0) ∧
      (k2 = 0 → ⟪k0 • a + k1 • b + k2 • c + k3 • d - a, cross (b - a) (d - a)⟫ = 0) := by
    intro a b c d k0 k1 k2 k3 hk
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have e : k0 • a + k1 • b + k2 • c + k3 • d - a = k1 • (b - a) + k2 • (c - a) := by
        rw [show k0 = 1 - k1 - k2 - k3 by linarith, h]
        simp only [sub_smul, one_smul, smul_sub, zero_smul]; abel
      rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_cross_left,
        inner_cross_right]; ring
    · have e : k0 • a + k1 • b + k2 • c + k3 • d - b = k2 • (c - b) + k3 • (d - b) := by
        rw [show k1 = 1 - k0 - k2 - k3 by linarith, h]
        simp only [sub_smul, one_smul, smul_sub, zero_smul]; abel
      rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_cross_left,
        inner_cross_right]; ring
    · have e : k0 • a + k1 • b + k2 • c + k3 • d - a = k2 • (c - a) + k3 • (d - a) := by
        rw [show k0 = 1 - k1 - k2 - k3 by linarith, h]
        simp only [sub_smul, one_smul, smul_sub, zero_smul]; abel
      rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_cross_left,
        inner_cross_right]; ring
    · have e : k0 • a + k1 • b + k2 • c + k3 • d - a = k1 • (b - a) + k3 • (d - a) := by
        rw [show k0 = 1 - k1 - k2 - k3 by linarith, h]
        simp only [sub_smul, one_smul, smul_sub, zero_smul]; abel
      rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_cross_left,
        inner_cross_right]; ring
  obtain ⟨f3, f0, f1, f2⟩ := face u v w ξ l0 l1 l2 l3 hs1
  obtain ⟨g3, g0, g1, g2⟩ := face u' v' w' ξ m0 m1 m2 m3 ks
  rw [← hxm] at g3 g0 g1 g2
  by_contra hxF
  simp only [hF, Set.mem_union, Set.mem_setOf_eq, not_or] at hxF
  obtain ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, ⟨⟨⟨n5, n6⟩, n7⟩, n8⟩⟩ := hxF
  have pl0 : 0 < l0 := lt_of_le_of_ne h0 (fun e => n2 (f0 e.symm))
  have pl1 : 0 < l1 := lt_of_le_of_ne h1 (fun e => n3 (f1 e.symm))
  have pl2 : 0 < l2 := lt_of_le_of_ne h2 (fun e => n4 (f2 e.symm))
  have pm0 : 0 < m0 := lt_of_le_of_ne k0 (fun e => n6 (g0 e.symm))
  have pm1 : 0 < m1 := lt_of_le_of_ne k1 (fun e => n7 (g1 e.symm))
  have pm2 : 0 < m2 := lt_of_le_of_ne k2 (fun e => n8 (g2 e.symm))
  exact hne (key l0 l1 l2 m0 m1 m2 pl0 pl1 pl2 pm0 pm1 pm2 (by rw [← ex, ← ex', hxm]))

end Kepler.Marchal
