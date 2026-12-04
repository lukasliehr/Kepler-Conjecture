import Kepler.Analytic.Final.S9HardZ

/-!
# Section 9: the two super-flat triangles of the rows `yapexSupFlat`, `crossdiag`

The rows `yapexSupFlat` and `crossdiag` are formed for two super-flat triangles `P₁ = (A, B, C)`, `P₂ = (A', C, B)`
of a branch (apex first) with the common cut edge `BC`. In a realized branch they are the two halves of one
quadrilateral `F = (C, A, B, D)` of (Qb), i.e. `A' = D`: `P₁` is a half of a quadrilateral `F` of (Qb) with the
corner `A → B → D` at `B` and `P₂` a half of a quadrilateral `F'` with the corner `D' → B → A'`; both corners contain
the direction of `C` (the diagonal) and neither contains an edge at `B` strictly inside, so they coincide
(`s9_corner_unique`). Hence (`pair_geo`) `|B - C| ≤ |A - A'|` (the condition of (Qb)), and the angles of `P₁` and
`P₂` at `B` add up to the dihedral angle of the simplex `{0, B, A', A}`.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-- **Two corners at a node `B` that contain the same direction `C`** and no edge at `B` strictly inside coincide:
the corner `A → B → D` (from `D` to `A`) of one face and the corner `D' → B → A'` of another face. -/
theorem s9_corner_unique {G : GGraph} (hG : G.Pre) {B D A C A' D' : R3}
    (hBD : G.E B D) (hBA' : G.E B A')
    (hFD : 0 < det3 B D A) (hF1 : 0 < det3 B D C) (hF2 : 0 < det3 B C A)
    (hF'D : 0 < det3 B A' D') (hF'1 : 0 < det3 B A' C) (hF'2 : 0 < det3 B C D')
    (eF : ¬ (0 < det3 B D A' ∧ 0 < det3 B A' A)) (eF' : ¬ (0 < det3 B A' D ∧ 0 < det3 B D D')) : A' = D := by
  have iD : Indep2 B D := hG.edge_indep _ _ hBD
  have iA' : Indep2 B A' := hG.edge_indep _ _ hBA'
  have iC : Indep2 B C := indep_of_det12 hF2.ne'
  have iA : Indep2 B A := indep_of_det12 (show det3 B A D ≠ 0 by rw [det3_swap23]; exact neg_ne_zero.mpr hFD.ne')
  have iD' : Indep2 B D' :=
    indep_of_det12 (show det3 B D' A' ≠ 0 by rw [det3_swap23]; exact neg_ne_zero.mpr hF'D.ne')
  by_contra hne
  have hφ : azim B D A' ≠ 0 := azim_ne_zero hG hBD hBA' (Ne.symm hne)
  obtain ⟨hφ0, hφ2⟩ := azim_mem B D A'
  have hφpos : 0 < azim B D A' := lt_of_le_of_ne hφ0 (Ne.symm hφ)
  have h1 : azim B D A ≤ azim B D A' := by
    by_contra hlt
    exact eF ((sector_iff iD iA iA' hFD).1 ⟨hφpos, not_le.mp hlt⟩)
  obtain ⟨c1, c2⟩ := (sector_iff iD iA iC hFD).2 ⟨hF1, hF2⟩
  obtain ⟨d1, d2⟩ := (sector_iff iA' iD' iC hF'D).2 ⟨hF'1, hF'2⟩
  have hc0 := (azim_mem B A' C).1
  rcases azim_add iD iA' iC with e | e
  · linarith
  · have hsw := azim_swap iD iA' hφ
    exact eF' ((sector_iff iA' iD' iD hF'D).1 ⟨by linarith, by linarith⟩)

/-! ## The super-flat pieces -/

theorem quad1_kind (k : FKind) (G : List ℕ) : ∀ Q ∈ quad1 k G, Q.kind = k := by
  intro Q hQ
  unfold quad1 at hQ
  split at hQ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl <;> rfl
  · simp at hQ

theorem pent1_kind (G : List ℕ) : ∀ Q ∈ pent1 G, Q.kind ≠ .sf := by
  intro Q hQ
  unfold pent1 at hQ
  split at hQ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl <;> simp [piece]
  · simp at hQ

theorem pent2_kind (G : List ℕ) : ∀ Q ∈ pent2 G, Q.kind ≠ .sf := by
  intro Q hQ
  unfold pent2 at hQ
  split at hQ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl <;> simp [piece]
  · simp at hQ

theorem hex1_kind (G : List ℕ) : ∀ Q ∈ hex1 G, Q.kind ≠ .sf := by
  intro Q hQ
  unfold hex1 at hQ
  split at hQ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl <;> simp [piece]
  · simp at hQ

/-- **A super-flat piece of a realized branch** is the half `(F(m+1), F(m+2), F(m))` of a quadrilateral `F` of `a`
cut along the diagonal `F(m) F(m+2)` of (Qb). -/
theorem sf_parent {br : Branch} (h : RB σ a n br) {P : Face} (hP : P ∈ br.faces) (hk : P.kind = .sf) :
    ∃ F ∈ a, F.length = 4 ∧ ∃ m : ℕ, P.nodes = [fnode F (m + 1), fnode F (m + 2), fnode F m] ∧
      √8 ≤ D σ F m (m + 2) ∧ D σ F m (m + 2) ≤ 3 ∧ D σ F m (m + 2) ≤ D σ F (m + 1) (m + 3) := by
  obtain ⟨F, hF, ps, hps, hm⟩ := h.cut.mem (mem_map_unflag hP)
  have hk' : (unflag P).kind = .sf := hk
  have hn' : (unflag P).nodes = P.nodes := rfl
  refine ⟨F, hF, ?_⟩
  rcases hps with rfl | halt
  · simp only [List.mem_singleton] at hm
    rw [hm] at hk'
    simp [piece] at hk'
  rcases halt with ⟨hl, r, hr, rfl, -⟩ | ⟨hl, r, hr, rfl, c1, c2, c3⟩ | ⟨hl, rfl, -⟩ | ⟨hl, rfl, -⟩ |
    ⟨hl, r, hr, rfl, -⟩ | ⟨hl, r, hr, rfl, -⟩ | ⟨hl, rfl⟩ | ⟨hl, r, hr, rfl, -⟩
  · exact absurd ((quad1_kind .ff _ _ hm).symm.trans hk') (by decide)
  · -- (Qb)
    refine ⟨hl, ?_⟩
    have hrl : r < F.length := by omega
    obtain ⟨g0, g1, g2, g3, hG⟩ := list4 (show (rotl F r).length = 4 by rw [rotl_length F hrl.le]; exact hl)
    have e : ∀ i, fnode F (r + i) = fnode (rotl F r) i := fun i => by rw [fnode_rotl hrl, Nat.add_comm]
    have e0 : fnode F r = g0 := by rw [← Nat.add_zero r, e, hG]; rfl
    have e1 : fnode F (r + 1) = g1 := by rw [e, hG]; rfl
    have e2 : fnode F (r + 2) = g2 := by rw [e, hG]; rfl
    have e3 : fnode F (r + 3) = g3 := by rw [e, hG]; rfl
    have e4 : fnode F (r + 4) = g0 := by rw [show r + 4 = r + F.length by omega, fnode_add_len, e0]
    have e5 : fnode F (r + 5) = g1 := by rw [show r + 5 = (r + 1) + F.length by omega, fnode_add_len, e1]
    have c1' : √8 ≤ dist (σ g0) (σ g2) := by rw [hG] at c1; simpa [D, fnode] using c1
    have c2' : dist (σ g0) (σ g2) ≤ 3 := by rw [hG] at c2; simpa [D, fnode] using c2
    have c3' : dist (σ g0) (σ g2) ≤ dist (σ g1) (σ g3) := by rw [hG] at c3; simpa [D, fnode] using c3
    rw [hG] at hm
    simp only [quad1, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    · refine ⟨r, ?_, ?_⟩
      · rw [← hn', hm, e0, e1, e2]; rfl
      · unfold D; rw [e0, e1, e2, e3]; exact ⟨c1', c2', c3'⟩
    · refine ⟨r + 2, ?_, ?_⟩
      · rw [← hn', hm, show r + 2 + 1 = r + 3 by omega, show r + 2 + 2 = r + 4 by omega, e2, e3, e4]; rfl
      · unfold D
        rw [show r + 2 + 2 = r + 4 by omega, show r + 2 + 1 = r + 3 by omega, show r + 2 + 3 = r + 5 by omega,
          e2, e3, e4, e5, dist_comm (σ g2), dist_comm (σ g3)]
        exact ⟨c1', c2', c3'⟩
  · simp only [List.mem_singleton] at hm
    rw [hm] at hk'
    simp [piece] at hk'
  · simp only [List.mem_singleton] at hm
    rw [hm] at hk'
    simp [piece] at hk'
  · exact absurd hk' (pent1_kind _ _ hm)
  · exact absurd hk' (pent2_kind _ _ hm)
  · simp only [List.mem_singleton] at hm
    rw [hm] at hk'
    simp [piece] at hk'
  · exact absurd hk' (hex1_kind _ _ hm)

/-- **The two super-flat triangles of a pair row** `P₁ = (A, B, C)`, `P₂ = (A', C, B)`: the diagonal `BC` is at
most the other diagonal `AA'`, the corner `A' → B → A` is convex, and the angles of `P₁`, `P₂` at `B` add up to the
dihedral angle of the simplex `{0, B, A', A}`. -/
theorem pair_geo (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br)
    {P1 P2 : Face} (hP1 : P1 ∈ br.faces) (hP2 : P2 ∈ br.faces) (hk1 : P1.kind = .sf) (hk2 : P2.kind = .sf)
    (hc1 : fnode P2.nodes 1 = fnode P1.nodes 2) (hc2 : fnode P2.nodes 2 = fnode P1.nodes 1) :
    dist (σ (fnode P1.nodes 1)) (σ (fnode P1.nodes 2)) ≤ dist (σ (fnode P1.nodes 0)) (σ (fnode P2.nodes 0)) ∧
    0 < det3 (σ (fnode P1.nodes 1)) (σ (fnode P2.nodes 0)) (σ (fnode P1.nodes 0)) ∧
    azim (σ (fnode P1.nodes 1)) (σ (fnode P1.nodes 2)) (σ (fnode P1.nodes 0)) +
      azim (σ (fnode P1.nodes 1)) (σ (fnode P2.nodes 0)) (σ (fnode P1.nodes 2)) =
      dihSX (sx (σ (fnode P1.nodes 1)) (σ (fnode P2.nodes 0)) (σ (fnode P1.nodes 0))) := by
  obtain ⟨F, hF, hl, m, hn1, -, -, c3⟩ := sf_parent h hP1 hk1
  obtain ⟨F', hF', hl', m', hn2, -, -, -⟩ := sf_parent h hP2 hk2
  have hA := hC.adm
  have a0 : fnode P1.nodes 0 = fnode F (m + 1) := by rw [hn1]; rfl
  have a1 : fnode P1.nodes 1 = fnode F (m + 2) := by rw [hn1]; rfl
  have a2 : fnode P1.nodes 2 = fnode F m := by rw [hn1]; rfl
  have b0 : fnode P2.nodes 0 = fnode F' (m' + 1) := by rw [hn2]; rfl
  have b1 : fnode P2.nodes 1 = fnode F' (m' + 2) := by rw [hn2]; rfl
  have b2 : fnode P2.nodes 2 = fnode F' m' := by rw [hn2]; rfl
  rw [b1, a2] at hc1
  rw [b2, a1] at hc2
  rw [a0, a1, a2, b0]
  have hw := RealizesF.walk hR hF
  have hw' := RealizesF.walk hR hF'
  have hcv := (walk_lfan hC hw).1.conv
  have hcv' := (walk_lfan hC hw').1.conv
  rw [hl] at hw hcv
  rw [hl'] at hw' hcv'
  have hper : ∀ t, fnode F (t + 4) = fnode F t := fun t => by rw [← hl]; exact fnode_add_len F t
  have hper' : ∀ t, fnode F' (t + 4) = fnode F' t := fun t => by rw [← hl']; exact fnode_add_len F' t
  -- the corner `A → B → D` of `F`, with `C` inside
  have hFD : 0 < det3 (σ (fnode F (m + 2))) (σ (fnode F (m + 3))) (σ (fnode F (m + 1))) := by
    have := hw.corner_det hA (m + 1)
    rw [show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega] at this
    exact this
  have hF1 : 0 < det3 (σ (fnode F (m + 2))) (σ (fnode F (m + 3))) (σ (fnode F m)) := by
    have := hcv.convex (m + 2) 2 le_rfl (by norm_num)
    rw [show m + 2 + 1 = m + 3 by omega, show m + 2 + 2 = m + 4 by omega] at this
    unfold pp at this
    rw [hper] at this
    exact this
  have hF2 : 0 < det3 (σ (fnode F (m + 2))) (σ (fnode F m)) (σ (fnode F (m + 1))) := by
    have := hcv.convex m 2 le_rfl (by norm_num)
    rw [← det3_cyc]
    exact this
  have eF : ∀ y, (pgraph W).E (σ (fnode F (m + 2))) y →
      ¬ (0 < det3 (σ (fnode F (m + 2))) (σ (fnode F (m + 3))) y ∧
        0 < det3 (σ (fnode F (m + 2))) y (σ (fnode F (m + 1)))) := by
    intro y hy
    exact hw.corner_empty hA (m + 1) hy
  have hBD : (pgraph W).E (σ (fnode F (m + 2))) (σ (fnode F (m + 3))) := hw.edge (m + 2)
  -- the corner `D' → B → A'` of `F'`, with `C` inside
  have hF'D : 0 < det3 (σ (fnode F' m')) (σ (fnode F' (m' + 1))) (σ (fnode F' (m' + 3))) := by
    have := hw'.corner_det hA (m' + 3)
    rw [show m' + 3 + 1 = m' + 4 by omega, show m' + 3 + 2 = (m' + 1) + 4 by omega] at this
    unfold pp at this
    rw [hper', hper'] at this
    exact this
  have hF'1 : 0 < det3 (σ (fnode F' m')) (σ (fnode F' (m' + 1))) (σ (fnode F' (m' + 2))) :=
    hcv'.convex m' 2 le_rfl (by norm_num)
  have hF'2 : 0 < det3 (σ (fnode F' m')) (σ (fnode F' (m' + 2))) (σ (fnode F' (m' + 3))) := by
    have := hcv'.convex (m' + 2) 2 le_rfl (by norm_num)
    rw [show m' + 2 + 1 = m' + 3 by omega, show m' + 2 + 2 = m' + 4 by omega] at this
    unfold pp at this
    rw [hper'] at this
    rw [← det3_cyc]
    exact this
  have eF' : ∀ y, (pgraph W).E (σ (fnode F' m')) y →
      ¬ (0 < det3 (σ (fnode F' m')) (σ (fnode F' (m' + 1))) y ∧
        0 < det3 (σ (fnode F' m')) y (σ (fnode F' (m' + 3)))) := by
    intro y hy
    have h1 : (pgraph W).E (pp σ F' (m' + 3 + 1)) y := by
      show (pgraph W).E (σ (fnode F' (m' + 3 + 1))) y
      rw [show m' + 3 + 1 = m' + 4 by omega, hper']
      exact hy
    have := hw'.corner_empty hA (m' + 3) h1
    rw [show m' + 3 + 1 = m' + 4 by omega, show m' + 3 + 2 = (m' + 1) + 4 by omega] at this
    unfold pp at this
    rw [hper', hper'] at this
    exact this
  have hBA' : (pgraph W).E (σ (fnode F' m')) (σ (fnode F' (m' + 1))) := hw'.edge m'
  rw [hc2] at hF'D hF'1 hF'2 eF' hBA'
  rw [hc1] at hF'1 hF'2
  -- the apex of `P₂` is the fourth node of `F`
  have hAD : σ (fnode F' (m' + 1)) = σ (fnode F (m + 3)) :=
    s9_corner_unique hA.pre hBD hBA' hFD hF1 hF2 hF'D hF'1 hF'2 (eF _ hBA') (eF' _ hBD)
  rw [hAD]
  refine ⟨?_, hFD, ?_⟩
  · have := c3
    unfold D at this
    rw [dist_comm (σ (fnode F (m + 2)))]
    exact this
  · have iD : Indep2 (σ (fnode F (m + 2))) (σ (fnode F (m + 3))) := hA.pre.edge_indep _ _ hBD
    have iC : Indep2 (σ (fnode F (m + 2))) (σ (fnode F m)) := indep_of_det12 hF2.ne'
    have iA : Indep2 (σ (fnode F (m + 2))) (σ (fnode F (m + 1))) :=
      indep_of_det12 (show det3 (σ (fnode F (m + 2))) (σ (fnode F (m + 1))) (σ (fnode F (m + 3))) ≠ 0 by
        rw [det3_swap23]; exact neg_ne_zero.mpr hFD.ne')
    have hd := hcv.corner_eq_dihatn (m + 1)
    rw [show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega] at hd
    unfold pp at hd
    rw [← hd]
    rcases azim_add iD iC iA with e | e
    · linarith
    · have := (azim_pos_lt_pi_iff iD _).2 hF1
      have := (azim_pos_lt_pi_iff iC _).2 hF2
      have := (azim_mem (σ (fnode F (m + 2))) (σ (fnode F (m + 3))) (σ (fnode F (m + 1)))).1
      linarith

end Kepler.S9

#print axioms Kepler.S9.pair_geo
