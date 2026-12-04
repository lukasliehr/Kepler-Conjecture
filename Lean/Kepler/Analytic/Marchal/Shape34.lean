import Kepler.Analytic.Marchal.TetShape

/-!
# Lemma `gamma-formulas` (4), (5): `γ` of 3- and 4-cells

* `verts_*_fs`: the vertex sets of the cells as finite sets;
* `gam_tetra4`: `γ` of the 4-cell `tetra a b c d` is `γ₄` of its edge lengths (numbered as in Section 2, with
  `v₀ v₁ v₂ v₃ = a b c d`);
* `gam_tetra3`: `γ` of the 3-cell `tetra u v w ξ` is `γ₃(|vw|, |uw|, |uv|)` (the simplex `ξ u v w` has the squared
  edges `(2, 2, 2, |vw|², |uw|², |uv|²)`);
* the bounds on the edges and the circumradii.
-/

namespace Kepler.Marchal

open scoped Real RealInnerProductSpace
open MeasureTheory Metric

variable {V : Set R3}

theorem verts_eq_fs {X : Set R3} {s : Finset R3} (hX : V ∩ X = ↑s) : verts V X = s := by
  have hfin : (V ∩ X).Finite := by rw [hX]; exact s.finite_toSet
  apply Finset.coe_injective
  rw [verts_eq hfin, hX]

theorem verts_C1_fs (hV : IsPacking V) {u : R3} (hu : u ∈ V) : verts V (C1 V u) = {u} :=
  verts_eq_fs (by rw [verts_C1 hV hu]; simp)

theorem verts_C2_fs (hV : IsPacking V) {u w : R3} (hu : u ∈ V) (hw : w ∈ V) (huw : u ≠ w) :
    verts V (C2 V u w) = {u, w} :=
  verts_eq_fs (by rw [verts_C2 hV hu hw huw]; simp)

theorem verts_tetra4_fs (hV : IsPacking V) {a b c d : R3} (h : IsSmall4 V a b c d) :
    verts V (tetra a b c d) = {a, b, c, d} :=
  verts_eq_fs (by rw [verts_tetra4 hV h]; simp)

theorem verts_tetra3_fs (hV : IsPacking V) {u v w ξ : R3} (h : IsApex V u v w ξ) :
    verts V (tetra u v w ξ) = {u, v, w} :=
  verts_eq_fs (by rw [verts_tetra3 hV h]; simp)

theorem offDiag_filter (s : Finset R3) : s.offDiag = (s ×ˢ s).filter (fun q => q.1 ≠ q.2) := by
  ext q
  simp [Finset.mem_offDiag, and_assoc]

theorem sum_offDiag3 {a b c : R3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (F : R3 × R3 → ℝ) :
    ∑ q ∈ ({a, b, c} : Finset R3).offDiag, F q =
      F (a, b) + F (a, c) + F (b, a) + F (b, c) + F (c, a) + F (c, b) := by
  rw [offDiag_filter, Finset.sum_filter, Finset.sum_product]
  simp [Finset.sum_insert, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  try ring

theorem sum_offDiag4 {a b c d : R3} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (F : R3 × R3 → ℝ) :
    ∑ q ∈ ({a, b, c, d} : Finset R3).offDiag, F q =
      F (a, b) + F (a, c) + F (a, d) + F (b, a) + F (b, c) + F (b, d) + F (c, a) + F (c, b) + F (c, d) +
        F (d, a) + F (d, b) + F (d, c) := by
  rw [offDiag_filter, Finset.sum_filter, Finset.sum_product]
  simp [Finset.sum_insert, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm,
    hcd.symm]
  try ring

/-! ## 4-cells -/

/-- **`γ` of a 4-cell is `γ₄` of its edge lengths.** -/
theorem gam_tetra4 (hV : IsPacking V) {a b c d : R3} (h : IsSmall4 V a b c d) :
    (cellSystem V hV).gam (tetra a b c d) =
      Cells.gamma4 (dist b a) (dist c a) (dist d a) (dist d c) (dist d b) (dist c b) := by
  have hD := h.2.2.2.2.1
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_det3_ne hD
  unfold CellSystem.gam CellSystem.tsol CellSystem.edgeSum
  simp only [cellSystem_verts, cellSystem_sol, cellSystem_dih]
  rw [verts_tetra4_fs hV h, sum_offDiag4 hab hac had hbc hbd hcd]
  dsimp only
  rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_pair hcd]
  rw [vol_tetra_eq, sol_tetra hD, sol_tetra1 hD, sol_tetra2 hD, sol_tetra3 hD]
  rw [dih_symm _ b a, dih_symm _ c a, dih_symm _ d a, dih_symm _ c b, dih_symm _ d b, dih_symm _ d c]
  rw [dih_tetra01 hD, dih_tetra02 hD, dih_tetra03 hD, dih_tetra23 hD, dih_tetra13 hD, dih_tetra12 hD]
  rw [dist_comm a b, dist_comm a c, dist_comm a d, dist_comm b c, dist_comm b d, dist_comm c d]
  unfold Cells.gamma4
  ring

theorem small4_edge_lt (hV : IsPacking V) {a b c d x y : R3} (h : IsSmall4 V a b c d)
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d) (hy : y = a ∨ y = b ∨ y = c ∨ y = d) : dist x y < Ineq.sqrt8 := by
  have h1 := dist_le_two_r (small4_dist h hx) (small4_dist h hy)
  have h2 : r4 a b c d < Real.sqrt 2 := h.2.2.2.2.2
  show dist x y < Real.sqrt 8
  rw [sqrt8_eq]
  linarith

theorem small4_edge_ge (hV : IsPacking V) {a b c d x y : R3} (h : IsSmall4 V a b c d)
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d) (hy : y = a ∨ y = b ∨ y = c ∨ y = d) (hxy : x ≠ y) : 2 ≤ dist x y :=
  two_le_dist hV (small4_mem h hx) (small4_mem h hy) hxy

theorem small4_delta_pos {a b c d : R3} (h : IsSmall4 V a b c d) :
    0 < Cells.delta (dist b a) (dist c a) (dist d a) (dist d c) (dist d b) (dist c b) :=
  delta_pos_of h.2.2.2.2.1

theorem small4_rad2_lt {a b c d : R3} (h : IsSmall4 V a b c d) :
    Cells.rad2 (dist b a) (dist c a) (dist d a) (dist d c) (dist d b) (dist c b) < 2 := by
  unfold Cells.rad2
  rw [← r4_sq_eq h.2.2.2.2.1]
  exact small4_r_sq h

/-! ## 3-cells -/

/-- **`γ` of a 3-cell is `γ₃` of its triangle.** -/
theorem gam_tetra3 (hV : IsPacking V) {u v w ξ : R3} (h : IsApex V u v w ξ) :
    (cellSystem V hV).gam (tetra u v w ξ) = Cells.gamma3 (dist v w) (dist u w) (dist u v) := by
  have hD0 := h.2.2.2.2.2.2.1
  obtain ⟨huv, huw, -, hvw, -, -⟩ := ne_of_det3_ne hD0
  have hD : det3 (u - ξ) (v - ξ) (w - ξ) ≠ 0 :=
    det_ne_of hD0 (Or.inr (by simp only [det3, PiLp.sub_apply]; ring))
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have du : dist u ξ ^ 2 = 2 := by rw [dist_comm, h.2.2.2.1, hs]
  have dv : dist v ξ ^ 2 = 2 := by rw [dist_comm, h.2.2.2.2.1, hs]
  have dw : dist w ξ ^ 2 = 2 := by rw [dist_comm, h.2.2.2.2.2.1, hs]
  unfold CellSystem.gam CellSystem.tsol CellSystem.edgeSum
  simp only [cellSystem_verts, cellSystem_sol, cellSystem_dih]
  rw [verts_tetra3_fs hV h, sum_offDiag3 huv huw hvw]
  dsimp only
  rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw]
  rw [tetraS3 u v w ξ]
  rw [vol_tetra_eq, sol_tetra1 hD, sol_tetra2 hD, sol_tetra3 hD]
  rw [dih_symm _ v u, dih_symm _ w u, dih_symm _ w v]
  rw [dih_tetra01 hD, dih_tetra02 hD, dih_tetra03 hD, dih_tetra23 hD, dih_tetra13 hD, dih_tetra12 hD]
  rw [du, dv, dw, dist_comm w v, dist_comm w u, dist_comm v u]
  unfold Cells.gamma3
  ring

theorem apex_edge_lt {u v w ξ x y : R3} (h : IsApex V u v w ξ) (hx : x = u ∨ x = v ∨ x = w)
    (hy : y = u ∨ y = v ∨ y = w) : dist x y < Ineq.sqrt8 := by
  have hG := h.gram_ne
  have hd : ∀ z, z = u ∨ z = v ∨ z = w → dist (cc3 u v w) z = r3 u v w := by
    rintro z (rfl | rfl | rfl)
    · rfl
    · exact dist_cc3_v hG
    · exact dist_cc3_w hG
  have h1 := dist_le_two_r (hd x hx) (hd y hy)
  have h2 := h.r3_lt
  show dist x y < Real.sqrt 8
  rw [sqrt8_eq]
  linarith

theorem apex_eta_lt {u v w ξ : R3} (h : IsApex V u v w ξ) :
    Cells.eta (dist v w) (dist u w) (dist u v) < Real.sqrt 2 := by
  rw [eta_eq_r3 h.gram_ne]
  exact h.r3_lt

end Kepler.Marchal
