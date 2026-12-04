import Kepler.Analytic.Marchal.ClGam

/-!
# Lemma `wedges`, Lemma `23cell`, "Cells of a cluster": the clusters of the Marchal cells; `MarchalCells`

For a critical edge `u₀ u₁` of a packing, take a frame along the edge. If the edge has no leaf, no 3- or 4-cell contains
it (their other vertices are leaves), so all cells around it are 2-cells. Otherwise the leaves, sorted by angle
(`exists_leafSeq`), give valid cluster data (`clData_valid`) whose contributions add up to `Γ(e)` (`gam_eq`).
This is **`clusters`**: `(cellSystem V hV).Clusters`, and with `marchalCells_of_clusters`, **`marchalCells`**.
-/

namespace Kepler.Marchal

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

/-- A frame along an edge. -/
theorem exists_edge_frame {u0 u1 : R3} (h01 : u0 ≠ u1) : ∃ (F : Frame) (L : ℝ), 0 < L ∧ u1 - u0 = L • F.e := by
  have hL : 0 < dist u0 u1 := dist_pos.mpr h01
  have hn : ‖(dist u0 u1)⁻¹ • (u1 - u0)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), ← dist_eq_norm, dist_comm u1 u0,
      inv_mul_cancel₀ hL.ne']
  obtain ⟨F, hFe⟩ := exists_frame hn
  exact ⟨F, dist u0 u1, hL, by rw [hFe, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]⟩

/-- **Lemma `wedges`** (with Lemma `23cell` and the paragraph "Cells of a cluster" of Section 5.7) **for the Marchal
cells**: around a critical edge the cells are all 2-cells, or they are described by valid cluster data whose
contributions add up to `Γ(e)`. -/
theorem clusters (V : Set R3) (hV : IsPacking V) (hS : IsSaturated V) : (cellSystem V hV).Clusters := by
  intro u0 hu0 u1 hu1 h01 hc
  obtain ⟨F, L, hL, hwu⟩ := exists_edge_frame h01
  by_cases hne : ∃ w, IsLeafPt V u0 u1 w
  · right
    obtain ⟨Λ⟩ := exists_leafSeq hV hu0 hu1 hL hwu hne
    exact ⟨clData Λ, clData_valid hV hL hwu hu0 hu1 hc Λ, rfl, gam_eq hV hL hwu hu0 hu1 Λ hc⟩
  · left
    push Not at hne
    intro X hX h0 h1
    rcases cell_cases hV hu0 hu1 h01 hX h0 h1 with rfl | ⟨w, p, rfl, hcell⟩
    · simp only [cellSystem_verts]
      rw [verts_C2_fs hV hu0 hu1 h01, Finset.card_pair h01]
    · exfalso
      rcases hcell with h | h
      · exact hne w (leafPt_of_apex h)
      · exact hne w (leafPt_of_small4 h)

/-- **Section 4: the Marchal cells** — every saturated packing has a `CellSystem` with `Shapes` and `Clusters`. -/
theorem marchalCells : MarchalCells := marchalCells_of_clusters clusters

end Kepler.Marchal
