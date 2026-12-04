import Kepler.Analytic.Marchal.AngleSum
import Kepler.Analytic.Cells.Basic

/-!
# The Marchal cells of a packing form a `CellSystem`

`cellSystem V hV`: the cells (`cells V`), their vertex sets `V ∩ X` (`verts V`), the solid angles `sol` and the
dihedral angles `dih` of a packing `V`, with all the properties of `CellSystem` (Lemmas `cell-partition` (3), (4)
and `angle-sums`).
-/

namespace Kepler.Marchal

open MeasureTheory Metric
open scoped Real

/-- A cell has finitely many points of `V`. -/
theorem finite_verts {V : Set R3} (hV : IsPacking V) {X : Set R3} (hX : X ∈ cells V) : (V ∩ X).Finite := by
  obtain ⟨v, hv, hvX⟩ : ∃ v ∈ V, v ∈ X := by
    rcases hX with ⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, huw, hd, rfl⟩ | ⟨a, b, c, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩
    · exact ⟨u, hu, Or.inr rfl⟩
    · exact ⟨u, hu, Or.inr (Or.inl rfl)⟩
    · exact ⟨a, h.1, mem_tetra_a _ _ _ _⟩
    · exact ⟨a, h.1, mem_tetra_a _ _ _ _⟩
  exact (finite_inter_closedBall hV v 3).subset fun z hz => ⟨hz.1, cells_sub_closedBall hV hX ⟨hv, hvX⟩ hz.2⟩

/-- **The Marchal cells of a packing, as a `CellSystem`.** -/
noncomputable def cellSystem (V : Set R3) (hV : IsPacking V) : CellSystem V where
  cells := cells V
  verts := verts V
  sol := sol
  dih := dih
  verts_eq X hX := verts_eq (finite_verts hV hX)
  measurableSet X hX := measurableSet_cells hV hX
  aedisjoint X hX Y hY hne := cells_aedisjoint hV hX hY hne
  finite_sub r := finite_cells_ball hV r
  sub_closedBall X hX v hv := cells_sub_closedBall hV hX hv
  card_le := ⟨_, fun v hv F hF => card_cells_at_le hV hv F hF⟩
  sol_nonneg X _ v _ := sol_nonneg X v
  dih_nonneg X _ u _ v _ _ := dih_nonneg X u v
  dih_symm X _ u _ v _ := dih_symm X u v
  sol_sum v hv F hF := sol_sum hV hv F hF
  dih_sum u hu v hv huv F hF := dih_sum hV hu hv huv F hF

@[simp] theorem cellSystem_cells (V : Set R3) (hV : IsPacking V) : (cellSystem V hV).cells = cells V := rfl
@[simp] theorem cellSystem_verts (V : Set R3) (hV : IsPacking V) : (cellSystem V hV).verts = verts V := rfl
@[simp] theorem cellSystem_sol (V : Set R3) (hV : IsPacking V) : (cellSystem V hV).sol = sol := rfl
@[simp] theorem cellSystem_dih (V : Set R3) (hV : IsPacking V) : (cellSystem V hV).dih = dih := rfl

/-- Every packing has a `CellSystem` (the Marchal cells). -/
theorem exists_cellSystem (V : Set R3) (hV : IsPacking V) : Nonempty (CellSystem V) := ⟨cellSystem V hV⟩

end Kepler.Marchal
