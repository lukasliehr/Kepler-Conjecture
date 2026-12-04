import Kepler.Analytic.Marchal.LocC12

/-!
# Lemma `angle-sums`

* `locCone_vertex`: every cell is locally conic at each of its vertices; `locCone_mid`: at the midpoint of each of
  its edges (two of its vertices).
* `tcone_cover`: the tangent cones at `v ∈ V` of the cells containing `v` cover space. A direction outside the
  cone of the 1-cell lies in the closed cone of an edge `v w` or in the tangent cone of a 3- or 4-cell at `v`; in the
  first case it lies in the tangent cone of the 2-cell of `v w`, or its ray lies in the wedge of a 3- or 4-cell
  along `v w`, and then in the tangent cone of that cell (`cap_sub_triCone3`, `cap_sub_triCone4`).
* **`sol_sum`**: `Σ_{X ∋ v} sol X v = 4π`; **`dih_sum`**: `Σ_{X ∋ u, v} dih X u v ≤ 2π`. The tangent cones overlap
  in null sets because the cells do (`cells_aedisjoint`) and the cells are locally conic.
-/

namespace Kepler.Marchal

open MeasureTheory Metric
open scoped Real

/-- **Every cell is locally conic at each of its vertices.** -/
theorem locCone_vertex {V : Set R3} (hV : IsPacking V) {X : Set R3} (hX : X ∈ cells V) {v : R3}
    (hv : v ∈ V ∩ X) : LocCone X v := by
  rcases hX with ⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, huw, hd, rfl⟩ | ⟨a, b, c, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩
  · rw [verts_C1 hV hu, Set.mem_singleton_iff] at hv
    subst hv
    exact locCone_C1 hV v
  · rw [verts_C2 hV hu hw huw] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact locCone_C2 hV huw hd
    · rw [← C2_swap]
      exact locCone_C2 hV (Ne.symm huw) (by rwa [dist_comm])
  · rw [verts_tetra3 hV h] at hv
    obtain ⟨b', c', h', e, -⟩ := apex_first h (by simpa using hv)
    rw [← e]
    exact locCone_tetra_vertex h'.2.2.2.2.2.2.1
  · rw [verts_tetra4 hV h] at hv
    obtain ⟨b', c', d', h', e, -⟩ := small4_first h (by simpa using hv)
    rw [← e]
    exact locCone_tetra_vertex h'.2.2.2.2.1

/-- **Every cell is locally conic at the midpoint of each of its edges.** -/
theorem locCone_mid {V : Set R3} (hV : IsPacking V) {X : Set R3} (hX : X ∈ cells V) {u v : R3}
    (hu : u ∈ V ∩ X) (hv : v ∈ V ∩ X) (huv : u ≠ v) : LocCone X ((1 / 2 : ℝ) • (u + v)) := by
  rcases hX with ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, hzw, hd, rfl⟩ | ⟨a, b, c, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩
  · rw [verts_C1 hV hz, Set.mem_singleton_iff] at hu hv
    exact absurd (hu.trans hv.symm) huv
  · rw [verts_C2 hV hz hw hzw] at hu hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first
      | exact absurd rfl huv
      | exact locCone_C2_mid hV hzw hd
      | exact locCone_congr rfl (by rw [add_comm]) (locCone_C2_mid hV hzw hd)
  · rw [verts_tetra3 hV h] at hu hv
    obtain ⟨c', h', e⟩ := apex_first2 h (by simpa using hu) (by simpa using hv) huv
    rw [← e]
    exact locCone_tetra_mid h'.2.2.2.2.2.2.1
  · rw [verts_tetra4 hV h] at hu hv
    obtain ⟨c', d', h', e⟩ := small4_first2 h (by simpa using hu) (by simpa using hv) huv
    rw [← e]
    exact locCone_tetra_mid h'.2.2.2.2.1

/-- **The tangent cones at `v ∈ V` of the cells containing `v` cover space.** -/
theorem tcone_cover {V : Set R3} (hV : IsPacking V) {v : R3} (hv : v ∈ V) (x : R3) :
    ∃ X ∈ cells V, v ∈ X ∧ x ∈ tcone X v := by
  by_cases hA : ∀ w ∈ V, w ≠ v → dist v w < Real.sqrt 8 → x ∉ rcone (w - v) (dist v w / Real.sqrt 8)
  · by_cases hB : ∀ p q r : R3, (IsApex V v p q r ∨ IsSmall4 V v p q r) → x ∉ triCone (p - v) (q - v) (r - v)
    · -- the 1-cell
      refine ⟨C1 V v, Or.inl ⟨v, hv, rfl⟩, Or.inr rfl, ?_⟩
      rw [tcone_C1]
      exact Or.inl ⟨hA, hB⟩
    · push Not at hB
      obtain ⟨p, q, r, hpqr, hx⟩ := hB
      rcases hpqr with h | h
      · refine ⟨tetra v p q r, Or.inr (Or.inr (Or.inl ⟨v, p, q, r, h, rfl⟩)), mem_tetra_a _ _ _ _, ?_⟩
        rw [tcone_tetra h.2.2.2.2.2.2.1]
        exact hx
      · refine ⟨tetra v p q r, Or.inr (Or.inr (Or.inr ⟨v, p, q, r, h, rfl⟩)), mem_tetra_a _ _ _ _, ?_⟩
        rw [tcone_tetra h.2.2.2.2.1]
        exact hx
  · push Not at hA
    obtain ⟨w, hw, hwv, hd, hx⟩ := hA
    have hvw : v ≠ w := Ne.symm hwv
    by_cases h2 : v + x ∈ Forb V v w
    · obtain ⟨p, q, hpq, hW⟩ := h2
      rcases hpq with h | h
      · refine ⟨tetra v w p q, Or.inr (Or.inr (Or.inl ⟨v, w, p, q, h, rfl⟩)), mem_tetra_a _ _ _ _, ?_⟩
        rw [tcone_tetra h.2.2.2.2.2.2.1]
        exact cap_sub_triCone3 hV h hx hW
      · refine ⟨tetra v w p q, Or.inr (Or.inr (Or.inr ⟨v, w, p, q, h, rfl⟩)), mem_tetra_a _ _ _ _, ?_⟩
        rw [tcone_tetra h.2.2.2.2.1]
        exact cap_sub_triCone4 hV h hx hW
    · -- the 2-cell of the edge `v w`
      refine ⟨C2 V v w, Or.inr (Or.inl ⟨v, hv, w, hw, hvw, hd, rfl⟩), Or.inr (Or.inl rfl), ?_⟩
      rw [tcone_C2 hvw hd]
      exact Or.inl ⟨hx, h2⟩

/-- **Lemma `angle-sums` (1)**: the solid angles of the cells at a point of `V` add up to `4π`. -/
theorem sol_sum {V : Set R3} (hV : IsPacking V) {v : R3} (hv : v ∈ V) (F : Finset (Set R3))
    (hF : (F : Set (Set R3)) = {X ∈ cells V | v ∈ X}) : ∑ X ∈ F, sol X v = 4 * π := by
  have hmem : ∀ X, X ∈ F ↔ X ∈ cells V ∧ v ∈ X := fun X => by
    rw [← Finset.mem_coe, hF]
    rfl
  show ∑ X ∈ F, solid (tcone X v) = 4 * π
  refine sum_solid_eq (fun X hX => ?_) (fun X hX Y hY hXY => ?_) (fun x => ?_)
  · obtain ⟨hXc, hvX⟩ := (hmem X).mp hX
    exact locCone_vertex hV hXc ⟨hv, hvX⟩
  · exact cells_aedisjoint hV ((hmem X).mp hX).1 ((hmem Y).mp hY).1 hXY
  · obtain ⟨X, hX, hvX, hx⟩ := tcone_cover hV hv x
    exact ⟨X, (hmem X).mpr ⟨hX, hvX⟩, hx⟩

/-- **Lemma `angle-sums` (2)**: the dihedral angles of the cells along an edge add up to at most `2π`. -/
theorem dih_sum {V : Set R3} (hV : IsPacking V) {u v : R3} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v)
    (F : Finset (Set R3)) (hF : (F : Set (Set R3)) = {X ∈ cells V | u ∈ X ∧ v ∈ X}) :
    ∑ X ∈ F, dih X u v ≤ 2 * π := by
  have hmem : ∀ X, X ∈ F ↔ X ∈ cells V ∧ u ∈ X ∧ v ∈ X := fun X => by
    rw [← Finset.mem_coe, hF]
    rfl
  have hL : ∀ X ∈ F, LocCone X ((1 / 2 : ℝ) • (u + v)) := fun X hX => by
    obtain ⟨hXc, huX, hvX⟩ := (hmem X).mp hX
    exact locCone_mid hV hXc ⟨hu, huX⟩ ⟨hv, hvX⟩ huv
  have hD : ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → volume (X ∩ Y) = 0 := fun X hX Y hY hXY =>
    cells_aedisjoint hV ((hmem X).mp hX).1 ((hmem Y).mp hY).1 hXY
  have h := sum_solid_le hL hD
  have e : ∑ X ∈ F, dih X u v = (∑ X ∈ F, solid (tcone X ((1 / 2 : ℝ) • (u + v)))) / 2 := by
    rw [Finset.sum_div]
    rfl
  rw [e]
  linarith

end Kepler.Marchal
