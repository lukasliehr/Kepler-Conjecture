import Kepler.Analytic.Marchal.Reorder

/-!
# The Marchal cells overlap in null sets (Lemma `cell-partition` (3))

`cells_aedisjoint`: two different cells of a packing overlap in a null set. The cases:

* 1-cells lie in the Voronoi cell of their vertex; a 1-cell meets a 2-cell or a 3- or 4-cell at the same vertex only in
  the vertex (by the definition of its directions `K1`);
* 2-cells lie in the Voronoi cells of their ends (`C2_sub_voronoi`); two 2-cells with a common end `u` meet in `Ω(u)`
  only in the intersection of two facet cones (a plane); a 2-cell is disjoint from the wedges `Forb` of the 3- and
  4-cells on its edge;
* 3- or 4-cells: `tet_cells_aedisjoint` (power functions), and the Rogers decomposition `tet_rogers` against cells
  with other vertices.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

/-- **Separation by Voronoi cells.** -/
theorem vor_sep {V X Y N N' A B : Set R3} (hA : A.Finite) (hB : B.Finite) (hAV : A ⊆ V) (hBV : B ⊆ V)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y) (hN : volume N = 0) (hN' : volume N' = 0)
    (hX : X ⊆ N ∪ ⋃ x ∈ A, voronoi V x) (hY : Y ⊆ N' ∪ ⋃ y ∈ B, voronoi V y) : volume (X ∩ Y) = 0 := by
  have hsub : X ∩ Y ⊆ N ∪ N' ∪ ⋃ x ∈ A, ⋃ y ∈ B, (voronoi V x ∩ voronoi V y) := by
    rintro z ⟨hzX, hzY⟩
    rcases hX hzX with h | h
    · left; left; exact h
    rcases hY hzY with h' | h'
    · left; right; exact h'
    right
    simp only [Set.mem_iUnion] at h h' ⊢
    obtain ⟨x, hx, hzx⟩ := h
    obtain ⟨y, hy, hzy⟩ := h'
    exact ⟨x, hx, y, hy, hzx, hzy⟩
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff, measure_union_null_iff]
  refine ⟨⟨hN, hN'⟩, ?_⟩
  rw [measure_biUnion_null_iff hA.countable]
  intro x hx
  rw [measure_biUnion_null_iff hB.countable]
  intro y hy
  exact voronoi_aedisjoint (hAV hx) (hBV hy) (hAB x hx y hy)

theorem tet_finite {V : Set R3} (hV : IsPacking V) {X : Set R3} (hX : IsTetCell V X) : (V ∩ X).Finite := by
  rcases hX with ⟨u, v, w, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩
  · rw [verts_tetra3 hV h]; exact Set.toFinite _
  · rw [verts_tetra4 hV h]; exact Set.toFinite _

theorem tet_vor {V : Set R3} (hV : IsPacking V) {X : Set R3} (hX : IsTetCell V X) :
    ∃ N, volume N = 0 ∧ X ⊆ N ∪ ⋃ x ∈ V ∩ X, voronoi V x := by
  obtain ⟨N, hN, h⟩ := tet_rogers hV hX
  refine ⟨N, hN, fun z hz => ?_⟩
  rcases h z hz with h1 | ⟨x0, hx0, x1, hx1, -, hz'⟩
  · left; exact h1
  · right; simp only [Set.mem_iUnion]; exact ⟨x0, hx0, facetCone_sub hx0.1 hz'⟩

theorem sub_vor1 {V X : Set R3} {u : R3} (h : X ⊆ voronoi V u) : X ⊆ ∅ ∪ ⋃ x ∈ ({u} : Set R3), voronoi V x := by
  intro z hz; right; simp only [Set.mem_iUnion, Set.mem_singleton_iff]; exact ⟨u, rfl, h hz⟩

theorem sub_vor2 {V X : Set R3} {u w : R3} (h : X ⊆ voronoi V u ∪ voronoi V w) :
    X ⊆ ∅ ∪ ⋃ x ∈ ({u, w} : Set R3), voronoi V x := by
  intro z hz; right
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases h hz with h1 | h1
  · exact ⟨u, Or.inl rfl, h1⟩
  · exact ⟨w, Or.inr rfl, h1⟩

/-! ## 1-cells -/

theorem d11 {V : Set R3} {u u' : R3} (hu : u ∈ V) (hu' : u' ∈ V) (hne : u ≠ u') :
    volume (C1 V u ∩ C1 V u') = 0 :=
  vor_sep (A := {u}) (B := {u'}) (Set.toFinite _) (Set.toFinite _) (by simpa using hu) (by simpa using hu')
    (by simpa using hne) measure_empty measure_empty (sub_vor1 (C1_sub_voronoi hu)) (sub_vor1 (C1_sub_voronoi hu'))

theorem C1_inter_C2_same {V : Set R3} (hV : IsPacking V) {u w : R3} (hu : u ∈ V) (hw : w ∈ V) (huw : u ≠ w)
    (hd : dist u w < Real.sqrt 8) : C1 V u ∩ C2 V u w ⊆ {u} := by
  rintro z ⟨hz1, hz2⟩
  rcases hz1 with ⟨hK, hn⟩ | hz1
  · rcases hz2 with ⟨hd2, -⟩ | hz2
    · exact absurd hd2.1 (hK.1 w hw (Ne.symm huw) hd)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz2
      rcases hz2 with rfl | rfl
      · rfl
      · exfalso
        have h1 := hV z hw u hu (Ne.symm huw)
        rw [dist_eq_norm] at h1
        have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
  · exact hz1

theorem d12 {V : Set R3} (hV : IsPacking V) {u v w : R3} (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V) (hvw : v ≠ w)
    (hd : dist v w < Real.sqrt 8) : volume (C1 V u ∩ C2 V v w) = 0 := by
  by_cases huv : u = v
  · subst huv
    exact measure_mono_null (C1_inter_C2_same hV hu hw hvw hd) (measure_singleton u)
  by_cases huw : u = w
  · subst huw
    rw [← C2_swap]
    exact measure_mono_null (C1_inter_C2_same hV hu hv (Ne.symm hvw) (by rwa [dist_comm])) (measure_singleton u)
  refine vor_sep (A := {u}) (B := {v, w}) (Set.toFinite _) (Set.toFinite _) (by simpa using hu)
    (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl <;> assumption)
    ?_ measure_empty measure_empty (sub_vor1 (C1_sub_voronoi hu)) (sub_vor2 (C2_sub_voronoi hV hv hw hvw hd))
  intro x hx y hy
  simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hx hy
  subst hx
  rcases hy with rfl | rfl
  · exact huv
  · exact huw

/-- A 1-cell meets a 3- or 4-cell with the same vertex only in the vertex. -/
theorem d1T {V : Set R3} (hV : IsPacking V) {u : R3} (hu : u ∈ V) {Y : Set R3} (hY : IsTetCell V Y) :
    volume (C1 V u ∩ Y) = 0 := by
  by_cases huY : u ∈ V ∩ Y
  · -- `u` is a vertex: the directions of the 1-cell avoid the tangent cone of `Y` at `u`
    have key : ∀ p q r : R3, (IsApex V u p q r ∨ IsSmall4 V u p q r) → Y = tetra u p q r →
        volume (C1 V u ∩ Y) = 0 := by
      intro p q r hpqr hY'
      refine measure_mono_null (fun z hz => ?_) (measure_singleton u)
      obtain ⟨hz1, hz2⟩ := hz
      rw [hY'] at hz2
      have hT := tetra_sub_triCone hz2
      rcases hz1 with ⟨hK, -⟩ | hz1
      · exact absurd hT (hK.2 p q r hpqr)
      · exact hz1
    rcases hY with ⟨a, b, c, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩
    · have hx : u = a ∨ u = b ∨ u = c := by
        have := huY; rw [verts_tetra3 hV h] at this; simpa using this
      obtain ⟨v', w', h1, e1, -⟩ := apex_first h hx
      exact key v' w' ξ (Or.inl h1) e1.symm
    · have hx : u = a ∨ u = b ∨ u = c ∨ u = d := by
        have := huY; rw [verts_tetra4 hV h] at this; simpa using this
      obtain ⟨b', c', d', h1, e1, -⟩ := small4_first h hx
      exact key b' c' d' (Or.inr h1) e1.symm
  · obtain ⟨N, hN, hYN⟩ := tet_vor hV hY
    refine vor_sep (A := {u}) (B := V ∩ Y) (Set.toFinite _) (tet_finite hV hY) (by simpa using hu)
      Set.inter_subset_left ?_ measure_empty hN (sub_vor1 (C1_sub_voronoi hu)) hYN
    intro x hx y hy
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    rintro rfl
    exact huY hy

end Kepler.Marchal
