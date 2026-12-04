import Kepler.Analytic.Marchal.Disjoint

/-!
# The Marchal cells overlap in null sets: 2-cells, and the main statement
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

/-- Two 2-cells with a common end and different other ends. -/
theorem d22_shared {V : Set R3} (hV : IsPacking V) {u w w' : R3} (hu : u ∈ V) (hw : w ∈ V) (hw' : w' ∈ V)
    (huw : u ≠ w) (huw' : u ≠ w') (hww : w ≠ w') (hd : dist u w < Real.sqrt 8) (hd' : dist u w' < Real.sqrt 8) :
    volume (C2 V u w ∩ C2 V u w') = 0 := by
  have hsub : C2 V u w ∩ C2 V u w' ⊆ (facetCone V u w ∩ facetCone V u w') ∪ (voronoi V w ∩ voronoi V w') := by
    rintro z ⟨h1, h2⟩
    by_cases hzu : z ∈ voronoi V u
    · left
      exact ⟨C2_inter_voronoi hV hu hw huw hd ⟨h1, hzu⟩, C2_inter_voronoi hV hu hw' huw' hd' ⟨h2, hzu⟩⟩
    · right
      rcases C2_sub_voronoi hV hu hw huw hd h1 with h | h
      · exact absurd h hzu
      rcases C2_sub_voronoi hV hu hw' huw' hd' h2 with h' | h'
      · exact absurd h' hzu
      exact ⟨h, h'⟩
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff]
  exact ⟨facetCone_inter_null hu hw hw' huw huw' hww, voronoi_aedisjoint hw hw' hww⟩

theorem d22 {V : Set R3} (hV : IsPacking V) {u w u' w' : R3} (hu : u ∈ V) (hw : w ∈ V) (hu' : u' ∈ V)
    (hw' : w' ∈ V) (huw : u ≠ w) (huw' : u' ≠ w') (hd : dist u w < Real.sqrt 8) (hd' : dist u' w' < Real.sqrt 8)
    (hne : C2 V u w ≠ C2 V u' w') : volume (C2 V u w ∩ C2 V u' w') = 0 := by
  by_cases e1 : u = u'
  · subst e1
    by_cases e2 : w = w'
    · subst e2; exact absurd rfl hne
    · exact d22_shared hV hu hw hw' huw huw' e2 hd hd'
  by_cases e3 : u = w'
  · subst e3
    rw [← C2_swap V u' u] at hne ⊢
    by_cases e4 : w = u'
    · subst e4; exact absurd rfl hne
    · exact d22_shared hV hu hw hu' huw (Ne.symm huw') e4 hd (by rwa [dist_comm])
  by_cases e5 : w = u'
  · subst e5
    rw [← C2_swap V u w] at hne ⊢
    by_cases e6 : u = w'
    · exact absurd e6 e3
    · exact d22_shared hV hw hu hw' (Ne.symm huw) huw' e6 (by rwa [dist_comm]) hd'
  by_cases e7 : w = w'
  · subst e7
    rw [← C2_swap V u w, ← C2_swap V u' w] at hne ⊢
    exact d22_shared hV hw hu hu' (Ne.symm huw) (Ne.symm huw') e1 (by rwa [dist_comm]) (by rwa [dist_comm])
  refine vor_sep (A := {u, w}) (B := {u', w'}) (Set.toFinite _) (Set.toFinite _) ?_ ?_ ?_ measure_empty
    measure_empty (sub_vor2 (C2_sub_voronoi hV hu hw huw hd)) (sub_vor2 (C2_sub_voronoi hV hu' hw' huw' hd'))
  · intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl <;> assumption
  · intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl <;> assumption
  · intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption

/-- A 2-cell and a 3- or 4-cell. -/
theorem d2T {V : Set R3} (hV : IsPacking V) {u w : R3} (hu : u ∈ V) (hw : w ∈ V) (huw : u ≠ w)
    (hd : dist u w < Real.sqrt 8) {Y : Set R3} (hY : IsTetCell V Y) : volume (C2 V u w ∩ Y) = 0 := by
  -- the case of both ends in `Y`: `Y` lies in the wedges `Forb`
  have both : u ∈ V ∩ Y → w ∈ V ∩ Y → volume (C2 V u w ∩ Y) = 0 := by
    intro huY hwY
    have key : ∀ p q : R3, (IsApex V u w p q ∨ IsSmall4 V u w p q) → Y = tetra u w p q →
        volume (C2 V u w ∩ Y) = 0 := by
      intro p q hpq hY'
      have hsub : C2 V u w ∩ Y ⊆ {u, w} := by
        rintro z ⟨hz1, hz2⟩
        rw [hY'] at hz2
        rcases hz1 with ⟨-, hF⟩ | hz1
        · exact absurd (tetra_sub_Forb hpq hz2) hF
        · exact hz1
      exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)
    rcases hY with ⟨a, b, c, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩
    · have hx : u = a ∨ u = b ∨ u = c := by
        have := huY; rw [verts_tetra3 hV h] at this; simpa using this
      have hy : w = a ∨ w = b ∨ w = c := by
        have := hwY; rw [verts_tetra3 hV h] at this; simpa using this
      obtain ⟨w', h1, e1⟩ := apex_first2 h hx hy huw
      exact key w' ξ (Or.inl h1) e1.symm
    · have hx : u = a ∨ u = b ∨ u = c ∨ u = d := by
        have := huY; rw [verts_tetra4 hV h] at this; simpa using this
      have hy : w = a ∨ w = b ∨ w = c ∨ w = d := by
        have := hwY; rw [verts_tetra4 hV h] at this; simpa using this
      obtain ⟨c', d', h1, e1⟩ := small4_first2 h hx hy huw
      exact key c' d' (Or.inr h1) e1.symm
  -- the case of exactly one end `u` in `Y`
  have one : ∀ {u w : R3}, u ∈ V → w ∈ V → u ≠ w → dist u w < Real.sqrt 8 → u ∈ V ∩ Y → w ∉ V ∩ Y →
      volume (C2 V u w ∩ Y) = 0 := by
    intro u w hu hw huw hd huY hwY
    obtain ⟨N, hN, hcov⟩ := tet_rogers hV hY
    have hfin := tet_finite hV hY
    have hsub : C2 V u w ∩ Y ⊆ N ∪ (⋃ x1 ∈ (V ∩ Y) \ {u}, (facetCone V u w ∩ facetCone V u x1)) ∪
        (⋃ x0 ∈ (V ∩ Y) \ {u}, ((voronoi V x0 ∩ voronoi V u) ∪ (voronoi V x0 ∩ voronoi V w))) := by
      rintro z ⟨hzX, hzY⟩
      rcases hcov z hzY with h | ⟨x0, hx0, x1, hx1, h01, hz⟩
      · left; left; exact h
      by_cases hx0u : x0 = u
      · subst hx0u
        left; right
        simp only [Set.mem_iUnion]
        refine ⟨x1, ⟨hx1, Ne.symm h01⟩, ?_, hz⟩
        exact C2_inter_voronoi hV hu hw huw hd ⟨hzX, facetCone_sub hu hz⟩
      · right
        simp only [Set.mem_iUnion]
        refine ⟨x0, ⟨hx0, hx0u⟩, ?_⟩
        rcases C2_sub_voronoi hV hu hw huw hd hzX with h | h
        · exact Or.inl ⟨facetCone_sub hx0.1 hz, h⟩
        · exact Or.inr ⟨facetCone_sub hx0.1 hz, h⟩
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff, measure_union_null_iff]
    refine ⟨⟨hN, ?_⟩, ?_⟩
    · rw [measure_biUnion_null_iff (hfin.diff).countable]
      intro x1 hx1
      exact facetCone_inter_null hu hw hx1.1.1 huw (Ne.symm hx1.2) (fun e => hwY (e ▸ hx1.1))
    · rw [measure_biUnion_null_iff (hfin.diff).countable]
      intro x0 hx0
      rw [measure_union_null_iff]
      exact ⟨voronoi_aedisjoint hx0.1.1 hu hx0.2, voronoi_aedisjoint hx0.1.1 hw (fun e => hwY (e ▸ hx0.1))⟩
  by_cases huY : u ∈ V ∩ Y <;> by_cases hwY : w ∈ V ∩ Y
  · exact both huY hwY
  · exact one hu hw huw hd huY hwY
  · rw [← C2_swap]
    exact one hw hu (Ne.symm huw) (by rwa [dist_comm]) hwY huY
  · obtain ⟨N, hN, hYN⟩ := tet_vor hV hY
    refine vor_sep (A := {u, w}) (B := V ∩ Y) (Set.toFinite _) (tet_finite hV hY) ?_ Set.inter_subset_left ?_
      measure_empty hN (sub_vor2 (C2_sub_voronoi hV hu hw huw hd)) hYN
    · intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl <;> assumption
    · intro x hx y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rintro rfl; exact huY hy
      · rintro rfl; exact hwY hy

/-- **Lemma `cell-partition` (3): two different Marchal cells overlap in a null set.** -/
theorem cells_aedisjoint {V : Set R3} (hV : IsPacking V) {X Y : Set R3} (hX : X ∈ cells V) (hY : Y ∈ cells V)
    (hne : X ≠ Y) : volume (X ∩ Y) = 0 := by
  have tet : ∀ {Z : Set R3}, ((∃ u v w ξ : R3, IsApex V u v w ξ ∧ Z = tetra u v w ξ) ∨
      (∃ a b c d : R3, IsSmall4 V a b c d ∧ Z = tetra a b c d)) → IsTetCell V Z := id
  rcases hX with ⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, huw, hd, rfl⟩ | hX <;>
    rcases hY with ⟨u', hu', rfl⟩ | ⟨u', hu', w', hw', huw', hd', rfl⟩ | hY
  · exact d11 hu hu' (fun e => hne (by rw [e]))
  · exact d12 hV hu hu' hw' huw' hd'
  · exact d1T hV hu (tet hY)
  · rw [Set.inter_comm]; exact d12 hV hu' hu hw huw hd
  · exact d22 hV hu hw hu' hw' huw huw' hd hd' hne
  · exact d2T hV hu hw huw hd (tet hY)
  · rw [Set.inter_comm]; exact d1T hV hu' (tet hX)
  · rw [Set.inter_comm]; exact d2T hV hu' hw' huw' hd' (tet hX)
  · exact tet_cells_aedisjoint hV (tet hX) (tet hY) hne

end Kepler.Marchal
