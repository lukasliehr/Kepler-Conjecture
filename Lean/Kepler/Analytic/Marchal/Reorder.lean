import Kepler.Analytic.Marchal.VertSet

/-!
# Reordering the vertices of 3- and 4-cells
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

/-- A vertex of a small tetrahedron can be put first. -/
theorem small4_first {V : Set R3} {a b c d x : R3} (h : IsSmall4 V a b c d) (hx : x = a ∨ x = b ∨ x = c ∨ x = d) :
    ∃ b' c' d', IsSmall4 V x b' c' d' ∧ tetra x b' c' d' = tetra a b c d ∧
      (∀ y, (y = x ∨ y = b' ∨ y = c' ∨ y = d') ↔ (y = a ∨ y = b ∨ y = c ∨ y = d)) := by
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨b, c, d, h, rfl, fun y => Iff.rfl⟩
  · refine ⟨a, c, d, h.swap12, (tetra_swap12 _ _ _ _).symm, fun y => by tauto⟩
  · refine ⟨a, b, d, h.swap23.swap12, by rw [← tetra_swap12, ← tetra_swap23], fun y => by tauto⟩
  · refine ⟨a, b, c, h.swap34.swap23.swap12, by rw [← tetra_swap12, ← tetra_swap23, ← tetra_swap34],
      fun y => by tauto⟩

/-- Two vertices of a small tetrahedron can be put first. -/
theorem small4_first2 {V : Set R3} {a b c d x y : R3} (h : IsSmall4 V a b c d)
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d) (hy : y = a ∨ y = b ∨ y = c ∨ y = d) (hxy : x ≠ y) :
    ∃ c' d', IsSmall4 V x y c' d' ∧ tetra x y c' d' = tetra a b c d := by
  obtain ⟨b', c', d', h1, e1, s1⟩ := small4_first h hx
  have hy' := (s1 y).mpr hy
  rcases hy' with rfl | rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨c', d', h1, e1⟩
  · exact ⟨b', d', h1.swap23, by rw [← tetra_swap23, e1]⟩
  · exact ⟨b', c', h1.swap34.swap23, by rw [← tetra_swap23, ← tetra_swap34, e1]⟩

/-- A vertex of the triangle of a 3-cell can be put first. -/
theorem apex_first {V : Set R3} {u v w ξ x : R3} (h : IsApex V u v w ξ) (hx : x = u ∨ x = v ∨ x = w) :
    ∃ v' w', IsApex V x v' w' ξ ∧ tetra x v' w' ξ = tetra u v w ξ ∧
      (∀ y, (y = x ∨ y = v' ∨ y = w') ↔ (y = u ∨ y = v ∨ y = w)) := by
  rcases hx with rfl | rfl | rfl
  · exact ⟨v, w, h, rfl, fun y => Iff.rfl⟩
  · exact ⟨u, w, h.swap12, (tetra_swap12 _ _ _ _).symm, fun y => by tauto⟩
  · exact ⟨u, v, h.swap23.swap12, by rw [← tetra_swap12, ← tetra_swap23], fun y => by tauto⟩

theorem apex_first2 {V : Set R3} {u v w ξ x y : R3} (h : IsApex V u v w ξ) (hx : x = u ∨ x = v ∨ x = w)
    (hy : y = u ∨ y = v ∨ y = w) (hxy : x ≠ y) :
    ∃ w', IsApex V x y w' ξ ∧ tetra x y w' ξ = tetra u v w ξ := by
  obtain ⟨v', w', h1, e1, s1⟩ := apex_first h hx
  have hy' := (s1 y).mpr hy
  rcases hy' with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨w', h1, e1⟩
  · exact ⟨v', h1.swap23, by rw [← tetra_swap23, e1]⟩

end Kepler.Marchal
