import Kepler.Analytic.Marchal.Rogers3

/-!
# Rogers simplices: the 4-cells, and the statement for all tetrahedral cells
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

theorem cross_ne_of_det3_ne {x y z : R3} (h : det3 x y z ≠ 0) : cross x y ≠ 0 := by
  intro h0
  apply h
  rw [det3_eq_inner_cross, h0, inner_zero_right]

/-- The circumcentre of a small tetrahedron lies in the Voronoi cells of its vertices. -/
theorem cc4_mem_voronoi {V : Set R3} (hV : IsPacking V) {a b c d x : R3} (h : IsSmall4 V a b c d)
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d) : cc4 a b c d ∈ voronoi V x := by
  intro z hz
  have e1 := small4_vert h hx
  have e2 := (small4_pow hV h hz).1
  rw [← dist_eq_norm, dist_comm] at e1 e2
  have h1 : dist (cc4 a b c d) x ^ 2 ≤ dist (cc4 a b c d) z ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg (by norm_num)).mp h1

theorem small4_dist {V : Set R3} {a b c d x : R3} (h : IsSmall4 V a b c d) (hx : x = a ∨ x = b ∨ x = c ∨ x = d) :
    dist (cc4 a b c d) x = r4 a b c d := by
  have hD := h.2.2.2.2.1
  rcases hx with rfl | rfl | rfl | rfl
  · rfl
  · exact dist_cc4 hD (Or.inl rfl)
  · exact dist_cc4 hD (Or.inr (Or.inl rfl))
  · exact dist_cc4 hD (Or.inr (Or.inr rfl))

/-- `FaceData` for a face of a small tetrahedron, with `P` the circumcentre of the tetrahedron. -/
theorem small4_faceData {V : Set R3} (hV : IsPacking V) {a b c d x y z : R3} (h : IsSmall4 V a b c d)
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d) (hy : y = a ∨ y = b ∨ y = c ∨ y = d)
    (hz : z = a ∨ z = b ∨ z = c ∨ z = d) (hc : cross (y - x) (z - x) ≠ 0) :
    FaceData V x y z (cc4 a b c d) := by
  have hG : gram (y - x) (z - x) ≠ 0 := (gram_ne_zero_iff _ _).mpr hc
  have dx := small4_dist h hx
  have dy := small4_dist h hy
  have dz := small4_dist h hz
  have hr : r3 x y z < Real.sqrt 2 := by
    have := r3_le_of_equidist (P := cc4 a b c d) hc (by rw [dy, dx]) (by rw [dz, dx])
    rw [dx] at this
    exact lt_of_le_of_lt this h.2.2.2.2.2
  exact faceData_of hV (small4_mem h hx) (small4_mem h hy) (small4_mem h hz) hG hr
    (cc4_mem_voronoi hV h hx) (cc4_mem_voronoi hV h hy) (cc4_mem_voronoi hV h hz) (by rw [dx, dy])
    (by rw [dx, dz])

/-- **Rogers decomposition of a 4-cell.** -/
theorem rogers4 {V : Set R3} (hV : IsPacking V) {a b c d : R3} (h : IsSmall4 V a b c d) :
    FacetCover V (tetra a b c d) := by
  have hD := h.2.2.2.2.1
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ne_of_det3_ne hD
  have hab := two_le_dist hV h.1 h.2.1 n1
  have hac := two_le_dist hV h.1 h.2.2.1 n2
  have had := two_le_dist hV h.1 h.2.2.2.1 n3
  have hbc := two_le_dist hV h.2.1 h.2.2.1 n4
  have hbd := two_le_dist hV h.2.1 h.2.2.2.1 n5
  have hcd := two_le_dist hV h.2.2.1 h.2.2.2.1 n6
  have hp := cc4_mem_tetra hD h.2.2.2.2.2 hab hac had hbc hbd hcd
  set p := cc4 a b c d
  -- the four faces
  have cbcd : cross (c - b) (d - b) ≠ 0 := cross_ne_of_det3_ne (z := a - b) (by
    intro h0; apply hD; simp only [det3, PiLp.sub_apply] at h0 ⊢; linarith)
  have cacd : cross (c - a) (d - a) ≠ 0 := cross_ne_of_det3_ne (z := b - a) (by
    intro h0; apply hD; simp only [det3, PiLp.sub_apply] at h0 ⊢; linarith)
  have cabd : cross (b - a) (d - a) ≠ 0 := cross_ne_of_det3_ne (z := c - a) (by
    intro h0; apply hD; simp only [det3, PiLp.sub_apply] at h0 ⊢; linarith)
  have cabc : cross (b - a) (c - a) ≠ 0 := cross_ne_of_det3_ne hD
  have A := small4_faceData hV h (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
    (Or.inr (Or.inr (Or.inr rfl))) cbcd
  have B := small4_faceData hV h (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) cacd
  have C := small4_faceData hV h (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) cabd
  have D := small4_faceData hV h (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) cabc
  have aX : a ∈ V ∩ tetra a b c d := ⟨h.1, mem_tetra_a _ _ _ _⟩
  have bX : b ∈ V ∩ tetra a b c d := ⟨h.2.1, mem_tetra_b _ _ _ _⟩
  have cX : c ∈ V ∩ tetra a b c d := ⟨h.2.2.1, mem_tetra_c _ _ _ _⟩
  have dX : d ∈ V ∩ tetra a b c d := ⟨h.2.2.2.1, mem_tetra_d _ _ _ _⟩
  refine ⟨faceNull b c d p ∪ faceNull a c d p ∪ faceNull a b d p ∪ faceNull a b c p, ?_, fun x hx => ?_⟩
  · simp only [measure_union_null_iff]
    exact ⟨⟨⟨volume_faceNull _ _ _ _, volume_faceNull _ _ _ _⟩, volume_faceNull _ _ _ _⟩,
      volume_faceNull _ _ _ _⟩
  -- a point of the union of the facet cones of a face
  have fin : ∀ {x0 x1 x2 : R3}, x0 ∈ V ∩ tetra a b c d → x1 ∈ V ∩ tetra a b c d → x2 ∈ V ∩ tetra a b c d →
      x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
      x ∈ facetCone V x0 x1 ∪ facetCone V x1 x0 ∪ facetCone V x1 x2 ∪ facetCone V x2 x1 ∪ facetCone V x0 x2 ∪
        facetCone V x2 x0 → ∃ y0 ∈ V ∩ tetra a b c d, ∃ y1 ∈ V ∩ tetra a b c d, y0 ≠ y1 ∧ x ∈ facetCone V y0 y1 := by
    intro x0 x1 x2 h0 h1 h2 e01 e02 e12 hx
    simp only [Set.mem_union] at hx
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
    · exact ⟨x0, h0, x1, h1, e01, hx⟩
    · exact ⟨x1, h1, x0, h0, e01.symm, hx⟩
    · exact ⟨x1, h1, x2, h2, e12, hx⟩
    · exact ⟨x2, h2, x1, h1, e12.symm, hx⟩
    · exact ⟨x0, h0, x2, h2, e02, hx⟩
    · exact ⟨x2, h2, x0, h0, e02.symm, hx⟩
  rcases tetra_stellar hp hx with h1 | h1 | h1 | h1
  · rcases face_rogers A h1 with h2 | h2
    · left; exact Or.inl (Or.inl (Or.inl h2))
    · right; exact fin bX cX dX n4 n5 n6 h2
  · rw [tetra_swap12] at h1
    rcases face_rogers B h1 with h2 | h2
    · left; exact Or.inl (Or.inl (Or.inr h2))
    · right; exact fin aX cX dX n2 n3 n6 h2
  · rw [tetra_swap23, tetra_swap12] at h1
    rcases face_rogers C h1 with h2 | h2
    · left; exact Or.inl (Or.inr h2)
    · right; exact fin aX bX dX n1 n3 n5 h2
  · rw [tetra_swap34, tetra_swap23, tetra_swap12] at h1
    rcases face_rogers D h1 with h2 | h2
    · left; exact Or.inr h2
    · right; exact fin aX bX cX n1 n2 n4 h2

/-- **Every 3- or 4-cell lies, up to a null set, in the facet cones of its vertices.** -/
theorem tet_rogers {V : Set R3} (hV : IsPacking V) {X : Set R3} (hX : IsTetCell V X) : FacetCover V X := by
  rcases hX with ⟨u, v, w, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩
  · exact rogers3 hV h
  · exact rogers4 hV h

end Kepler.Marchal
