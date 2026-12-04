import Kepler.Analytic.Marchal.Cone

/-!
# Tetrahedra are locally conic at their vertices and at the midpoints of their edges

* `locCone_tetra_vertex`: at a vertex (the tangent cone is the trihedral cone of the edges, `tcone_tetra`);
* `tcone_tetra_mid`, `locCone_tetra_mid`: at the midpoint of the edge `a b` the tangent cone is the dihedral wedge
  `wedgeA (b - a) (c - a) (d - a)` of the edge.

The point is a uniform bound: the coordinates of `x` in the basis of the edges are `O(‖x‖)` (`coord_small`).
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

theorem abs_det3_le1 (x B C : R3) : |det3 x B C| ≤ ‖x‖ * ‖cross B C‖ := by
  rw [← det3_cyc, det3_eq_inner_cross]
  exact abs_real_inner_le_norm _ _

theorem abs_det3_le2 (A x C : R3) : |det3 A x C| ≤ ‖x‖ * ‖cross C A‖ := by
  rw [← det3_cyc, ← det3_cyc, det3_eq_inner_cross]
  exact abs_real_inner_le_norm _ _

theorem abs_det3_le3 (A B x : R3) : |det3 A B x| ≤ ‖x‖ * ‖cross A B‖ := by
  rw [det3_eq_inner_cross]
  exact abs_real_inner_le_norm _ _

/-- The norm of the edge-vectors used to bound the coordinates. -/
noncomputable def cnorm (A B C : R3) : ℝ := ‖cross B C‖ + ‖cross C A‖ + ‖cross A B‖ + 1

theorem cnorm_pos (A B C : R3) : 0 < cnorm A B C := by unfold cnorm; positivity

/-- **The coordinates of a small vector are small.** -/
theorem coord_small {A B C : R3} (hD : det3 A B C ≠ 0) {x : R3} {ε : ℝ}
    (hx : ‖x‖ * cnorm A B C ≤ ε * |det3 A B C|) :
    |det3 x B C / det3 A B C| + |det3 A x C / det3 A B C| + |det3 A B x / det3 A B C| ≤ ε := by
  have hD' : 0 < |det3 A B C| := abs_pos.mpr hD
  rw [abs_div, abs_div, abs_div, ← add_div, ← add_div, div_le_iff₀ hD']
  have h1 := abs_det3_le1 x B C
  have h2 := abs_det3_le2 A x C
  have h3 := abs_det3_le3 A B x
  unfold cnorm at hx
  nlinarith [norm_nonneg x]

theorem small_of_lt {A B C x : R3} {ε δ : ℝ} (hδ : δ = ε * |det3 A B C| / cnorm A B C) (hx : ‖x‖ < δ) :
    ‖x‖ * cnorm A B C ≤ ε * |det3 A B C| := by
  rw [hδ, lt_div_iff₀ (cnorm_pos A B C)] at hx
  exact hx.le

/-- **A tetrahedron is locally conic at a vertex.** -/
theorem locCone_tetra_vertex {a b c d : R3} (hD : det3 (b - a) (c - a) (d - a) ≠ 0) :
    LocCone (tetra a b c d) a := by
  have hD' : 0 < |det3 (b - a) (c - a) (d - a)| := abs_pos.mpr hD
  refine locCone_of_local (K := triCone (b - a) (c - a) (d - a))
    (δ := 1 * |det3 (b - a) (c - a) (d - a)| / cnorm (b - a) (c - a) (d - a))
    (fun t ht x hx => triCone_smul hx ht.le) (isClosed_triCone _ _ _).measurableSet
    (div_pos (by linarith) (cnorm_pos _ _ _)) ?_
  intro x hx
  constructor
  · intro h
    have := tetra_sub_triCone h
    rwa [add_sub_cancel_left] at this
  · intro h
    have hs := coord_small hD (small_of_lt rfl hx)
    obtain ⟨k1, k2, k3⟩ := triCone_coords hD h
    have hc := cramer' hD x
    rw [mem_tetra_iff]
    refine ⟨_, _, _, k1, k2, k3, ?_, ?_⟩
    · rw [abs_of_nonneg k1, abs_of_nonneg k2, abs_of_nonneg k3] at hs
      exact hs
    · conv_lhs => rw [hc]
      abel

/-- Near the midpoint of the edge `a b`, the tetrahedron is the dihedral wedge of the edge. -/
theorem tetra_mid_local {a b c d : R3} (hD : det3 (b - a) (c - a) (d - a) ≠ 0) :
    ∃ δ > 0, ∀ x : R3, ‖x‖ < δ →
      ((1 / 2 : ℝ) • (a + b) + x ∈ tetra a b c d ↔ x ∈ wedgeA (b - a) (c - a) (d - a)) := by
  have hD' : 0 < |det3 (b - a) (c - a) (d - a)| := abs_pos.mpr hD
  refine ⟨(1 / 3) * |det3 (b - a) (c - a) (d - a)| / cnorm (b - a) (c - a) (d - a),
    div_pos (by linarith) (cnorm_pos _ _ _), fun x hx => ?_⟩
  have em : (1 / 2 : ℝ) • (a + b) + x - a = x + (1 / 2 : ℝ) • (b - a) := by module
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := tetra_sub_triCone h
    rw [em] at h2 h3
    rw [det3_add_smul_left2] at h2
    rw [det3_add_smul_left3] at h3
    exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    have hs := coord_small hD (small_of_lt rfl hx)
    have hc := cramer' hD x
    set D := det3 (b - a) (c - a) (d - a) with hDdef
    have k2 : 0 ≤ det3 (b - a) x (d - a) / D := by
      rw [show det3 (b - a) x (d - a) / D = D * det3 (b - a) x (d - a) * (D ^ 2)⁻¹ by field_simp]
      exact mul_nonneg h2 (by positivity)
    have k3 : 0 ≤ det3 (b - a) (c - a) x / D := by
      rw [show det3 (b - a) (c - a) x / D = D * det3 (b - a) (c - a) x * (D ^ 2)⁻¹ by field_simp]
      exact mul_nonneg h3 (by positivity)
    rw [abs_of_nonneg k2, abs_of_nonneg k3] at hs
    have k1 := neg_abs_le (det3 x (c - a) (d - a) / D)
    have k1' := le_abs_self (det3 x (c - a) (d - a) / D)
    rw [mem_tetra_iff]
    refine ⟨1 / 2 + det3 x (c - a) (d - a) / D, _, _, by linarith, k2, k3, by linarith, ?_⟩
    conv_lhs => rw [hc]
    module

/-- **The tangent cone of a tetrahedron at the midpoint of the edge `a b` is the dihedral wedge of the edge.** -/
theorem tcone_tetra_mid {a b c d : R3} (hD : det3 (b - a) (c - a) (d - a) ≠ 0) :
    tcone (tetra a b c d) ((1 / 2 : ℝ) • (a + b)) = wedgeA (b - a) (c - a) (d - a) := by
  obtain ⟨δ, hδ, h⟩ := tetra_mid_local hD
  refine tcone_eq_of_local ?_ hδ h
  rintro t ht x ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [det3_smul2']; nlinarith
  · rw [det3_smul3']; nlinarith

theorem isClosed_wedgeA (A B C : R3) : IsClosed (wedgeA A B C) :=
  IsClosed.inter (isClosed_le continuous_const (continuous_const.mul (continuous_det3_2 A C)))
    (isClosed_le continuous_const (continuous_const.mul (continuous_det3_3 A B)))

/-- **A tetrahedron is locally conic at the midpoint of an edge.** -/
theorem locCone_tetra_mid {a b c d : R3} (hD : det3 (b - a) (c - a) (d - a) ≠ 0) :
    LocCone (tetra a b c d) ((1 / 2 : ℝ) • (a + b)) := by
  obtain ⟨δ, hδ, h⟩ := tetra_mid_local hD
  refine ⟨by rw [tcone_tetra_mid hD]; exact (isClosed_wedgeA _ _ _).measurableSet, δ, hδ, fun x hx hxδ => ?_⟩
  rw [tcone_tetra_mid hD] at hx
  exact (h x hxδ).mpr hx

end Kepler.Marchal
