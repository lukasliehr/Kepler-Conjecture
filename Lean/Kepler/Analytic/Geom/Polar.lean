import Kepler.Analytic.Geom.ConvPoly

/-!
# The perimeter of a convex spherical polygon (Lemma `girard`, second part)

For a convex polygon `x` the normals `n j = x j × x (j+1)` of its sides form a convex polygon again, the polar
polygon (`ConvPoly.polar`), whose angle at `n (j+1)` is `π` minus the side `∠(x (j+1), x (j+2))`
(`ConvPoly.polar_angle`). Girard's formula for the polar polygon and `solid ≥ 0` give
**`ConvPoly.perimeter_le`**: the sides of a convex spherical polygon add up to at most `2π`.
-/

namespace Kepler

open Set Classical GGraph MeasureTheory InnerProductGeometry
open scoped Real RealInnerProductSpace

theorem inner_cross_cross (a b c d : R3) : ⟪cross a b, cross c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  rw [inner_eq, inner_eq, inner_eq, inner_eq, inner_eq]
  simp only [cross_apply0, cross_apply1, cross_apply2]
  ring

theorem cross_cross_cross (a b c : R3) : cross (cross a b) (cross b c) = det3 a b c • b := by
  rw [cross_cross, real_inner_comm, ← det3_eq_inner_cross, real_inner_comm b, inner_cross_right, zero_smul,
    sub_zero]

theorem cross_cross_cross' (z a b : R3) : cross (cross a b) (cross z a) = -(det3 a b z • a) := by
  rw [cross_cross, real_inner_comm a (cross a b), inner_cross_left, zero_smul, zero_sub,
    real_inner_comm z (cross a b), ← det3_eq_inner_cross]

/-- The dihedral angle by cross products. -/
theorem dihV_eq_angle_cross {v u w : R3} (hv : v ≠ 0) : dihV v u w = angle (cross v u) (cross v w) := by
  unfold dihV angle
  congr 1
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  have e1 : ⟪perpTo v u, perpTo v w⟫ = ⟪cross v u, cross v w⟫ / ‖v‖ ^ 2 := by
    rw [inner_perpTo v u w hv, inner_cross_cross, real_inner_self_eq_norm_sq, real_inner_comm u v]
    ring
  have e2 : ‖perpTo v u‖ = ‖cross v u‖ / ‖v‖ := by
    rw [eq_div_iff (by positivity)]
    have h1 := norm_perpTo_sq v u hv
    have h2 := norm_cross_sq v u
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, h1, h2]
    field_simp
  have e3 : ‖perpTo v w‖ = ‖cross v w‖ / ‖v‖ := by
    rw [eq_div_iff (by positivity)]
    have h1 := norm_perpTo_sq v w hv
    have h2 := norm_cross_sq v w
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, h1, h2]
    field_simp
  rw [e1, e2, e3]
  have hn : ‖v‖ ≠ 0 := by positivity
  field_simp

namespace ConvPoly

variable {x : ℕ → R3} {k : ℕ}

/-- The normals of the sides. -/
noncomputable def nrm (x : ℕ → R3) (j : ℕ) : R3 := cross (x j) (x (j + 1))

theorem det_nrm (x : ℕ → R3) (j : ℕ) (w : R3) :
    det3 (nrm x j) (nrm x (j + 1)) w = det3 (x j) (x (j + 1)) (x (j + 2)) * ⟪w, x (j + 1)⟫ := by
  unfold nrm
  rw [det3_eq_inner_cross, show j + 1 + 1 = j + 2 by ring, cross_cross_cross, inner_smul_right]

/-- **The polar polygon** is convex. -/
theorem polar (hw : ConvPoly x k) : ConvPoly (nrm x) k := by
  refine ⟨hw.three, fun n => ?_, fun j l hl1 hl2 => ?_⟩
  · unfold nrm
    rw [show n + k + 1 = (n + 1) + k by ring, hw.per, hw.per]
  · rw [det_nrm]
    apply mul_pos (hw.convex j 2 le_rfl (by omega))
    unfold nrm
    rw [real_inner_comm, ← det3_eq_inner_cross]
    have := hw.convex (j + l) (k + 1 - l) (by omega) (by omega)
    rwa [show j + l + (k + 1 - l) = (j + 1) + k by omega, hw.per] at this

/-- The angle of the polar polygon at `n (j+1)` is `π` minus the side `∠(x (j+1), x (j+2))`. -/
theorem polar_angle (hw : ConvPoly x k) (j : ℕ) :
    azim (nrm x (j + 1)) (nrm x (j + 2)) (nrm x j) = π - angle (x (j + 1)) (x (j + 2)) := by
  have hp := hw.polar
  have hD := hp.corner_det j
  have hi : Indep2 (nrm x (j + 1)) (nrm x (j + 2)) := hp.indep_succ (j + 1)
  rw [azim_eq_dihV hi hD, dihV_eq_angle_cross hi.ne_zero]
  unfold nrm
  rw [show j + 1 + 1 = j + 2 by ring, show j + 2 + 1 = j + 3 by ring, cross_cross_cross,
    cross_cross_cross']
  have h1 : 0 < det3 (x (j + 1)) (x (j + 2)) (x (j + 3)) := hw.convex (j + 1) 2 le_rfl (by have := hw.three; omega)
  have h2 : 0 < det3 (x (j + 1)) (x (j + 2)) (x j) := hw.corner_det j
  rw [angle_smul_left_of_pos _ _ h1, angle_neg_right, angle_smul_right_of_pos _ _ h2, angle_comm]

/-- **The perimeter of a convex spherical polygon is at most `2π`.** -/
theorem perimeter_le (hw : ConvPoly x k) : ∑ j ∈ Finset.range k, angle (x j) (x (j + 1)) ≤ 2 * π := by
  have h3 := hw.three
  have hg := hw.polar.solid_wcone
  have hs : 0 ≤ solid (wcone (nrm x) k) := by unfold solid; positivity
  rw [hg] at hs
  have e : ∑ j ∈ Finset.range k, azim (nrm x (j + 1)) (nrm x (j + 2)) (nrm x j) =
      ∑ j ∈ Finset.range k, (π - angle (x (j + 1)) (x (j + 2))) :=
    Finset.sum_congr rfl fun j _ => hw.polar_angle j
  rw [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  -- shift the indices of the sides by one
  have e2 : ∑ j ∈ Finset.range k, angle (x (j + 1)) (x (j + 2)) =
      ∑ j ∈ Finset.range k, angle (x j) (x (j + 1)) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun j => angle (x j) (x (j + 1)))]
    rw [show k' + 2 = (k' + 1) + 1 by ring, hw.x_k1, hw.x_k]
  rw [e2] at hs
  linarith

end ConvPoly

end Kepler

#print axioms Kepler.ConvPoly.perimeter_le
