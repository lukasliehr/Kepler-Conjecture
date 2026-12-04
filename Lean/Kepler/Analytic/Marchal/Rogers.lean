import Kepler.Analytic.Marchal.Power3
import Kepler.Analytic.Marchal.Volume
import Kepler.Analytic.Reduction

/-!
# Rogers simplices: the 3- and 4-cells lie in the Voronoi cells of their vertices

(Lemma `cell-partition` (2) of the text.) For a vertex `u` and a neighbour `x` let `facetCone V u x` be the cone
from `u` over the part of the Voronoi cell `Ω(u)` in the bisector plane of `u x`; it lies in `Ω(u)`.

`face_rogers`: if `P` is equidistant from the vertices of a triangle `b c d` and lies in their Voronoi cells, and
so do the circumcentre of the triangle (which lies in the triangle) and the midpoints of its sides, then the pyramid
`tetra P b c d` is, up to a null set (degenerate tetrahedra), the union of the six Rogers simplices
`tetra P q m x₀` (`m` the midpoint of an edge `x₀ x₁`, `q` the circumcentre), and `tetra P q m x₀ ⊆ facetCone V x₀ x₁`.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

/-- The midpoint. -/
noncomputable def mid (x y : R3) : R3 := (1 / 2 : ℝ) • (x + y)

theorem convex_voronoi (V : Set R3) (u : R3) : Convex ℝ (voronoi V u) := by
  have e : voronoi V u = ⋂ w ∈ V, {x | ⟪x, w - u⟫ ≤ (‖w‖ ^ 2 - ‖u‖ ^ 2) / 2} := by
    ext x
    simp only [voronoi, Set.mem_setOf_eq, Set.mem_iInter]
    refine forall₂_congr fun w _ => ?_
    rw [dist_eq_norm, dist_eq_norm]
    constructor
    · intro h
      have h2 : ‖x - u‖ ^ 2 ≤ ‖x - w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [norm_sub_sq_real, norm_sub_sq_real] at h2
      rw [inner_sub_right]
      linarith
    · intro h
      have h2 : ‖x - u‖ ^ 2 ≤ ‖x - w‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_sub_sq_real]
        rw [inner_sub_right] at h
        linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h2
  rw [e]
  refine convex_iInter₂ fun w _ => ?_
  exact convex_halfSpace_le ⟨fun x y => inner_add_left x y _, fun c x => by
    rw [real_inner_smul_left, smul_eq_mul]⟩ _

/-- The cone from `u` over the part of `Ω(u)` in the bisector plane of `u x`. -/
def facetCone (V : Set R3) (u x : R3) : Set R3 :=
  {z | ∃ y, y ∈ voronoi V u ∧ dist y u = dist y x ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = u + t • (y - u)}

theorem self_mem_voronoi (V : Set R3) (u : R3) (hu : u ∈ V) : u ∈ voronoi V u := by
  intro w _
  rw [dist_self]
  exact dist_nonneg

theorem facetCone_sub {V : Set R3} {u x : R3} (hu : u ∈ V) : facetCone V u x ⊆ voronoi V u := by
  rintro z ⟨y, hy, -, t, ht0, ht1, rfl⟩
  have := convex_voronoi V u (self_mem_voronoi V u hu) hy (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  convert this using 1
  simp only [smul_sub, sub_smul, one_smul]
  abel

/-- A Rogers simplex `tetra P q m x₀` with `P, q, m ∈ Ω(x₀)` in the bisector plane of `x₀ x₁` lies in the facet
cone. -/
theorem tetra_sub_facetCone {V : Set R3} {P q m x0 x1 : R3}
    (hP : P ∈ voronoi V x0) (hq : q ∈ voronoi V x0) (hm : m ∈ voronoi V x0)
    (hP' : dist P x0 = dist P x1) (hq' : dist q x0 = dist q x1) (hm' : dist m x0 = dist m x1) :
    tetra P q m x0 ⊆ facetCone V x0 x1 := by
  rintro z ⟨l0, l1, l2, l3, h0, h1, h2, h3, hs, rfl⟩
  by_cases hl : l3 = 1
  · refine ⟨P, hP, hP', 0, le_rfl, by norm_num, ?_⟩
    have e0 : l0 = 0 := by linarith
    have e1 : l1 = 0 := by linarith
    have e2 : l2 = 0 := by linarith
    rw [e0, e1, e2, hl]
    simp
  · have hpos : 0 < 1 - l3 := by
      rcases lt_or_eq_of_le (show l3 ≤ 1 by linarith) with h | h
      · linarith
      · exact absurd h hl
    set y := (1 - l3)⁻¹ • (l0 • P + l1 • q + l2 • m) with hy
    have hconv : y ∈ voronoi V x0 ∩ {z | dist z x0 = dist z x1} := by
      have hc : Convex ℝ (voronoi V x0 ∩ {z | dist z x0 = dist z x1}) := by
        refine (convex_voronoi V x0).inter ?_
        have e : {z : R3 | dist z x0 = dist z x1} = (AffineSubspace.perpBisector x0 x1 : Set R3) := by
          ext z
          simp [AffineSubspace.mem_perpBisector_iff_dist_eq]
        rw [e]
        exact (AffineSubspace.perpBisector x0 x1).convex
      have := hc.sum_mem (t := (Finset.univ : Finset (Fin 3)))
        (w := ![l0 / (1 - l3), l1 / (1 - l3), l2 / (1 - l3)]) (z := ![P, q, m])
        (by intro i _; fin_cases i <;> simp <;> positivity)
        (by simp only [Fin.sum_univ_three]; simp; field_simp; linarith)
        (by intro i _; fin_cases i <;> simp [hP, hq, hm, hP', hq', hm'])
      simp only [Fin.sum_univ_three] at this
      convert this using 1
      simp only [hy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, smul_add, smul_smul]
      congr 2 <;> ring_nf
    refine ⟨y, hconv.1, hconv.2, 1 - l3, hpos.le, by linarith, ?_⟩
    rw [hy, smul_sub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have : l0 = 1 - l3 - l1 - l2 := by linarith
    rw [this]
    simp only [sub_smul, one_smul]
    abel

end Kepler.Marchal
