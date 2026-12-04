import Kepler.Analytic.Marchal.Unique
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The 3- and 4-cells overlap in null sets (power functions)

To a 4-cell `tetra a b c d` we attach its circumsphere (centre `cc4`, radius `r4 < √2`), to a 3-cell
`tetra u v w ξ` the sphere of radius `√2` about its apex `ξ`. The *power* `|x - c|² - ρ` of a point with respect
to such a sphere is `≤ 0` on the cell and `≥ 0` at the points of `V` (Lemma `sqrt2`, resp. the definition of an
apex), and it is `≥ -2` everywhere. So for two cells the affine function `power_X - power_Y` is `≤ 0` on `X` and
`≥ 0` on `Y`, and `X ∩ Y` lies in a plane — unless the two spheres coincide; then the cells have the same vertices
(4-cells), or they are 3-cells with the same apex, handled by `same_apex`.

Main result: `tet_cells_aedisjoint`.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

/-! ## Null planes -/

/-- A plane `⟨x, n⟩ = k` (`n ≠ 0`) is a null set. -/
theorem volume_plane {n : R3} (hn : n ≠ 0) (k : ℝ) : volume {x : R3 | ⟪x, n⟫ = k} = 0 := by
  have hnn : 0 < ‖n‖ ^ 2 := by positivity
  set s := k / ‖n‖ ^ 2
  set c1 := s • n - n
  set c2 := s • n + n
  have hne : c1 ≠ c2 := by
    intro h
    have : (2 : ℝ) • n = 0 := by
      have e : c2 - c1 = (2 : ℝ) • n := by simp only [c1, c2]; module
      rw [← e, h, sub_self]
    rcases smul_eq_zero.mp this with h2 | h2
    · norm_num at h2
    · exact hn h2
  have hsub : {x : R3 | ⟪x, n⟫ = k} ⊆ (AffineSubspace.perpBisector c1 c2 : Set R3) := by
    intro x hx
    rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq, dist_eq_norm, dist_eq_norm]
    apply norm_eq_of_sq_eq
    simp only [Set.mem_setOf_eq] at hx
    have e1 : x - c1 = (x - s • n) + n := by simp only [c1]; abel
    have e2 : x - c2 = (x - s • n) - n := by simp only [c2]; abel
    rw [e1, e2, norm_add_sq_real (x - s • n) n, norm_sub_sq_real (x - s • n) n]
    have : ⟪x - s • n, n⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx]
      simp only [s]
      field_simp
      ring
    rw [this]
    ring
  have h0 : volume (AffineSubspace.perpBisector c1 c2 : Set R3) = 0 :=
    Measure.addHaar_affineSubspace volume _ (by rw [Ne, AffineSubspace.perpBisector_eq_top]; exact hne)
  exact measure_mono_null hsub h0

/-- The plane through three non-collinear points is a null set. -/
theorem volume_plane3 {p1 p2 p3 : R3} (hc : cross (p2 - p1) (p3 - p1) ≠ 0) :
    volume {x : R3 | ⟪x - p1, cross (p2 - p1) (p3 - p1)⟫ = 0} = 0 := by
  have e : {x : R3 | ⟪x - p1, cross (p2 - p1) (p3 - p1)⟫ = 0} =
      {x : R3 | ⟪x, cross (p2 - p1) (p3 - p1)⟫ = ⟪p1, cross (p2 - p1) (p3 - p1)⟫} := by
    ext x
    simp only [Set.mem_setOf_eq, inner_sub_left, sub_eq_zero]
  rw [e]
  exact volume_plane hc _

/-! ## Separation by powers -/

/-- The affine function `|x - c|² - |x - c'|²` on a tetrahedron. -/
theorem pow_diff_affine (c c' : R3) (k : ℝ) (a b cc d : R3) (l0 l1 l2 l3 : ℝ) (hs : l0 + l1 + l2 + l3 = 1) :
    (fun x : R3 => ‖x - c‖ ^ 2 - ‖x - c'‖ ^ 2 - k) (l0 • a + l1 • b + l2 • cc + l3 • d) =
      l0 * (‖a - c‖ ^ 2 - ‖a - c'‖ ^ 2 - k) + l1 * (‖b - c‖ ^ 2 - ‖b - c'‖ ^ 2 - k) +
        l2 * (‖cc - c‖ ^ 2 - ‖cc - c'‖ ^ 2 - k) + l3 * (‖d - c‖ ^ 2 - ‖d - c'‖ ^ 2 - k) := by
  have key : ∀ x : R3, ‖x - c‖ ^ 2 - ‖x - c'‖ ^ 2 - k = 2 * ⟪x, c' - c⟫ + (‖c‖ ^ 2 - ‖c'‖ ^ 2 - k) := by
    intro x
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
    ring
  simp only [key, inner_add_left, real_inner_smul_left]
  linear_combination (-(‖c‖ ^ 2 - ‖c'‖ ^ 2 - k)) * hs

/-- **Separation**: if `|x - c|² - ρ ≤ |x - c'|² - ρ'` at the vertices of `X` and the reverse inequality at the
vertices of `Y` (two tetrahedra), and `c ≠ c'`, then `X ∩ Y` is a null set. -/
theorem power_sep {a b c d a' b' c' d' cX cY : R3} {ρX ρY : ℝ} (hc : cX ≠ cY)
    (hX : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) → ‖x - cX‖ ^ 2 - ‖x - cY‖ ^ 2 - (ρX - ρY) ≤ 0)
    (hY : ∀ y, (y = a' ∨ y = b' ∨ y = c' ∨ y = d') → 0 ≤ ‖y - cX‖ ^ 2 - ‖y - cY‖ ^ 2 - (ρX - ρY)) :
    volume (tetra a b c d ∩ tetra a' b' c' d') = 0 := by
  set f : R3 → ℝ := fun x => ‖x - cX‖ ^ 2 - ‖x - cY‖ ^ 2 - (ρX - ρY) with hf
  have h1 : ∀ x ∈ tetra a b c d, f x ≤ 0 := fun x hx =>
    tetra_le hx f 0 (fun l0 l1 l2 l3 hs => pow_diff_affine cX cY _ a b c d l0 l1 l2 l3 hs)
      (hX a (Or.inl rfl)) (hX b (Or.inr (Or.inl rfl))) (hX c (Or.inr (Or.inr (Or.inl rfl))))
      (hX d (Or.inr (Or.inr (Or.inr rfl))))
  have h2 : ∀ x ∈ tetra a' b' c' d', 0 ≤ f x := by
    intro x hx
    have := tetra_le hx (fun x => -f x) 0 (fun l0 l1 l2 l3 hs => by
        have e := pow_diff_affine cX cY (ρX - ρY) a' b' c' d' l0 l1 l2 l3 hs
        simp only [hf] at e ⊢
        rw [e]; ring)
      (by have := hY a' (Or.inl rfl); simp only [hf]; linarith)
      (by have := hY b' (Or.inr (Or.inl rfl)); simp only [hf]; linarith)
      (by have := hY c' (Or.inr (Or.inr (Or.inl rfl))); simp only [hf]; linarith)
      (by have := hY d' (Or.inr (Or.inr (Or.inr rfl))); simp only [hf]; linarith)
    linarith
  have hsub : tetra a b c d ∩ tetra a' b' c' d' ⊆ {x : R3 | ⟪x, cY - cX⟫ = (‖cY‖ ^ 2 - ‖cX‖ ^ 2 + (ρX - ρY)) / 2} := by
    rintro x ⟨hx1, hx2⟩
    have e1 := h1 x hx1
    have e2 := h2 x hx2
    have hfx : f x = 0 := le_antisymm e1 e2
    simp only [hf] at hfx
    rw [norm_sub_sq_real, norm_sub_sq_real] at hfx
    simp only [Set.mem_setOf_eq, inner_sub_right]
    linarith
  exact measure_mono_null hsub (volume_plane (sub_ne_zero.mpr hc.symm) _)

end Kepler.Marchal
