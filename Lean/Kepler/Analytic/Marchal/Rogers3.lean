import Kepler.Analytic.Marchal.Rogers2

/-!
# Rogers simplices: the 3- and 4-cells

`tet_rogers`: a 3- or 4-cell `X` lies, up to a null set, in the union of the facet cones `facetCone V x₀ x₁` over
the ordered pairs of distinct vertices `x₀, x₁ ∈ V ∩ X`; in particular in the union of the Voronoi cells of its
vertices (Lemma `cell-partition` (2) and (4) of the text).
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

/-- A point equidistant from the vertices of a triangle projects to its circumcentre, so the circumradius is at most
its distance. -/
theorem r3_le_of_equidist {u v w P : R3} (hc : cross (v - u) (w - u) ≠ 0) (hv : dist P v = dist P u)
    (hw : dist P w = dist P u) : r3 u v w ≤ dist P u := by
  have e0 := foot_dist_sq (ξ := P) hc (Or.inl rfl)
  have e1 := foot_dist_sq (ξ := P) hc (Or.inr (Or.inl rfl))
  have e2 := foot_dist_sq (ξ := P) hc (Or.inr (Or.inr rfl))
  have hf : foot u v w P = cc3 u v w := by
    apply cc3_unique ((gram_ne_zero_iff _ _).mpr hc)
    · apply dist_eq_of_sq_eq'; rw [e1, e0, hv]
    · apply dist_eq_of_sq_eq'; rw [e2, e0, hw]
    · set n := cross (v - u) (w - u) with hn
      have hnn : 0 < ‖n‖ ^ 2 := by positivity
      have e : foot u v w P - u = (P - u) - (⟪P - u, n⟫ / ‖n‖ ^ 2) • n := by
        unfold foot; rw [← hn]; abel
      rw [e, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
      ring
  rw [hf] at e0
  have h : r3 u v w ^ 2 ≤ dist P u ^ 2 := by
    rw [r3, e0]
    have : 0 ≤ ⟪P - u, cross (v - u) (w - u)⟫ ^ 2 / ‖cross (v - u) (w - u)‖ ^ 2 := by positivity
    linarith
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg (by norm_num)).mp h

/-- The midpoint of a short edge lies in the Voronoi cells of its ends. -/
theorem mid_mem_voronoi {V : Set R3} (hV : IsPacking V) {x y : R3} (hx : x ∈ V) (hy : y ∈ V)
    (hxy : dist x y < Real.sqrt 8) : mid x y ∈ voronoi V x := by
  intro z hz
  have h2 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hm : dist (mid x y) x = dist x y / 2 := by
    rw [mid, dist_eq_norm, show (1 / 2 : ℝ) • (x + y) - x = (1 / 2 : ℝ) • (y - x) by module, norm_smul,
      dist_comm, dist_eq_norm]
    norm_num
    ring
  by_cases zx : z = x
  · rw [zx]
  by_cases zy : z = y
  · rw [zy, ← dist_mid_left]
  have := sqrt2_edge (u := x) (w := y) (z := z) (by rw [← h2]; exact hxy) (hV z hz x hx zx) (hV z hz y hy zy)
  rw [hm, dist_comm (mid x y) z, mid]
  exact this.le

/-- The circumcentre of a small triangle of points of `V` lies in their Voronoi cells. -/
theorem cc3_mem_voronoi {V : Set R3} (hV : IsPacking V) {u v w : R3} (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V)
    (hG : gram (v - u) (w - u) ≠ 0) (hr : r3 u v w < Real.sqrt 2) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    cc3 u v w ∈ voronoi V u ∧ cc3 u v w ∈ voronoi V v ∧ cc3 u v w ∈ voronoi V w := by
  have key : ∀ z ∈ V, r3 u v w ≤ dist (cc3 u v w) z := by
    intro z hz
    by_cases zu : z = u
    · rw [zu]; exact le_rfl
    by_cases zv : z = v
    · rw [zv, dist_cc3_v hG]
    by_cases zw : z = w
    · rw [zw, dist_cc3_w hG]
    have := sqrt2_tri hG hr (hV u hu v hv huv) (hV u hu w hw huw) (hV v hv w hw hvw) (hV z hz u hu zu)
      (hV z hz v hv zv) (hV z hz w hw zw)
    rw [dist_comm]
    exact this.le
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact key z hz
  · rw [dist_cc3_v hG]; exact key z hz
  · rw [dist_cc3_w hG]; exact key z hz

/-- **The hypotheses `FaceData`** for a small triangle of points of `V` and a point `P` equidistant from its
vertices that lies in their Voronoi cells. -/
theorem faceData_of {V : Set R3} (hV : IsPacking V) {u v w P : R3} (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V)
    (hG : gram (v - u) (w - u) ≠ 0) (hr : r3 u v w < Real.sqrt 2)
    (hPu : P ∈ voronoi V u) (hPv : P ∈ voronoi V v) (hPw : P ∈ voronoi V w)
    (hP1 : dist P u = dist P v) (hP2 : dist P u = dist P w) : FaceData V u v w P := by
  have hc : cross (v - u) (w - u) ≠ 0 := (gram_ne_zero_iff _ _).mp hG
  have huv : u ≠ v := by
    rintro rfl; apply hc; ext i; fin_cases i <;> simp
  have huw : u ≠ w := by
    rintro rfl; apply hc; ext i; fin_cases i <;> simp
  have hvw : v ≠ w := by
    rintro rfl; apply hc; ext i; fin_cases i <;> simp <;> ring
  have d1 := hV u hu v hv huv
  have d2 := hV u hu w hw huw
  have d3 := hV v hv w hw hvw
  obtain ⟨c1, c2, c3⟩ := cc3_coeffs hG hr d1 d2 d3
  obtain ⟨q1, q2, q3⟩ := cc3_mem_voronoi hV hu hv hw hG hr huv huw hvw
  have h8 : ∀ x y : R3, dist (cc3 u v w) x = r3 u v w → dist (cc3 u v w) y = r3 u v w →
      dist x y < Real.sqrt 8 := by
    intro x y hx hy
    have := dist_le_two_r hx hy
    have h2 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h2]
    linarith
  have ru : dist (cc3 u v w) u = r3 u v w := rfl
  have rv := dist_cc3_v hG
  have rw' := dist_cc3_w hG
  refine ⟨hG, c1.le, c2.le, c3.le, q1, q2, q3, hPu, hPv, hPw, hP1, hP2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mid_mem_voronoi hV hu hv (h8 u v ru rv)
  · rw [show mid u v = mid v u by rw [mid, mid, add_comm]]
    exact mid_mem_voronoi hV hv hu (h8 v u rv ru)
  · exact mid_mem_voronoi hV hu hw (h8 u w ru rw')
  · rw [show mid u w = mid w u by rw [mid, mid, add_comm]]
    exact mid_mem_voronoi hV hw hu (h8 w u rw' ru)
  · exact mid_mem_voronoi hV hv hw (h8 v w rv rw')
  · rw [show mid v w = mid w v by rw [mid, mid, add_comm]]
    exact mid_mem_voronoi hV hw hv (h8 w v rw' rv)

/-- The facet cones of the ordered pairs of distinct vertices of a cell. -/
def FacetCover (V : Set R3) (X : Set R3) : Prop :=
  ∃ N : Set R3, volume N = 0 ∧ ∀ x ∈ X, x ∈ N ∨
    ∃ x0 ∈ V ∩ X, ∃ x1 ∈ V ∩ X, x0 ≠ x1 ∧ x ∈ facetCone V x0 x1

/-- **Rogers decomposition of a 3-cell.** -/
theorem rogers3 {V : Set R3} (hV : IsPacking V) {u v w ξ : R3} (h : IsApex V u v w ξ) :
    FacetCover V (tetra u v w ξ) := by
  have hc := h.cross_ne
  have hG := h.gram_ne
  obtain ⟨hu, hv, hw, du, dv, dw, hD, hξ⟩ := h
  have hr := (show IsApex V u v w ξ from ⟨hu, hv, hw, du, dv, dw, hD, hξ⟩).r3_lt
  have hvor : ∀ x, dist ξ x = Real.sqrt 2 → ξ ∈ voronoi V x := by
    intro x hx z hz
    rw [hx, dist_comm]
    exact hξ z hz
  have hF := faceData_of hV hu hv hw hG hr (hvor u du) (hvor v dv) (hvor w dw) (by rw [du, dv])
    (by rw [du, dw])
  have huv : u ≠ v := by rintro rfl; apply hc; ext i; fin_cases i <;> simp
  have huw : u ≠ w := by rintro rfl; apply hc; ext i; fin_cases i <;> simp
  have hvw : v ≠ w := by rintro rfl; apply hc; ext i; fin_cases i <;> simp <;> ring
  refine ⟨faceNull u v w ξ, volume_faceNull u v w ξ, fun x hx => ?_⟩
  have hx' : x ∈ tetra ξ u v w := by
    rw [tetra_swap34, tetra_swap23, tetra_swap12] at hx
    exact hx
  have uX : u ∈ V ∩ tetra u v w ξ := ⟨hu, mem_tetra_a _ _ _ _⟩
  have vX : v ∈ V ∩ tetra u v w ξ := ⟨hv, mem_tetra_b _ _ _ _⟩
  have wX : w ∈ V ∩ tetra u v w ξ := ⟨hw, mem_tetra_c _ _ _ _⟩
  rcases face_rogers hF hx' with h1 | h1
  · exact Or.inl h1
  · right
    simp only [Set.mem_union] at h1
    rcases h1 with ((((h1 | h1) | h1) | h1) | h1) | h1
    · exact ⟨u, uX, v, vX, huv, h1⟩
    · exact ⟨v, vX, u, uX, huv.symm, h1⟩
    · exact ⟨v, vX, w, wX, hvw, h1⟩
    · exact ⟨w, wX, v, vX, hvw.symm, h1⟩
    · exact ⟨u, uX, w, wX, huw, h1⟩
    · exact ⟨w, wX, u, uX, huw.symm, h1⟩

end Kepler.Marchal
