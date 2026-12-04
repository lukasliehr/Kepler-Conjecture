import Kepler.Analytic.Marchal.Circum

/-!
# Marchal cells: definitions (Section 4, Definition `cells`)

We define the Marchal cells of a packing `V` in a *merged* form, which has the same `γ`-sums as the cells of the
text (Lemma `gamma-formulas`) and is easier to handle:

* **4-cells** `tetra a b c d` for the *small tetrahedra* (`IsSmall4`): four points of `V`, affinely independent,
  with circumradius `< √2` (Delaunay simplices of circumradius `< √2`, by Lemma `sqrt2`);
* **3-cells** `tetra u v w ξ` for a triangle `u v w` of points of `V` and an *apex* `ξ` (`IsApex`): `|ξ - u| =
  |ξ - v| = |ξ - w| = √2`, `ξ` not in the plane of the triangle (so its circumradius is `< √2`), and no point of
  `V` is closer than `√2` to `ξ` (this is the point `ξ` of the text, which lies on the Voronoi edge of the triangle);
* **2-cells** `C2 V u w`: for an edge of length `< 2√2`, the double cone `dcone u w` (the text's
  `rc(u, w, a) ∩ rc(w, u, a)`) minus the closed dihedral wedges of the 3- and 4-cells that have `u w` as an edge
  (`Forb`). The text cuts this set further, along Rogers simplices, into several 2-cells; all of them have the same
  edge, the same shape and `γ = α t(y)` additive in the angle `α`, so the cluster sums are unchanged;
* **1-cells** `C1 V u`: the cone of the directions at `u` outside all closed double cones `dcone u w` and outside the
  tangent cones of the 3- and 4-cells at `u`, truncated at radius `√2` (the union of the 1-cells of the text at
  `u`);
* the 0-cells are not needed: `CellSystem` does not require the cells to cover space.

Solid and dihedral angles are defined intrinsically through tangent cones: `sol X v` is the solid angle of the
tangent cone of `X` at `v`, `dih X u v` half the solid angle of the tangent cone at the midpoint of `uv`.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

/-- The tetrahedron (convex hull) of four points, in barycentric coordinates. -/
def tetra (a b c d : R3) : Set R3 :=
  {x | ∃ l0 l1 l2 l3 : ℝ, 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ l0 + l1 + l2 + l3 = 1 ∧
    x = l0 • a + l1 • b + l2 • c + l3 • d}

/-- The closed circular cone at the origin with axis `e` and cosine `a`: `⟨x, e⟩ ≥ a |x| |e|`. -/
def rcone (e : R3) (a : ℝ) : Set R3 := {x | a * (‖x‖ * ‖e‖) ≤ ⟪x, e⟫}

/-- The double cone of the edge `u w`: `rc(u, w, a) ∩ rc(w, u, a)` with `a = |u - w| / √8`. -/
def dcone (u w : R3) : Set R3 :=
  {x | x - u ∈ rcone (w - u) (dist u w / Real.sqrt 8) ∧ x - w ∈ rcone (u - w) (dist u w / Real.sqrt 8)}

/-- The closed dihedral wedge along the line `u w`, spanned by the half-planes through `p` and `q`
(`u + wedgeA (w - u) (p - u) (q - u)`). -/
def wedge (u w p q : R3) : Set R3 :=
  {x | 0 ≤ det3 (w - u) (p - u) (q - u) * det3 (w - u) (x - u) (q - u) ∧
    0 ≤ det3 (w - u) (p - u) (q - u) * det3 (w - u) (p - u) (x - u)}

/-- `ξ` is an apex of a 3-cell over the triangle `u v w` of points of `V`. -/
def IsApex (V : Set R3) (u v w ξ : R3) : Prop :=
  u ∈ V ∧ v ∈ V ∧ w ∈ V ∧ dist ξ u = Real.sqrt 2 ∧ dist ξ v = Real.sqrt 2 ∧ dist ξ w = Real.sqrt 2 ∧
    det3 (v - u) (w - u) (ξ - u) ≠ 0 ∧ ∀ z ∈ V, Real.sqrt 2 ≤ dist z ξ

/-- A small tetrahedron: four affinely independent points of `V` with circumradius `< √2`. -/
def IsSmall4 (V : Set R3) (a b c d : R3) : Prop :=
  a ∈ V ∧ b ∈ V ∧ c ∈ V ∧ d ∈ V ∧ det3 (b - a) (c - a) (d - a) ≠ 0 ∧ r4 a b c d < Real.sqrt 2

/-- The closed wedges of the 3- and 4-cells with edge `u w` (`u w p q` is such a cell). -/
def Forb (V : Set R3) (u w : R3) : Set R3 :=
  {x | ∃ p q : R3, (IsApex V u w p q ∨ IsSmall4 V u w p q) ∧ x ∈ wedge u w p q}

/-- The (merged) 2-cell of the edge `u w`. -/
def C2 (V : Set R3) (u w : R3) : Set R3 := (dcone u w \ Forb V u w) ∪ {u, w}

/-- The directions of the 1-cell at `u`: outside the closed double cones of the edges at `u` and outside the
tangent cones at `u` of the 3- and 4-cells with vertex `u`. -/
def K1 (V : Set R3) (u : R3) : Set R3 :=
  {d | (∀ w ∈ V, w ≠ u → dist u w < Real.sqrt 8 → d ∉ rcone (w - u) (dist u w / Real.sqrt 8)) ∧
    ∀ p q r : R3, (IsApex V u p q r ∨ IsSmall4 V u p q r) → d ∉ triCone (p - u) (q - u) (r - u)}

/-- The (merged) 1-cell of `u`. -/
def C1 (V : Set R3) (u : R3) : Set R3 := {x | x - u ∈ K1 V u ∧ ‖x - u‖ ≤ Real.sqrt 2} ∪ {u}

/-- The Marchal cells. -/
def cells (V : Set R3) : Set (Set R3) :=
  {X | (∃ u ∈ V, X = C1 V u) ∨
    (∃ u ∈ V, ∃ w ∈ V, u ≠ w ∧ dist u w < Real.sqrt 8 ∧ X = C2 V u w) ∨
    (∃ u v w ξ : R3, IsApex V u v w ξ ∧ X = tetra u v w ξ) ∨
    (∃ a b c d : R3, IsSmall4 V a b c d ∧ X = tetra a b c d)}

/-- The tangent cone of a set at a point: the directions along which the set contains a small segment. -/
def tcone (X : Set R3) (x : R3) : Set R3 := {d | ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → x + t • d ∈ X}

/-- The vertex set `V ∩ X` (when finite). -/
noncomputable def verts (V : Set R3) (X : Set R3) : Finset R3 := by
  classical
  exact if h : (V ∩ X).Finite then h.toFinset else ∅

/-- The solid angle of `X` at `v`: the solid angle of its tangent cone. -/
noncomputable def sol (X : Set R3) (v : R3) : ℝ := solid (tcone X v)

/-- The dihedral angle of `X` along `uv`: half the solid angle of its tangent cone at the midpoint. -/
noncomputable def dih (X : Set R3) (u v : R3) : ℝ := solid (tcone X ((1 / 2 : ℝ) • (u + v))) / 2

/-! ## Elementary properties -/

theorem solid_nonneg (K : Set R3) : 0 ≤ solid K := by
  unfold solid
  positivity

theorem sol_nonneg (X : Set R3) (v : R3) : 0 ≤ sol X v := solid_nonneg _

theorem dih_nonneg (X : Set R3) (u v : R3) : 0 ≤ dih X u v := by
  unfold dih
  have := solid_nonneg (tcone X ((1 / 2 : ℝ) • (u + v)))
  linarith

theorem dih_symm (X : Set R3) (u v : R3) : dih X u v = dih X v u := by
  unfold dih
  rw [add_comm]

theorem verts_eq {V X : Set R3} (h : (V ∩ X).Finite) : (verts V X : Set R3) = V ∩ X := by
  classical
  unfold verts
  simp only [dif_pos h, Set.Finite.coe_toFinset]

theorem mem_tetra_a (a b c d : R3) : a ∈ tetra a b c d :=
  ⟨1, 0, 0, 0, by norm_num, le_rfl, le_rfl, le_rfl, by norm_num, by simp⟩

theorem mem_tetra_b (a b c d : R3) : b ∈ tetra a b c d :=
  ⟨0, 1, 0, 0, le_rfl, by norm_num, le_rfl, le_rfl, by norm_num, by simp⟩

theorem mem_tetra_c (a b c d : R3) : c ∈ tetra a b c d :=
  ⟨0, 0, 1, 0, le_rfl, le_rfl, by norm_num, le_rfl, by norm_num, by simp⟩

theorem mem_tetra_d (a b c d : R3) : d ∈ tetra a b c d :=
  ⟨0, 0, 0, 1, le_rfl, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩

/-- An affine function that is `≤ 0` at the four vertices is `≤ 0` on the tetrahedron. -/
theorem tetra_le {a b c d x : R3} (hx : x ∈ tetra a b c d) (f : R3 → ℝ) (k : ℝ)
    (hf : ∀ l0 l1 l2 l3 : ℝ, l0 + l1 + l2 + l3 = 1 →
      f (l0 • a + l1 • b + l2 • c + l3 • d) = l0 * f a + l1 * f b + l2 * f c + l3 * f d)
    (ha : f a ≤ k) (hb : f b ≤ k) (hc : f c ≤ k) (hd : f d ≤ k) : f x ≤ k := by
  obtain ⟨l0, l1, l2, l3, h0, h1, h2, h3, hs, rfl⟩ := hx
  rw [hf l0 l1 l2 l3 hs]
  have e0 : l0 * f a ≤ l0 * k := mul_le_mul_of_nonneg_left ha h0
  have e1 : l1 * f b ≤ l1 * k := mul_le_mul_of_nonneg_left hb h1
  have e2 : l2 * f c ≤ l2 * k := mul_le_mul_of_nonneg_left hc h2
  have e3 : l3 * f d ≤ l3 * k := mul_le_mul_of_nonneg_left hd h3
  have : l0 * k + l1 * k + l2 * k + l3 * k = k := by rw [← add_mul, ← add_mul, ← add_mul, hs, one_mul]
  linarith

/-- The distance from a point of a tetrahedron to `p` is at most the largest distance from a vertex to `p`. -/
theorem tetra_dist_le {a b c d x p : R3} (hx : x ∈ tetra a b c d) {r : ℝ} (ha : dist a p ≤ r)
    (hb : dist b p ≤ r) (hc : dist c p ≤ r) (hd : dist d p ≤ r) : dist x p ≤ r := by
  obtain ⟨l0, l1, l2, l3, h0, h1, h2, h3, hs, rfl⟩ := hx
  have e : l0 • a + l1 • b + l2 • c + l3 • d - p = l0 • (a - p) + l1 • (b - p) + l2 • (c - p) + l3 • (d - p) := by
    have : p = (l0 + l1 + l2 + l3) • p := by rw [hs, one_smul]
    conv_lhs => rw [this]
    simp only [add_smul, smul_sub]
    abel
  rw [dist_eq_norm, e]
  calc ‖l0 • (a - p) + l1 • (b - p) + l2 • (c - p) + l3 • (d - p)‖
      ≤ ‖l0 • (a - p)‖ + ‖l1 • (b - p)‖ + ‖l2 • (c - p)‖ + ‖l3 • (d - p)‖ := norm_add₄_le
    _ = l0 * dist a p + l1 * dist b p + l2 * dist c p + l3 * dist d p := by
        rw [norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1,
          Real.norm_of_nonneg h2, Real.norm_of_nonneg h3, dist_eq_norm, dist_eq_norm, dist_eq_norm,
          dist_eq_norm]
    _ ≤ l0 * r + l1 * r + l2 * r + l3 * r := by gcongr
    _ = r := by rw [← add_mul, ← add_mul, ← add_mul, hs, one_mul]

theorem isCompact_tetra (a b c d : R3) : IsCompact (tetra a b c d) := by
  set S : Set (ℝ × ℝ × ℝ × ℝ) := {l | 0 ≤ l.1 ∧ 0 ≤ l.2.1 ∧ 0 ≤ l.2.2.1 ∧ 0 ≤ l.2.2.2 ∧
    l.1 + l.2.1 + l.2.2.1 + l.2.2.2 = 1} with hS
  have hSc : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · apply IsClosed.inter (isClosed_le continuous_const continuous_fst)
      apply IsClosed.inter (isClosed_le continuous_const (continuous_fst.comp continuous_snd))
      apply IsClosed.inter (isClosed_le continuous_const (continuous_fst.comp (continuous_snd.comp
        continuous_snd)))
      apply IsClosed.inter (isClosed_le continuous_const (continuous_snd.comp (continuous_snd.comp
        continuous_snd)))
      exact isClosed_eq (by fun_prop) continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun l hl => ?_⟩
      obtain ⟨h0, h1, h2, h3, hs⟩ := hl
      rw [mem_closedBall, dist_zero_right]
      simp only [Prod.norm_def, Real.norm_eq_abs]
      refine max_le (by rw [abs_of_nonneg h0]; linarith) (max_le (by rw [abs_of_nonneg h1]; linarith)
        (max_le (by rw [abs_of_nonneg h2]; linarith) (by rw [abs_of_nonneg h3]; linarith)))
  have e : tetra a b c d = (fun l : ℝ × ℝ × ℝ × ℝ => l.1 • a + l.2.1 • b + l.2.2.1 • c + l.2.2.2 • d) '' S := by
    ext x
    constructor
    · rintro ⟨l0, l1, l2, l3, h0, h1, h2, h3, hs, rfl⟩
      exact ⟨(l0, l1, l2, l3), ⟨h0, h1, h2, h3, hs⟩, rfl⟩
    · rintro ⟨l, ⟨h0, h1, h2, h3, hs⟩, rfl⟩
      exact ⟨l.1, l.2.1, l.2.2.1, l.2.2.2, h0, h1, h2, h3, hs, rfl⟩
  rw [e]
  exact hSc.image (by fun_prop)

theorem measurableSet_tetra (a b c d : R3) : MeasurableSet (tetra a b c d) :=
  (isCompact_tetra a b c d).isClosed.measurableSet

end Kepler.Marchal
