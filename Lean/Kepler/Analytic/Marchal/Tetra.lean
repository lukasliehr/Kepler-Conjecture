import Kepler.Analytic.Marchal.Defs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Tetrahedra

* symmetry of `tetra` under permutations, the edge form `a + s (b - a) + t (c - a) + r (d - a)`, convexity;
* `tetra_sub_triCone`, `tcone_tetra`: the tangent cone at a vertex is the trihedral cone of the edges;
* `tetra_sub_wedge`: a tetrahedron lies in the dihedral wedge of each edge;
* `mem_tetra_of_nonacute`: if the vectors from `x` to the four vertices are pairwise non-acute, then `x` lies in
  the tetrahedron (Hahn–Banach separation and `no_four_halfspace`);
* `tetra_stellar`: stellar subdivision from an interior point.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

/-! ## Determinants -/

theorem det3_lin1 (A B C : R3) (s t r : ℝ) : det3 (s • A + t • B + r • C) B C = s * det3 A B C := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem det3_lin2 (A B C : R3) (s t r : ℝ) : det3 A (s • A + t • B + r • C) C = t * det3 A B C := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem det3_lin3 (A B C : R3) (s t r : ℝ) : det3 A B (s • A + t • B + r • C) = r * det3 A B C := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem det3_smul1' (A B C : R3) (k : ℝ) : det3 (k • A) B C = k * det3 A B C := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]
  ring

theorem det3_smul2' (A B C : R3) (k : ℝ) : det3 A (k • B) C = k * det3 A B C := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]
  ring

theorem det3_smul3' (A B C : R3) (k : ℝ) : det3 A B (k • C) = k * det3 A B C := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Cramer's rule in the form `x = κ₁ A + κ₂ B + κ₃ C`. -/
theorem cramer' {A B C : R3} (hD : det3 A B C ≠ 0) (x : R3) :
    x = (det3 x B C / det3 A B C) • A + (det3 A x C / det3 A B C) • B + (det3 A B x / det3 A B C) • C := by
  have h := cramer A B C x
  have e : x = (det3 A B C)⁻¹ • (det3 A B C • x) := by rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
  conv_lhs => rw [e, h]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul]

/-! ## Symmetry and the edge form -/

theorem tetra_swap12 (a b c d : R3) : tetra a b c d = tetra b a c d := by
  ext x
  constructor <;> rintro ⟨l0, l1, l2, l3, h0, h1, h2, h3, hs, rfl⟩ <;>
    exact ⟨l1, l0, l2, l3, h1, h0, h2, h3, by linarith, by abel⟩

theorem tetra_swap23 (a b c d : R3) : tetra a b c d = tetra a c b d := by
  ext x
  constructor <;> rintro ⟨l0, l1, l2, l3, h0, h1, h2, h3, hs, rfl⟩ <;>
    exact ⟨l0, l2, l1, l3, h0, h2, h1, h3, by linarith, by abel⟩

theorem tetra_swap34 (a b c d : R3) : tetra a b c d = tetra a b d c := by
  ext x
  constructor <;> rintro ⟨l0, l1, l2, l3, h0, h1, h2, h3, hs, rfl⟩ <;>
    exact ⟨l0, l1, l3, l2, h0, h1, h3, h2, by linarith, by abel⟩

theorem mem_tetra_iff (a b c d x : R3) : x ∈ tetra a b c d ↔
    ∃ s t r : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ r ∧ s + t + r ≤ 1 ∧ x = a + s • (b - a) + t • (c - a) + r • (d - a) := by
  constructor
  · rintro ⟨l0, l1, l2, l3, h0, h1, h2, h3, hs, rfl⟩
    refine ⟨l1, l2, l3, h1, h2, h3, by linarith, ?_⟩
    have : l0 = 1 - l1 - l2 - l3 := by linarith
    subst this
    simp only [sub_smul, one_smul, smul_sub]
    abel
  · rintro ⟨s, t, r, hs, ht, hr, hsum, rfl⟩
    refine ⟨1 - s - t - r, s, t, r, by linarith, hs, ht, hr, by ring, ?_⟩
    simp only [sub_smul, one_smul, smul_sub]
    abel

theorem convex_tetra (a b c d : R3) : Convex ℝ (tetra a b c d) := by
  intro x hx y hy α β hα hβ hαβ
  obtain ⟨l0, l1, l2, l3, h0, h1, h2, h3, hs, rfl⟩ := hx
  obtain ⟨m0, m1, m2, m3, k0, k1, k2, k3, ks, rfl⟩ := hy
  refine ⟨α * l0 + β * m0, α * l1 + β * m1, α * l2 + β * m2, α * l3 + β * m3, by positivity, by positivity,
    by positivity, by positivity, by linear_combination α * hs + β * ks + hαβ, ?_⟩
  simp only [smul_add, smul_smul, add_smul]
  abel

/-- A tetrahedron lies in every convex set containing its vertices. -/
theorem tetra_subset {a b c d : R3} {S : Set R3} (hS : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) : tetra a b c d ⊆ S := by
  rintro x ⟨l0, l1, l2, l3, h0, h1, h2, h3, hs, rfl⟩
  have := hS.sum_mem (t := (Finset.univ : Finset (Fin 4))) (w := ![l0, l1, l2, l3]) (z := ![a, b, c, d])
    (by intro i _; fin_cases i <;> simp [h0, h1, h2, h3])
    (by simp only [Fin.sum_univ_four]; simpa using hs)
    (by intro i _; fin_cases i <;> simp [ha, hb, hc, hd])
  simpa [Fin.sum_univ_four] using this

/-! ## Tangent cones and wedges -/

theorem triCone_smul {A B C x : R3} (hx : x ∈ triCone A B C) {k : ℝ} (hk : 0 ≤ k) : k • x ∈ triCone A B C := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨?_, ?_, ?_⟩
  · rw [det3_smul1']; nlinarith
  · rw [det3_smul2']; nlinarith
  · rw [det3_smul3']; nlinarith

theorem tetra_sub_triCone {a b c d x : R3} (hx : x ∈ tetra a b c d) :
    x - a ∈ triCone (b - a) (c - a) (d - a) := by
  obtain ⟨s, t, r, hs, ht, hr, -, rfl⟩ := (mem_tetra_iff a b c d x).mp hx
  have e : a + s • (b - a) + t • (c - a) + r • (d - a) - a = s • (b - a) + t • (c - a) + r • (d - a) := by abel
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · rw [det3_lin1]; nlinarith [sq_nonneg (det3 (b - a) (c - a) (d - a))]
  · rw [det3_lin2]; nlinarith [sq_nonneg (det3 (b - a) (c - a) (d - a))]
  · rw [det3_lin3]; nlinarith [sq_nonneg (det3 (b - a) (c - a) (d - a))]

/-- The coordinates of a point of the trihedral cone are nonnegative. -/
theorem triCone_coords {A B C x : R3} (hD : det3 A B C ≠ 0) (hx : x ∈ triCone A B C) :
    0 ≤ det3 x B C / det3 A B C ∧ 0 ≤ det3 A x C / det3 A B C ∧ 0 ≤ det3 A B x / det3 A B C := by
  obtain ⟨h1, h2, h3⟩ := hx
  have hD2 : 0 < det3 A B C ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [show det3 x B C / det3 A B C = det3 A B C * det3 x B C * (det3 A B C ^ 2)⁻¹ by field_simp]
    exact mul_nonneg h1 (by positivity)
  · rw [show det3 A x C / det3 A B C = det3 A B C * det3 A x C * (det3 A B C ^ 2)⁻¹ by field_simp]
    exact mul_nonneg h2 (by positivity)
  · rw [show det3 A B x / det3 A B C = det3 A B C * det3 A B x * (det3 A B C ^ 2)⁻¹ by field_simp]
    exact mul_nonneg h3 (by positivity)

/-- **The tangent cone of a tetrahedron at a vertex** is the trihedral cone of its edges. -/
theorem tcone_tetra {a b c d : R3} (hD : det3 (b - a) (c - a) (d - a) ≠ 0) :
    tcone (tetra a b c d) a = triCone (b - a) (c - a) (d - a) := by
  ext v
  constructor
  · rintro ⟨ε, hε, h⟩
    have h1 := tetra_sub_triCone (h (ε / 2) (by linarith) (by linarith))
    rw [add_sub_cancel_left] at h1
    have h2 := triCone_smul h1 (k := (ε / 2)⁻¹) (by positivity)
    rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h2
  · intro hv
    obtain ⟨k1, k2, k3⟩ := triCone_coords hD hv
    have hc := cramer' hD v
    set s := det3 v (c - a) (d - a) / det3 (b - a) (c - a) (d - a)
    set t := det3 (b - a) v (d - a) / det3 (b - a) (c - a) (d - a)
    set r := det3 (b - a) (c - a) v / det3 (b - a) (c - a) (d - a)
    refine ⟨1 / (s + t + r + 1), by positivity, fun τ hτ hτε => ?_⟩
    rw [mem_tetra_iff]
    have hb : τ * (s + t + r) ≤ 1 := by
      rw [lt_div_iff₀ (by positivity)] at hτε
      nlinarith
    refine ⟨τ * s, τ * t, τ * r, by positivity, by positivity, by positivity, by linarith, ?_⟩
    conv_lhs => rw [hc]
    simp only [smul_add, smul_smul]
    abel

/-- A tetrahedron lies in the dihedral wedge of its edge `a b`. -/
theorem tetra_sub_wedge (a b c d : R3) : tetra a b c d ⊆ wedge a b c d := by
  intro x hx
  obtain ⟨s, t, r, hs, ht, hr, -, rfl⟩ := (mem_tetra_iff a b c d x).mp hx
  have e : a + s • (b - a) + t • (c - a) + r • (d - a) - a = s • (b - a) + t • (c - a) + r • (d - a) := by abel
  refine ⟨?_, ?_⟩
  · rw [e, det3_lin2]; nlinarith [sq_nonneg (det3 (b - a) (c - a) (d - a))]
  · rw [e, det3_lin3]; nlinarith [sq_nonneg (det3 (b - a) (c - a) (d - a))]

/-! ## Points inside a tetrahedron -/

/-- **If the vectors from `x` to the four vertices are pairwise non-acute, then `x` lies in the tetrahedron.** -/
theorem mem_tetra_of_nonacute {a b c d x : R3} (hab : ⟪a - x, b - x⟫ ≤ 0) (hac : ⟪a - x, c - x⟫ ≤ 0)
    (had : ⟪a - x, d - x⟫ ≤ 0) (hbc : ⟪b - x, c - x⟫ ≤ 0) (hbd : ⟪b - x, d - x⟫ ≤ 0)
    (hcd : ⟪c - x, d - x⟫ ≤ 0) : x ∈ tetra a b c d := by
  by_contra hx
  obtain ⟨f, u, hfx, hf⟩ :=
    geometric_hahn_banach_point_closed (convex_tetra a b c d) (isCompact_tetra a b c d).isClosed hx
  set ν := (InnerProductSpace.toDual ℝ R3).symm f
  have key : ∀ y ∈ tetra a b c d, 0 < ⟪ν, y - x⟫ := by
    intro y hy
    rw [inner_sub_right, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    linarith [hf y hy]
  exact no_four_halfspace (key a (mem_tetra_a a b c d)) (key b (mem_tetra_b a b c d))
    (key c (mem_tetra_c a b c d)) (key d (mem_tetra_d a b c d)) hab hac had hbc hbd hcd

/-! ## Stellar subdivision -/

/-- **Stellar subdivision**: if `p` lies in a tetrahedron, every point of it lies in one of the four tetrahedra
obtained by replacing a vertex by `p`. -/
theorem tetra_stellar {a b c d p x : R3} (hp : p ∈ tetra a b c d) (hx : x ∈ tetra a b c d) :
    x ∈ tetra p b c d ∨ x ∈ tetra a p c d ∨ x ∈ tetra a b p d ∨ x ∈ tetra a b c p := by
  obtain ⟨p0, p1, p2, p3, q0, q1, q2, q3, qs, rfl⟩ := hp
  obtain ⟨l0, l1, l2, l3, h0, h1, h2, h3, hs, rfl⟩ := hx
  set P : Fin 4 → ℝ := ![p0, p1, p2, p3] with hP
  set L : Fin 4 → ℝ := ![l0, l1, l2, l3] with hL
  set S := (Finset.univ : Finset (Fin 4)).filter (fun i => 0 < P i)
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have e0 := hne (Finset.mem_univ 0)
    have e1 := hne (Finset.mem_univ 1)
    have e2 := hne (Finset.mem_univ 2)
    have e3 := hne (Finset.mem_univ 3)
    simp [hP] at e0 e1 e2 e3
    linarith
  obtain ⟨i, hiS, hmin⟩ := S.exists_min_image (fun i => L i / P i) hSne
  have hPi : 0 < P i := (Finset.mem_filter.mp hiS).2
  -- the key inequality: `L i * P k ≤ L k * P i` for all `k`
  have hk : ∀ k : Fin 4, L i * P k ≤ L k * P i := by
    intro k
    by_cases hPk : 0 < P k
    · have := hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hPk⟩)
      rw [div_le_div_iff₀ hPi hPk] at this
      linarith
    · have hPk0 : P k = 0 := by
        have : 0 ≤ P k := by fin_cases k <;> simp [hP, q0, q1, q2, q3]
        linarith
      rw [hPk0, mul_zero]
      have : 0 ≤ L k := by fin_cases k <;> simp [hL, h0, h1, h2, h3]
      positivity
  have hLi : 0 ≤ L i := by fin_cases i <;> simp [hL, h0, h1, h2, h3]
  set τ := L i / P i with hτ
  have hτ0 : 0 ≤ τ := by positivity
  -- the new coefficients `L k - τ P k ≥ 0`
  have hc : ∀ k : Fin 4, 0 ≤ L k - τ * P k := by
    intro k
    have := hk k
    rw [hτ, div_mul_eq_mul_div, sub_nonneg, div_le_iff₀ hPi]
    linarith
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  have c3 := hc 3
  simp only [hP, hL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
  have hzero : L i - τ * P i = 0 := by
    rw [hτ, div_mul_cancel₀ _ hPi.ne', sub_self]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · left
    have hz : l0 - τ * p0 = 0 := by simpa [hP, hL] using hzero
    refine ⟨τ, l1 - τ * p1, l2 - τ * p2, l3 - τ * p3, hτ0, c1, c2, c3,
      by linear_combination hs - τ * qs - hz, ?_⟩
    rw [show l0 = τ * p0 by linarith]
    simp only [smul_add, smul_smul, sub_smul]
    abel
  · right; left
    have hz : l1 - τ * p1 = 0 := by simpa [hP, hL] using hzero
    refine ⟨l0 - τ * p0, τ, l2 - τ * p2, l3 - τ * p3, c0, hτ0, c2, c3,
      by linear_combination hs - τ * qs - hz, ?_⟩
    rw [show l1 = τ * p1 by linarith]
    simp only [smul_add, smul_smul, sub_smul]
    abel
  · right; right; left
    have hz : l2 - τ * p2 = 0 := by simpa [hP, hL] using hzero
    refine ⟨l0 - τ * p0, l1 - τ * p1, τ, l3 - τ * p3, c0, c1, hτ0, c3,
      by linear_combination hs - τ * qs - hz, ?_⟩
    rw [show l2 = τ * p2 by linarith]
    simp only [smul_add, smul_smul, sub_smul]
    abel
  · right; right; right
    have hz : l3 - τ * p3 = 0 := by simpa [hP, hL] using hzero
    refine ⟨l0 - τ * p0, l1 - τ * p1, l2 - τ * p2, τ, c0, c1, c2, hτ0,
      by linear_combination hs - τ * qs - hz, ?_⟩
    rw [show l3 = τ * p3 by linarith]
    simp only [smul_add, smul_smul, sub_smul]
    abel

end Kepler.Marchal
