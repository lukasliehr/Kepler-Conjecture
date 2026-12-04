import Kepler.Analytic.Marchal.Obtuse

/-!
# Circumcentres of triangles and tetrahedra, and Lemma `sqrt2` (nondegeneracy)

Explicit circumcentres in `ℝ³`:

* `cc3 u v w = u + α (v - u) + β (w - u)`, the point of the plane of the triangle equidistant from its vertices
  (if the Gram determinant `gram (v - u) (w - u)` is not zero); `r3` its circumradius;
* `cc4 u₀ u₁ u₂ u₃ = u₀ + (|a|² b × c + |b|² c × a + |c|² a × b) / (2 det(a, b, c))`, `aᵢ = uᵢ - u₀`; `r4`.

**Lemma `sqrt2`** of the text, for the three cases used (`sqrt2_edge`, `sqrt2_tri`, `sqrt2_tet`): if the points
of `S` are at distance `≥ 2` from each other and from `z`, and the circumradius `h(S)` is `< √2`, then
`|z - p| > h(S)` for the circumcentre `p`. The proof: otherwise the vectors from `p` to the points of `S ∪ {z}` would
be pairwise obtuse, which is impossible for four vectors in a plane and for five vectors in space.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace

/-- The Gram determinant `|a|²|b|² - ⟨a, b⟩²`. -/
noncomputable def gram (a b : R3) : ℝ := ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2

theorem gram_eq (a b : R3) : gram a b = ‖cross a b‖ ^ 2 := (norm_cross_sq a b).symm

theorem gram_nonneg' (a b : R3) : 0 ≤ gram a b := gram_nonneg a b

/-- The polarization identity in the form used here. -/
theorem inner_eq_half (x y : R3) : ⟪x, y⟫ = (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) / 2 := by
  rw [norm_sub_sq_real]
  ring

theorem norm_eq_of_sq_eq {x y : R3} (h : ‖x‖ ^ 2 = ‖y‖ ^ 2) : ‖x‖ = ‖y‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).mp h

/-! ## The circumcentre of a triangle -/

/-- The circumcentre of the triangle `u v w`. -/
noncomputable def cc3 (u v w : R3) : R3 :=
  u + (‖w - u‖ ^ 2 * (‖v - u‖ ^ 2 - ⟪v - u, w - u⟫) / (2 * gram (v - u) (w - u))) • (v - u) +
    (‖v - u‖ ^ 2 * (‖w - u‖ ^ 2 - ⟪v - u, w - u⟫) / (2 * gram (v - u) (w - u))) • (w - u)

/-- The circumradius of the triangle `u v w`. -/
noncomputable def r3 (u v w : R3) : ℝ := dist (cc3 u v w) u

theorem cc3_sub (u v w : R3) : cc3 u v w - u =
    (‖w - u‖ ^ 2 * (‖v - u‖ ^ 2 - ⟪v - u, w - u⟫) / (2 * gram (v - u) (w - u))) • (v - u) +
    (‖v - u‖ ^ 2 * (‖w - u‖ ^ 2 - ⟪v - u, w - u⟫) / (2 * gram (v - u) (w - u))) • (w - u) := by
  unfold cc3
  abel

theorem inner_cc3_a {u v w : R3} (hG : gram (v - u) (w - u) ≠ 0) :
    ⟪cc3 u v w - u, v - u⟫ = ‖v - u‖ ^ 2 / 2 := by
  rw [cc3_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm (v - u) (w - u)]
  field_simp
  simp only [gram]
  ring

theorem inner_cc3_b {u v w : R3} (hG : gram (v - u) (w - u) ≠ 0) :
    ⟪cc3 u v w - u, w - u⟫ = ‖w - u‖ ^ 2 / 2 := by
  rw [cc3_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp
  simp only [gram]
  ring

/-- If `⟨q - u, v - u⟩ = |v - u|²/2`, then `q` is equidistant from `u` and `v`. -/
theorem dist_eq_of_inner {q u v : R3} (h : ⟪q - u, v - u⟫ = ‖v - u‖ ^ 2 / 2) : dist q v = dist q u := by
  rw [dist_eq_norm, dist_eq_norm]
  apply norm_eq_of_sq_eq
  have e : q - v = (q - u) - (v - u) := by abel
  rw [e, norm_sub_sq_real, h]
  ring

theorem inner_of_dist_eq {q u v : R3} (h : dist q v = dist q u) : ⟪q - u, v - u⟫ = ‖v - u‖ ^ 2 / 2 := by
  rw [dist_eq_norm, dist_eq_norm] at h
  have e : q - v = (q - u) - (v - u) := by abel
  rw [e] at h
  have h2 : ‖q - u - (v - u)‖ ^ 2 = ‖q - u‖ ^ 2 := by rw [h]
  rw [norm_sub_sq_real] at h2
  linarith

theorem dist_cc3_v {u v w : R3} (hG : gram (v - u) (w - u) ≠ 0) : dist (cc3 u v w) v = r3 u v w :=
  dist_eq_of_inner (inner_cc3_a hG)

theorem dist_cc3_w {u v w : R3} (hG : gram (v - u) (w - u) ≠ 0) : dist (cc3 u v w) w = r3 u v w :=
  dist_eq_of_inner (inner_cc3_b hG)

/-- The circumcentre lies in the plane of the triangle. -/
theorem inner_cc3_cross (u v w : R3) : ⟪cc3 u v w - u, cross (v - u) (w - u)⟫ = 0 := by
  rw [cc3_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_cross_left,
    inner_cross_right, mul_zero, mul_zero, add_zero]

/-- `r3² = |a|² |b|² |b - a|² / (4 gram(a, b))`. -/
theorem r3_sq {u v w : R3} (hG : gram (v - u) (w - u) ≠ 0) :
    r3 u v w ^ 2 = ‖v - u‖ ^ 2 * ‖w - u‖ ^ 2 * ‖w - v‖ ^ 2 / (4 * gram (v - u) (w - u)) := by
  have e1 : r3 u v w ^ 2 = ⟪cc3 u v w - u, cc3 u v w - u⟫ := by
    rw [r3, dist_eq_norm, real_inner_self_eq_norm_sq]
  have e2 : ⟪cc3 u v w - u, cc3 u v w - u⟫ =
      (‖w - u‖ ^ 2 * (‖v - u‖ ^ 2 - ⟪v - u, w - u⟫) / (2 * gram (v - u) (w - u))) * (‖v - u‖ ^ 2 / 2) +
      (‖v - u‖ ^ 2 * (‖w - u‖ ^ 2 - ⟪v - u, w - u⟫) / (2 * gram (v - u) (w - u))) * (‖w - u‖ ^ 2 / 2) := by
    conv_lhs => rw [cc3_sub u v w]
    rw [inner_add_right, inner_smul_right, inner_smul_right, ← cc3_sub, inner_cc3_a hG, inner_cc3_b hG]
  have e3 : ‖w - v‖ ^ 2 = ‖w - u‖ ^ 2 - 2 * ⟪w - u, v - u⟫ + ‖v - u‖ ^ 2 := by
    rw [← norm_sub_sq_real]
    congr 1
    abel_nf
  rw [e1, e2, e3, real_inner_comm (v - u) (w - u)]
  unfold gram at *
  field_simp
  ring

/-! ## The circumcentre of a tetrahedron -/

/-- The circumcentre of the tetrahedron `u₀ u₁ u₂ u₃`. -/
noncomputable def cc4 (u0 u1 u2 u3 : R3) : R3 :=
  u0 + (2 * det3 (u1 - u0) (u2 - u0) (u3 - u0))⁻¹ •
    (‖u1 - u0‖ ^ 2 • cross (u2 - u0) (u3 - u0) + ‖u2 - u0‖ ^ 2 • cross (u3 - u0) (u1 - u0) +
      ‖u3 - u0‖ ^ 2 • cross (u1 - u0) (u2 - u0))

/-- The circumradius of a tetrahedron. -/
noncomputable def r4 (u0 u1 u2 u3 : R3) : ℝ := dist (cc4 u0 u1 u2 u3) u0

theorem det3_cyc' (a b c : R3) : det3 c a b = det3 a b c := by
  simp only [det3]
  ring

theorem inner_cross_left' (a b : R3) : ⟪cross a b, a⟫ = 0 := by
  rw [real_inner_comm]; exact inner_cross_left a b

theorem inner_cross_right' (a b : R3) : ⟪cross a b, b⟫ = 0 := by
  rw [real_inner_comm]; exact inner_cross_right a b

theorem cc4_inner {a b c x : R3} (hD : det3 a b c ≠ 0) (hx : x = a ∨ x = b ∨ x = c) :
    ⟪(2 * det3 a b c)⁻¹ • (‖a‖ ^ 2 • cross b c + ‖b‖ ^ 2 • cross c a + ‖c‖ ^ 2 • cross a b), x⟫ =
      ‖x‖ ^ 2 / 2 := by
  rw [real_inner_smul_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]
  have h1 : ⟪cross b c, a⟫ = det3 a b c := by rw [real_inner_comm, ← det3_eq_inner_cross, det3_cyc]
  have h2 : ⟪cross c a, b⟫ = det3 a b c := by rw [real_inner_comm, ← det3_eq_inner_cross, det3_cyc']
  have h3 : ⟪cross a b, c⟫ = det3 a b c := by rw [real_inner_comm, ← det3_eq_inner_cross]
  rcases hx with rfl | rfl | rfl
  · rw [h1, inner_cross_right' c x, inner_cross_left' x b]
    field_simp
    ring
  · rw [h2, inner_cross_left' x c, inner_cross_right' a x]
    field_simp
    ring
  · rw [h3, inner_cross_right' b x, inner_cross_left' x a]
    field_simp
    ring

theorem inner_cc4 {u0 u1 u2 u3 : R3} (hD : det3 (u1 - u0) (u2 - u0) (u3 - u0) ≠ 0) {x : R3}
    (hx : x = u1 ∨ x = u2 ∨ x = u3) : ⟪cc4 u0 u1 u2 u3 - u0, x - u0⟫ = ‖x - u0‖ ^ 2 / 2 := by
  have e : cc4 u0 u1 u2 u3 - u0 = (2 * det3 (u1 - u0) (u2 - u0) (u3 - u0))⁻¹ •
      (‖u1 - u0‖ ^ 2 • cross (u2 - u0) (u3 - u0) + ‖u2 - u0‖ ^ 2 • cross (u3 - u0) (u1 - u0) +
        ‖u3 - u0‖ ^ 2 • cross (u1 - u0) (u2 - u0)) := by
    unfold cc4
    abel
  rw [e]
  apply cc4_inner hD
  rcases hx with rfl | rfl | rfl <;> simp

theorem dist_cc4 {u0 u1 u2 u3 : R3} (hD : det3 (u1 - u0) (u2 - u0) (u3 - u0) ≠ 0) {x : R3}
    (hx : x = u1 ∨ x = u2 ∨ x = u3) : dist (cc4 u0 u1 u2 u3) x = r4 u0 u1 u2 u3 :=
  dist_eq_of_inner (inner_cc4 hD hx)

/-! ## Lemma `sqrt2` -/

/-- Two points at distance `≥ 2` both within `r < √2` of `p` make an obtuse angle at `p`. -/
theorem inner_neg_of_far {p x y : R3} {r : ℝ} (hr : r < Real.sqrt 2) (hx : dist x p ≤ r) (hy : dist y p ≤ r)
    (hxy : 2 ≤ dist x y) : ⟪x - p, y - p⟫ < 0 := by
  have hr0 : 0 ≤ r := le_trans dist_nonneg hx
  have hs : r ^ 2 < 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  rw [inner_eq_half]
  have e : x - p - (y - p) = x - y := by abel
  rw [e, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
  have h1 : dist x p ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hx 2
  have h2 : dist y p ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hy 2
  have h3 : 4 ≤ dist x y ^ 2 := by nlinarith
  linarith

theorem apollonius (X Y : R3) :
    ‖(1 / 2 : ℝ) • (X + Y)‖ ^ 2 = (‖X‖ ^ 2 + ‖Y‖ ^ 2) / 2 - ‖Y - X‖ ^ 2 / 4 := by
  rw [norm_smul, mul_pow, norm_add_sq_real, norm_sub_sq_real, real_inner_comm X Y, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- **Lemma `sqrt2` for an edge**: a point at distance `≥ 2` from both ends of an edge of length `< 2√2` is farther
from its midpoint than half the length. -/
theorem sqrt2_edge {u w z : R3} (huw : dist u w < 2 * Real.sqrt 2) (hzu : 2 ≤ dist z u) (hzw : 2 ≤ dist z w) :
    dist u w / 2 < dist z ((1 / 2 : ℝ) • (u + w)) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h8 : dist u w ^ 2 < 8 := by
    have h0 : 0 ≤ dist u w := dist_nonneg
    nlinarith [Real.sqrt_nonneg 2]
  -- Apollonius
  have hA : dist z ((1 / 2 : ℝ) • (u + w)) ^ 2 = (dist z u ^ 2 + dist z w ^ 2) / 2 - dist u w ^ 2 / 4 := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have e1 : z - (1 / 2 : ℝ) • (u + w) = (1 / 2 : ℝ) • ((z - u) + (z - w)) := by
      rw [smul_add, smul_add, smul_sub, smul_sub]
      module
    have e2 : u - w = (z - w) - (z - u) := by abel
    rw [e1, e2]
    exact apollonius (z - u) (z - w)
  have h4 : 4 ≤ dist z u ^ 2 := by nlinarith
  have h5 : 4 ≤ dist z w ^ 2 := by nlinarith
  have hpos : 0 ≤ dist z ((1 / 2 : ℝ) • (u + w)) := dist_nonneg
  by_contra h
  push Not at h
  have : dist z ((1 / 2 : ℝ) • (u + w)) ^ 2 ≤ (dist u w / 2) ^ 2 := pow_le_pow_left₀ hpos h 2
  nlinarith

/-- **Lemma `sqrt2` for a triangle.** -/
theorem sqrt2_tri {u v w z : R3} (hG : gram (v - u) (w - u) ≠ 0) (hr : r3 u v w < Real.sqrt 2)
    (huv : 2 ≤ dist u v) (huw : 2 ≤ dist u w) (hvw : 2 ≤ dist v w)
    (hzu : 2 ≤ dist z u) (hzv : 2 ≤ dist z v) (hzw : 2 ≤ dist z w) :
    r3 u v w < dist z (cc3 u v w) := by
  by_contra hc
  push Not at hc
  set q := cc3 u v w with hq
  set r := r3 u v w with hrdef
  set n := cross (v - u) (w - u) with hn
  have hn0 : n ≠ 0 := by
    intro h0
    apply hG
    rw [gram_eq, ← hn, h0, norm_zero]
    norm_num
  have hnn : 0 < ‖n‖ ^ 2 := by positivity
  have hu : dist u q ≤ r := by rw [dist_comm]; exact le_rfl
  have hv : dist v q ≤ r := by rw [dist_comm, hq, dist_cc3_v hG]
  have hw : dist w q ≤ r := by rw [dist_comm, hq, dist_cc3_w hG]
  -- the vectors from `q` are orthogonal to the normal
  have hqn : ⟪q - u, n⟫ = 0 := inner_cc3_cross u v w
  have p1 : ⟪u - q, n⟫ = 0 := by
    rw [show u - q = -(q - u) by abel, inner_neg_left, hqn, neg_zero]
  have p2 : ⟪v - q, n⟫ = 0 := by
    rw [show v - q = (v - u) - (q - u) by abel, inner_sub_left, hqn, hn, inner_cross_left, sub_zero]
  have p3 : ⟪w - q, n⟫ = 0 := by
    rw [show w - q = (w - u) - (q - u) by abel, inner_sub_left, hqn, hn, inner_cross_right, sub_zero]
  set y := (z - q) - (⟪z - q, n⟫ / ‖n‖ ^ 2) • n with hy
  have py : ⟪y, n⟫ = 0 := by
    rw [hy, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp
    ring
  have hyx : ∀ x : R3, ⟪x - q, n⟫ = 0 → ⟪y, x - q⟫ = ⟪z - q, x - q⟫ := by
    intro x hx
    rw [hy, inner_sub_left, inner_smul_left, real_inner_comm (x - q) n, hx]
    simp
  have o12 := inner_neg_of_far hr hu hv huv
  have o13 := inner_neg_of_far hr hu hw huw
  have o23 := inner_neg_of_far hr hv hw hvw
  have o1 := inner_neg_of_far hr hc hu hzu
  have o2 := inner_neg_of_far hr hc hv hzv
  have o3 := inner_neg_of_far hr hc hw hzw
  rw [← hyx u p1] at o1
  rw [← hyx v p2] at o2
  rw [← hyx w p3] at o3
  rw [real_inner_comm] at o1 o2 o3
  exact no_four_obtuse_perp hn0 p1 p2 p3 py o12 o13 o1 o23 o2 o3

/-- **Lemma `sqrt2` for a tetrahedron.** -/
theorem sqrt2_tet {u0 u1 u2 u3 z : R3} (hD : det3 (u1 - u0) (u2 - u0) (u3 - u0) ≠ 0)
    (hr : r4 u0 u1 u2 u3 < Real.sqrt 2)
    (h01 : 2 ≤ dist u0 u1) (h02 : 2 ≤ dist u0 u2) (h03 : 2 ≤ dist u0 u3) (h12 : 2 ≤ dist u1 u2)
    (h13 : 2 ≤ dist u1 u3) (h23 : 2 ≤ dist u2 u3)
    (hz0 : 2 ≤ dist z u0) (hz1 : 2 ≤ dist z u1) (hz2 : 2 ≤ dist z u2) (hz3 : 2 ≤ dist z u3) :
    r4 u0 u1 u2 u3 < dist z (cc4 u0 u1 u2 u3) := by
  by_contra hc
  push Not at hc
  set p := cc4 u0 u1 u2 u3
  set r := r4 u0 u1 u2 u3 with hrdef
  have d0 : dist u0 p ≤ r := by rw [dist_comm]; exact le_rfl
  have d1 : dist u1 p ≤ r := by rw [dist_comm, dist_cc4 hD (Or.inl rfl)]
  have d2 : dist u2 p ≤ r := by rw [dist_comm, dist_cc4 hD (Or.inr (Or.inl rfl))]
  have d3 : dist u3 p ≤ r := by rw [dist_comm, dist_cc4 hD (Or.inr (Or.inr rfl))]
  exact no_five_obtuse (inner_neg_of_far hr hc d0 hz0) (inner_neg_of_far hr hc d1 hz1)
    (inner_neg_of_far hr hc d2 hz2) (inner_neg_of_far hr hc d3 hz3) (inner_neg_of_far hr d0 d1 h01)
    (inner_neg_of_far hr d0 d2 h02) (inner_neg_of_far hr d0 d3 h03) (inner_neg_of_far hr d1 d2 h12)
    (inner_neg_of_far hr d1 d3 h13) (inner_neg_of_far hr d2 d3 h23)

end Kepler.Marchal
