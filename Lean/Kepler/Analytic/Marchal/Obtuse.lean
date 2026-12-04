import Kepler.Analytic.Geom.Girard
import Kepler.Analytic.Geom.Azim

/-!
# Pairwise obtuse vectors (the core of Lemma `sqrt2`)

* `span_of_perp`: three vectors orthogonal to a nonzero vector `n` are linearly dependent: the third is a
  combination of the first two (if those are independent).
* `no_four_obtuse_perp`: four vectors orthogonal to a nonzero vector cannot have pairwise negative inner products
  (four vectors in a plane with pairwise obtuse angles do not exist).
* `no_five_obtuse`: five vectors of `ℝ³` cannot have pairwise negative inner products.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace

/-- The Gram determinant of two vectors is `‖a × b‖²`, hence nonnegative. -/
theorem gram_nonneg (a b : R3) : 0 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  rw [← norm_cross_sq]
  positivity

/-- If `x₁, x₂` make an obtuse angle and some `y` makes obtuse angles with both, then `x₁, x₂` are independent. -/
theorem gram_pos_of_obtuse {x1 x2 y : R3} (h12 : ⟪x1, x2⟫ < 0) (h1 : ⟪x1, y⟫ < 0) (h2 : ⟪x2, y⟫ < 0) :
    0 < ‖x1‖ ^ 2 * ‖x2‖ ^ 2 - ⟪x1, x2⟫ ^ 2 := by
  have hx1 : x1 ≠ 0 := by
    rintro rfl
    simp at h12
  have hn1 : 0 < ‖x1‖ ^ 2 := by positivity
  rcases (gram_nonneg x1 x2).lt_or_eq with h | h
  · exact h
  exfalso
  set t := ⟪x1, x2⟫ / ‖x1‖ ^ 2 with ht
  have ht0 : t < 0 := div_neg_of_neg_of_pos h12 hn1
  have e : ‖x2 - t • x1‖ ^ 2 = (‖x1‖ ^ 2 * ‖x2‖ ^ 2 - ⟪x1, x2⟫ ^ 2) / ‖x1‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm x1 x2, ht]
    field_simp
    ring
  have hz : ‖x2 - t • x1‖ ^ 2 = 0 := by rw [e, ← h, zero_div]
  have hx2 : x2 = t • x1 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz
    rw [norm_eq_zero, sub_eq_zero] at this
    exact this
  rw [hx2, inner_smul_left] at h2
  simp only [conj_trivial] at h2
  nlinarith

/-- `det(x₁, x₂, n)² = ‖n‖² · Gram(x₁, x₂)` when `n ⊥ x₁, x₂`. -/
theorem det3_sq_of_perp {x1 x2 n : R3} (h1 : ⟪x1, n⟫ = 0) (h2 : ⟪x2, n⟫ = 0) :
    det3 x1 x2 n ^ 2 = ‖n‖ ^ 2 * (‖x1‖ ^ 2 * ‖x2‖ ^ 2 - ⟪x1, x2⟫ ^ 2) := by
  rw [det3_eq_inner_cross, ← norm_cross_sq]
  have hc : cross n (cross x1 x2) = 0 := by
    rw [cross_cross, real_inner_comm x2 n, real_inner_comm x1 n, h1, h2, zero_smul, zero_smul, sub_zero]
  have hl := norm_cross_sq n (cross x1 x2)
  rw [hc, norm_zero] at hl
  linarith

/-- **Three vectors orthogonal to `n ≠ 0`**: the third is a combination of the first two (if they are
independent). -/
theorem span_of_perp {n x1 x2 y : R3} (hn : n ≠ 0) (h1 : ⟪x1, n⟫ = 0) (h2 : ⟪x2, n⟫ = 0) (hy : ⟪y, n⟫ = 0)
    (hG : 0 < ‖x1‖ ^ 2 * ‖x2‖ ^ 2 - ⟪x1, x2⟫ ^ 2) : ∃ a b : ℝ, y = a • x1 + b • x2 := by
  set D := det3 x1 x2 n with hD
  have hD2 : D ^ 2 = ‖n‖ ^ 2 * (‖x1‖ ^ 2 * ‖x2‖ ^ 2 - ⟪x1, x2⟫ ^ 2) := det3_sq_of_perp h1 h2
  have hnn : 0 < ‖n‖ ^ 2 := by positivity
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0] at hD2
    nlinarith
  have hc := cramer x1 x2 n y
  -- the coefficient of `n` vanishes
  have hC : det3 x1 x2 y = 0 := by
    have hi := inner_cramer x1 x2 n y n
    rw [real_inner_comm y n, hy, real_inner_comm x1 n, h1, real_inner_comm x2 n, h2,
      real_inner_self_eq_norm_sq] at hi
    have : det3 x1 x2 y * ‖n‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hnn.ne'
  rw [hC, zero_smul, add_zero, ← hD] at hc
  refine ⟨det3 y x2 n / D, det3 x1 y n / D, ?_⟩
  have e1 : y = D⁻¹ • (D • y) := by rw [smul_smul, inv_mul_cancel₀ hD0, one_smul]
  calc y = D⁻¹ • (D • y) := e1
    _ = D⁻¹ • (det3 y x2 n • x1 + det3 x1 y n • x2) := by rw [hc]
    _ = (det3 y x2 n / D) • x1 + (det3 x1 y n / D) • x2 := by
        rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]

/-- The coefficients of a vector making obtuse angles with two independent vectors that make an obtuse angle are
negative. -/
theorem coeffs_neg {x1 x2 y : R3} {a b : ℝ} (hy : y = a • x1 + b • x2) (h12 : ⟪x1, x2⟫ < 0)
    (h1 : ⟪y, x1⟫ < 0) (h2 : ⟪y, x2⟫ < 0) (hG : 0 < ‖x1‖ ^ 2 * ‖x2‖ ^ 2 - ⟪x1, x2⟫ ^ 2) : a < 0 ∧ b < 0 := by
  have hx1 : x1 ≠ 0 := by
    rintro rfl
    simp at h12
  have hx2 : x2 ≠ 0 := by
    rintro rfl
    simp at h12
  have hn1 : 0 < ‖x1‖ ^ 2 := by positivity
  have hn2 : 0 < ‖x2‖ ^ 2 := by positivity
  have e1 : ⟪y, x1⟫ = a * ‖x1‖ ^ 2 + b * ⟪x1, x2⟫ := by
    rw [hy, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm x2 x1]
    simp
  have e2 : ⟪y, x2⟫ = a * ⟪x1, x2⟫ + b * ‖x2‖ ^ 2 := by
    rw [hy, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp
  set g := ⟪x1, x2⟫
  have ha : a * (‖x1‖ ^ 2 * ‖x2‖ ^ 2 - g ^ 2) = ‖x2‖ ^ 2 * ⟪y, x1⟫ - g * ⟪y, x2⟫ := by
    rw [e1, e2]
    ring
  have hb : b * (‖x1‖ ^ 2 * ‖x2‖ ^ 2 - g ^ 2) = ‖x1‖ ^ 2 * ⟪y, x2⟫ - g * ⟪y, x1⟫ := by
    rw [e1, e2]
    ring
  constructor
  · by_contra h
    push Not at h
    have : 0 ≤ a * (‖x1‖ ^ 2 * ‖x2‖ ^ 2 - g ^ 2) := mul_nonneg h hG.le
    nlinarith
  · by_contra h
    push Not at h
    have : 0 ≤ b * (‖x1‖ ^ 2 * ‖x2‖ ^ 2 - g ^ 2) := mul_nonneg h hG.le
    nlinarith

/-- **Four vectors orthogonal to a nonzero vector cannot have pairwise negative inner products.** -/
theorem no_four_obtuse_perp {n x1 x2 x3 x4 : R3} (hn : n ≠ 0)
    (h1 : ⟪x1, n⟫ = 0) (h2 : ⟪x2, n⟫ = 0) (h3 : ⟪x3, n⟫ = 0) (h4 : ⟪x4, n⟫ = 0)
    (h12 : ⟪x1, x2⟫ < 0) (h13 : ⟪x1, x3⟫ < 0) (h14 : ⟪x1, x4⟫ < 0) (h23 : ⟪x2, x3⟫ < 0)
    (h24 : ⟪x2, x4⟫ < 0) (h34 : ⟪x3, x4⟫ < 0) : False := by
  have hG := gram_pos_of_obtuse h12 h13 h23
  obtain ⟨a, b, hab⟩ := span_of_perp hn h1 h2 h3 hG
  obtain ⟨a', b', hab'⟩ := span_of_perp hn h1 h2 h4 hG
  have h31 : ⟪x3, x1⟫ < 0 := by rw [real_inner_comm]; exact h13
  have h32 : ⟪x3, x2⟫ < 0 := by rw [real_inner_comm]; exact h23
  have h41 : ⟪x4, x1⟫ < 0 := by rw [real_inner_comm]; exact h14
  have h42 : ⟪x4, x2⟫ < 0 := by rw [real_inner_comm]; exact h24
  obtain ⟨ha', hb'⟩ := coeffs_neg hab' h12 h41 h42 hG
  have e : ⟪x3, x4⟫ = a' * ⟪x3, x1⟫ + b' * ⟪x3, x2⟫ := by
    rw [hab', inner_add_right, inner_smul_right, inner_smul_right]
  have : 0 < a' * ⟪x3, x1⟫ + b' * ⟪x3, x2⟫ := by nlinarith
  linarith

/-- **Five vectors of `ℝ³` cannot have pairwise negative inner products.** -/
theorem no_five_obtuse {x0 x1 x2 x3 x4 : R3}
    (h01 : ⟪x0, x1⟫ < 0) (h02 : ⟪x0, x2⟫ < 0) (h03 : ⟪x0, x3⟫ < 0) (h04 : ⟪x0, x4⟫ < 0)
    (h12 : ⟪x1, x2⟫ < 0) (h13 : ⟪x1, x3⟫ < 0) (h14 : ⟪x1, x4⟫ < 0) (h23 : ⟪x2, x3⟫ < 0)
    (h24 : ⟪x2, x4⟫ < 0) (h34 : ⟪x3, x4⟫ < 0) : False := by
  have hx0 : x0 ≠ 0 := by
    rintro rfl
    simp at h01
  have hn : 0 < ‖x0‖ ^ 2 := by positivity
  set y : R3 → R3 := fun x => x - (⟪x, x0⟫ / ‖x0‖ ^ 2) • x0 with hy
  have hperp : ∀ x, ⟪y x, x0⟫ = 0 := by
    intro x
    simp only [hy, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp
    ring
  have hprod : ∀ x x', ⟪y x, y x'⟫ = ⟪x, x'⟫ - ⟪x, x0⟫ * ⟪x', x0⟫ / ‖x0‖ ^ 2 := by
    intro x x'
    simp only [hy, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    rw [real_inner_comm x0 x']
    field_simp
    ring
  have key : ∀ x x', ⟪x0, x⟫ < 0 → ⟪x0, x'⟫ < 0 → ⟪x, x'⟫ < 0 → ⟪y x, y x'⟫ < 0 := by
    intro x x' hx hx' hxx'
    rw [hprod]
    rw [real_inner_comm] at hx hx'
    have : 0 < ⟪x, x0⟫ * ⟪x', x0⟫ / ‖x0‖ ^ 2 := div_pos (mul_pos_of_neg_of_neg hx hx') hn
    linarith
  exact no_four_obtuse_perp hx0 (hperp x1) (hperp x2) (hperp x3) (hperp x4)
    (key _ _ h01 h02 h12) (key _ _ h01 h03 h13) (key _ _ h01 h04 h14) (key _ _ h02 h03 h23)
    (key _ _ h02 h04 h24) (key _ _ h03 h04 h34)

/-- **Four pairwise non-acute vectors do not lie in an open half-space**: if `⟨ν, xᵢ⟩ > 0` for four vectors with
pairwise non-positive inner products, contradiction. -/
theorem no_four_halfspace {ν x1 x2 x3 x4 : R3}
    (h1 : 0 < ⟪ν, x1⟫) (h2 : 0 < ⟪ν, x2⟫) (h3 : 0 < ⟪ν, x3⟫) (h4 : 0 < ⟪ν, x4⟫)
    (h12 : ⟪x1, x2⟫ ≤ 0) (h13 : ⟪x1, x3⟫ ≤ 0) (h14 : ⟪x1, x4⟫ ≤ 0) (h23 : ⟪x2, x3⟫ ≤ 0)
    (h24 : ⟪x2, x4⟫ ≤ 0) (h34 : ⟪x3, x4⟫ ≤ 0) : False := by
  have hν : ν ≠ 0 := by
    rintro rfl
    simp at h1
  have hn : 0 < ‖ν‖ ^ 2 := by positivity
  set y : R3 → R3 := fun x => x - (⟪x, ν⟫ / ‖ν‖ ^ 2) • ν with hy
  have hperp : ∀ x, ⟪y x, ν⟫ = 0 := by
    intro x
    simp only [hy, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp
    ring
  have hprod : ∀ x x', ⟪y x, y x'⟫ = ⟪x, x'⟫ - ⟪x, ν⟫ * ⟪x', ν⟫ / ‖ν‖ ^ 2 := by
    intro x x'
    simp only [hy, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    rw [real_inner_comm ν x']
    field_simp
    ring
  have key : ∀ x x', 0 < ⟪ν, x⟫ → 0 < ⟪ν, x'⟫ → ⟪x, x'⟫ ≤ 0 → ⟪y x, y x'⟫ < 0 := by
    intro x x' hx hx' hxx'
    rw [hprod]
    rw [real_inner_comm] at hx hx'
    have : 0 < ⟪x, ν⟫ * ⟪x', ν⟫ / ‖ν‖ ^ 2 := div_pos (mul_pos hx hx') hn
    linarith
  exact no_four_obtuse_perp hν (hperp x1) (hperp x2) (hperp x3) (hperp x4)
    (key _ _ h1 h2 h12) (key _ _ h1 h3 h13) (key _ _ h1 h4 h14) (key _ _ h2 h3 h23)
    (key _ _ h2 h4 h24) (key _ _ h3 h4 h34)

end Kepler.Marchal
