import Kepler.Analytic.Marchal.Tetra

/-!
# Circumcentres: uniqueness; small triangles, small tetrahedra and apexes

* `eq_zero_of_perp3`, `cc3_unique`, `cc4_unique`: a point equidistant from the vertices (and, for a triangle, in its
  plane) is the circumcentre.
* `cc3_coeffs`: the circumcentre of a triangle with sides `≥ 2` and circumradius `< √2` lies in the interior of the
  triangle (such triangles are acute).
* `cc4_mem_tetra`: the circumcentre of a small tetrahedron lies in it.
* For an apex `ξ` of a 3-cell over `u v w` (`IsApex`): the triangle is not degenerate, `cc3 u v w` is the foot of
  `ξ` on its plane, and its circumradius is `< √2` (`apex_r3_lt`).
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

/-- A vector orthogonal to three independent vectors is zero. -/
theorem eq_zero_of_perp3 {A B C x : R3} (hD : det3 A B C ≠ 0) (hA : ⟪x, A⟫ = 0) (hB : ⟪x, B⟫ = 0)
    (hC : ⟪x, C⟫ = 0) : x = 0 := by
  have h := inner_cramer A B C x x
  rw [hA, hB, hC, real_inner_self_eq_norm_sq] at h
  simp only [mul_zero, add_zero] at h
  have : ‖x‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hD
    · exact h'
  exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)

theorem det3_cross_self (a b : R3) : det3 a b (cross a b) = ‖cross a b‖ ^ 2 := by
  rw [det3_eq_inner_cross, real_inner_self_eq_norm_sq]

theorem gram_ne_zero_iff (a b : R3) : gram a b ≠ 0 ↔ cross a b ≠ 0 := by
  rw [gram_eq]
  constructor
  · intro h h0
    rw [h0, norm_zero] at h
    exact h (by norm_num)
  · intro h h0
    exact h (norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h0))

/-- **Uniqueness of the circumcentre of a triangle.** -/
theorem cc3_unique {u v w q : R3} (hG : gram (v - u) (w - u) ≠ 0) (hv : dist q v = dist q u)
    (hw : dist q w = dist q u) (hn : ⟪q - u, cross (v - u) (w - u)⟫ = 0) : q = cc3 u v w := by
  have hc : cross (v - u) (w - u) ≠ 0 := (gram_ne_zero_iff _ _).mp hG
  have hD : det3 (v - u) (w - u) (cross (v - u) (w - u)) ≠ 0 := by
    rw [det3_cross_self]
    positivity
  have h := eq_zero_of_perp3 (x := q - cc3 u v w) hD ?_ ?_ ?_
  · exact sub_eq_zero.mp h
  · have e : q - cc3 u v w = (q - u) - (cc3 u v w - u) := by abel
    rw [e, inner_sub_left, inner_of_dist_eq hv, inner_cc3_a hG, sub_self]
  · have e : q - cc3 u v w = (q - u) - (cc3 u v w - u) := by abel
    rw [e, inner_sub_left, inner_of_dist_eq hw, inner_cc3_b hG, sub_self]
  · have e : q - cc3 u v w = (q - u) - (cc3 u v w - u) := by abel
    rw [e, inner_sub_left, hn, inner_cc3_cross, sub_self]

/-- **Uniqueness of the circumcentre of a tetrahedron.** -/
theorem cc4_unique {u0 u1 u2 u3 p : R3} (hD : det3 (u1 - u0) (u2 - u0) (u3 - u0) ≠ 0)
    (h1 : dist p u1 = dist p u0) (h2 : dist p u2 = dist p u0) (h3 : dist p u3 = dist p u0) :
    p = cc4 u0 u1 u2 u3 := by
  have e : p - cc4 u0 u1 u2 u3 = (p - u0) - (cc4 u0 u1 u2 u3 - u0) := by abel
  have h := eq_zero_of_perp3 (x := p - cc4 u0 u1 u2 u3) hD ?_ ?_ ?_
  · exact sub_eq_zero.mp h
  · rw [e, inner_sub_left, inner_of_dist_eq h1, inner_cc4 hD (Or.inl rfl), sub_self]
  · rw [e, inner_sub_left, inner_of_dist_eq h2, inner_cc4 hD (Or.inr (Or.inl rfl)), sub_self]
  · rw [e, inner_sub_left, inner_of_dist_eq h3, inner_cc4 hD (Or.inr (Or.inr rfl)), sub_self]

/-! ## Small triangles -/

/-- A chord of a circle of radius `r` has length `≤ 2r`. -/
theorem dist_le_two_r {q x y : R3} {r : ℝ} (hx : dist q x = r) (hy : dist q y = r) : dist x y ≤ 2 * r := by
  calc dist x y ≤ dist x q + dist q y := dist_triangle _ _ _
    _ = 2 * r := by rw [dist_comm, hx, hy]; ring

/-- **The circumcentre of a triangle with sides `≥ 2` and circumradius `< √2` lies in its interior.** -/
theorem cc3_coeffs {u v w : R3} (hG : gram (v - u) (w - u) ≠ 0) (hr : r3 u v w < Real.sqrt 2)
    (huv : 2 ≤ dist u v) (huw : 2 ≤ dist u w) (hvw : 2 ≤ dist v w) :
    0 < ‖v - u‖ ^ 2 - ⟪v - u, w - u⟫ ∧ 0 < ‖w - u‖ ^ 2 - ⟪v - u, w - u⟫ ∧ 0 < ⟪v - u, w - u⟫ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r3 u v w := dist_nonneg
  have h8 : ∀ x y : R3, dist (cc3 u v w) x = r3 u v w → dist (cc3 u v w) y = r3 u v w → dist x y ^ 2 < 8 := by
    intro x y hx hy
    have h := dist_le_two_r hx hy
    have h0 : 0 ≤ dist x y := dist_nonneg
    nlinarith [Real.sqrt_nonneg 2]
  have hu : dist (cc3 u v w) u = r3 u v w := rfl
  have hv := dist_cc3_v hG
  have hw := dist_cc3_w hG
  have e1 : ‖v - u‖ = dist u v := by rw [dist_comm, dist_eq_norm]
  have e2 : ‖w - u‖ = dist u w := by rw [dist_comm, dist_eq_norm]
  have e3 : ‖w - v‖ = dist v w := by rw [dist_comm, dist_eq_norm]
  have hpol : ⟪v - u, w - u⟫ = (‖v - u‖ ^ 2 + ‖w - u‖ ^ 2 - ‖w - v‖ ^ 2) / 2 := by
    rw [inner_eq_half, show v - u - (w - u) = -(w - v) by abel, norm_neg]
  rw [hpol, e1, e2, e3]
  have a1 := h8 u v hu hv
  have a2 := h8 u w hu hw
  have a3 := h8 v w hv hw
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-! ## Small tetrahedra -/

/-- **The circumcentre of a small tetrahedron lies in it.** -/
theorem cc4_mem_tetra {a b c d : R3} (hD : det3 (b - a) (c - a) (d - a) ≠ 0) (hr : r4 a b c d < Real.sqrt 2)
    (hab : 2 ≤ dist a b) (hac : 2 ≤ dist a c) (had : 2 ≤ dist a d) (hbc : 2 ≤ dist b c) (hbd : 2 ≤ dist b d)
    (hcd : 2 ≤ dist c d) : cc4 a b c d ∈ tetra a b c d := by
  set p := cc4 a b c d
  have da : dist a p ≤ r4 a b c d := by rw [dist_comm]; exact le_rfl
  have db : dist b p ≤ r4 a b c d := by rw [dist_comm, dist_cc4 hD (Or.inl rfl)]
  have dc : dist c p ≤ r4 a b c d := by rw [dist_comm, dist_cc4 hD (Or.inr (Or.inl rfl))]
  have dd : dist d p ≤ r4 a b c d := by rw [dist_comm, dist_cc4 hD (Or.inr (Or.inr rfl))]
  exact mem_tetra_of_nonacute (inner_neg_of_far hr da db hab).le (inner_neg_of_far hr da dc hac).le
    (inner_neg_of_far hr da dd had).le (inner_neg_of_far hr db dc hbc).le (inner_neg_of_far hr db dd hbd).le
    (inner_neg_of_far hr dc dd hcd).le

/-! ## Apexes -/

section Apex

variable {V : Set R3} {u v w ξ : R3}

theorem IsApex.cross_ne (h : IsApex V u v w ξ) : cross (v - u) (w - u) ≠ 0 := by
  intro h0
  apply h.2.2.2.2.2.2.1
  rw [det3_eq_inner_cross, h0, inner_zero_right]

theorem IsApex.gram_ne (h : IsApex V u v w ξ) : gram (v - u) (w - u) ≠ 0 :=
  (gram_ne_zero_iff _ _).mpr h.cross_ne

/-- The foot of `ξ` on the plane of the triangle. -/
noncomputable def foot (u v w ξ : R3) : R3 :=
  ξ - (⟪ξ - u, cross (v - u) (w - u)⟫ / ‖cross (v - u) (w - u)‖ ^ 2) • cross (v - u) (w - u)

theorem foot_dist_sq {u v w ξ x : R3} (hc : cross (v - u) (w - u) ≠ 0) (hx : x = u ∨ x = v ∨ x = w) :
    dist (foot u v w ξ) x ^ 2 =
      dist ξ x ^ 2 - ⟪ξ - u, cross (v - u) (w - u)⟫ ^ 2 / ‖cross (v - u) (w - u)‖ ^ 2 := by
  set n := cross (v - u) (w - u) with hn
  have hnn : 0 < ‖n‖ ^ 2 := by positivity
  have hxn : ⟪x - u, n⟫ = 0 := by
    rcases hx with rfl | rfl | rfl
    · simp
    · rw [hn]; exact inner_cross_left _ _
    · rw [hn]; exact inner_cross_right _ _
  rw [dist_eq_norm, dist_eq_norm]
  have e : foot u v w ξ - x = (ξ - x) - (⟪ξ - u, n⟫ / ‖n‖ ^ 2) • n := by
    unfold foot; rw [← hn]; abel
  have hξx : ⟪ξ - x, n⟫ = ⟪ξ - u, n⟫ := by
    rw [show ξ - x = (ξ - u) - (x - u) by abel, inner_sub_left, hxn, sub_zero]
  rw [e, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hξx]
  field_simp
  ring

theorem dist_eq_of_sq_eq' {a b c d : R3} (h : dist a b ^ 2 = dist c d ^ 2) : dist a b = dist c d :=
  (pow_left_inj₀ dist_nonneg dist_nonneg (by norm_num : (2 : ℕ) ≠ 0)).mp h

/-- The foot of an apex is the circumcentre of the triangle. -/
theorem IsApex.foot_eq (h : IsApex V u v w ξ) : foot u v w ξ = cc3 u v w := by
  have hc := h.cross_ne
  have hu : dist ξ u = Real.sqrt 2 := h.2.2.2.1
  have hv : dist ξ v = Real.sqrt 2 := h.2.2.2.2.1
  have hw : dist ξ w = Real.sqrt 2 := h.2.2.2.2.2.1
  have e0 := foot_dist_sq (ξ := ξ) hc (Or.inl rfl)
  have e1 := foot_dist_sq (ξ := ξ) hc (Or.inr (Or.inl rfl))
  have e2 := foot_dist_sq (ξ := ξ) hc (Or.inr (Or.inr rfl))
  apply cc3_unique ((gram_ne_zero_iff _ _).mpr hc)
  · apply dist_eq_of_sq_eq'
    rw [e1, e0, hu, hv]
  · apply dist_eq_of_sq_eq'
    rw [e2, e0, hu, hw]
  · set n := cross (v - u) (w - u) with hn
    have hnn : 0 < ‖n‖ ^ 2 := by positivity
    have e : foot u v w ξ - u = (ξ - u) - (⟪ξ - u, n⟫ / ‖n‖ ^ 2) • n := by
      unfold foot; rw [← hn]; abel
    rw [e, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
    ring

/-- The circumradius of the triangle of an apex: `r3² = 2 - ⟨ξ - u, n⟩² / |n|²`, and `r3 < √2`. -/
theorem IsApex.r3_sq (h : IsApex V u v w ξ) :
    r3 u v w ^ 2 = 2 - ⟪ξ - u, cross (v - u) (w - u)⟫ ^ 2 / ‖cross (v - u) (w - u)‖ ^ 2 := by
  have hc := h.cross_ne
  have e := foot_dist_sq (ξ := ξ) hc (Or.inl rfl)
  rw [h.foot_eq, h.2.2.2.1, Real.sq_sqrt (by norm_num)] at e
  rw [r3, e]

theorem IsApex.r3_lt (h : IsApex V u v w ξ) : r3 u v w < Real.sqrt 2 := by
  have hc := h.cross_ne
  have hD := h.2.2.2.2.2.2.1
  have hne : ⟪ξ - u, cross (v - u) (w - u)⟫ ≠ 0 := by
    rw [det3_eq_inner_cross] at hD
    exact hD
  have hpos : 0 < ⟪ξ - u, cross (v - u) (w - u)⟫ ^ 2 / ‖cross (v - u) (w - u)‖ ^ 2 := by positivity
  have e := h.r3_sq
  have h0 : 0 ≤ r3 u v w := dist_nonneg
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- The apex is the circumcentre plus a multiple of the normal: `ξ = cc3 + c n`. -/
theorem IsApex.eq_cc3_add (h : IsApex V u v w ξ) :
    ξ = cc3 u v w + (⟪ξ - u, cross (v - u) (w - u)⟫ / ‖cross (v - u) (w - u)‖ ^ 2) • cross (v - u) (w - u) := by
  rw [← h.foot_eq]
  unfold foot
  abel

end Apex

end Kepler.Marchal
