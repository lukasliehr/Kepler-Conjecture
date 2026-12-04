import Kepler.Analytic.Marchal.Bounds

/-!
# The double cone near a vertex is covered by the cells on its edge (4-cells)

`cap_sub_triCone4`: for a 4-cell `tetra u w v z` and a direction `d` of the closed cone `rc(u, w, a)` whose ray
lies in the wedge of the cell along `u w`, `d` lies in the tangent cone of the cell at `u`.

Proof: the circumcentre `p` lies strictly inside the wedge (`cc4_off_face`); split the wedge at `p`. On the side of
`v`, let `ξ` be the point of the Voronoi line of `u w v` beyond `p` at distance `√2` from `u, w, v`; it is within
`√2` of `z` (the power with respect to `z` decreases along the line), hence lies in the 4-cell
(`mem_tetra_of_nonacute`), and `cap_core` with `P = ξ` applies to the sector between `v` and `p`. The other side is
the same with `v, z` exchanged.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

theorem det3_plucker (e f g X Y : R3) :
    det3 e X Y * det3 e f g = det3 e X g * det3 e f Y - det3 e f X * det3 e Y g := by
  simp only [det3]; ring

theorem triCone_swap23 (A B C : R3) : triCone A C B = triCone A B C := by
  ext x
  simp only [triCone, Set.mem_setOf_eq]
  have e1 : det3 A C B = -det3 A B C := by simp only [det3]; ring
  have e2 : det3 x C B = -det3 x B C := by simp only [det3]; ring
  have e3 : det3 A x B = -det3 A B x := by simp only [det3]; ring
  have e4 : det3 A C x = -det3 A x C := by simp only [det3]; ring
  rw [e1, e2, e3, e4, neg_mul_neg, neg_mul_neg, neg_mul_neg]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩

theorem wedge_swap34 (u w p q : R3) : wedge u w q p = wedge u w p q := by
  ext x
  simp only [wedge, Set.mem_setOf_eq]
  have e1 : det3 (w - u) (q - u) (p - u) = -det3 (w - u) (p - u) (q - u) := by simp only [det3]; ring
  have e2 : det3 (w - u) (x - u) (p - u) = -det3 (w - u) (p - u) (x - u) := by simp only [det3]; ring
  have e3 : det3 (w - u) (q - u) (x - u) = -det3 (w - u) (x - u) (q - u) := by simp only [det3]; ring
  rw [e1, e2, e3, neg_mul_neg, neg_mul_neg]
  exact And.comm

theorem triCone_add {A B C x y : R3} (hx : x ∈ triCone A B C) (hy : y ∈ triCone A B C) : x + y ∈ triCone A B C := by
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  have l1 : det3 (x + y) B C = det3 x B C + det3 y B C := by simp only [det3, PiLp.add_apply]; ring
  have l2 : det3 A (x + y) C = det3 A x C + det3 A y C := by simp only [det3, PiLp.add_apply]; ring
  have l3 : det3 A B (x + y) = det3 A B x + det3 A B y := by simp only [det3, PiLp.add_apply]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [l1, mul_add]; linarith
  · rw [l2, mul_add]; linarith
  · rw [l3, mul_add]; linarith

/-- The circumcentre of a small tetrahedron is off the plane of each face. -/
theorem cc4_off_face {V : Set R3} (hV : IsPacking V) {a b c d : R3} (h : IsSmall4 V a b c d) :
    det3 (b - a) (c - a) (cc4 a b c d - a) ≠ 0 := by
  intro h0
  have hD := h.2.2.2.2.1
  have hr := h.2.2.2.2.2
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ne_of_det3_ne hD
  have hn0 : cross (b - a) (c - a) ≠ 0 := cross_ne_of_det3_ne hD
  set n := cross (b - a) (c - a) with hn
  set p := cc4 a b c d
  have hnn : 0 < ‖n‖ ^ 2 := by positivity
  have hp : ⟪p - a, n⟫ = 0 := by rw [hn, ← det3_eq_inner_cross]; exact h0
  have p1 : ⟪a - p, n⟫ = 0 := by rw [show a - p = -(p - a) by abel, inner_neg_left, hp, neg_zero]
  have p2 : ⟪b - p, n⟫ = 0 := by
    rw [show b - p = (b - a) - (p - a) by abel, inner_sub_left, hp, hn, inner_cross_left, sub_zero]
  have p3 : ⟪c - p, n⟫ = 0 := by
    rw [show c - p = (c - a) - (p - a) by abel, inner_sub_left, hp, hn, inner_cross_right, sub_zero]
  set y := (d - p) - (⟪d - p, n⟫ / ‖n‖ ^ 2) • n with hy
  have py : ⟪y, n⟫ = 0 := by
    rw [hy, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp; ring
  have hyx : ∀ x : R3, ⟪x - p, n⟫ = 0 → ⟪y, x - p⟫ = ⟪d - p, x - p⟫ := by
    intro x hx
    rw [hy, inner_sub_left, real_inner_smul_left, real_inner_comm (x - p) n, hx, mul_zero, sub_zero]
  have da : dist a p ≤ r4 a b c d := by rw [dist_comm]; exact le_rfl
  have db : dist b p ≤ r4 a b c d := by rw [dist_comm, small4_dist h (Or.inr (Or.inl rfl))]
  have dc : dist c p ≤ r4 a b c d := by rw [dist_comm, small4_dist h (Or.inr (Or.inr (Or.inl rfl)))]
  have dd : dist d p ≤ r4 a b c d := by rw [dist_comm, small4_dist h (Or.inr (Or.inr (Or.inr rfl)))]
  have hab := two_le_dist hV h.1 h.2.1 n1
  have hac := two_le_dist hV h.1 h.2.2.1 n2
  have had := two_le_dist hV h.1 h.2.2.2.1 n3
  have hbc := two_le_dist hV h.2.1 h.2.2.1 n4
  have hbd := two_le_dist hV h.2.1 h.2.2.2.1 n5
  have hcd := two_le_dist hV h.2.2.1 h.2.2.2.1 n6
  have o1 := inner_neg_of_far hr dd da (by rwa [dist_comm])
  have o2 := inner_neg_of_far hr dd db (by rwa [dist_comm])
  have o3 := inner_neg_of_far hr dd dc (by rwa [dist_comm])
  rw [← hyx a p1] at o1
  rw [← hyx b p2] at o2
  rw [← hyx c p3] at o3
  rw [real_inner_comm] at o1 o2 o3
  exact no_four_obtuse_perp hn0 p1 p2 p3 py (inner_neg_of_far hr da db hab) (inner_neg_of_far hr da dc hac) o1
    (inner_neg_of_far hr db dc hbc) o2 o3

end Kepler.Marchal

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

theorem inner_sub_sub (A B x : R3) : ⟪A - x, B - x⟫ = ⟪A, B⟫ - ⟪x, A⟫ - ⟪x, B⟫ + ⟪x, x⟫ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm x A]; ring

theorem triCone_e {A B C : R3} : A ∈ triCone A B C := by
  have := triCone_of_comb (A := A) (B := B) (C := C) (α := 1) (β := 0) (γ := 0) zero_le_one le_rfl le_rfl
  simpa using this

theorem triCone_f {A B C : R3} : B ∈ triCone A B C := by
  have := triCone_of_comb (A := A) (B := B) (C := C) (α := 0) (β := 1) (γ := 0) le_rfl zero_le_one le_rfl
  simpa using this

set_option maxHeartbeats 4000000 in
/-- One half of the wedge of a 4-cell: the side of `v` with respect to the circumcentre. -/
theorem cap4_half {V : Set R3} (hV : IsPacking V) {u w v z y : R3} (h : IsSmall4 V u w v z)
    (hye : ⟪y, w - u⟫ = ‖w - u‖ ^ 2 / 2) (hy2 : ‖y‖ ^ 2 ≤ 2) (hW : u + y ∈ wedge u w v z)
    (hA : 0 ≤ det3 (w - u) y (z - u) * det3 (w - u) (v - u) (cc4 u w v z - u) -
      det3 (w - u) (v - u) y * det3 (w - u) (cc4 u w v z - u) (z - u)) :
    y ∈ triCone (w - u) (v - u) (z - u) := by
  have hD := h.2.2.2.2.1
  have hR := h.2.2.2.2.2
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ne_of_det3_ne hD
  have hu := h.1
  have hw := h.2.1
  have hv := h.2.2.1
  have hz := h.2.2.2.1
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hoff := cc4_off_face hV h
  have hpT := cc4_mem_tetra hD hR (hV u hu w hw n1) (hV u hu v hv n2) (hV u hu z hz n3) (hV w hw v hv n4)
    (hV w hw z hz n5) (hV v hv z hz n6)
  set e := w - u with he
  set f := v - u with hf
  set g := z - u with hg'
  set p := cc4 u w v z with hp
  set P := p - u with hP
  set D := det3 e f g with hDdef
  have pw : dist p w = dist p u := by rw [hp, small4_dist h (Or.inr (Or.inl rfl))]; rfl
  have pv : dist p v = dist p u := by rw [hp, small4_dist h (Or.inr (Or.inr (Or.inl rfl)))]; rfl
  have pz : dist p z = dist p u := by rw [hp, small4_dist h (Or.inr (Or.inr (Or.inr rfl)))]; rfl
  have hPe : ⟪P, e⟫ = ‖e‖ ^ 2 / 2 := inner_of_dist_eq pw
  have hPf : ⟪P, f⟫ = ‖f‖ ^ 2 / 2 := inner_of_dist_eq pv
  have hc : cross e f ≠ 0 := cross_ne_of_det3_ne hD
  have hG : gram e f ≠ 0 := (gram_ne_zero_iff _ _).mpr hc
  have hr3 : r3 u w v < Real.sqrt 2 := lt_of_le_of_lt (r3_le_of_equidist hc pw pv) hR
  obtain ⟨-, co2, co3⟩ := cc3_coeffs hG hr3 (hV u hu w hw n1) (hV u hu v hv n2) (hV w hw v hv n4)
  set q := cc3 u w v with hq
  set Q := q - u with hQdef
  have hQ := cc3_sub u w v
  set αq := ‖v - u‖ ^ 2 * (‖w - u‖ ^ 2 - ⟪w - u, v - u⟫) / (2 * gram (w - u) (v - u)) with hαq
  set βq := ‖w - u‖ ^ 2 * (‖v - u‖ ^ 2 - ⟪w - u, v - u⟫) / (2 * gram (w - u) (v - u)) with hβq
  have hG0 : 0 < gram e f := lt_of_le_of_ne (gram_nonneg' _ _) (Ne.symm hG)
  have hβq0 : 0 ≤ βq := by rw [hβq]; exact div_nonneg (mul_nonneg (by positivity) co2.le) (by positivity)
  have hQe : ⟪Q, e⟫ = ‖e‖ ^ 2 / 2 := inner_cc3_a hG
  have hQf : ⟪Q, f⟫ = ‖f‖ ^ 2 / 2 := inner_cc3_b hG
  have hPQe : ⟪P - Q, e⟫ = 0 := by rw [inner_sub_left, hPe, hQe, sub_self]
  have hPQf : ⟪P - Q, f⟫ = 0 := by rw [inner_sub_left, hPf, hQf, sub_self]
  have hQ' : Q = αq • e + βq • f := hQ
  have hPQQ : ⟪P - Q, Q⟫ = 0 := by
    have : ⟪P - Q, Q⟫ = ⟪P - Q, αq • e + βq • f⟫ := congrArg (fun t => ⟪P - Q, t⟫) hQ'
    rw [this, inner_add_right, real_inner_smul_right, real_inner_smul_right, hPQe, hPQf]
    ring
  have hP2 : ‖P‖ ^ 2 = r4 u w v z ^ 2 := by rw [hP, ← dist_eq_norm]; rfl
  have hQ2 : ‖Q‖ ^ 2 = r3 u w v ^ 2 := by rw [hQdef, ← dist_eq_norm]; rfl
  have hPQ2 : ‖P - Q‖ ^ 2 = r4 u w v z ^ 2 - r3 u w v ^ 2 := by
    have e1 : ‖P‖ ^ 2 = ‖Q + (P - Q)‖ ^ 2 := by congr 1; abel_nf
    rw [norm_add_sq_real, real_inner_comm, hPQQ, hP2, hQ2] at e1
    linarith
  have hDQ : det3 e f Q = 0 := by
    rw [hQ']; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hPQ0 : 0 < ‖P - Q‖ ^ 2 := by
    have : P - Q ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      apply hoff
      rw [h0, hDQ]
    positivity
  have hr4 : r4 u w v z ^ 2 < 2 := small4_r_sq h
  set lam := Real.sqrt ((2 - r3 u w v ^ 2) / ‖P - Q‖ ^ 2) with hlam
  have hlam2 : lam ^ 2 = (2 - r3 u w v ^ 2) / ‖P - Q‖ ^ 2 := Real.sq_sqrt (by
    apply div_nonneg _ hPQ0.le
    have h0 : 0 ≤ r3 u w v := dist_nonneg
    nlinarith [Real.sqrt_nonneg 2])
  have hlam1 : 1 ≤ lam := by
    rw [hlam, Real.one_le_sqrt, le_div_iff₀ hPQ0, hPQ2]
    linarith
  set x := lam • P - (lam - 1) • Q with hx
  have hx' : x = Q + lam • (P - Q) := by rw [hx]; module
  have hx2 : ‖x‖ ^ 2 = 2 := by
    rw [hx', norm_add_sq_real, real_inner_smul_right, real_inner_comm, hPQQ, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, hlam2, hQ2, div_mul_cancel₀ _ hPQ0.ne']
    ring
  have hxe : ⟪x, e⟫ = ‖e‖ ^ 2 / 2 := by
    rw [hx, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hPe, hQe]; ring
  have hxf : ⟪x, f⟫ = ‖f‖ ^ 2 / 2 := by
    rw [hx, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hPf, hQf]; ring
  -- `ξ = u + x` is within `√2` of `z`
  have hφ0 : 0 < ‖Q - g‖ ^ 2 - ‖Q‖ ^ 2 := by
    have := sqrt2_tri hG hr3 (hV u hu w hw n1) (hV u hu v hv n2) (hV w hw v hv n4) (hV z hz u hu n3.symm)
      (hV z hz w hw n5.symm) (hV z hz v hv n6.symm)
    rw [hQ2, show Q - g = q - z by rw [hQdef, hg']; abel, ← dist_eq_norm, dist_comm]
    have h0 : 0 ≤ r3 u w v := dist_nonneg
    nlinarith
  have hφ1 : ‖P - g‖ ^ 2 - ‖P‖ ^ 2 = 0 := by
    rw [show P - g = p - z by rw [hP, hg']; abel, hP, ← dist_eq_norm, ← dist_eq_norm, pz]; ring
  have hxg : ‖x - g‖ ^ 2 ≤ 2 := by
    have key : ∀ t : ℝ, ‖Q + t • (P - Q) - g‖ ^ 2 - ‖Q + t • (P - Q)‖ ^ 2 =
        (‖Q - g‖ ^ 2 - ‖Q‖ ^ 2) - 2 * t * ⟪P - Q, g⟫ := by
      intro t
      rw [norm_sub_sq_real (Q + t • (P - Q)) g, norm_sub_sq_real Q g, inner_add_left, real_inner_smul_left]
      ring
    have k1 := key 1
    rw [one_smul, show Q + (P - Q) = P by abel] at k1
    rw [hφ1] at k1
    have kl := key lam
    rw [← hx'] at kl
    have : ‖x - g‖ ^ 2 - ‖x‖ ^ 2 ≤ 0 := by
      rw [kl]; nlinarith
    linarith
  have hE4 : 4 ≤ ‖e‖ ^ 2 := by rw [he, ← dist_eq_norm, dist_comm]; nlinarith [hV u hu w hw n1]
  have hF4 : 4 ≤ ‖f‖ ^ 2 := by rw [hf, ← dist_eq_norm, dist_comm]; nlinarith [hV u hu v hv n2]
  have hG4 : 4 ≤ ‖g‖ ^ 2 := by rw [hg', ← dist_eq_norm, dist_comm]; nlinarith [hV u hu z hz n3]
  have hef : 4 ≤ ‖e - f‖ ^ 2 := by
    rw [he, hf, show w - u - (v - u) = w - v by abel, ← dist_eq_norm]; nlinarith [hV w hw v hv n4]
  have heg : 4 ≤ ‖e - g‖ ^ 2 := by
    rw [he, hg', show w - u - (z - u) = w - z by abel, ← dist_eq_norm]; nlinarith [hV w hw z hz n5]
  have hfg : 4 ≤ ‖f - g‖ ^ 2 := by
    rw [hf, hg', show v - u - (z - u) = v - z by abel, ← dist_eq_norm]; nlinarith [hV v hv z hz n6]
  have hxgi : ‖g‖ ^ 2 / 2 ≤ ⟪x, g⟫ := by
    rw [norm_sub_sq_real] at hxg; linarith
  have hξT : u + x ∈ tetra u w v z := by
    have a1 : u - (u + x) = -x := by abel
    have a2 : w - (u + x) = e - x := by rw [he]; abel
    have a3 : v - (u + x) = f - x := by rw [hf]; abel
    have a4 : z - (u + x) = g - x := by rw [hg']; abel
    have ix : ⟪x, x⟫ = 2 := by rw [real_inner_self_eq_norm_sq, hx2]
    have iex : ⟪e, x⟫ = ‖e‖ ^ 2 / 2 := by rw [real_inner_comm]; exact hxe
    have ifx : ⟪f, x⟫ = ‖f‖ ^ 2 / 2 := by rw [real_inner_comm]; exact hxf
    have igx : ‖g‖ ^ 2 / 2 ≤ ⟪g, x⟫ := by rw [real_inner_comm]; exact hxgi
    have nef : ‖e - f‖ ^ 2 = ‖e‖ ^ 2 - 2 * ⟪e, f⟫ + ‖f‖ ^ 2 := norm_sub_sq_real e f
    have neg : ‖e - g‖ ^ 2 = ‖e‖ ^ 2 - 2 * ⟪e, g⟫ + ‖g‖ ^ 2 := norm_sub_sq_real e g
    have nfg : ‖f - g‖ ^ 2 = ‖f‖ ^ 2 - 2 * ⟪f, g⟫ + ‖g‖ ^ 2 := norm_sub_sq_real f g
    refine mem_tetra_of_nonacute ?_ ?_ ?_ ?_ ?_ ?_
    · rw [a1, a2, inner_neg_left, inner_sub_right, hxe, ix]; linarith
    · rw [a1, a3, inner_neg_left, inner_sub_right, hxf, ix]; linarith
    · rw [a1, a4, inner_neg_left, inner_sub_right, ix, real_inner_comm]; linarith
    · rw [a2, a3, inner_sub_sub, hxe, hxf, ix]; linarith
    · rw [a2, a4, inner_sub_sub, hxe, ix]; linarith
    · rw [a3, a4, inner_sub_sub, hxf, ix]; linarith
  have hxT : x ∈ triCone e f g := by
    have := tetra_sub_triCone hξT
    rwa [add_sub_cancel_left] at this
  have hlam0 : 0 < lam := by linarith
  have hDx : det3 e f x = lam * det3 e f P := by
    rw [hx, hQ']; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hDx0 : det3 e f x ≠ 0 := by rw [hDx]; exact mul_ne_zero hlam0.ne' hoff
  -- the wedge conditions
  obtain ⟨w1, w2⟩ := hW
  rw [add_sub_cancel_left] at w1 w2
  have hpW := tetra_sub_wedge u w v z hpT
  obtain ⟨s0, s1⟩ := hpW
  have hpl := det3_plucker e f g y P
  have s2 : 0 ≤ D * det3 e y P := by rw [mul_comm]; rw [hpl]; exact hA
  have hD2 : 0 < D ^ 2 := by positivity
  have m1 : 0 ≤ det3 e f P * det3 e y P := by
    have e1 : D ^ 2 * (det3 e f P * det3 e y P) = (D * det3 e f P) * (D * det3 e y P) := by ring
    have : 0 ≤ D ^ 2 * (det3 e f P * det3 e y P) := by rw [e1]; exact mul_nonneg s1 s2
    by_contra hc'
    push Not at hc'
    have := mul_neg_of_pos_of_neg hD2 hc'
    linarith
  have m2 : 0 ≤ det3 e f P * det3 e f y := by
    have e1 : D ^ 2 * (det3 e f P * det3 e f y) = (D * det3 e f P) * (D * det3 e f y) := by ring
    have : 0 ≤ D ^ 2 * (det3 e f P * det3 e f y) := by rw [e1]; exact mul_nonneg s1 w2
    by_contra hc'
    push Not at hc'
    have := mul_neg_of_pos_of_neg hD2 hc'
    linarith
  have hi1 : det3 e y x = lam * det3 e y P + (lam - 1) * βq * det3 e f y := by
    rw [hx, hQ']; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hw1' : 0 ≤ det3 e f x * det3 e y x := by
    rw [hDx, hi1]
    have h1 : 0 ≤ lam - 1 := by linarith
    have : lam * det3 e f P * (lam * det3 e y P + (lam - 1) * βq * det3 e f y) =
        lam ^ 2 * (det3 e f P * det3 e y P) + lam * (lam - 1) * βq * (det3 e f P * det3 e f y) := by ring
    rw [this]
    have := mul_nonneg (mul_nonneg (mul_nonneg hlam0.le h1) hβq0) m2
    have := mul_nonneg (sq_nonneg lam) m1
    linarith
  have hw2' : 0 ≤ det3 e f x * det3 e f y := by
    rw [hDx, mul_assoc]; exact mul_nonneg hlam0.le m2
  have hE8 : ‖e‖ ^ 2 < 8 := by
    have := dist_le_two_r (q := p) (x := u) (y := w) rfl (by rw [pw])
    rw [dist_comm, dist_eq_norm, ← he] at this
    have h0 : 0 ≤ r4 u w v z := dist_nonneg
    have h1 : ‖e‖ ^ 2 ≤ (2 * dist p u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    have h2 : dist p u ^ 2 < 2 := hr4
    nlinarith
  have hfe : 4 ≤ ‖f - e‖ ^ 2 := by rw [norm_sub_rev]; exact hef
  obtain ⟨α, β, γ, hα, hβ, hγ, hy⟩ := cap_core hE4 hE8 hF4 hfe (by rw [real_inner_comm]; exact co3) hx2 hxe
    hxf hDx0 hye hy2 hw1' hw2'
  rw [hy]
  exact triCone_add (triCone_add (triCone_smul triCone_e hα) (triCone_smul triCone_f hβ)) (triCone_smul hxT hγ)

end Kepler.Marchal
