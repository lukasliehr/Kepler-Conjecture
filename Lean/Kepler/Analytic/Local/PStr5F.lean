import Kepler.Analytic.Local.PStr5L2

/-!
# `P5str`: the two vertices opposite to the straight vertex are far apart (Section 7)

Let `S = α A + β B` (`α, β > 0`) be straight, `C` a point with `|B - C| = 2`, `|S - C| ≥ 3.01`, and `D` a point with
`|A - D| = 2`, `|S - D| ≥ 3.01` (norms in `[2, 2h₀]`, `|S - A|, |S - B|` standard). Project onto the unit vector `u`
in the plane `0, A, B` orthogonal to `S` (pointing to `B`): `⟨C, u⟩ ≥ 1.03` and `⟨D, u⟩ ≤ -1.03` if `|S| = 2` or the
edge at `S` towards `B` (resp. `A`) is `2` (`ps_side`, `ps_side_poly`; the exact minima are `1.078`, `1.080`).

**`ps5_CD`**: if `|S| = 2` or both edges at `S` are `2`, then `|C - D| ≥ 2.06 > 2`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 4000000 in
/-- The polynomial core: `x = |S|²`, `y = |B|²`, `z = |C|²`, `t = |S - B|²`, `q = ⟨C, S⟩`. -/
theorem ps_side_poly {x y z t q : ℝ} (hx : 4 ≤ x ∧ x ≤ 6.3504) (hy : 4 ≤ y ∧ y ≤ 6.3504) (hz : 4 ≤ z ∧ z ≤ 6.3504)
    (ht : 4 ≤ t ∧ t ≤ 6.3504) (hq : 2 * q ≤ x + z - 9.0601) (hxt : x = 4 ∨ t = 4) :
    0 < x * ((y + z - 4) / 2) - (x + y - t) / 2 * q ∧
      1.03 ^ 2 * x * (x * y - ((x + y - t) / 2) ^ 2) ≤ (x * ((y + z - 4) / 2) - (x + y - t) / 2 * q) ^ 2 := by
  set p := (x + y - t) / 2 with hp
  have hp0 : 0.8248 ≤ p := by rw [hp]; linarith [ht.2, hx.1, hy.1]
  -- replace `q` by its bound and `z` by `4`
  set L4 := x * y / 2 - p * (x - 5.0601) / 2 with hL4
  have hL : L4 ≤ x * ((y + z - 4) / 2) - p * q := by
    have h1 : p * (2 * q) ≤ p * (x + z - 9.0601) := mul_le_mul_of_nonneg_left hq (by linarith)
    have h2 : 0 ≤ (z - 4) * (x - p) := mul_nonneg (by linarith [hz.1]) (by rw [hp]; linarith [ht.1, hy.2, hx.1])
    rw [hL4]; nlinarith
  have hM : 0 ≤ x * y - p ^ 2 := by
    rw [hp]; nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hy.1), sq_nonneg (x - y),
      mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.1)]
  have key : 0 < L4 ∧ 1.03 ^ 2 * x * (x * y - p ^ 2) ≤ L4 ^ 2 := by
    rcases hxt with rfl | rfl
    · -- `x = 4`: `L4 = 2 y + 0.53005 p`, `M = 4 y - p²`
      have e : L4 = 2 * y + 0.53005 * p := by rw [hL4]; ring
      rw [e]
      have hp1 : 2 * p ≥ y - 2.3504 := by rw [hp]; linarith [ht.2]
      constructor
      · nlinarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hy.1) (sub_nonneg.2 hy.1), mul_nonneg (sub_nonneg.2 hy.1)
          (show (0 : ℝ) ≤ p - 0.8248 by linarith), mul_nonneg (show (0 : ℝ) ≤ p - 0.8248 by linarith)
          (show (0 : ℝ) ≤ p - 0.8248 by linarith)]
    · -- `t = 4`: `p = (x + y - 4)/2`
      have e : 4 * L4 = x * y - x ^ 2 + 9.0601 * x + 5.0601 * y - 20.2404 := by rw [hL4, hp]; ring
      have eM : 4 * (x * y - p ^ 2) = -(x - y) ^ 2 + 8 * (x + y) - 16 := by rw [hp]; ring
      have a1 := sub_nonneg.2 hx.1
      have a2 := sub_nonneg.2 hx.2
      have b1 := sub_nonneg.2 hy.1
      have b2 := sub_nonneg.2 hy.2
      constructor
      · nlinarith [mul_nonneg a1 b1, mul_nonneg a2 b1, mul_nonneg a1 b2, mul_nonneg a2 b2]
      · have h4L : 0 < 4 * L4 := by nlinarith [mul_nonneg a1 b1, mul_nonneg a2 b1, mul_nonneg a1 b2, mul_nonneg a2 b2]
        suffices hs : 4 * 1.03 ^ 2 * x * (4 * (x * y - p ^ 2)) ≤ (4 * L4) ^ 2 by nlinarith
        rw [e, eM]
        nlinarith [mul_nonneg a1 b1, mul_nonneg a2 b1, mul_nonneg a1 b2, mul_nonneg a2 b2,
          mul_nonneg (mul_nonneg a1 b1) b1, mul_nonneg (mul_nonneg a1 b1) a1, mul_nonneg (mul_nonneg a2 b2) b2,
          mul_nonneg (mul_nonneg a2 b2) a2, mul_nonneg (mul_nonneg a1 a2) b1, mul_nonneg (mul_nonneg a1 a2) b2,
          mul_nonneg (mul_nonneg b1 b2) a1, mul_nonneg (mul_nonneg b1 b2) a2, mul_nonneg a1 a2, mul_nonneg b1 b2,
          mul_nonneg (mul_nonneg a1 b1) (mul_nonneg a1 b1), mul_nonneg (mul_nonneg a2 b1) (mul_nonneg a2 b1)]
  obtain ⟨k1, k2⟩ := key
  refine ⟨lt_of_lt_of_le k1 hL, le_trans k2 ?_⟩
  exact pow_le_pow_left₀ k1.le hL 2

set_option maxHeartbeats 2000000 in
/-- **One side**: `⟨C, perpTo S B⟩ ≥ 1.03 |perpTo S B|` if `|S| = 2` or `|S - B| = 2`. -/
theorem ps_side {S B C : R3} (nS : 2 ≤ ‖S‖ ∧ ‖S‖ ≤ 2 * h0) (nB : 2 ≤ ‖B‖ ∧ ‖B‖ ≤ 2 * h0)
    (nC : 2 ≤ ‖C‖ ∧ ‖C‖ ≤ 2 * h0) (hSB : 2 ≤ dist S B ∧ dist S B ≤ 2 * h0) (hBC : dist B C = 2)
    (hSC : 3.01 ≤ dist S C) (hc : ‖S‖ = 2 ∨ dist S B = 2) :
    1.03 * ‖perpTo S B‖ ≤ ⟪C, perpTo S B⟫ := by
  have hh : h0 = 1.26 := rfl
  have hS0 : S ≠ 0 := fun h => by rw [h, norm_zero] at nS; linarith [nS.1]
  have hx := norm_sq_box nS.1 nS.2
  have hy := norm_sq_box nB.1 nB.2
  have hz := norm_sq_box nC.1 nC.2
  have ht : 4 ≤ dist S B ^ 2 ∧ dist S B ^ 2 ≤ 6.3504 := by
    have h2 := hSB.2
    rw [hh] at h2
    constructor <;> nlinarith [hSB.1, dist_nonneg (x := S) (y := B)]
  have dSB : dist S B ^ 2 = ‖S‖ ^ 2 - 2 * ⟪S, B⟫ + ‖B‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dBC : dist B C ^ 2 = ‖B‖ ^ 2 - 2 * ⟪B, C⟫ + ‖C‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dSC : dist S C ^ 2 = ‖S‖ ^ 2 - 2 * ⟪S, C⟫ + ‖C‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have hq : 2 * ⟪C, S⟫ ≤ ‖S‖ ^ 2 + ‖C‖ ^ 2 - 9.0601 := by
    rw [real_inner_comm]; nlinarith [dist_nonneg (x := S) (y := C)]
  have er : ⟪C, B⟫ = (‖B‖ ^ 2 + ‖C‖ ^ 2 - 4) / 2 := by rw [real_inner_comm]; rw [hBC] at dBC; linarith
  have ep : ⟪S, B⟫ = (‖S‖ ^ 2 + ‖B‖ ^ 2 - dist S B ^ 2) / 2 := by linarith
  have hxt : ‖S‖ ^ 2 = 4 ∨ dist S B ^ 2 = 4 := by
    rcases hc with h | h
    · left; rw [h]; norm_num
    · right; rw [h]; norm_num
  obtain ⟨k1, k2⟩ := ps_side_poly hx hy hz ht hq hxt
  -- the projection
  have hx0 : 0 < ‖S‖ ^ 2 := by linarith [hx.1]
  have eI : ⟪C, perpTo S B⟫ = (‖S‖ ^ 2 * ((‖B‖ ^ 2 + ‖C‖ ^ 2 - 4) / 2) -
      (‖S‖ ^ 2 + ‖B‖ ^ 2 - dist S B ^ 2) / 2 * ⟪C, S⟫) / ‖S‖ ^ 2 := by
    unfold perpTo
    rw [inner_sub_right, real_inner_smul_right, er, ep]
    field_simp
  have eN : ‖perpTo S B‖ ^ 2 = (‖S‖ ^ 2 * ‖B‖ ^ 2 - ((‖S‖ ^ 2 + ‖B‖ ^ 2 - dist S B ^ 2) / 2) ^ 2) / ‖S‖ ^ 2 := by
    rw [norm_perpTo_sq S B hS0, ep]
  set Lq := ‖S‖ ^ 2 * ((‖B‖ ^ 2 + ‖C‖ ^ 2 - 4) / 2) - (‖S‖ ^ 2 + ‖B‖ ^ 2 - dist S B ^ 2) / 2 * ⟪C, S⟫ with hLq
  have hI0 : 0 < ⟪C, perpTo S B⟫ := by rw [eI]; exact div_pos k1 hx0
  set M := ‖S‖ ^ 2 * ‖B‖ ^ 2 - ((‖S‖ ^ 2 + ‖B‖ ^ 2 - dist S B ^ 2) / 2) ^ 2 with hMdef
  have hsq : (1.03 * ‖perpTo S B‖) ^ 2 ≤ ⟪C, perpTo S B⟫ ^ 2 := by
    have e1 : (1.03 * ‖perpTo S B‖) ^ 2 = 1.03 ^ 2 * ‖S‖ ^ 2 * M / (‖S‖ ^ 2) ^ 2 := by
      rw [mul_pow, eN]; field_simp
    have e2 : ⟪C, perpTo S B⟫ ^ 2 = Lq ^ 2 / (‖S‖ ^ 2) ^ 2 := by rw [eI, div_pow]
    rw [e1, e2]
    exact div_le_div_of_nonneg_right k2 (by positivity)
  have h1 : 0 ≤ 1.03 * ‖perpTo S B‖ := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The two vertices opposite to the straight vertex are far apart.** -/
theorem ps5_CD {A S B C D : R3} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hS : S = α • A + β • B)
    (nA : 2 ≤ ‖A‖ ∧ ‖A‖ ≤ 2 * h0) (nB : 2 ≤ ‖B‖ ∧ ‖B‖ ≤ 2 * h0) (nS : 2 ≤ ‖S‖ ∧ ‖S‖ ≤ 2 * h0)
    (nC : 2 ≤ ‖C‖ ∧ ‖C‖ ≤ 2 * h0) (nD : 2 ≤ ‖D‖ ∧ ‖D‖ ≤ 2 * h0)
    (hSA : 2 ≤ dist S A ∧ dist S A ≤ 2 * h0) (hSB : 2 ≤ dist S B ∧ dist S B ≤ 2 * h0)
    (hBC : dist B C = 2) (hAD : dist A D = 2) (hSC : 3.01 ≤ dist S C) (hSD : 3.01 ≤ dist S D)
    (hc : ‖S‖ = 2 ∨ (dist S A = 2 ∧ dist S B = 2)) : 2 < dist C D := by
  have hS0 : S ≠ 0 := fun h => by rw [h, norm_zero] at nS; linarith [nS.1]
  have kC := ps_side nS nB nC hSB hBC hSC (by rcases hc with h | h; exact Or.inl h; exact Or.inr h.2)
  have kD := ps_side nS nA nD hSA hAD hSD (by rcases hc with h | h; exact Or.inl h; exact Or.inr h.1)
  -- `perpTo S A = (-β/α) perpTo S B`
  have hpa := qs_perp_straight hα.ne' hS hS0
  have h252 : (2 : ℝ) * h0 = 2.52 := by norm_num [show h0 = 1.26 from rfl]
  have iSB : Indep2 S B := SCS.indep_of_dist nS.1 nS.2 nB.1 nB.2 hSB.1 (by linarith [hSB.2])
  have hu0 : 0 < ‖perpTo S B‖ := norm_pos_iff.mpr (perpTo_ne_zero iSB)
  have hneg : -β / α < 0 := by rw [neg_div]; exact neg_neg_of_pos (div_pos hβ hα)
  rw [hpa, norm_smul, real_inner_smul_right, Real.norm_eq_abs, abs_of_neg hneg] at kD
  have hc0 : 0 < β / α := div_pos hβ hα
  -- `⟨D, u⟩ ≤ -1.03 |u|`
  have kD' : ⟪D, perpTo S B⟫ ≤ -(1.03 * ‖perpTo S B‖) := by
    have e : -(-β / α) = β / α := by ring
    have e2 : -β / α * ⟪D, perpTo S B⟫ = -(β / α * ⟪D, perpTo S B⟫) := by ring
    rw [e, e2] at kD
    have h3 : β / α * (1.03 * ‖perpTo S B‖ + ⟪D, perpTo S B⟫) =
        1.03 * (β / α * ‖perpTo S B‖) + β / α * ⟪D, perpTo S B⟫ := by ring
    by_contra hc
    push Not at hc
    have h4 := mul_pos hc0 (show 0 < 1.03 * ‖perpTo S B‖ + ⟪D, perpTo S B⟫ by linarith)
    linarith
  have hCD : ⟪C - D, perpTo S B⟫ ≤ dist C D * ‖perpTo S B‖ := by
    rw [dist_eq_norm]; exact real_inner_le_norm _ _
  rw [inner_sub_left] at hCD
  have : 2.06 * ‖perpTo S B‖ ≤ dist C D * ‖perpTo S B‖ := by linarith
  have := le_of_mul_le_mul_right this hu0
  linarith

end Kepler

#print axioms Kepler.ps_side_poly
#print axioms Kepler.ps_side
#print axioms Kepler.ps5_CD
