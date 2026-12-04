import Kepler.Analytic.Local.PStr5F

/-!
# `P5str`: the vertices opposite to the straight vertex, distinguished edge at the straight vertex (Section 7)

Let `S = α A + β B` (`α, β > 0`) be straight with `|S| = 2`, the edge `S A` standard and the edge `S B` in
`[2h₀, 3.01]`; `|B - C| = |A - D| = 2`, `|S - C|, |S - D| ≥ 3.01`. Project onto `u = perpTo S B` (in the plane
`0, A, B`, orthogonal to `S`, pointing to `B`). The side of `D` is `⟨D, u⟩ ≤ -1.03 |u|` (`ps_side`).

* `⟨S, B⟩ ≥ 0` (`ps_sideC1`): `⟨C, u⟩ ≥ |B|²/2 ≥ |u|`, so `|C - D| ≥ 2.03`.
* `⟨S, B⟩ < 0` (`ps_sideC2`): `⟨C, u⟩ ≥ 0.74 |u|` by the Cauchy–Schwarz inequality for the components orthogonal to
  `B` (the exact minimum is `0.7618`, at `|B| = |C| = 2`, `|S - B| = 3.01`, `C` in the plane `0, S, B`). If moreover
  the dihedral angle at `B` between `A` and `D` is at most `π/2`, then `⟨S, D⟩ > 0`, hence `|D|² > 5.0601`, and the side
  of `D` improves to `⟨D, u⟩ ≤ -1.27 |u|` (`ps_sideD2`), so `|C - D| ≥ 2.01`.

**`ps5_CDac`**: under these hypotheses `|C - D| > 2`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- From the side of `A` to the side of `B` at a straight vertex `S = α A + β B`. -/
theorem ps_side_conv {A S B D : R3} {α β κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hS : S = α • A + β • B)
    (hS0 : S ≠ 0) (h : κ * ‖perpTo S A‖ ≤ ⟪D, perpTo S A⟫) : ⟪D, perpTo S B⟫ ≤ -(κ * ‖perpTo S B‖) := by
  have hpa := qs_perp_straight hα.ne' hS hS0
  have hneg : -β / α < 0 := by rw [neg_div]; exact neg_neg_of_pos (div_pos hβ hα)
  rw [hpa, norm_smul, real_inner_smul_right, Real.norm_eq_abs, abs_of_neg hneg] at h
  have hc0 : 0 < β / α := div_pos hβ hα
  have e : -(-β / α) = β / α := by ring
  have e2 : -β / α * ⟪D, perpTo S B⟫ = -(β / α * ⟪D, perpTo S B⟫) := by ring
  rw [e, e2] at h
  by_contra hc
  push Not at hc
  have h4 := mul_pos hc0 (show 0 < κ * ‖perpTo S B‖ + ⟪D, perpTo S B⟫ by linarith)
  have h3 : β / α * (κ * ‖perpTo S B‖ + ⟪D, perpTo S B⟫) =
      κ * (β / α * ‖perpTo S B‖) + β / α * ⟪D, perpTo S B⟫ := by ring
  linarith

set_option maxHeartbeats 1000000 in
/-- **`⟨S, B⟩ ≥ 0`**: `⟨C, perpTo S B⟩ ≥ |perpTo S B|`. -/
theorem ps_sideC1 {S B C : R3} (nS : ‖S‖ = 2) (nB : 2 ≤ ‖B‖ ∧ ‖B‖ ≤ 2 * h0) (nC : 2 ≤ ‖C‖ ∧ ‖C‖ ≤ 2 * h0)
    (hBC : dist B C = 2) (hSC : 3.01 ≤ dist S C) (hp : 0 ≤ ⟪S, B⟫) (hp2 : ⟪S, B⟫ ≤ 2) :
    ‖perpTo S B‖ ≤ ⟪C, perpTo S B⟫ := by
  have hS0 : S ≠ 0 := fun h => by rw [h, norm_zero] at nS; norm_num at nS
  have hy := norm_sq_box nB.1 nB.2
  have hz := norm_sq_box nC.1 nC.2
  have dBC : dist B C ^ 2 = ‖B‖ ^ 2 - 2 * ⟪B, C⟫ + ‖C‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dSC : dist S C ^ 2 = ‖S‖ ^ 2 - 2 * ⟪S, C⟫ + ‖C‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have hq : 2 * ⟪S, C⟫ ≤ ‖C‖ ^ 2 - 5.0601 := by
    rw [nS] at dSC; nlinarith [dist_nonneg (x := S) (y := C)]
  have er : ⟪B, C⟫ = (‖B‖ ^ 2 + ‖C‖ ^ 2 - 4) / 2 := by rw [hBC] at dBC; linarith
  have eI : ⟪C, perpTo S B⟫ = ⟪B, C⟫ - ⟪S, B⟫ * ⟪S, C⟫ / 4 := by
    unfold perpTo
    rw [inner_sub_right, real_inner_smul_right, nS, real_inner_comm C B, real_inner_comm C S]
    ring
  have eN : ‖perpTo S B‖ ^ 2 = ‖B‖ ^ 2 - ⟪S, B⟫ ^ 2 / 4 := by
    rw [norm_perpTo_sq S B hS0, nS]; ring
  have hL : ‖B‖ ^ 2 / 2 ≤ ⟪C, perpTo S B⟫ := by
    rw [eI, er]
    have h1 : ⟪S, B⟫ * (2 * ⟪S, C⟫) ≤ ⟪S, B⟫ * (‖C‖ ^ 2 - 5.0601) := mul_le_mul_of_nonneg_left hq hp
    nlinarith [mul_nonneg (sub_nonneg.2 hz.1) (show (0 : ℝ) ≤ 4 - ⟪S, B⟫ by linarith)]
  have hN : ‖perpTo S B‖ ^ 2 ≤ (‖B‖ ^ 2 / 2) ^ 2 := by
    rw [eN]
    nlinarith [sq_nonneg ⟪S, B⟫, mul_nonneg (sub_nonneg.2 hy.1) (show (0 : ℝ) ≤ ‖B‖ ^ 2 by positivity)]
  have h0' : 0 ≤ ‖B‖ ^ 2 / 2 := by positivity
  have hu : ‖perpTo S B‖ ≤ ‖B‖ ^ 2 / 2 := by
    nlinarith [norm_nonneg (perpTo S B)]
  linarith

set_option maxHeartbeats 4000000 in
/-- The polynomial core of `ps_sideC2`: `b = |B|`, `c = |C|`, `p = ⟨S, B⟩`, `e = |perpTo S B|`,
`r = ⟨B, C⟩ = (b² + c² - 4)/2`. -/
theorem ps_sideC2_poly {b c p e : ℝ} (hb : 2 ≤ b) (hc : 2 ≤ c) (hc' : c ≤ 2.52) (hp : p < 0)
    (hp' : b ^ 2 - 5.0601 ≤ 2 * p) (he : 0 ≤ e) (he2 : e ^ 2 = b ^ 2 - p ^ 2 / 4) :
    (b ^ 2 * c ^ 2 - ((b ^ 2 + c ^ 2 - 4) / 2) ^ 2) * (b ^ 2 - e ^ 2) ≤
      ((b ^ 2 + c ^ 2 - 4) / 2 * e - 0.74 * b ^ 2) ^ 2 := by
  set r := (b ^ 2 + c ^ 2 - 4) / 2 with hr
  have hb2 : b ^ 2 < 5.0601 := by linarith
  have hb' : b ≤ 2.25 := by nlinarith
  have hp53 : -0.53005 ≤ p := by nlinarith
  have hpp : p ^ 2 ≤ 0.281 := by nlinarith
  -- `8 b e ≤ 8 b² - p²`
  have s1 : 8 * b * e ≤ 8 * b ^ 2 - p ^ 2 := by
    have h0 : 0 ≤ 8 * b ^ 2 - p ^ 2 := by nlinarith
    have hsq : (8 * b * e) ^ 2 ≤ (8 * b ^ 2 - p ^ 2) ^ 2 := by
      have : (8 * b * e) ^ 2 = 64 * b ^ 2 * e ^ 2 := by ring
      rw [this, he2]; nlinarith [sq_nonneg (p ^ 2)]
    have h8 : 0 ≤ 8 * b * e := by positivity
    nlinarith
  set f := c ^ 2 * e ^ 2 - 2 * 0.74 * r * e + r ^ 2 + 0.74 ^ 2 * b ^ 2 - b ^ 2 * c ^ 2 with hf
  have key : (r * e - 0.74 * b ^ 2) ^ 2 - (b ^ 2 * c ^ 2 - r ^ 2) * (b ^ 2 - e ^ 2) = b ^ 2 * f := by
    rw [hf]; ring
  set u := r - 0.74 * b with hu
  have hu52 : 0.52 ≤ u := by
    rw [hu, hr]; nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hb), mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hc)]
  have hr0 : 0 ≤ r := by rw [hr]; nlinarith
  -- `8 b f ≥ 8 b u² - 2 p² (b c² - 0.74 r)`
  have hA : 8 * b * f = -2 * b * c ^ 2 * p ^ 2 - 2 * 0.74 * r * (8 * b * e) + 8 * b * r ^ 2 +
      8 * 0.74 ^ 2 * b ^ 3 := by
    rw [hf]
    have : c ^ 2 * e ^ 2 = c ^ 2 * (b ^ 2 - p ^ 2 / 4) := by rw [he2]
    linear_combination 8 * b * this
  have hB : 2 * 0.74 * r * (8 * b * e) ≤ 2 * 0.74 * r * (8 * b ^ 2 - p ^ 2) :=
    mul_le_mul_of_nonneg_left s1 (mul_nonneg (by norm_num) hr0)
  have hC : 8 * b * f ≥ 8 * b * u ^ 2 - 2 * p ^ 2 * (b * c ^ 2 - 0.74 * r) := by
    rw [hA, hu]; nlinarith [hB]
  -- the bounds
  have hc4 : 4 ≤ c ^ 2 := by nlinarith
  have hW : 0 ≤ b * c ^ 2 - 0.74 * r := by
    have := mul_le_mul_of_nonneg_right hb (sq_nonneg c)
    rw [hr]; nlinarith
  have hW' : b * c ^ 2 - 0.74 * r ≤ 3.76 * u + 4.8248 := by
    have e1 : b * c ^ 2 - 0.74 * r = u * (2 * b - 0.74) + (2 * 0.74 * b ^ 2 - 0.74 ^ 2 * b + 4 * b - b ^ 3) := by
      rw [hu, hr]; ring
    have g1 : 2 * 0.74 * b ^ 2 - 0.74 ^ 2 * b + 4 * b - b ^ 3 ≤ 4.8248 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hb), mul_nonneg (sub_nonneg.2 hb)
        (mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hb))]
    have g2 : u * (2 * b - 0.74) ≤ u * 3.76 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [e1]; linarith
  have hb4 : 4 ≤ b ^ 2 := by nlinarith
  have hP4 : 4 * p ^ 2 ≤ (5.0601 - b ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 5.0601 - b ^ 2 + 2 * p by linarith)
      (show (0 : ℝ) ≤ 5.0601 - b ^ 2 - 2 * p by linarith)]
  have hQ : (5.0601 - b ^ 2) ^ 2 ≤ 1.12381201 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ b ^ 2 - 4 by linarith) (show (0 : ℝ) ≤ 5.0601 - b ^ 2 by linarith)]
  have hD : 2 * p ^ 2 * (b * c ^ 2 - 0.74 * r) ≤ (5.0601 - b ^ 2) ^ 2 * (b * c ^ 2 - 0.74 * r) / 2 := by
    have := mul_le_mul_of_nonneg_right hP4 hW
    linarith
  have hE : (5.0601 - b ^ 2) ^ 2 * (b * c ^ 2 - 0.74 * r) ≤ 1.12381201 * (3.76 * u + 4.8248) :=
    mul_le_mul hQ hW' hW (by norm_num)
  have hF : 16 * u ^ 2 ≤ 8 * b * u ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hb) (sq_nonneg u)]
  have hfp : 0 < 8 * b * f := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ u - 0.52 by linarith) (show (0 : ℝ) ≤ u - 0.52 by linarith)]
  have hf0 : 0 ≤ f := by
    by_contra hneg
    push Not at hneg
    have : 8 * b * f < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
    linarith
  nlinarith [key, mul_nonneg (sq_nonneg b) hf0]

set_option maxHeartbeats 4000000 in
/-- `ps_sideC2` for real numbers: `I = ⟨C, perpTo S B⟩`, with the Cauchy–Schwarz inequality for the components of
`C` and `perpTo S B` orthogonal to `B`. -/
theorem ps_sideC2_real {b c p e I : ℝ} (hb : 2 ≤ b) (hc : 2 ≤ c) (hc' : c ≤ 2.52) (hp : p < 0)
    (hp' : b ^ 2 - 5.0601 ≤ 2 * p) (he : 0 ≤ e) (he2 : e ^ 2 = b ^ 2 - p ^ 2 / 4)
    (hcs : (b ^ 2 * I - (b ^ 2 + c ^ 2 - 4) / 2 * e ^ 2) / b ^ 2 * ((b ^ 2 * I - (b ^ 2 + c ^ 2 - 4) / 2 * e ^ 2) / b ^ 2) ≤
      (b ^ 2 * c ^ 2 - ((b ^ 2 + c ^ 2 - 4) / 2) ^ 2) / b ^ 2 * ((b ^ 2 * e ^ 2 - (e ^ 2) ^ 2) / b ^ 2)) :
    0.74 * e ≤ I := by
  set r := (b ^ 2 + c ^ 2 - 4) / 2 with hr
  have hb0 : 0 < b ^ 2 := by positivity
  have h1 : (b ^ 2 * I - r * e ^ 2) ^ 2 ≤ (b ^ 2 * c ^ 2 - r ^ 2) * (b ^ 2 * e ^ 2 - (e ^ 2) ^ 2) := by
    have e1 : (b ^ 2 * I - r * e ^ 2) / b ^ 2 * ((b ^ 2 * I - r * e ^ 2) / b ^ 2) =
        (b ^ 2 * I - r * e ^ 2) ^ 2 / (b ^ 2) ^ 2 := by ring
    have e2 : (b ^ 2 * c ^ 2 - r ^ 2) / b ^ 2 * ((b ^ 2 * e ^ 2 - (e ^ 2) ^ 2) / b ^ 2) =
        (b ^ 2 * c ^ 2 - r ^ 2) * (b ^ 2 * e ^ 2 - (e ^ 2) ^ 2) / (b ^ 2) ^ 2 := by ring
    rw [e1, e2] at hcs
    exact (div_le_div_iff_of_pos_right (by positivity)).mp hcs
  by_contra hI
  push Not at hI
  have hb2 : b ^ 2 < 5.0601 := by linarith
  have hb4 : 4 ≤ b ^ 2 := by nlinarith
  have hp53 : -0.53005 ≤ p := by linarith
  have hpp : p ^ 2 ≤ 0.281 := by nlinarith
  have he1 : 1.9 ≤ e := by nlinarith
  have hrb : b ^ 2 / 2 ≤ r := by rw [hr]; nlinarith
  have hre : 0.74 * b ^ 2 < r * e := by
    nlinarith [mul_nonneg (sub_nonneg.2 hrb) he, mul_nonneg (sq_nonneg b) (sub_nonneg.2 he1)]
  have h2 : b ^ 2 * I - r * e ^ 2 < e * (0.74 * b ^ 2 - r * e) := by
    have := mul_lt_mul_of_pos_left hI hb0
    nlinarith
  have h3 : e * (0.74 * b ^ 2 - r * e) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have h4 : (e * (r * e - 0.74 * b ^ 2)) ^ 2 < (b ^ 2 * I - r * e ^ 2) ^ 2 := by
    have h5 := mul_pos_of_neg_of_neg (sub_neg.2 h2) (show b ^ 2 * I - r * e ^ 2 + e * (0.74 * b ^ 2 - r * e) < 0 by
      linarith)
    nlinarith
  have h5 : (b ^ 2 * c ^ 2 - r ^ 2) * (b ^ 2 - e ^ 2) ≤ (r * e - 0.74 * b ^ 2) ^ 2 :=
    ps_sideC2_poly hb hc hc' hp hp' he he2
  have h6 : (b ^ 2 * c ^ 2 - r ^ 2) * (b ^ 2 * e ^ 2 - (e ^ 2) ^ 2) ≤ (e * (r * e - 0.74 * b ^ 2)) ^ 2 := by
    have : (b ^ 2 * c ^ 2 - r ^ 2) * (b ^ 2 * e ^ 2 - (e ^ 2) ^ 2) =
        e ^ 2 * ((b ^ 2 * c ^ 2 - r ^ 2) * (b ^ 2 - e ^ 2)) := by ring
    rw [this, mul_pow]
    exact mul_le_mul_of_nonneg_left h5 (sq_nonneg e)
  linarith

set_option maxHeartbeats 2000000 in
/-- **`⟨S, B⟩ < 0`**: `⟨C, perpTo S B⟩ ≥ 0.74 |perpTo S B|`. -/
theorem ps_sideC2 {S B C : R3} (nS : ‖S‖ = 2) (nB : 2 ≤ ‖B‖ ∧ ‖B‖ ≤ 2 * h0) (nC : 2 ≤ ‖C‖ ∧ ‖C‖ ≤ 2 * h0)
    (hBC : dist B C = 2) (hSB : dist S B ≤ 3.01) (hp : ⟪S, B⟫ < 0) :
    0.74 * ‖perpTo S B‖ ≤ ⟪C, perpTo S B⟫ := by
  have hh : h0 = 1.26 := rfl
  have hS0 : S ≠ 0 := fun h => by rw [h, norm_zero] at nS; norm_num at nS
  have hB0 : B ≠ 0 := fun h => by have := nB.1; rw [h, norm_zero] at this; norm_num at this
  have dBC : dist B C ^ 2 = ‖B‖ ^ 2 - 2 * ⟪B, C⟫ + ‖C‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dSB : dist S B ^ 2 = ‖S‖ ^ 2 - 2 * ⟪S, B⟫ + ‖B‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have er : ⟪B, C⟫ = (‖B‖ ^ 2 + ‖C‖ ^ 2 - 4) / 2 := by rw [hBC] at dBC; linarith
  have hp' : ‖B‖ ^ 2 - 5.0601 ≤ 2 * ⟪S, B⟫ := by
    rw [nS] at dSB; nlinarith [dist_nonneg (x := S) (y := B)]
  have eN : ‖perpTo S B‖ ^ 2 = ‖B‖ ^ 2 - ⟪S, B⟫ ^ 2 / 4 := by rw [norm_perpTo_sq S B hS0, nS]; ring
  have eBu : ⟪B, perpTo S B⟫ = ‖perpTo S B‖ ^ 2 := by
    rw [eN]
    unfold perpTo
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, nS, real_inner_comm B S]
    ring
  have hcs := real_inner_mul_inner_self_le (perpTo B C) (perpTo B (perpTo S B))
  rw [inner_perpTo B C (perpTo S B) hB0, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_perpTo_sq B C hB0, norm_perpTo_sq B (perpTo S B) hB0, eBu, er] at hcs
  have hc' : ‖C‖ ≤ 2.52 := by rw [hh] at nC; linarith [nC.2]
  exact ps_sideC2_real nB.1 nC.1 hc' hp hp' (norm_nonneg _) eN hcs

set_option maxHeartbeats 2000000 in
/-- **The side of `A` when `|D|² ≥ 5.0601`**: `⟨D, perpTo S A⟩ ≥ 1.27 |perpTo S A|`. -/
theorem ps_sideD2 {S A D : R3} (nS : ‖S‖ = 2) (nA : 2 ≤ ‖A‖ ∧ ‖A‖ ≤ 2 * h0) (nD : ‖D‖ ≤ 2 * h0)
    (hSA : 2 ≤ dist S A ∧ dist S A ≤ 2 * h0) (hAD : dist A D = 2) (hSD : 3.01 ≤ dist S D)
    (hz : 5.0601 ≤ ‖D‖ ^ 2) : 1.27 * ‖perpTo S A‖ ≤ ⟪D, perpTo S A⟫ := by
  have hh : h0 = 1.26 := rfl
  have hS0 : S ≠ 0 := fun h => by rw [h, norm_zero] at nS; norm_num at nS
  have hy := norm_sq_box nA.1 nA.2
  have hz2 : ‖D‖ ^ 2 ≤ 6.3504 := by rw [hh] at nD; nlinarith [norm_nonneg D]
  have dAD : dist A D ^ 2 = ‖A‖ ^ 2 - 2 * ⟪A, D⟫ + ‖D‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dSD : dist S D ^ 2 = ‖S‖ ^ 2 - 2 * ⟪S, D⟫ + ‖D‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dSA : dist S A ^ 2 = ‖S‖ ^ 2 - 2 * ⟪S, A⟫ + ‖A‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have hq : 2 * ⟪S, D⟫ ≤ ‖D‖ ^ 2 - 5.0601 := by
    rw [nS] at dSD; nlinarith [dist_nonneg (x := S) (y := D)]
  have er : ⟪A, D⟫ = (‖A‖ ^ 2 + ‖D‖ ^ 2 - 4) / 2 := by rw [hAD] at dAD; linarith
  have hpA : ‖A‖ ^ 2 - 2.3504 ≤ 2 * ⟪S, A⟫ := by
    have h2 := hSA.2
    rw [hh] at h2
    rw [nS] at dSA; nlinarith [dist_nonneg (x := S) (y := A)]
  have hpA' : 2 * ⟪S, A⟫ ≤ ‖A‖ ^ 2 := by
    rw [nS] at dSA; nlinarith [hSA.1, dist_nonneg (x := S) (y := A)]
  have eI : ⟪D, perpTo S A⟫ = ⟪A, D⟫ - ⟪S, A⟫ * ⟪S, D⟫ / 4 := by
    unfold perpTo
    rw [inner_sub_right, real_inner_smul_right, nS, real_inner_comm D A, real_inner_comm D S]
    ring
  have eN : ‖perpTo S A‖ ^ 2 = ‖A‖ ^ 2 - ⟪S, A⟫ ^ 2 / 4 := by
    rw [norm_perpTo_sq S A hS0, nS]; ring
  have hpA0 : 0 ≤ ⟪S, A⟫ := by linarith [hy.1]
  have hL : ‖A‖ ^ 2 / 2 + 0.53005 ≤ ⟪D, perpTo S A⟫ := by
    rw [eI, er]
    have h1 : ⟪S, A⟫ * (2 * ⟪S, D⟫) ≤ ⟪S, A⟫ * (‖D‖ ^ 2 - 5.0601) := mul_le_mul_of_nonneg_left hq hpA0
    nlinarith [mul_nonneg (sub_nonneg.2 hz) (show (0 : ℝ) ≤ 4 - ⟪S, A⟫ by linarith)]
  have hN : (1.27 * ‖perpTo S A‖) ^ 2 ≤ (‖A‖ ^ 2 / 2 + 0.53005) ^ 2 := by
    rw [mul_pow, eN]
    have hpA2 : (‖A‖ ^ 2 - 2.3504) ^ 2 ≤ (2 * ⟪S, A⟫) ^ 2 := by
      have : 0 ≤ ‖A‖ ^ 2 - 2.3504 := by linarith [hy.1]
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hy.1) (sub_nonneg.2 hy.1)]
  have h0' : 0 ≤ ‖A‖ ^ 2 / 2 + 0.53005 := by positivity
  have hu : 1.27 * ‖perpTo S A‖ ≤ ‖A‖ ^ 2 / 2 + 0.53005 := by
    nlinarith [norm_nonneg (perpTo S A)]
  linarith

set_option maxHeartbeats 2000000 in
/-- **The vertices opposite to the straight vertex, distinguished edge `S B`**: if the dihedral angle at `B` between
`A` and `D` is at most `π/2` (`⟨A, B⟩⟨B, D⟩ ≤ |B|² ⟨A, D⟩`), then `|C - D| > 2`. -/
theorem ps5_CDac {A S B C D : R3} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hS : S = α • A + β • B)
    (nA : 2 ≤ ‖A‖ ∧ ‖A‖ ≤ 2 * h0) (nB : 2 ≤ ‖B‖ ∧ ‖B‖ ≤ 2 * h0) (nS : ‖S‖ = 2)
    (nC : 2 ≤ ‖C‖ ∧ ‖C‖ ≤ 2 * h0) (nD : 2 ≤ ‖D‖ ∧ ‖D‖ ≤ 2 * h0)
    (hSA : 2 ≤ dist S A ∧ dist S A ≤ 2 * h0) (hSB : 2 * h0 ≤ dist S B ∧ dist S B ≤ 3.01)
    (hBC : dist B C = 2) (hAD : dist A D = 2) (hSC : 3.01 ≤ dist S C) (hSD : 3.01 ≤ dist S D)
    (hac : ⟪A, B⟫ * ⟪B, D⟫ ≤ ‖B‖ ^ 2 * ⟪A, D⟫) : 2 < dist C D := by
  have hh : h0 = 1.26 := rfl
  have hS0 : S ≠ 0 := fun h => by rw [h, norm_zero] at nS; norm_num at nS
  have nS' : 2 ≤ ‖S‖ ∧ ‖S‖ ≤ 2 * h0 := by rw [nS, hh]; norm_num
  have hy := norm_sq_box nB.1 nB.2
  -- the side of `D`
  have kD := ps_side_conv hα hβ hS hS0 (ps_side nS' nA nD hSA hAD hSD (Or.inl nS))
  have iSB : Indep2 S B := SCS.indep_of_dist nS'.1 nS'.2 nB.1 nB.2 (by rw [hh] at hSB; linarith [hSB.1])
    (by linarith [hSB.2])
  have hu0 : 0 < ‖perpTo S B‖ := norm_pos_iff.mpr (perpTo_ne_zero iSB)
  have hCD : ⟪C - D, perpTo S B⟫ ≤ dist C D * ‖perpTo S B‖ := by
    rw [dist_eq_norm]; exact real_inner_le_norm _ _
  rw [inner_sub_left] at hCD
  have dSB : dist S B ^ 2 = ‖S‖ ^ 2 - 2 * ⟪S, B⟫ + ‖B‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have hp2 : ⟪S, B⟫ ≤ 2 := by
    have h1 := hSB.1
    rw [hh] at h1
    have h6 : 6.3504 ≤ dist S B ^ 2 := by nlinarith
    rw [nS] at dSB; linarith [hy.2]
  rcases le_or_gt 0 ⟪S, B⟫ with hp | hp
  · have kC := ps_sideC1 nS nB nC hBC hSC hp hp2
    have : 2.03 * ‖perpTo S B‖ ≤ dist C D * ‖perpTo S B‖ := by linarith
    have := le_of_mul_le_mul_right this hu0
    linarith
  · -- the dihedral angle at `B`: `⟨S, D⟩ > 0`
    have i1 : ⟪S, D⟫ = α * ⟪A, D⟫ + β * ⟪B, D⟫ := by
      rw [hS, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have i2 : ⟪S, B⟫ = α * ⟪A, B⟫ + β * ‖B‖ ^ 2 := by
      rw [hS, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h1 : 0 ≤ ‖B‖ ^ 2 * ⟪S, D⟫ - ⟪S, B⟫ * ⟪B, D⟫ := by
      have e : ‖B‖ ^ 2 * ⟪S, D⟫ - ⟪S, B⟫ * ⟪B, D⟫ = α * (‖B‖ ^ 2 * ⟪A, D⟫ - ⟪A, B⟫ * ⟪B, D⟫) := by
        rw [i1, i2]; ring
      rw [e]; exact mul_nonneg hα.le (sub_nonneg.2 hac)
    have eD : ⟪D, perpTo S B⟫ = ⟪B, D⟫ - ⟪S, B⟫ * ⟪S, D⟫ / 4 := by
      unfold perpTo
      rw [inner_sub_right, real_inner_smul_right, nS, real_inner_comm D B, real_inner_comm D S]
      ring
    have h2 : 4 * ⟪B, D⟫ < ⟪S, B⟫ * ⟪S, D⟫ := by
      have : ⟪D, perpTo S B⟫ < 0 := by linarith
      rw [eD] at this; linarith
    have h3 : (-⟪S, B⟫) * (4 * ⟪B, D⟫) < (-⟪S, B⟫) * (⟪S, B⟫ * ⟪S, D⟫) := mul_lt_mul_of_pos_left h2 (neg_pos.2 hp)
    have hG : 0 < 4 * ‖B‖ ^ 2 - ⟪S, B⟫ ^ 2 := by
      have e : ‖perpTo S B‖ ^ 2 = (4 * ‖B‖ ^ 2 - ⟪S, B⟫ ^ 2) / 4 := by rw [norm_perpTo_sq S B hS0, nS]; ring
      have : 0 < ‖perpTo S B‖ ^ 2 := by positivity
      rw [e] at this; linarith
    have hSD0 : 0 < ⟪S, D⟫ := by
      by_contra hneg
      push Not at hneg
      have h4 : (4 * ‖B‖ ^ 2 - ⟪S, B⟫ ^ 2) * ⟪S, D⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hG.le hneg
      nlinarith
    have dSD : dist S D ^ 2 = ‖S‖ ^ 2 - 2 * ⟪S, D⟫ + ‖D‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
    have hz : 5.0601 ≤ ‖D‖ ^ 2 := by
      rw [nS] at dSD; nlinarith [dist_nonneg (x := S) (y := D)]
    have kD2 := ps_side_conv hα hβ hS hS0 (ps_sideD2 nS nA nD.2 hSA hAD hSD hz)
    have kC := ps_sideC2 nS nB nC hBC hSB.2 hp
    have : 2.01 * ‖perpTo S B‖ ≤ dist C D * ‖perpTo S B‖ := by linarith
    have := le_of_mul_le_mul_right this hu0
    linarith

end Kepler

#print axioms Kepler.ps_side_conv
#print axioms Kepler.ps_sideC1
#print axioms Kepler.ps_sideC2_poly
#print axioms Kepler.ps_sideC2
#print axioms Kepler.ps_sideD2
#print axioms Kepler.ps5_CDac
