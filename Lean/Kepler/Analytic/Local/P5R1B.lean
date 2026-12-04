import Kepler.Analytic.Local.P5R1A

/-!
# `P5TwoR1`: two adjacent straight vertices on a half turn are impossible (Section 7)

`v 0 = α v 4 + β v 1`, `v 1 = γ v 0 + δ v 2` (coefficients `> 0`) and `βγ ≤ 1` give
`(1 - βγ) v 1 = αγ v 4 + δ v 2` and `(1 - βγ) v 0 = βδ v 2 + α v 4`. With `t = |v 3|²`:

* `p5r_simple`: if both edges at `v 3` are standard, `c v 1 = p v 4 + q v 2` (`c ≥ 0`, `p, q > 0`) contradicts
  `|v 1 - v 3| ≥ 3.01`: `⟨v 3, v 4⟩ ≥ |v 4| (t - 2.3504)/4`, `⟨v 3, v 2⟩ ≥ |v 2| (t - 2.3504)/4`,
  `⟨v 3, v 1⟩ ≤ |v 1| (t - 2.7097)/5.04` and `c |v 1| ≤ p |v 4| + q |v 2|` (the distinguished edge is `v 0 v 1`,
  `v 4 v 0` or `v 1 v 2`).
* `p5r_anti`: `p v 4 + q v 2 = 0` (the case `βγ = 1`) with `|v 3 - v 4| ≤ 3.01`, `|v 2 - v 3| ≤ 2.52`.
* `p5r_coreR` (Gram form), `p5r_core`: the distinguished edge `v 3 v 4` with `v 1 = a v 4 + b v 2`
  (`a, b > 0`), `v 0 = α v 4 + β v 1`: the projection bounds (`⟨v 3, v 4⟩ ≥ |v 4| (t - 5.0601)/4`), the angle at `v 0`
  (`p5r_double`: `cos ∠(v 4, v 1) ≤ -0.06`) and the trigonometric inequality (`p5r_trigS`) with
  `sin ∠(v 4, v 1) = b D/(|v 4| |v 1|)`, `sin ∠(v 1, v 2) = a D/(|v 1| |v 2|)`, `D² = |v 4|² |v 2|² - ⟨v 4, v 2⟩²`
  give `a |v 4| L₄ + b |v 2| L₂ > |v 1| U`, against `⟨v 3, v 1⟩ = a ⟨v 3, v 4⟩ + b ⟨v 3, v 2⟩`.
* `p5r_core'`: both cases `c = 0`, `c > 0` of `c v 1 = p v 4 + q v 2`.
* **`p5twoR1 : P5TwoR1`**: the distinguished edge `v 2 v 3` is the case `v 3 v 4` for the points
  `v 1, v 0, v 4, v 3, v 2`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

theorem p5r_dsq (x y : R3) : dist x y ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real]

theorem p5r_dle {x y : R3} {h H : ℝ} (hd : dist x y ≤ h) (hH : h ^ 2 = H) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ ≤ H := by
  have e := p5r_dsq x y
  have : dist x y ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  rw [hH] at this
  linarith

theorem p5r_dge {x y : R3} {l H : ℝ} (hl : 0 ≤ l) (hd : l ≤ dist x y) (hH : l ^ 2 = H) :
    H ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ := by
  have e := p5r_dsq x y
  have : l ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ hl hd 2
  rw [hH] at this
  linarith

set_option maxHeartbeats 1000000 in
/-- **Both edges at `v 3` standard**: `c v 1 = p v 4 + q v 2` (`c ≥ 0`, `p, q > 0`) with `|v 1 - v 3| ≥ 3.01` is
impossible. -/
theorem p5r_simple {x1 x2 x3 x4 : R3} {c p q : ℝ} (hc : 0 ≤ c) (hp : 0 < p) (hq : 0 < q)
    (h : c • x1 = p • x4 + q • x2) (n1 : 2 ≤ ‖x1‖ ∧ ‖x1‖ ≤ 2.52) (n2 : 2 ≤ ‖x2‖ ∧ ‖x2‖ ≤ 2.52)
    (n3 : 2 ≤ ‖x3‖ ∧ ‖x3‖ ≤ 2.52) (n4 : 2 ≤ ‖x4‖ ∧ ‖x4‖ ≤ 2.52) (e23 : dist x2 x3 ≤ 2.52)
    (e34 : dist x3 x4 ≤ 2.52) (d13 : 3.01 ≤ dist x1 x3) : False := by
  have E : c * ⟪x1, x3⟫ = p * ⟪x4, x3⟫ + q * ⟪x2, x3⟫ := by
    have := congrArg (fun w => ⟪w, x3⟫) h
    simp only [inner_add_left, real_inner_smul_left] at this
    exact this
  have hN : c * ‖x1‖ ≤ p * ‖x4‖ + q * ‖x2‖ := by
    have e1 : ‖c • x1‖ = c * ‖x1‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
    have e2 : ‖p • x4 + q • x2‖ ≤ p * ‖x4‖ + q * ‖x2‖ := by
      calc ‖p • x4 + q • x2‖ ≤ ‖p • x4‖ + ‖q • x2‖ := norm_add_le _ _
        _ = p * ‖x4‖ + q * ‖x2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le]
    rw [← e1, h]
    exact e2
  have t6 : ‖x3‖ ^ 2 ≤ 6.3504 := by nlinarith [n3.1, n3.2]
  have t4 : 4 ≤ ‖x3‖ ^ 2 := by nlinarith [n3.1]
  have B4 : ‖x4‖ * (‖x3‖ ^ 2 - 2.3504) / 4 ≤ ⟪x4, x3⟫ := by
    have h1 := p5r_dle e34 (by norm_num : (2.52 : ℝ) ^ 2 = 6.3504)
    rw [real_inner_comm x4 x3] at h1
    exact p5r_G2 n4.1 t6 (by linarith)
  have B2 : ‖x2‖ * (‖x3‖ ^ 2 - 2.3504) / 4 ≤ ⟪x2, x3⟫ := by
    have h1 := p5r_dle e23 (by norm_num : (2.52 : ℝ) ^ 2 = 6.3504)
    exact p5r_G2 n2.1 t6 (by linarith)
  have B1 : ⟪x1, x3⟫ ≤ 25 / 126 * (‖x1‖ * (‖x3‖ ^ 2 - 2.7097)) := by
    have h1 := p5r_dge (by norm_num) d13 (by norm_num : (3.01 : ℝ) ^ 2 = 9.0601)
    exact p5r_G1 (norm_nonneg _) n1.2 t6 (by linarith)
  have h1 := mul_le_mul_of_nonneg_left B4 hp.le
  have h2 := mul_le_mul_of_nonneg_left B2 hq.le
  have h3 := mul_le_mul_of_nonneg_left B1 hc
  have hU : 0 ≤ 25 / 126 * (‖x3‖ ^ 2 - 2.7097) := by linarith
  have h4 := mul_le_mul_of_nonneg_right hN hU
  have hpos : 0 < p * ‖x4‖ + q * ‖x2‖ := by
    have a1 := mul_pos hp (show 0 < ‖x4‖ by linarith [n4.1])
    have a2 := mul_pos hq (show 0 < ‖x2‖ by linarith [n2.1])
    linarith
  have h5 : 0 < (p * ‖x4‖ + q * ‖x2‖) * ((‖x3‖ ^ 2 - 2.3504) / 4 - 25 / 126 * (‖x3‖ ^ 2 - 2.7097)) :=
    mul_pos hpos (by linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- **Opposite `v 4`, `v 2`** (the case `βγ = 1`): `p v 4 + q v 2 = 0` with `|v 3 - v 4| ≤ 3.01`,
`|v 2 - v 3| ≤ 2.52` is impossible. -/
theorem p5r_anti {x2 x3 x4 : R3} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : p • x4 + q • x2 = 0)
    (n2 : 2 ≤ ‖x2‖ ∧ ‖x2‖ ≤ 2.52) (n3 : 2 ≤ ‖x3‖ ∧ ‖x3‖ ≤ 2.52) (n4 : 2 ≤ ‖x4‖ ∧ ‖x4‖ ≤ 2.52)
    (e23 : dist x2 x3 ≤ 2.52) (e34 : dist x3 x4 ≤ 3.01) : False := by
  have E : p * ⟪x4, x3⟫ + q * ⟪x2, x3⟫ = 0 := by
    have := congrArg (fun w => ⟪w, x3⟫) h
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at this
    exact this
  have hN : p * ‖x4‖ = q * ‖x2‖ := by
    have e : p • x4 = -(q • x2) := eq_neg_of_add_eq_zero_left h
    have := congrArg norm e
    rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] at this
    exact this
  have t6 : ‖x3‖ ^ 2 ≤ 6.3504 := by nlinarith [n3.1, n3.2]
  have t4 : 4 ≤ ‖x3‖ ^ 2 := by nlinarith [n3.1]
  have B4 : ‖x4‖ * (‖x3‖ ^ 2 - 5.0601) / 4 ≤ ⟪x4, x3⟫ := by
    have h1 := p5r_dle e34 (by norm_num : (3.01 : ℝ) ^ 2 = 9.0601)
    rw [real_inner_comm x4 x3] at h1
    exact p5r_G4 n4.1 t6 (by linarith)
  have B2 : ‖x2‖ * (‖x3‖ ^ 2 - 2.3504) / 4 ≤ ⟪x2, x3⟫ := by
    have h1 := p5r_dle e23 (by norm_num : (2.52 : ℝ) ^ 2 = 6.3504)
    exact p5r_G2 n2.1 t6 (by linarith)
  have h1 := mul_le_mul_of_nonneg_left B4 hp.le
  have h2 := mul_le_mul_of_nonneg_left B2 hq.le
  have h3 : q * (‖x2‖ * (‖x3‖ ^ 2 - 2.3504) / 4) = p * (‖x4‖ * (‖x3‖ ^ 2 - 2.3504) / 4) := by
    have e : q * (‖x2‖ * (‖x3‖ ^ 2 - 2.3504) / 4) = (q * ‖x2‖) * (‖x3‖ ^ 2 - 2.3504) / 4 := by ring
    rw [e, ← hN]
    ring
  have h4 : 0 < p * ‖x4‖ * (2 * ‖x3‖ ^ 2 - 7.4105) :=
    mul_pos (mul_pos hp (by linarith [n4.1])) (by linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- **The distinguished edge `v 3 v 4`, in Gram form** (`r i = |v i|`, `g ij = ⟨v i, v j⟩`, `g34 = ⟨v 4, v 3⟩`):
`v 0 = α v 4 + β v 1`, `v 1 = a v 4 + b v 2` with the bounds from the edges and the diagonal `v 1 v 3` is
impossible. -/
theorem p5r_coreR {r0 r1 r2 r3 r4 g40 g01 g41 g42 g12 g34 g23 g13 α β a b : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b) (hr0 : 0 < r0) (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hr3 : 2 ≤ r3) (hr4 : 0 < r4)
    (E40 : g40 = α * r4 ^ 2 + β * g41) (E01 : g01 = α * g41 + β * r1 ^ 2) (E00 : r0 ^ 2 = α * g40 + β * g01)
    (E41 : g41 = a * r4 ^ 2 + b * g42) (E12 : g12 = a * g42 + b * r2 ^ 2) (E11 : r1 ^ 2 = a * g41 + b * g12)
    (E13 : g13 = a * g34 + b * g23)
    (C40 : |g40| ≤ 0.6851 * (r4 * r0)) (C01 : |g01| ≤ 0.6851 * (r0 * r1))
    (C12a : 0.2 * (r1 * r2) ≤ g12) (C12b : g12 ≤ 0.6851 * (r1 * r2))
    (B34 : r4 * (r3 ^ 2 - 5.0601) / 4 ≤ g34) (B23 : r2 * (r3 ^ 2 - 2.3504) / 4 ≤ g23)
    (B13 : g13 ≤ 25 / 126 * (r1 * (r3 ^ 2 - 2.7097))) : False := by
  obtain ⟨hcA, hΔ⟩ := p5r_double hα hβ hr4 hr0 hr1 E40 E01 E00 C40 C01
  -- `v 4`, `v 2` are independent
  have K1 : r4 ^ 2 * r1 ^ 2 - g41 ^ 2 = b ^ 2 * (r4 ^ 2 * r2 ^ 2 - g42 ^ 2) := by
    rw [E11, E41, E12]; ring
  have K2 : r1 ^ 2 * r2 ^ 2 - g12 ^ 2 = a ^ 2 * (r4 ^ 2 * r2 ^ 2 - g42 ^ 2) := by
    rw [E11, E41, E12]; ring
  have hΔ' : 0 < r4 ^ 2 * r2 ^ 2 - g42 ^ 2 := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) h
    linarith
  obtain ⟨D, hD0, hD2⟩ : ∃ D : ℝ, 0 < D ∧ D ^ 2 = r4 ^ 2 * r2 ^ 2 - g42 ^ 2 :=
    ⟨Real.sqrt _, Real.sqrt_pos.mpr hΔ', Real.sq_sqrt hΔ'.le⟩
  -- the sines `b D / (r4 r1)` of `∠(v 4, v 1)` and `a D / (r1 r2)` of `∠(v 1, v 2)`
  have hAB : b * D * g12 + g41 * (a * D) = D * r1 ^ 2 := by rw [E11]; ring
  have hT := p5r_trigS (t := r3 ^ 2) (mul_pos hr4 hr1) (mul_pos hr1 hr2)
    (show g41 ^ 2 + (b * D) ^ 2 = (r4 * r1) ^ 2 by linear_combination b ^ 2 * hD2 - K1)
    (show g12 ^ 2 + (a * D) ^ 2 = (r1 * r2) ^ 2 by linear_combination a ^ 2 * hD2 - K2)
    (mul_pos hb hD0) (mul_pos ha hD0) (by rw [hAB]; exact mul_pos hD0 (pow_pos hr1 2)) hcA C12a C12b
    (by nlinarith)
  have key : a * D * ((r3 ^ 2 - 5.0601) / 4 * (r4 * r1) - 25 / 126 * (r3 ^ 2 - 2.7097) * g41) +
      b * D * ((r3 ^ 2 - 2.3504) / 4 * (r1 * r2) - 25 / 126 * (r3 ^ 2 - 2.7097) * g12) =
      D * r1 * (a * (r4 * (r3 ^ 2 - 5.0601) / 4) + b * (r2 * (r3 ^ 2 - 2.3504) / 4) -
        25 / 126 * (r1 * (r3 ^ 2 - 2.7097))) := by
    linear_combination (D * (25 / 126 * (r3 ^ 2 - 2.7097))) * E11
  rw [key] at hT
  have hX : 0 < a * (r4 * (r3 ^ 2 - 5.0601) / 4) + b * (r2 * (r3 ^ 2 - 2.3504) / 4) -
      25 / 126 * (r1 * (r3 ^ 2 - 2.7097)) := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hD0 hr1).le h
    linarith
  have h1 := mul_le_mul_of_nonneg_left B34 ha.le
  have h2 := mul_le_mul_of_nonneg_left B23 hb.le
  linarith

set_option maxHeartbeats 1000000 in
/-- **The distinguished edge `v 3 v 4`**: `v 0 = α v 4 + β v 1`, `v 1 = a v 4 + b v 2` (coefficients `> 0`) with the
norms in `[2, 2.52]`, `|v 4 - v 0|, |v 0 - v 1| ∈ [2, 3.01]`, `|v 1 - v 2| ∈ [2, 2.52]`, `|v 2 - v 3| ≤ 2.52`,
`|v 3 - v 4| ≤ 3.01` and `|v 1 - v 3| ≥ 3.01` is impossible. -/
theorem p5r_core {x0 x1 x2 x3 x4 : R3} {α β a b : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b)
    (h0 : x0 = α • x4 + β • x1) (h1 : x1 = a • x4 + b • x2)
    (n0 : 2 ≤ ‖x0‖ ∧ ‖x0‖ ≤ 2.52) (n1 : 2 ≤ ‖x1‖ ∧ ‖x1‖ ≤ 2.52) (n2 : 2 ≤ ‖x2‖ ∧ ‖x2‖ ≤ 2.52)
    (n3 : 2 ≤ ‖x3‖ ∧ ‖x3‖ ≤ 2.52) (n4 : 2 ≤ ‖x4‖ ∧ ‖x4‖ ≤ 2.52)
    (e40 : 2 ≤ dist x4 x0 ∧ dist x4 x0 ≤ 3.01) (e01 : 2 ≤ dist x0 x1 ∧ dist x0 x1 ≤ 3.01)
    (e12 : 2 ≤ dist x1 x2 ∧ dist x1 x2 ≤ 2.52) (e23 : dist x2 x3 ≤ 2.52) (e34 : dist x3 x4 ≤ 3.01)
    (d13 : 3.01 ≤ dist x1 x3) : False := by
  -- the linear relations
  have E40 : ⟪x4, x0⟫ = α * ‖x4‖ ^ 2 + β * ⟪x4, x1⟫ := by
    rw [h0, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have E01 : ⟪x0, x1⟫ = α * ⟪x4, x1⟫ + β * ‖x1‖ ^ 2 := by
    rw [h0, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have E00 : ‖x0‖ ^ 2 = α * ⟪x4, x0⟫ + β * ⟪x0, x1⟫ := by
    have e : ⟪x0, x0⟫ = ⟪α • x4 + β • x1, x0⟫ := by rw [← h0]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm x0 x1,
      real_inner_self_eq_norm_sq] at e
    exact e
  have E41 : ⟪x4, x1⟫ = a * ‖x4‖ ^ 2 + b * ⟪x4, x2⟫ := by
    rw [h1, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have E12 : ⟪x1, x2⟫ = a * ⟪x4, x2⟫ + b * ‖x2‖ ^ 2 := by
    rw [h1, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have E11 : ‖x1‖ ^ 2 = a * ⟪x4, x1⟫ + b * ⟪x1, x2⟫ := by
    have e : ⟪x1, x1⟫ = ⟪a • x4 + b • x2, x1⟫ := by rw [← h1]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm x1 x2,
      real_inner_self_eq_norm_sq] at e
    exact e
  have E13 : ⟪x1, x3⟫ = a * ⟪x4, x3⟫ + b * ⟪x2, x3⟫ := by
    rw [h1, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  -- the bounds
  have t6 : ‖x3‖ ^ 2 ≤ 6.3504 := by nlinarith [n3.1, n3.2]
  have B34 : ‖x4‖ * (‖x3‖ ^ 2 - 5.0601) / 4 ≤ ⟪x4, x3⟫ := by
    have h := p5r_dle e34 (by norm_num : (3.01 : ℝ) ^ 2 = 9.0601)
    rw [real_inner_comm x4 x3] at h
    exact p5r_G4 n4.1 t6 (by linarith)
  have B23 : ‖x2‖ * (‖x3‖ ^ 2 - 2.3504) / 4 ≤ ⟪x2, x3⟫ := by
    have h := p5r_dle e23 (by norm_num : (2.52 : ℝ) ^ 2 = 6.3504)
    exact p5r_G2 n2.1 t6 (by linarith)
  have B13 : ⟪x1, x3⟫ ≤ 25 / 126 * (‖x1‖ * (‖x3‖ ^ 2 - 2.7097)) := by
    have h := p5r_dge (by norm_num) d13 (by norm_num : (3.01 : ℝ) ^ 2 = 9.0601)
    exact p5r_G1 (norm_nonneg _) n1.2 t6 (by linarith)
  have C12a : 0.2 * (‖x1‖ * ‖x2‖) ≤ ⟪x1, x2⟫ :=
    p5r_cos_lo2 n1.1 n2.1 (p5r_dle e12.2 (by norm_num : (2.52 : ℝ) ^ 2 = 6.3504))
  have C12b : ⟪x1, x2⟫ ≤ 0.6851 * (‖x1‖ * ‖x2‖) :=
    p5r_cos_hi n1 n2 (p5r_dge (by norm_num) e12.1 (by norm_num : (2 : ℝ) ^ 2 = 4))
  have C40 : |⟪x4, x0⟫| ≤ 0.6851 * (‖x4‖ * ‖x0‖) := abs_le.mpr
    ⟨p5r_cos_lo n4.1 n0.1 (p5r_dle e40.2 (by norm_num : (3.01 : ℝ) ^ 2 = 9.0601)),
      p5r_cos_hi n4 n0 (p5r_dge (by norm_num) e40.1 (by norm_num : (2 : ℝ) ^ 2 = 4))⟩
  have C01 : |⟪x0, x1⟫| ≤ 0.6851 * (‖x0‖ * ‖x1‖) := abs_le.mpr
    ⟨p5r_cos_lo n0.1 n1.1 (p5r_dle e01.2 (by norm_num : (3.01 : ℝ) ^ 2 = 9.0601)),
      p5r_cos_hi n0 n1 (p5r_dge (by norm_num) e01.1 (by norm_num : (2 : ℝ) ^ 2 = 4))⟩
  exact p5r_coreR hα hβ ha hb (by linarith [n0.1]) (by linarith [n1.1]) (by linarith [n2.1]) n3.1
    (by linarith [n4.1]) E40 E01 E00 E41 E12 E11 E13 C40 C01 C12a C12b B34 B23 B13

/-- **The distinguished edge `v 3 v 4`**, with `c v 1 = p v 4 + q v 2` (`c ≥ 0`, `p, q > 0`). -/
theorem p5r_core' {x0 x1 x2 x3 x4 : R3} {α β c p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 ≤ c) (hp : 0 < p)
    (hq : 0 < q) (h0 : x0 = α • x4 + β • x1) (h1 : c • x1 = p • x4 + q • x2)
    (n0 : 2 ≤ ‖x0‖ ∧ ‖x0‖ ≤ 2.52) (n1 : 2 ≤ ‖x1‖ ∧ ‖x1‖ ≤ 2.52) (n2 : 2 ≤ ‖x2‖ ∧ ‖x2‖ ≤ 2.52)
    (n3 : 2 ≤ ‖x3‖ ∧ ‖x3‖ ≤ 2.52) (n4 : 2 ≤ ‖x4‖ ∧ ‖x4‖ ≤ 2.52)
    (e40 : 2 ≤ dist x4 x0 ∧ dist x4 x0 ≤ 3.01) (e01 : 2 ≤ dist x0 x1 ∧ dist x0 x1 ≤ 3.01)
    (e12 : 2 ≤ dist x1 x2 ∧ dist x1 x2 ≤ 2.52) (e23 : dist x2 x3 ≤ 2.52) (e34 : dist x3 x4 ≤ 3.01)
    (d13 : 3.01 ≤ dist x1 x3) : False := by
  rcases hc.eq_or_lt with hc0 | hcpos
  · rw [← hc0, zero_smul] at h1
    exact p5r_anti hp hq h1.symm n2 n3 n4 e23 e34
  · have h1' : x1 = (p / c) • x4 + (q / c) • x2 := by
      have e : x1 = c⁻¹ • (c • x1) := by rw [smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul]
      rw [e, h1, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
    exact p5r_core hα hβ (div_pos hp hcpos) (div_pos hq hcpos) h0 h1' n0 n1 n2 n3 n4 e40 e01 e12 e23 e34 d13

set_option maxHeartbeats 1000000 in
/-- **`P5TwoR1`**: two adjacent straight vertices `v 0 = α v 4 + β v 1`, `v 1 = γ v 0 + δ v 2` with `βγ ≤ 1` do not
occur in `5M2`. -/
theorem p5twoR1 : P5TwoR1 := by
  intro m v hv α β γ δ hα hβ hγ hδ hv0 hv1 hbg
  obtain ⟨hp, hn, he, hd, -⟩ := hv
  have v5 : v 5 = v 0 := by simpa using hp 0
  have hh : (2 : ℝ) * h0 = 2.52 := by rw [show h0 = 1.26 from rfl]; norm_num
  have nrm : ∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2.52 := fun n => ⟨(hn n).1, by linarith [(hn n).2]⟩
  have edge : ∀ n, 2 ≤ dist (v n) (v (n + 1)) ∧ dist (v n) (v (n + 1)) ≤ 3.01 :=
    fun n => ⟨(he n).1, le_trans (he n).2 (hiS_le m n)⟩
  have std : ∀ n, (n + m) % 5 ≠ 0 → dist (v n) (v (n + 1)) ≤ 2.52 := by
    intro n hn5
    have h := (he n).2
    have e : hiS m n = 2 * h0 := by unfold hiS hiP5; rw [if_neg hn5]
    rw [e, hh] at h
    exact h
  have d13 : 3.01 ≤ dist (v 1) (v 3) := hd 1 2 le_rfl (by norm_num)
  have d03 : 3.01 ≤ dist (v 0) (v 3) := by
    have h := hd 3 2 le_rfl (by norm_num)
    rw [show (3 : ℕ) + 2 = 5 from rfl, v5, dist_comm] at h
    exact h
  have e4 : 2 ≤ dist (v 4) (v 0) ∧ dist (v 4) (v 0) ≤ 3.01 := by
    have h := edge 4
    rw [show (4 : ℕ) + 1 = 5 from rfl, v5] at h
    exact h
  have hc : 0 ≤ 1 - β * γ := by linarith
  -- `(1 - βγ) v 1 = αγ v 4 + δ v 2` and `(1 - βγ) v 0 = βδ v 2 + α v 4`
  have r1 : (1 - β * γ) • v 1 = (α * γ) • v 4 + δ • v 2 := by
    calc (1 - β * γ) • v 1 = v 1 - (β * γ) • v 1 := by rw [sub_smul, one_smul]
      _ = (γ • v 0 + δ • v 2) - (β * γ) • v 1 := by rw [← hv1]
      _ = (α * γ) • v 4 + δ • v 2 := by rw [hv0]; module
  have r0 : (1 - β * γ) • v 0 = (β * δ) • v 2 + α • v 4 := by
    calc (1 - β * γ) • v 0 = v 0 - (β * γ) • v 0 := by rw [sub_smul, one_smul]
      _ = (α • v 4 + β • v 1) - (β * γ) • v 0 := by rw [← hv0]
      _ = (β * δ) • v 2 + α • v 4 := by rw [hv1]; module
  rcases (show m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 by omega) with h | h | h | h | h
  · exact p5r_simple hc (mul_pos hα hγ) hδ r1 (nrm 1) (nrm 2) (nrm 3) (nrm 4) (std 2 (by omega))
      (std 3 (by omega)) d13
  · exact p5r_simple hc (mul_pos hα hγ) hδ r1 (nrm 1) (nrm 2) (nrm 3) (nrm 4) (std 2 (by omega))
      (std 3 (by omega)) d13
  · -- the distinguished edge `v 3 v 4`
    exact p5r_core' hα hβ hc (mul_pos hα hγ) hδ hv0 r1 (nrm 0) (nrm 1) (nrm 2) (nrm 3) (nrm 4) e4 (edge 0)
      ⟨(edge 1).1, std 1 (by omega)⟩ (std 2 (by omega)) (edge 3).2 d13
  · -- the distinguished edge `v 2 v 3`: the points `v 1, v 0, v 4, v 3, v 2`
    have e1 := edge 1
    have e0 := edge 0
    have e2 := edge 2
    have s3 := std 3 (by omega)
    have s4 : dist (v 4) (v 0) ≤ 2.52 := by
      have h' := std 4 (by omega)
      rw [show (4 : ℕ) + 1 = 5 from rfl, v5] at h'
      exact h'
    exact p5r_core' hδ hγ hc (mul_pos hβ hδ) hα (by rw [hv1, add_comm]) r0 (nrm 1) (nrm 0) (nrm 4) (nrm 3)
      (nrm 2) ⟨by rw [dist_comm]; exact e1.1, by rw [dist_comm]; exact e1.2⟩
      ⟨by rw [dist_comm]; exact e0.1, by rw [dist_comm]; exact e0.2⟩
      ⟨by rw [dist_comm]; exact e4.1, by rw [dist_comm]; exact s4⟩
      (by rw [dist_comm]; exact s3) (by rw [dist_comm]; exact e2.2) d03
  · exact p5r_simple hc (mul_pos hα hγ) hδ r1 (nrm 1) (nrm 2) (nrm 3) (nrm 4) (std 2 (by omega))
      (std 3 (by omega)) d13

end Kepler

#print axioms Kepler.p5r_simple
#print axioms Kepler.p5r_core'
#print axioms Kepler.p5twoR1
