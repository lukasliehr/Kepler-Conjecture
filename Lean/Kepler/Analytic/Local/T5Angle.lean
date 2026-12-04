import Kepler.Analytic.Local.T5Comb
import Kepler.Analytic.Tame.Arctan

/-!
# Lemma `5T1` (Section 7), step (c): one outer simplex has `Δ ≥ 20`

A pentagon `x 0, …, x 4` with edges `2`, diagonals `≥ 3.01` and both diagonals at `x 0` at most `3.237`. If both
outer simplices `T₁ = {0, x 1, x 0, x 2}` and `T₄ = {0, x 4, x 0, x 3}` had `Δ < 20`, their angles at `x 0` would be
`< arctan √0.110186 < 0.3205` (entry `7175074394`, Lemma `CM` (3), the signs from `outer signs`), and the angle of
`S = {0, x 0, x 2, x 3}` at `x 0` is `< 1.109` (entry `6789182745`). Their sum is the angle of the pentagon at `x 0`,
which is `> 1.75` (entry `4887115291` at `|x 1 - x 4| = 3.01` and Lemma `CM` (4), with `Δ > 0` there by
`t5_dc_pos`): `t5_angle`.
-/

namespace Kepler

open Set Filter Topology Real InnerProductGeometry
open scoped RealInnerProductSpace

/-- `Δ > 0` at `x₄ = 3.01²`, `x₅ = x₆ = 4` on the box: `Δ` minus `3.01² p₁ + 4 p₂ + 4 p₃` (`pᵢ` the products of
the bounds of `xᵢ`) is multilinear, and its values at the vertices are `> 33`. -/
theorem t5_dc_pos {a b c : ℝ} (ha : 4 ≤ a ∧ a ≤ 6.3504) (hb : 4 ≤ b ∧ b ≤ 6.3504) (hc : 4 ≤ c ∧ c ≤ 6.3504) :
    0 < Ineq.delta_x a b c (3.01 * 3.01) 4 4 := by
  have a1 := sub_nonneg.mpr ha.1
  have a2 := sub_nonneg.mpr ha.2
  have b1 := sub_nonneg.mpr hb.1
  have b2 := sub_nonneg.mpr hb.2
  have c1 := sub_nonneg.mpr hc.1
  have c2 := sub_nonneg.mpr hc.2
  unfold Ineq.delta_x
  nlinarith [mul_nonneg a1 a2, mul_nonneg b1 b2, mul_nonneg c1 c2,
    mul_nonneg (mul_nonneg a1 b1) c1, mul_nonneg (mul_nonneg a1 b1) c2, mul_nonneg (mul_nonneg a1 b2) c1,
    mul_nonneg (mul_nonneg a1 b2) c2, mul_nonneg (mul_nonneg a2 b1) c1, mul_nonneg (mul_nonneg a2 b1) c2,
    mul_nonneg (mul_nonneg a2 b2) c1, mul_nonneg (mul_nonneg a2 b2) c2]

/-- **Lemma `CM` (4)**: the angle increases with the opposite edge. -/
theorem t5_dih_mono {x1 x2 x3 x4 x5 x6 c : ℝ} (hx1 : 0 < x1) (hΔ : 0 < Ineq.delta_x x1 x2 x3 x4 x5 x6)
    (hΔc : 0 < Ineq.delta_x x1 x2 x3 c x5 x6) (hc : c ≤ x4) :
    Ineq.dihatn_x x1 x2 x3 c x5 x6 ≤ Ineq.dihatn_x x1 x2 x3 x4 x5 x6 := by
  rw [dihatn_eq_arccos hx1 hΔ, dihatn_eq_arccos hx1 hΔc]
  apply Real.arccos_le_arccos
  exact div_le_div_of_nonneg_right (delta4_anti hx1.le hc) (Real.sqrt_nonneg _)

/-- `arctan √0.110186 < 0.3205` (`0.110186 ≤ 0.331943²` and the Taylor bound of order `9`). -/
theorem t5_atan : arctan √0.110186 < 0.3205 := by
  have h1 := arctan_mono_sqrt (b := 0.110186) (s := 0.331943) (by norm_num) (by norm_num)
  have h2 := arctan_le_poly 3 (t := (0.331943 : ℝ)) (by norm_num)
  simp only [Kepler.Nonlinear.atanPoly, Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num at h2
  linarith

/-- The angle of an outer simplex at a base vertex (`x₁ = A` its norm², `Z` the apex norm², `W` the other base norm²,
`T` the base length²) if `Δ < 20` (entries `7175074394`, `outer signs`). -/
theorem t5_side (h140 : Ineq.Entry0140) (h821 : Ineq.Entry0821) {A Z W T : ℝ} (bA : 4 ≤ A ∧ A ≤ 6.3504)
    (bZ : 4 ≤ Z ∧ Z ≤ 6.3504) (bW : 4 ≤ W ∧ W ≤ 6.3504) (bT : 3.01 * 3.01 ≤ T ∧ T ≤ 3.237 * 3.237)
    (hpos : 0 < Ineq.delta_x A Z W 4 T 4) (h20 : Ineq.delta_x Z A W T 4 4 < 20) :
    Ineq.dihatn_x A Z W 4 T 4 < arctan √0.110186 := by
  have e4 : (4 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 4 := ⟨le_rfl, le_rfl⟩
  have eΔ : Ineq.delta_x A Z W 4 T 4 = Ineq.delta_x Z A W T 4 4 := by unfold Ineq.delta_x; ring
  have hD4 : 0 < Ineq.delta_x4 A Z W 4 T 4 := by
    have h := h821 Z A W T 4 4 bZ bA bW ⟨bT.1, by linarith [bT.2]⟩ e4 e4
    have s := delta4_swap A W Z 4 4 T
    linarith
  have e := h140 A Z W 4 T 4 bA bZ bW e4 bT e4
  simp only [Ineq.unit6] at e
  rcases e with e | e
  · linarith
  · apply dihatn_lt_arctan_sqrt (by linarith [bA.1]) hpos hD4
    linarith

/-- The angle of the pentagon at `x 0` (entry `4887115291`, Lemma `CM` (4)). -/
theorem t5_big (h090 : Ineq.Entry0090) {A Z1 Z4 d : ℝ} (bA : 4 ≤ A ∧ A ≤ 6.3504) (bZ1 : 4 ≤ Z1 ∧ Z1 ≤ 6.3504)
    (bZ4 : 4 ≤ Z4 ∧ Z4 ≤ 6.3504) (hd : 3.01 * 3.01 ≤ d) (hpos : 0 < Ineq.delta_x A Z1 Z4 d 4 4) :
    1.75 < Ineq.dihatn_x A Z1 Z4 d 4 4 := by
  have e4 : (4 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 4 := ⟨le_rfl, le_rfl⟩
  have m := t5_dih_mono (by linarith [bA.1]) hpos (t5_dc_pos bA bZ1 bZ4) hd
  have e := h090 A Z1 Z4 (3.01 * 3.01) 4 4 bA bZ1 bZ4 ⟨le_rfl, le_rfl⟩ e4 e4
  simp only [Ineq.unit6] at e
  linarith

/-! ## The geometry -/

theorem t5_e2 {a b : R3} (h : dist a b = 2) : ‖b - a‖ ^ 2 = 4 ∧ ‖a - b‖ ^ 2 = 4 := by
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm b a, h]
  norm_num

theorem t5_d2 {a b : R3} (h1 : 3.01 ≤ dist a b) (h2 : dist a b ≤ 3.237) :
    3.01 * 3.01 ≤ ‖b - a‖ ^ 2 ∧ ‖b - a‖ ^ 2 ≤ 3.237 * 3.237 := by
  rw [← dist_eq_norm, dist_comm b a]
  constructor <;> nlinarith

theorem t5_dihV_comm (a b c : R3) : dihV a b c = dihV a c b := angle_comm _ _

/-- The angle of a convex pentagon at `x 0` is the sum of the angles of the fan from `x 0`. -/
theorem t5_pent_angle {x : ℕ → R3} (hc : ConvPoly x 5) :
    dihV (x 0) (x 1) (x 4) = dihV (x 0) (x 1) (x 2) + dihV (x 0) (x 2) (x 3) + dihV (x 0) (x 3) (x 4) := by
  have f2 : azim (x 0) (x 1) (x 3) = azim (x 0) (x 1) (x 2) + azim (x 0) (x 2) (x 3) :=
    hc.fan_add (j := 2) (by norm_num) (by norm_num)
  have f3 : azim (x 0) (x 1) (x 4) = azim (x 0) (x 1) (x 3) + azim (x 0) (x 3) (x 4) :=
    hc.fan_add (j := 3) (by norm_num) (by norm_num)
  have i1 : Indep2 (x 0) (x 1) := hc.indep_succ 0
  have i2 : Indep2 (x 0) (x 2) := hc.indep0 (i := 2) (by norm_num) (by norm_num)
  have i3 : Indep2 (x 0) (x 3) := hc.indep0 (i := 3) (by norm_num) (by norm_num)
  have d12 : 0 < det3 (x 0) (x 1) (x 2) := hc.conv0 (l := 2) le_rfl (by norm_num)
  have d14 : 0 < det3 (x 0) (x 1) (x 4) := hc.conv0 (l := 4) (by norm_num) (by norm_num)
  have d23 : 0 < det3 (x 0) (x 2) (x 3) := hc.det0 (j := 2) (by norm_num) (by norm_num)
  have d34 : 0 < det3 (x 0) (x 3) (x 4) := hc.det0 (j := 3) (by norm_num) (by norm_num)
  rw [← azim_eq_dihV i1 d14, ← azim_eq_dihV i1 d12, ← azim_eq_dihV i2 d23, ← azim_eq_dihV i3 d34]
  linarith

/-- **Step (c) of `5T1`**: one of the outer simplices `T₁ = {0, x 1, x 0, x 2}`, `T₄ = {0, x 4, x 0, x 3}` has
`Δ ≥ 20`. -/
theorem t5_angle (h140 : Ineq.Entry0140) (h131 : Ineq.Entry0131) (h090 : Ineq.Entry0090) (h821 : Ineq.Entry0821)
    {x : ℕ → R3} (hL : LFan x 5) (hE : ∀ i, dist (x i) (x (i + 1)) = 2) (hD : DiagGe x 5 3.01)
    (h2 : dist (x 0) (x 2) ≤ 3.237) (h3 : dist (x 0) (x 3) ≤ 3.237) :
    20 ≤ (sx (x 1) (x 0) (x 2)).delta ∨ 20 ≤ (sx (x 4) (x 0) (x 3)).delta := by
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨hA, hB⟩ := hcon
  have hc := hL.conv
  have nb : ∀ i, 4 ≤ ‖x i‖ ^ 2 ∧ ‖x i‖ ^ 2 ≤ 6.3504 := fun i => norm_sq_box (hL.norm_ge i) (hL.norm_le i)
  have e01 : dist (x 0) (x 1) = 2 := hE 0
  have e12 : dist (x 1) (x 2) = 2 := hE 1
  have e23 : dist (x 2) (x 3) = 2 := hE 2
  have e34 : dist (x 3) (x 4) = 2 := hE 3
  have e40 : dist (x 4) (x 0) = 2 := by rw [← hc.x_k]; exact hE 4
  have q01 := t5_e2 e01
  have q12 := t5_e2 e12
  have q23 := t5_e2 e23
  have q34 := t5_e2 e34
  have q40 := t5_e2 e40
  have t2 := t5_d2 (hD 0 2 (by norm_num) (by norm_num) (by omega)) h2
  have t3 := t5_d2 (hD 0 3 (by norm_num) (by norm_num) (by omega)) h3
  have d14 : 3.01 * 3.01 ≤ ‖x 4 - x 1‖ ^ 2 := by
    have h := hD 1 4 (by norm_num) (by norm_num) (by omega)
    rw [← dist_eq_norm, dist_comm]
    nlinarith
  -- the simplices
  have s012 : sx (x 0) (x 1) (x 2) = ⟨‖x 0‖ ^ 2, ‖x 1‖ ^ 2, ‖x 2‖ ^ 2, 4, ‖x 2 - x 0‖ ^ 2, 4⟩ := by
    simp only [sx, q12.1, q01.1]
  have s102 : sx (x 1) (x 0) (x 2) = ⟨‖x 1‖ ^ 2, ‖x 0‖ ^ 2, ‖x 2‖ ^ 2, ‖x 2 - x 0‖ ^ 2, 4, 4⟩ := by
    simp only [sx, q12.1, q01.2]
  have s023 : sx (x 0) (x 2) (x 3) = ⟨‖x 0‖ ^ 2, ‖x 2‖ ^ 2, ‖x 3‖ ^ 2, 4, ‖x 3 - x 0‖ ^ 2, ‖x 2 - x 0‖ ^ 2⟩ := by
    simp only [sx, q23.1]
  have s043 : sx (x 0) (x 4) (x 3) = ⟨‖x 0‖ ^ 2, ‖x 4‖ ^ 2, ‖x 3‖ ^ 2, 4, ‖x 3 - x 0‖ ^ 2, 4⟩ := by
    simp only [sx, q34.2, q40.2]
  have s403 : sx (x 4) (x 0) (x 3) = ⟨‖x 4‖ ^ 2, ‖x 0‖ ^ 2, ‖x 3‖ ^ 2, ‖x 3 - x 0‖ ^ 2, 4, 4⟩ := by
    simp only [sx, q34.2, q40.1]
  have s014 : sx (x 0) (x 1) (x 4) = ⟨‖x 0‖ ^ 2, ‖x 1‖ ^ 2, ‖x 4‖ ^ 2, ‖x 4 - x 1‖ ^ 2, 4, 4⟩ := by
    simp only [sx, q40.2, q01.1]
  -- `Δ > 0` from the convexity
  have d012 : 0 < det3 (x 0) (x 1) (x 2) := hc.conv0 (l := 2) le_rfl (by norm_num)
  have d014 : 0 < det3 (x 0) (x 1) (x 4) := hc.conv0 (l := 4) (by norm_num) (by norm_num)
  have d023 : 0 < det3 (x 0) (x 2) (x 3) := hc.det0 (j := 2) (by norm_num) (by norm_num)
  have d034 : 0 < det3 (x 0) (x 3) (x 4) := hc.det0 (j := 3) (by norm_num) (by norm_num)
  have r043 : det3 (x 0) (x 4) (x 3) = -det3 (x 0) (x 3) (x 4) := by unfold det3; ring
  have p012 : 0 < (sx (x 0) (x 1) (x 2)).delta := by
    rw [delta_eq]; have := pow_pos d012 2; linarith
  have p014 : 0 < (sx (x 0) (x 1) (x 4)).delta := by
    rw [delta_eq]; have := pow_pos d014 2; linarith
  have p023 : 0 < (sx (x 0) (x 2) (x 3)).delta := by
    rw [delta_eq]; have := pow_pos d023 2; linarith
  have p043 : 0 < (sx (x 0) (x 4) (x 3)).delta := by
    rw [delta_eq, r043, neg_sq]; have := pow_pos d034 2; linarith
  -- the angles
  have g012 : dihV (x 0) (x 1) (x 2) =
      Ineq.dihatn_x (‖x 0‖ ^ 2) (‖x 1‖ ^ 2) (‖x 2‖ ^ 2) 4 (‖x 2 - x 0‖ ^ 2) 4 := by
    simp only [dihV_eq_dihatn _ _ _ p012, s012]
  have g014 : dihV (x 0) (x 1) (x 4) =
      Ineq.dihatn_x (‖x 0‖ ^ 2) (‖x 1‖ ^ 2) (‖x 4‖ ^ 2) (‖x 4 - x 1‖ ^ 2) 4 4 := by
    simp only [dihV_eq_dihatn _ _ _ p014, s014]
  have g023 : dihV (x 0) (x 2) (x 3) =
      Ineq.dihatn_x (‖x 0‖ ^ 2) (‖x 2‖ ^ 2) (‖x 3‖ ^ 2) 4 (‖x 3 - x 0‖ ^ 2) (‖x 2 - x 0‖ ^ 2) := by
    simp only [dihV_eq_dihatn _ _ _ p023, s023]
  have g043 : dihV (x 0) (x 4) (x 3) =
      Ineq.dihatn_x (‖x 0‖ ^ 2) (‖x 4‖ ^ 2) (‖x 3‖ ^ 2) 4 (‖x 3 - x 0‖ ^ 2) 4 := by
    simp only [dihV_eq_dihatn _ _ _ p043, s043]
  rw [s012] at p012
  rw [s014] at p014
  rw [s043] at p043
  rw [s102] at hA
  rw [s403] at hB
  have a1 := t5_side h140 h821 (nb 0) (nb 1) (nb 2) t2 p012 hA
  have a4 := t5_side h140 h821 (nb 0) (nb 4) (nb 3) t3 p043 hB
  have aS := h131 _ _ _ _ _ _ (nb 0) (nb 2) (nb 3) ⟨le_rfl, le_rfl⟩ t3 t2
  simp only [Ineq.unit6] at aS
  have aB := t5_big h090 (nb 0) (nb 1) (nb 4) d14 p014
  have hsum := t5_pent_angle hc
  have hcomm := t5_dihV_comm (x 0) (x 3) (x 4)
  have hat := t5_atan
  linarith

end Kepler

#print axioms Kepler.t5_angle
