import Kepler.Analytic.Local.Outer5T

/-!
# The entries of Lemma `5T1` (Section 7) in terms of `τ_d`

The pentagon `v 0, …, v 4` (edges `2`) is sliced along `v 0 v 2` and `v 0 v 3` into the outer simplex `A` (apex
`v 1`, base `v 0 v 2`), the simplex `S = {0, v 0, v 2, v 3}` and the outer simplex `B` (apex `v 4`, base `v 0 v 3`).
With `a₀ = |v 0|²`, `a₂ = |v 2|²`, `a₃ = |v 3|²`, `t₂ = |v 0 - v 2|²`, `t₃ = |v 0 - v 3|²`, the entries of the table of
Lemma `5T1` are stated in the variables `(a₀, a₂, a₃, 4, t₃, t₂)` of `S`, with `A`, `B` the outer simplices on the
edges `126` and `135` of `S`. Here they are restated with `τ_d` of `A` and `B` at the special apex norms (`tdf`):
`z = 2` (`delta_126_x (2·2) …`), `z = 2h₀`, and the points with `Δ = 0` (`flat_term2_126_x 0 …`) or `Δ = 20`
(`flat_term2_135_x 20 …`), which are the larger roots by `td_root`.
-/

namespace Kepler

open Set Filter Topology Real
open scoped RealInnerProductSpace

/-! ## Conversions -/

theorem sol0_lt_5513 : Ineq.sol0 < 0.5513 := by
  rw [sol0_eq]
  have hw : (0.353553 : ℝ) ≤ Ineq.sqrt8⁻¹ := by
    have h8 : Ineq.sqrt8 = √8 := rfl
    have hp : (0 : ℝ) < √8 := Real.sqrt_pos.mpr (by norm_num)
    rw [h8, le_inv_comm₀ (by norm_num) hp, Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 := Real.arctan_strictMono.monotone hw
  have h2 := poly_le_arctan 4 (t := (0.353553 : ℝ)) (by norm_num)
  simp only [Kepler.Nonlinear.atanPoly, Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num at h2
  have hπ := Real.pi_lt_d6
  linarith

theorem sqrt_four' : √((2 : ℝ) * 2) = 2 := Real.sqrt_mul_self (by norm_num)

theorem sqrt_6' : √((2 : ℝ) * 1.26 * 2 * 1.26) = 2.52 := by
  rw [show ((2 : ℝ) * 1.26 * 2 * 1.26) = 2.52 * 2.52 by norm_num, Real.sqrt_mul_self (by norm_num)]

theorem tdmu_eq_mu6 {a b z2 z : ℝ} (hz : √z2 = z) : Ineq.mu6_x z2 a b 0 0 0 = tdmu a b z := by
  unfold Ineq.mu6_x Ineq.mu_y tdmu tdc
  rw [hz]

theorem d126_eq (z2 e1 e2 a0 a2 a3 x4 t3 t2 : ℝ) :
    Ineq.delta_126_x z2 e1 e2 a0 a2 a3 x4 t3 t2 = Ineq.delta_x z2 a0 a2 t2 e1 e2 := by
  unfold Ineq.delta_126_x Ineq.delta_x
  ring

theorem d135_eq (z2 e1 e2 a0 a2 a3 x4 t3 t2 : ℝ) :
    Ineq.delta_135_x z2 e1 e2 a0 a2 a3 x4 t3 t2 = Ineq.delta_x z2 a0 a3 t3 e1 e2 := by
  unfold Ineq.delta_135_x Ineq.delta_x
  ring

theorem tdD_two_eq (a b t : ℝ) : Ineq.delta_x (2 * 2) a b t (2 * 2) (2 * 2) = tdD a b t 2 := by
  unfold tdD
  norm_num

theorem tdD_252_eq (a b t : ℝ) : Ineq.delta_x (2 * 1.26 * 2 * 1.26) a b t (2 * 2) (2 * 2) = tdD a b t 2.52 := by
  unfold tdD
  norm_num

theorem tdD_252_eq' (a b t : ℝ) : Ineq.delta_x (4 * 1.26 * 1.26) a b t 4 4 = tdD a b t 2.52 := by
  unfold tdD
  norm_num

theorem tdf_two (a b t : ℝ) : tdf a b t 2 = tdmu a b 2 * √(tdD a b t 2) - Ineq.sol0 := by
  unfold tdf
  ring

theorem tdf_252 (a b t : ℝ) : tdf a b t 2.52 = tdmu a b 2.52 * √(tdD a b t 2.52) := by
  unfold tdf
  ring

/-- `τ_d` at a point with `Δ = 0` is `φ` at the larger root. -/
theorem tdf_root0 {a b t z : ℝ} (ht : 0 < t) (h2 : 0 < tdD a b t 2) (hz : 2 ≤ z) (hR : tdD a b t z = 0) :
    Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 a b t 4 4) = tdf a b t z := by
  rw [← (td_root ht h2 hz hR).1, q4_flat, Real.sqrt_sq (by linarith)]
  unfold tdf
  rw [hR, Real.sqrt_zero]
  ring

/-- `φ` at the point with `Δ = 20`. -/
theorem flat_root20 {a b t z : ℝ} (ht : 0 < t) (h2 : 20 < tdD a b t 2) (hz : 2 ≤ z) (hR : tdD a b t z = 20) :
    Ineq.flat_term_x (Ineq.edge2_flatD_x1 20 a b t 4 4) = Ineq.sol0 * (z - 2.52) / 0.52 := by
  rw [← (td_root ht h2 hz hR).1, q4_flat, Real.sqrt_sq (by linarith)]

/-- `τ_d ≥ 0.705 φ + 4.47 (0.012 + 0.01 (2·2h₀ - |u| - |w|))` where `Δ = 20`. -/
theorem tdf_R20 {a b t z : ℝ} (ha : 4 ≤ a ∧ a ≤ 6.3504) (hb : 4 ≤ b ∧ b ≤ 6.3504) (hz : 2 ≤ z ∧ z ≤ 2.52)
    (hR : tdD a b t z = 20) :
    0.705 * (Ineq.sol0 * (z - 2.52) / 0.52) + 4.47 * (0.012 + 0.01 * (5.04 - √a - √b)) ≤ tdf a b t z := by
  have hs0 := sol0_lt_5513
  have hsa : √a ≤ 2.52 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [ha.2]
  have hsb : √b ≤ 2.52 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [hb.2]
  have h20 : (4.47 : ℝ) ≤ √20 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hsol : 0.55 < Ineq.sol0 := sol0_bounds.1
  unfold tdf tdmu tdc
  rw [hR]
  have hc : 0 ≤ 0.012 + 0.01 * (5.04 - √a - √b) := by linarith
  have hz' : 0 ≤ 2.52 - z := by linarith [hz.2]
  have hφ : Ineq.sol0 * (z - 2.52) / 0.52 * 0.52 = Ineq.sol0 * (z - 2.52) := div_mul_cancel₀ _ (by norm_num)
  set φ := Ineq.sol0 * (z - 2.52) / 0.52 with hφdef
  linarith [mul_nonneg (sub_nonneg.mpr h20) hc, mul_nonneg (sub_nonneg.mpr h20) hz',
    mul_nonneg hz' (sub_nonneg.mpr hs0.le)]

/-- `τ_d ≥ 0` at the apex norm `2h₀`, and `≥ 0.053` if `Δ ≥ 20` there. -/
theorem tdf_252_nonneg {a b t : ℝ} (ha : 4 ≤ a ∧ a ≤ 6.3504) (hb : 4 ≤ b ∧ b ≤ 6.3504) :
    0 ≤ tdf a b t 2.52 ∧ (20 ≤ tdD a b t 2.52 → 0.053 < tdf a b t 2.52) := by
  have hsa : √a ≤ 2.52 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [ha.2]
  have hsb : √b ≤ 2.52 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [hb.2]
  have hmu : 0.012 ≤ tdmu a b 2.52 := by
    unfold tdmu tdc
    linarith
  rw [tdf_252]
  refine ⟨mul_nonneg (by linarith) (Real.sqrt_nonneg _), fun h => ?_⟩
  have h20 : (4.47 : ℝ) ≤ √(tdD a b t 2.52) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    nlinarith
  nlinarith

end Kepler
