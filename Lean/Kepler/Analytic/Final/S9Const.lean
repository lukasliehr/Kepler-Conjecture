import Kepler.Analytic.Final.S9Base
import Kepler.Analytic.Tame.Arctan

/-!
# Section 9: the constants of the linear programs

Rational enclosures of `π` (Mathlib), `σ₀ = sol0` (from the series of the arc tangent at `1/√8`, seventeen
terms), `√8`, and `c₁ = σ₀/π`, and the comparisons of the numbers of `Kepler/LP/Data.lean` (times `cD`) with the
irrational constants that they enclose.
-/

namespace Kepler.S9

open Kepler.LP Real Kepler.Nonlinear

theorem pi_lo : (3.14159265358979323846 : ℝ) < π := Real.pi_gt_d20
theorem pi_hi : π < 3.14159265358979323847 := Real.pi_lt_d20

theorem sqrt8_lo : (2.82842712474619009760 : ℝ) < √8 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt8_hi : √8 < 2.82842712474619009761 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem w_sq : (√8)⁻¹ ^ 2 = 1 / 8 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem w_pos : 0 < (√8)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

theorem w_lo : (0.35355339059327376220 : ℝ) < (√8)⁻¹ := by
  have h2 := w_sq
  have h0 := w_pos
  nlinarith

theorem w_hi : (√8)⁻¹ < 0.35355339059327376221 := by
  have h2 := w_sq
  have h0 := w_pos
  nlinarith

theorem w_pow (i : ℕ) : (√8)⁻¹ ^ (2 * i + 1) = (√8)⁻¹ * (1 / 8) ^ i := by
  rw [pow_succ, pow_mul, w_sq]; ring

/-- `arctan (1/√8)` to `10⁻¹⁷`. -/
theorem atan_w : (0.3398369094541219366 : ℝ) < arctan (√8)⁻¹ ∧ arctan (√8)⁻¹ < 0.3398369094541219457 := by
  have hl := poly_le_arctan 16 w_pos.le
  have hu := arctan_le_poly 16 w_pos.le
  have h35 : (√8)⁻¹ ^ (2 * 16 + 3) = (√8)⁻¹ * (1 / 8) ^ 17 := by
    rw [show 2 * 16 + 3 = 2 * 17 + 1 by norm_num]; exact w_pow 17
  rw [h35] at hl hu
  simp only [atanPoly, Finset.sum_range_succ, Finset.sum_range_zero, w_pow] at hl hu
  norm_num at hl hu
  have a := w_lo
  have b := w_hi
  constructor <;> linarith

/-- `σ₀ = 3 arccos(1/3) - π` to `3 · 10⁻¹⁷`. -/
theorem sol0_lo : (0.55128559843253078 : ℝ) < Ineq.sol0 := by
  rw [sol0_eq]; unfold Ineq.sqrt8
  have := atan_w.2; have := pi_lo; linarith

theorem sol0_hi : Ineq.sol0 < 0.55128559843253081 := by
  rw [sol0_eq]; unfold Ineq.sqrt8
  have := atan_w.1; have := pi_hi; linarith

/-- `c₁ = σ₀ / π`. -/
theorem c1_lo : (0.17547965609182180 : ℝ) < Ineq.sol0 / π := by
  rw [lt_div_iff₀ Real.pi_pos]; have := sol0_lo; have := pi_hi; nlinarith

theorem c1_hi : Ineq.sol0 / π < 0.17547965609182182 := by
  rw [div_lt_iff₀ Real.pi_pos]; have := sol0_hi; have := pi_lo; nlinarith

/-! ## The numbers of `Data.lean` -/

theorem cD_pos : (0 : ℝ) < cD := by norm_num [cD]

theorem k_cPiU : π * cD ≤ (cPiU : ℝ) := by have := pi_hi; norm_num [cPiU, cD]; linarith
theorem k_cPiL : (cPiL : ℝ) ≤ π * cD := by have := pi_lo; norm_num [cPiL, cD]; linarith
theorem k_c2PiU : 2 * π * cD ≤ (c2PiU : ℝ) := by have := pi_hi; norm_num [c2PiU, cD]; linarith
theorem k_c2PiL : (c2PiL : ℝ) ≤ 2 * π * cD := by have := pi_lo; norm_num [c2PiL, cD]; linarith
theorem k_cPiSolU : (π + Ineq.sol0) * cD ≤ (cPiSolU : ℝ) := by
  have := pi_hi; have := sol0_hi; norm_num [cPiSolU, cD]; linarith
theorem k_cPiSolL : (cPiSolL : ℝ) ≤ (π + Ineq.sol0) * cD := by
  have := pi_lo; have := sol0_lo; norm_num [cPiSolL, cD]; linarith
theorem k_cSqrt8U : √8 * cD ≤ (cSqrt8U : ℝ) := by have := sqrt8_hi; norm_num [cSqrt8U, cD]; linarith
theorem k_cSqrt8L : (cSqrt8L : ℝ) ≤ √8 * cD := by have := sqrt8_lo; norm_num [cSqrt8L, cD]; linarith
theorem k_cRhb : (1 + Ineq.sol0 / π) * cD ≤ (cRhb : ℝ) := by have := c1_hi; norm_num [cRhb, cD]; linarith
theorem k_cRhoU : (1 + Ineq.sol0 / π * (18 / 52)) * cD ≤ (cRhoU : ℝ) := by
  have := c1_hi; norm_num [cRhoU, cD]; linarith
theorem k_cRhoL : (cRhoL : ℝ) ≤ (1 + Ineq.sol0 / π * (18 / 52)) * cD := by
  have := c1_lo; norm_num [cRhoL, cD]; linarith

theorem k_bAz : π * S15 ≤ (bAz : ℝ) := by have := pi_hi; norm_num [bAz, S15]; linarith
theorem k_bRh : (π + Ineq.sol0) * S15 ≤ (bRh : ℝ) := by
  have := pi_hi; have := sol0_hi; norm_num [bRh, S15]; linarith
theorem k_bSol : 4 * π * S15 ≤ (bSol : ℝ) := by have := pi_hi; norm_num [bSol, S15]; linarith

/-- The rows `rhazim_sum`: `2π ρ(y) = 2π + 2σ₀ (y - 2)/0.52`, enclosed by the numbers of the rows. -/
theorem k_rhzLo {y : ℝ} (hy : 2 ≤ y) :
    (cRhzLoRp : ℝ) - cRhzLoRn ≤ (2 * π + 2 * Ineq.sol0 * ((y - 2) / 0.52)) * cD - cRhzLo * y := by
  have := pi_lo; have := sol0_lo
  norm_num [cRhzLoRp, cRhzLoRn, cRhzLo, cD]
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show (0 : ℝ) ≤ 1 by norm_num)]

theorem k_rhzHi {y : ℝ} (hy : 2 ≤ y) :
    (cRhzHiRp : ℝ) - cRhzHiRn ≤ cRhzHi * y - (2 * π + 2 * Ineq.sol0 * ((y - 2) / 0.52)) * cD := by
  have := pi_hi; have := sol0_hi
  norm_num [cRhzHiRp, cRhzHiRn, cRhzHi, cD]
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show (0 : ℝ) ≤ 1 by norm_num)]

end Kepler.S9

#print axioms Kepler.S9.sol0_lo
#print axioms Kepler.S9.k_rhzLo
