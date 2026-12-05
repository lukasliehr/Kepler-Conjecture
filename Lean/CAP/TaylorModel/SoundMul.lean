module

public import CAP.TaylorModel.Sound

/-!
# The real error of the product

`mul_err_real`.
-/

@[expose] public section

namespace CAP.TaylorModel
open Nat

variable {N S B W : ℕ}

/-- the real error bookkeeping of the truncated, rounded product -/
theorem mul_err_real {D f g PA PB sA sB eA eB X0 Zc Tl tl c1 c2 m : ℝ} (hD : 0 < D)
    (hprod : |f * g - PA * PB / (D * D)| ≤ (sA * eB + sB * eA + eA * eB) / (D * D))
    (hzt : PA * PB = X0 + Tl) (htl : |Tl| ≤ tl) (hround : |X0 - D * Zc| ≤ m * D)
    (hc1 : (sA * eB + sB * eA + eA * eB) / D ≤ c1) (hc2 : tl / D ≤ c2) :
    |f * g - Zc / D| ≤ (c1 + c2 + m) / D := by
  have hDD : 0 < D * D := by positivity
  have key : f * g - Zc / D = (f * g - PA * PB / (D * D)) + (X0 - D * Zc) / (D * D) + Tl / (D * D) := by
    rw [hzt]; field_simp; ring
  have b1 : |(X0 - D * Zc) / (D * D)| ≤ m / D := by
    rw [abs_div, abs_of_pos hDD, div_le_div_iff₀ hDD hD]
    nlinarith [abs_nonneg (X0 - D * Zc)]
  have b2 : |Tl / (D * D)| ≤ tl / (D * D) := by
    rw [abs_div, abs_of_pos hDD]; exact div_le_div_of_nonneg_right htl hDD.le
  have b3 : (sA * eB + sB * eA + eA * eB) / (D * D) ≤ c1 / D := by
    rw [← div_div]; exact div_le_div_of_nonneg_right hc1 hD.le
  have b4 : tl / (D * D) ≤ c2 / D := by
    rw [← div_div]; exact div_le_div_of_nonneg_right hc2 hD.le
  rw [key]
  calc |(f * g - PA * PB / (D * D)) + (X0 - D * Zc) / (D * D) + Tl / (D * D)|
      ≤ |f * g - PA * PB / (D * D)| + |(X0 - D * Zc) / (D * D)| + |Tl / (D * D)| := abs_add_three _ _ _
    _ ≤ c1 / D + m / D + c2 / D := by linarith
    _ = (c1 + c2 + m) / D := by ring

end CAP.TaylorModel
