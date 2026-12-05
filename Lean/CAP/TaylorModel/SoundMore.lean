module

public import CAP.TaylorModel.SoundMul
public import CAP.TaylorModel.PAbs

/-!
# The real error of the scalar multiple and of the reciprocal

`smul_err_real`, `recip_err_real`.
-/

@[expose] public section

namespace CAP.TaylorModel
open Nat

variable {N S B W : ℕ}

theorem smul_err_real {D σ F P s0 q dq sA eA Zc c1 m : ℝ} (hD : 0 < D)
    (hF : |F - P / D| ≤ eA / D) (hP : |P| ≤ sA) (hs0 : |s0| = q) (hσ : |σ - s0 / D| ≤ dq / D)
    (_heA : 0 ≤ eA) (hround : |s0 * P - D * Zc| ≤ m * D) (hc1 : (q * eA + dq * (sA + eA)) / D ≤ c1) :
    |σ * F - Zc / D| ≤ (c1 + m) / D := by
  have hDD : 0 < D * D := by positivity
  have hσa : |σ| ≤ q / D + dq / D := by
    have h1 : |s0 / D| = q / D := by rw [abs_div, hs0, abs_of_pos hD]
    calc |σ| = |s0 / D + (σ - s0 / D)| := by ring_nf
      _ ≤ |s0 / D| + |σ - s0 / D| := abs_add_le _ _
      _ ≤ q / D + dq / D := by rw [h1]; linarith
  have key : σ * F - Zc / D = σ * (F - P / D) + (σ - s0 / D) * (P / D) + (s0 * P - D * Zc) / (D * D) := by
    field_simp; ring
  have b1 : |σ * (F - P / D)| ≤ (q / D + dq / D) * (eA / D) := by
    rw [abs_mul]; exact mul_le_mul hσa hF (abs_nonneg _) ((abs_nonneg σ).trans hσa)
  have b2 : |(σ - s0 / D) * (P / D)| ≤ dq / D * (sA / D) := by
    rw [abs_mul, abs_div, abs_of_pos hD]
    exact mul_le_mul hσ (div_le_div_of_nonneg_right hP hD.le) (by positivity)
      ((abs_nonneg _).trans hσ)
  have b3 : |(s0 * P - D * Zc) / (D * D)| ≤ m / D := by
    rw [abs_div, abs_of_pos hDD, div_le_div_iff₀ hDD hD]
    nlinarith [abs_nonneg (s0 * P - D * Zc)]
  have b4 : (q / D + dq / D) * (eA / D) + dq / D * (sA / D) = (q * eA + dq * (sA + eA)) / D / D := by
    field_simp; ring
  have b5 : (q * eA + dq * (sA + eA)) / D / D ≤ c1 / D := div_le_div_of_nonneg_right hc1 hD.le
  rw [key]
  calc |σ * (F - P / D) + (σ - s0 / D) * (P / D) + (s0 * P - D * Zc) / (D * D)|
      ≤ |σ * (F - P / D)| + |(σ - s0 / D) * (P / D)| + |(s0 * P - D * Zc) / (D * D)| := abs_add_three _ _ _
    _ ≤ c1 / D + m / D := by linarith
    _ = (c1 + m) / D := by ring

/-! ## Reciprocal from a supplied witness -/

theorem recip_err_real {a b ε sR : ℝ} (hab : |1 - a * b| ≤ ε) (hε : ε < 1 / 2) (ha : |a| ≤ sR) :
    b ≠ 0 ∧ |b⁻¹ - a| ≤ ε * sR / (1 - ε) := by
  have h0 : 0 ≤ ε := (abs_nonneg _).trans hab
  have h1 : 1 - ε ≤ |a * b| := by
    have := abs_sub_abs_le_abs_sub 1 (a * b)
    rw [abs_one] at this
    linarith
  have hab0 : 0 < |a * b| := by linarith
  have hb : b ≠ 0 := by
    intro hb; rw [hb, mul_zero, abs_zero] at hab0; exact lt_irrefl _ hab0
  have hb0 : 0 < |b| := abs_pos.mpr hb
  refine ⟨hb, ?_⟩
  have e : b⁻¹ - a = (1 - a * b) / b := by field_simp
  rw [e, abs_div, div_le_div_iff₀ hb0 (by linarith)]
  rw [abs_mul] at h1
  calc |1 - a * b| * (1 - ε) ≤ ε * (1 - ε) := mul_le_mul_of_nonneg_right hab (by linarith)
    _ ≤ ε * (|a| * |b|) := mul_le_mul_of_nonneg_left h1 h0
    _ ≤ ε * (sR * |b|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hb0.le) h0
    _ = ε * sR * |b| := by ring

end CAP.TaylorModel
