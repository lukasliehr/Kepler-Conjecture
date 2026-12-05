module

public import CAP.TaylorModel.Rep
public import Mathlib.Tactic.FieldSimp

/-!
# Rounding: integer and real facts

`toNat_div_offset`, `abs_ediv_le_ceil`, `le_cdiv`, `le_ceil_div`: quotients rounded down and up; `prod_err`: the
real error of a product of two models.
-/

@[expose] public section

namespace CAP.TaylorModel
open Nat

theorem toNat_div_offset {S W : ℕ} (hSW : S + 1 ≤ W) (x : ℤ) (hx : 0 ≤ x + 2 ^ (W - 1)) :
    (x + 2 ^ (W - 1)).toNat / 2 ^ S = (x / 2 ^ S + 2 ^ (W - 1 - S)).toNat := by
  have hdvd : (2 : ℤ) ^ S ∣ 2 ^ (W - 1) := pow_dvd_pow 2 (by omega)
  have hsplit : (2 : ℤ) ^ (W - 1) / 2 ^ S = 2 ^ (W - 1 - S) := by
    rw [show W - 1 = S + (W - 1 - S) by omega, pow_add, Int.mul_ediv_cancel_left _ (by positivity)]
    congr 1
    omega
  have h1 : (x + 2 ^ (W - 1)) / 2 ^ S = x / 2 ^ S + 2 ^ (W - 1 - S) := by
    rw [Int.add_ediv_of_dvd_right hdvd, hsplit]
  have h2 : 0 ≤ x / 2 ^ S + 2 ^ (W - 1 - S) := by
    rw [← h1]; exact Int.ediv_nonneg hx (by positivity)
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg h2, ← h1, ← Int.ofNat_ediv_ofNat, Int.toNat_of_nonneg hx]
  push_cast
  rfl

/-- `|⌊x/d⌋| ≤ ⌈g/d⌉` whenever `|x| ≤ g` -/
theorem abs_ediv_le_ceil (x : ℤ) (d : ℕ) (hd : 0 < d) (g : ℕ) (hx : |x| ≤ g) :
    |x / (d : ℤ)| ≤ (((g + (d - 1)) / d : ℕ) : ℤ) := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have h1 : 0 ≤ x % d := Int.emod_nonneg x hd'.ne'
  have h2 : x % d < d := Int.emod_lt_of_pos x hd'
  have h2' : x % (d : ℤ) ≤ d - 1 := by omega
  have h3 : (d : ℤ) * (x / d) + x % d = x := Int.mul_ediv_add_emod x d
  have hx' := abs_le.mp hx
  rw [← Int.ofNat_ediv_ofNat, Int.le_ediv_iff_mul_le hd']
  push_cast [Nat.cast_sub (show 1 ≤ d from hd)]
  rcases abs_cases (x / (d : ℤ)) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h, mul_comm]; linarith
  · rw [h, neg_mul, mul_comm]; linarith

/-- product error: `|f g - (pA pB)/D²| ≤ (sA eB + sB eA + eA eB)/D²` for enclosures at scale `1/D` -/
theorem prod_err {D f g pA pB sA sB eA eB : ℝ} (hD : 0 < D)
    (hf : |f - pA / D| ≤ eA / D) (hg : |g - pB / D| ≤ eB / D) (hpA : |pA| ≤ sA) (hpB : |pB| ≤ sB)
    (heA : 0 ≤ eA) (_heB : 0 ≤ eB) :
    |f * g - pA * pB / (D * D)| ≤ (sA * eB + sB * eA + eA * eB) / (D * D) := by
  set dA := f - pA / D
  set dB := g - pB / D
  have e : f * g - pA * pB / (D * D) = pA / D * dB + pB / D * dA + dA * dB := by
    simp only [dA, dB]; field_simp; ring
  rw [e]
  have h1 : |pA / D * dB| ≤ sA / D * (eB / D) := by
    rw [abs_mul, abs_div, abs_of_pos hD]
    exact mul_le_mul (div_le_div_of_nonneg_right hpA hD.le) hg (abs_nonneg _) (by
      have := abs_nonneg pA; exact div_nonneg (this.trans hpA) hD.le)
  have h2 : |pB / D * dA| ≤ sB / D * (eA / D) := by
    rw [abs_mul, abs_div, abs_of_pos hD]
    exact mul_le_mul (div_le_div_of_nonneg_right hpB hD.le) hf (abs_nonneg _) (by
      have := abs_nonneg pB; exact div_nonneg (this.trans hpB) hD.le)
  have h3 : |dA * dB| ≤ eA / D * (eB / D) := by
    rw [abs_mul]; exact mul_le_mul hf hg (abs_nonneg _) (div_nonneg heA hD.le)
  calc |pA / D * dB + pB / D * dA + dA * dB| ≤ |pA / D * dB| + |pB / D * dA| + |dA * dB| := abs_add_three _ _ _
    _ ≤ sA / D * (eB / D) + sB / D * (eA / D) + eA / D * (eB / D) := by linarith
    _ = (sA * eB + sB * eA + eA * eB) / (D * D) := by field_simp

/-- `x / 2^S ≤ ⌈x / 2^S⌉` as reals -/
theorem le_cdiv (S x : ℕ) : (x : ℝ) / 2 ^ S ≤ (cdiv S x : ℝ) := by
  have hc : cdiv S x = (x + (2 ^ S - 1)) / 2 ^ S := by
    show (x + (2 ^ S - 1)) >>> S = _
    rw [Nat.shiftRight_eq_div_pow]
  have hpos : 0 < 2 ^ S := Nat.two_pow_pos S
  have key : x ≤ 2 ^ S * cdiv S x := by
    rw [hc]
    have := Nat.div_add_mod (x + (2 ^ S - 1)) (2 ^ S)
    have := Nat.mod_lt (x + (2 ^ S - 1)) hpos
    omega
  rw [div_le_iff₀ (by positivity)]
  have : (x : ℝ) ≤ ((2 ^ S * cdiv S x : ℕ) : ℝ) := by exact_mod_cast key
  push_cast at this
  linarith

/-- `x / d ≤ ⌈x / d⌉` with the Nat ceiling `(x + d - 1) / d` -/
theorem le_ceil_div (x d : ℕ) (hd : 0 < d) : (x : ℝ) / d ≤ (((x + (d - 1)) / d : ℕ) : ℝ) := by
  have key : x ≤ d * ((x + (d - 1)) / d) := by
    have := Nat.div_add_mod (x + (d - 1)) d
    have := Nat.mod_lt (x + (d - 1)) hd
    omega
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  have : (x : ℝ) ≤ ((d * ((x + (d - 1)) / d) : ℕ) : ℝ) := by exact_mod_cast key
  push_cast at this
  linarith

end CAP.TaylorModel
