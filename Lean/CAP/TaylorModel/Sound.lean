module

public import CAP.TaylorModel.Round

/-!
# Residues and powers of two

`neg_emod_emod`, `toZ_mod_mask`, `ceil_le_self`, `two_pow_W`.
-/

@[expose] public section

namespace CAP.TaylorModel
open Nat

/-! ## Helpers -/

theorem neg_emod_emod (a n : ℤ) : (-(a % n)) % n = (-a) % n := by
  have : -(a % n) = -a + n * (a / n) := by rw [Int.emod_def]; ring
  rw [this, Int.add_mul_emod_self_left]

theorem ceil_le_self (S g : ℕ) : (g + (2 ^ S - 1)) / 2 ^ S ≤ g := by
  have hpos := Nat.two_pow_pos S
  have : (g + (2 ^ S - 1)) / 2 ^ S < g + 1 := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    have : g ≤ g * 2 ^ S := Nat.le_mul_of_pos_right g hpos
    rw [Nat.add_mul, one_mul]
    omega
  omega

theorem two_pow_W {W : ℕ} (hW : 1 ≤ W) : (2 : ℕ) ^ W = 2 * 2 ^ (W - 1) := by
  conv_lhs => rw [show W = (W - 1) + 1 by omega]
  exact pow_succ' 2 (W - 1)

theorem toZ_mod_mask {K x : ℕ} : (((x &&& (2 ^ K - 1)) : ℕ) : ℤ) = (x : ℤ) % 2 ^ K := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Int.natCast_emod]; push_cast; rfl

variable {N S B W : ℕ}

end CAP.TaylorModel
