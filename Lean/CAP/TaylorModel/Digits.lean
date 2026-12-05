module

public import CAP.TaylorModel.Core
public import CAP.TaylorModel.ListPoly
public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Digit sums in base `2^W`

Facts about `Nat.ofDigits (2^W) L` used by the packed checker: splitting by `take`/`drop` (masks and shifts),
digit-wise `&&&` (via `testBit`), slot-wise floor rounding by one mask and one shift, digit sums by casting out
`2^W - 1`, and the `ones` pattern.
-/

@[expose] public section

namespace CAP.TaylorModel
open Nat

theorem ofDigits_eq_horner (b : ℕ) : ∀ L : List ℕ, Nat.ofDigits b L = horner b L
  | [] => rfl
  | d :: L => by simp [Nat.ofDigits_cons, ofDigits_eq_horner b L]

theorem ofDigits_convL (b : ℕ) (L M : List ℕ) :
    Nat.ofDigits b (convL L M) = Nat.ofDigits b L * Nat.ofDigits b M := by
  simp only [ofDigits_eq_horner, horner_convL]

theorem ofDigits_map_mul (b k : ℕ) (f : ℕ → ℕ) :
    ∀ L : List ℕ, Nat.ofDigits b (L.map (fun x => k * f x)) = k * Nat.ofDigits b (L.map f)
  | [] => by simp
  | d :: L => by simp only [List.map_cons, Nat.ofDigits_cons, ofDigits_map_mul b k f L]; ring

theorem two_pow_gt_one {W : ℕ} (hW : 0 < W) : 1 < 2 ^ W := by
  simpa using Nat.pow_lt_pow_right (by norm_num : 1 < 2) hW

theorem ofDigits_lt_pow {W : ℕ} (hW : 0 < W) (L : List ℕ) (h : ∀ d ∈ L, d < 2 ^ W) :
    Nat.ofDigits (2 ^ W) L < 2 ^ (W * L.length) := by
  rw [pow_mul]; exact Nat.ofDigits_lt_base_pow_length (two_pow_gt_one hW) h

/-! ## Digit-wise `&&&` -/

theorem land_two_pow_mul_add {W d e : ℕ} (hd : d < 2 ^ W) (he : e < 2 ^ W) (a b : ℕ) :
    (2 ^ W * a + d) &&& (2 ^ W * b + e) = 2 ^ W * (a &&& b) + (d &&& e) := by
  have hde : d &&& e < 2 ^ W := Nat.and_lt_two_pow d he
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add a hd, Nat.testBit_two_pow_mul_add b he,
    Nat.testBit_two_pow_mul_add (a &&& b) hde]
  split_ifs <;> simp [Nat.testBit_and]

theorem land_round {W S u : ℕ} (hSW : S ≤ W) (hu : u < 2 ^ W) :
    u &&& (2 ^ W - 2 ^ S) = 2 ^ S * (u / 2 ^ S) := by
  have hpat : 2 ^ W - 2 ^ S = 2 ^ S * (2 ^ (W - S) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hSW]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, hpat, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h1 : S ≤ i
  · rw [Nat.sub_add_cancel h1]
    by_cases h2 : i < W
    · simp [h1, show i - S < W - S by omega]
    · have hb : u.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [hb]
  · simp [h1]

/-! ## Digit sums by casting out `2^W - 1` -/

theorem ofDigits_mod_pred {W : ℕ} (hW : 2 ≤ W) (L : List ℕ) (h : L.sum < 2 ^ W - 1) :
    Nat.ofDigits (2 ^ W) L % (2 ^ W - 1) = L.sum := by
  have h4 : 4 ≤ 2 ^ W := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have hmod : 2 ^ W ≡ 1 [MOD 2 ^ W - 1] := by
    unfold Nat.ModEq
    generalize hX : 2 ^ W = X at h4 ⊢
    calc X % (X - 1) = ((X - 1) + 1) % (X - 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ X)]
      _ = 1 % (X - 1) := Nat.add_mod_left _ _
  have := Nat.ofDigits_modEq' (2 ^ W) 1 (2 ^ W - 1) hmod L
  rw [Nat.ofDigits_one] at this
  unfold Nat.ModEq at this
  rw [this]
  exact Nat.mod_eq_of_lt h

/-! ## The `ones` pattern -/

theorem ofDigits_replicate_one_mul {W : ℕ} :
    ∀ n : ℕ, (2 ^ W - 1) * Nat.ofDigits (2 ^ W) (List.replicate n 1) = 2 ^ (W * n) - 1
  | 0 => by simp
  | n + 1 => by
    have ih := ofDigits_replicate_one_mul (W := W) n
    rw [List.replicate_succ, Nat.ofDigits_cons, Nat.mul_add, mul_one]
    have h1 : 1 ≤ 2 ^ W := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (W * n) := Nat.one_le_two_pow
    have e : (2 ^ W - 1) * (2 ^ W * Nat.ofDigits (2 ^ W) (List.replicate n 1)) =
        2 ^ W * (2 ^ (W * n) - 1) := by rw [← ih]; ring
    rw [e, Nat.mul_sub, mul_one, ← pow_add, show W + W * n = W * (n + 1) by ring]
    have h3 : 2 ^ W ≤ 2 ^ (W * (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    omega

theorem ones_eq {W : ℕ} (hW : 0 < W) (n : ℕ) : ones W n = Nat.ofDigits (2 ^ W) (List.replicate n 1) := by
  have hpos : 0 < 2 ^ W - 1 := by have := two_pow_gt_one hW; omega
  show (2 ^ (W * n) - 1) / (2 ^ W - 1) = _
  rw [← ofDigits_replicate_one_mul n, Nat.mul_div_cancel_left _ hpos]

theorem ofDigits_replicate {W : ℕ} (hW : 0 < W) (n d : ℕ) :
    Nat.ofDigits (2 ^ W) (List.replicate n d) = d * ones W n := by
  rw [ones_eq hW]
  have : List.replicate n d = (List.replicate n 1).map (fun x => d * id x) := by simp
  rw [this, ofDigits_map_mul]
  simp

end CAP.TaylorModel
