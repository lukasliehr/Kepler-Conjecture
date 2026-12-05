module

public import CAP.TaylorModel.Round

/-!
# Digits: sums, differences and masks

`ofDigits_map_add`, `ofDigits_map_sub`: the numbers of digit-wise sums and differences; `digit_cases`,
`land_full`, `land_half`: a digit below `2 ^ W` and its masks; `absDigit_offset`: the magnitude of a digit with an
offset.
-/

@[expose] public section

namespace CAP.TaylorModel
open Nat

/-! ## Digitwise operations on lists that are images of one digit list -/

theorem ofDigits_map_add (b : ℕ) (f g : ℕ → ℕ) : ∀ L : List ℕ,
    Nat.ofDigits b (L.map f) + Nat.ofDigits b (L.map g) = Nat.ofDigits b (L.map (fun x => f x + g x))
  | [] => by simp
  | d :: L => by
    simp only [List.map_cons, Nat.ofDigits_cons]
    rw [← ofDigits_map_add b f g L]; ring

theorem ofDigits_map_sub (b : ℕ) (f g : ℕ → ℕ) (L : List ℕ) (h : ∀ x ∈ L, g x ≤ f x) :
    Nat.ofDigits b (L.map f) - Nat.ofDigits b (L.map g) = Nat.ofDigits b (L.map (fun x => f x - g x)) := by
  have e : L.map f = L.map (fun x => (f x - g x) + g x) :=
    List.map_congr_left (fun x hx => (Nat.sub_add_cancel (h x hx)).symm)
  rw [e, ← ofDigits_map_add, Nat.add_sub_cancel]

/-! ## Per-digit facts -/

theorem digit_cases {W d : ℕ} (hW : 1 ≤ W) (hd : d < 2 ^ W) :
    (d / 2 ^ (W - 1) = 0 ∧ d < 2 ^ (W - 1)) ∨ (d / 2 ^ (W - 1) = 1 ∧ 2 ^ (W - 1) ≤ d) := by
  have hH : 2 ^ W = 2 * 2 ^ (W - 1) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hp : 0 < 2 ^ (W - 1) := Nat.two_pow_pos _
  rcases Nat.lt_or_ge d (2 ^ (W - 1)) with h | h
  · exact Or.inl ⟨Nat.div_eq_of_lt h, h⟩
  · refine Or.inr ⟨?_, h⟩
    apply Nat.div_eq_of_lt_le
    · omega
    · omega

theorem land_full {W d : ℕ} (hd : d < 2 ^ W) : d &&& (2 ^ W - 1) = d := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hd]

theorem land_half {W d : ℕ} (hW : 1 ≤ W) (hd : d < 2 ^ W) :
    d &&& 2 ^ (W - 1) = 2 ^ (W - 1) * (d / 2 ^ (W - 1)) := by
  have e : 2 ^ (W - 1) = 2 ^ W - 2 ^ (W - 1) := by
    have : 2 ^ W = 2 * 2 ^ (W - 1) := by
      conv_lhs => rw [show W = (W - 1) + 1 by omega]
      rw [pow_succ]; ring
    omega
  conv_lhs => rw [e]
  exact land_round (by omega) hd

/-! ## Digits with an offset -/

theorem absDigit_offset (x : ℤ) (H : ℕ) (hx : 0 ≤ x + (H : ℤ)) :
    ((x + (H : ℤ)).toNat - H) + (H - (x + (H : ℤ)).toNat) = x.natAbs := by
  omega

end CAP.TaylorModel
