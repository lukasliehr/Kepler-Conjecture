module

/-!
# Packed natural numbers (`Init` only)

A vector `(x₀, …, xₙ₋₁)` of natural numbers below `2 ^ w` is stored as the single natural number
`∑ⱼ xⱼ * 2 ^ (w * j)`; the entries are the *slots* and `w` is the *slot width*. `mask w` is `2 ^ w - 1`, and
`slot w x j` is the slot `j` of `x`. The definitions call the primitive operations on `Nat` explicitly, since
these are the operations that the Lean kernel evaluates with arbitrary-precision arithmetic.
-/

@[expose] public section

namespace CAP

/-- `2 ^ w - 1` -/
def mask (w : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 w) 1

/-- Slot `j` of the packed vector `x` with slot width `w`. -/
def slot (w x j : Nat) : Nat := Nat.land (Nat.shiftRight x (Nat.mul w j)) (mask w)

end CAP
