module

public import CAP.Interval.Kernel

/-!
# Power series: the denominators (`Init` only)

For natural numbers `α, β ≥ 1` the series `∑ i, (-1) ^ i * x ^ (2 * i) / ∏ j < i, (2 * j + α) * (2 * j + β)` is
`cos x` for `(α, β) = (1, 2)` and `sin x / x` for `(2, 3)`. `serK α β i = (2 i + α) (2 i + β)` is the
denominator of its step `i`.
-/

@[expose] public section

namespace CAP.Interval

/-- The denominator `(2 i + α) (2 i + β)` of the step `i`. -/
def serK (α β i : Nat) : Nat := Nat.mul (Nat.add (Nat.mul 2 i) α) (Nat.add (Nat.mul 2 i) β)

end CAP.Interval
