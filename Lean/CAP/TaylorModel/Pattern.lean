module

public import CAP.TaylorModel.Trig
public import CAP.TaylorModel.Core2
public import CAP.Interval.Expr

/-!
# The context of a pattern of kept slots (`Init` only)

`mkCtxP` builds the context of the models whose coefficients lie in `n2` slots of `W` bits, of which the `m`
slots of the pattern `pat` are kept. The operations of `Core.lean`, `Core2.lean` and `Trig.lean` read the kept
slots from the masks of the context only, so that they are operations on these models.
-/

@[expose] public section

namespace CAP.TaylorModel

open CAP.Interval (Ex)

/-! ## Contexts of a pattern of kept slots -/

/-- The context of a pattern: `n2` slots of `W` bits, of which the `m` slots of `pat` are kept; `pat` is the sum
of `2^(W k)` over the kept slots `k`, and `N` is the last kept slot. -/
def mkCtxP (S B W n2 m N pat : Nat) : Ctx :=
  let K := Nat.mul W n2
  { N := N, S := S, B := B, W := W, m := m, K := K,
    wm := Nat.mul W (Nat.add N 1),
    maskK := Nat.sub (Nat.pow 2 K) 1,
    modW := Nat.sub (Nat.pow 2 W) 1,
    maskWm := Nat.mul (Nat.sub (Nat.pow 2 W) 1) pat,
    maskW := Nat.sub (Nat.pow 2 W) 1,
    biasP := Nat.mul (Nat.pow 2 (Nat.sub W 1)) (ones W n2),
    hb := Nat.mul (Nat.pow 2 (Nat.sub W 1)) pat,
    rmask := Nat.mul (Nat.sub (Nat.pow 2 W) (Nat.pow 2 S)) pat,
    ceilAdd := Nat.mul (Nat.sub (Nat.pow 2 S) 1) pat,
    unb := Nat.sub (Nat.pow 2 K) (Nat.mul (Nat.pow 2 (Nat.sub (Nat.sub W 1) S)) pat),
    hiPat := Nat.mul (Nat.sub (Nat.pow 2 W) (Nat.pow 2 B)) pat,
    twoK := Nat.pow 2 K, twoB := Nat.pow 2 B, twoS := Nat.pow 2 S,
    hW := Nat.pow 2 (Nat.sub W 1) }

end CAP.TaylorModel
