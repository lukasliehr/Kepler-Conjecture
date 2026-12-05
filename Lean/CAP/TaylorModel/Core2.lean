module

public import CAP.TaylorModel.Core

/-!
# Packed Taylor models, part 2: kernel code (`Init` only)

`zeroTM` and `constTM` (a constant), `polyOnly` and `widen` (the error set to `0` or increased), `refresh` (the
magnitude bounds reset to the exact magnitudes), `ratMag` (a rational magnitude at the scale of a context) and
`coef0` (the constant coefficient).
-/

@[expose] public section

namespace CAP.TaylorModel

/-- the zero TM -/
def zeroTM : TM := ⟨0, 0, 0, 0, true⟩

/-- the constant `±mag·2^-S` (`dq` = distance to the intended constant, in units) -/
def constTM (c : Ctx) (ng : Bool) (mag dq : Nat) : TM := addC c ng mag dq zeroTM

/-- keep the polynomial, drop the error (for witnesses: only the polynomial matters) -/
def polyOnly (A : TM) : TM := ⟨A.v, A.a, A.s, 0, A.ok⟩

/-- widen the error by `δ` units -/
def widen (A : TM) (δ : Nat) : TM := ⟨A.v, A.a, A.s, Nat.add A.e δ, A.ok⟩

/-- reset the magnitude bounds to the exact magnitudes (sees cancellation; O(1) bignum operations) -/
def refresh (c : Ctx) (A : TM) : TM :=
  let a := pabs c A
  ⟨A.v, a, ssum c a, A.e, A.ok⟩

/-- `⌊n·2^S/d⌋`: dyadic magnitude of `n/d` (error `< 1` unit) -/
def ratMag (c : Ctx) (n d : Nat) : Nat := Nat.div (Nat.mul n c.twoS) d

/-! ## The constant coefficient -/

/-- constant coefficient of `A` as (negative?, magnitude) -/
def coef0 (c : Ctx) (A : TM) : Bool × Nat :=
  let d := Nat.land (Nat.land (Nat.add A.v c.hb) c.maskK) c.maskW
  (Nat.blt d c.hW, Nat.add (Nat.sub d c.hW) (Nat.sub c.hW d))

end CAP.TaylorModel
