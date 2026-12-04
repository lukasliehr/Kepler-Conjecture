import Kepler.Nonlinear.Kernel

/-!
# (C1) Nonlinear inequalities: evaluation of a certificate by compiled code

These functions run the code of `Kernel.lean` with `#eval` and report the leaves of a tree on which the test
fails, and the model of a disjunct on a box. They are tools of the search for certificates; no theorem uses
them.
-/

namespace Kepler.Nonlinear

open CAP.TaylorModel

/-- The model of a disjunct on a box. -/
def leafModel (c : Ctx) (p : NPar) (ev : Ev) (b : Box) : TM :=
  ev c p (varT c 35 b.l0 b.h0) (varT c 36 b.l1 b.h1) (varT c 39 b.l2 b.h2)
    (varT c 45 b.l3 b.h3) (varT c 47 b.l4 b.h4) (varT c 52 b.l5 b.h5)

/-- `(valid, negative, |c₀|, range without c₀, error)` of the model of a disjunct on a box. -/
def leafInfo (c : Ctx) (p : NPar) (ev : Ev) (b : Box) : Bool × Bool × Nat × Nat × Nat :=
  let T := leafModel c p ev b
  let d := coef0 c T
  let U := addC c (!d.1) d.2 0 T
  (T.ok && U.ok, d.1, d.2, rangeX c U, T.e)

/-- The leaves of a tree on which the test fails: the path (`l`, `r`), the disjunct and `leafInfo`. -/
def failures (c : Ctx) (p : NPar) (evs : List (Bool × Ev)) : Tree → Box → String →
    List (String × Nat × Bool × Bool × Nat × Nat × Nat)
  | .leaf d, b, path =>
    match evs[d]? with
    | none => [(path, d, false, false, 0, 0, 0)]
    | some (strict, ev) =>
      if leafOK c strict (leafModel c p ev b) then [] else [(path, d, leafInfo c p ev b)]
  | .split i l r, b, path =>
    failures c p evs l (boxL b i) (path ++ "l") ++ failures c p evs r (boxR b i) (path ++ "r")

/-- The number of leaves of a tree. -/
def Tree.leaves : Tree → Nat
  | .leaf _ => 1
  | .split _ l r => l.leaves + r.leaves

end Kepler.Nonlinear
