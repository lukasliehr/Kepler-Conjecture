import CAP.TaylorModel.Pattern

/-!
# (C1) Nonlinear inequalities: kernel code (`Init` and the kernel code of `CAP` only)

**Statement.** A function `f` of six real variables is given by a program: a finite sequence of constants,
sums, differences, products, quotients, square roots and arc tangents that starts from the variables. The
constants are closed expressions in rational numbers, `π` and named real numbers. For a box `b` and a tree of bisections of `b`: on every leaf of the tree the value of the disjunct that
the leaf names is negative (or not positive, for a disjunct that is not strict).

**The test of a leaf.** On a box the variables are the affine functions `x_i = m_i + r_i t_i` of a point `t` of
`[-1, 1]^6`. Every expression of the program is enclosed by a Taylor model of order two in `t`: a polynomial of
degree two with integer coefficients at the scale `2^-S` and an error bound. The models are the packed models of
`CAP.TaylorModel` for a pattern of kept slots: the slot of the monomial `t_i` is `35 + s_i` and that of `t_i t_j`
is `70 + s_i + s_j`, with `s = (0, 1, 4, 10, 12, 17)`; sums of two of these six numbers determine the pair, so
no two monomials of degree at most two meet in a slot, and a product of two models is one product of natural
numbers. Monomials of degree three and four fall into slots that are not kept, and their coefficients are added
to the error bound.

* Sums, differences, products: the operations of `Core.lean`, each followed by `refresh`.
* Reciprocals (`opInv`): the polynomial `(1 - δ + δ²) / m` for the centre `m` of the argument `D` and
  `δ = (D - m) / m`, with the test `recip` of the defect `1 - R D`.
* Square roots (`opSqrt`): the Taylor polynomial `P` of degree two at the centre of the argument `u`, then the
  model of the defect `u - P²` with its exact range `ε`; then `|√u - P| ≤ ε / (√u + P)`.
* Arc tangents (`opAtan`): the Taylor polynomial of degree two at the centre `m` of the argument, with the
  remainder from `atan u - atan m = atan w`, `w = (u - m) / (1 + m u)`. If the argument has no model, the result
  is the constant `0` with the error `π / 2`.
* The value at a leaf is negative if the constant coefficient `c₀` of its model is negative and exceeds the
  range of the model without `c₀` (`leafOK`).

A program is evaluated in two forms. `run` evaluates a list of instructions with a list of registers; it is the
form of the soundness proof (`Sound.lean`). For the kernel every program is also written as a term in which each
register is a bound variable (written by `certgen/ineqgen.py`), and the two forms are equal by reduction
(`KernelRfl.lean`). Every operation receives models whose fields are numerals (`withT`).

All functions are executable (`implemented_by`), so that `#eval` runs the same code on a certificate before the
kernel does.
-/

namespace Kepler.Nonlinear

open CAP.TaylorModel

/-! ## Evaluation once -/

/-- The implementation of `frc` for compiled code. -/
def frcImpl {α : Type} (v : Nat) (F : Nat → α) : α := F v

/-- `F v`, with the value of `v` as a numeral: the recursor needs the numeral of `v + 1` before it can take a
step (`CAP.frcN`). -/
@[implemented_by frcImpl] def frc {α : Type} (v : Nat) (F : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (F 0) (fun m _ => F m) (Nat.add v 1)

/-- The implementation of `withT` for compiled code. -/
def withTImpl {R : Type} (T : TM) (k : TM → R) : R := k T

/-- `k T`, with the fields of the model `T` as numerals. -/
@[implemented_by withTImpl] def withT {R : Type} (T : TM) (k : TM → R) : R :=
  frc T.v fun v => frc T.a fun a => frc T.s fun s => frc T.e fun e =>
    Bool.rec (motive := fun _ => R) (k ⟨v, a, s, e, false⟩) (k ⟨v, a, s, e, true⟩) T.ok

/-! ## Parameters -/

/-- The parameters of an evaluation: `|π - piM 2^-S| ≤ piD 2^-S`; `nA + 1` terms of the series of the arc
tangent. -/
structure NPar where
  piM : Nat
  piD : Nat
  nA : Nat

/-- An upper bound of `π / 2` in units. -/
def piHalfUp (p : NPar) : Nat := Nat.add (Nat.shiftRight (Nat.add p.piM p.piD) 1) 1

/-- A model without a meaning. -/
def badT : TM := ⟨0, 0, 0, 0, false⟩

/-! ## Sums, products, reciprocals -/

def opAdd (c : Ctx) (x y : TM) : TM := refresh c (add c x y)

def opSub (c : Ctx) (x y : TM) : TM := refresh c (add c x (neg c y))

def opNeg (c : Ctx) (x : TM) : TM := neg c x

def opMul (c : Ctx) (x y : TM) : TM := refresh c (mul c x y)

/-- The reciprocal of a model `D` with the centre `m = ± d₀`: with `δ = (D - m) / m` the polynomial is
`R = (1 - δ + δ²) / m` (only its coefficients matter), and `recip` bounds `|1 / D - R|` by the exact range of the
defect `1 - R D`. -/
def opInv (c : Ctx) (D : TM) : TM :=
  (fun (d : Bool × Nat) =>
    frc d.2 fun d0 =>
    frc (Nat.div (Nat.mul c.twoS c.twoS) d0) fun r0 =>
    withT (refresh c (addC c (!d.1) d0 0 D)) fun Δ =>
    withT (smul c d.1 r0 0 Δ) fun δ =>
    withT (refresh c (mul c δ δ)) fun δ2 =>
    withT (refresh c (polyOnly (smul c d.1 r0 0 (addC c false c.twoS 0 (add c (neg c δ) δ2))))) fun R =>
    withT (recip c D R) fun T =>
    (⟨T.v, T.a, T.s, T.e, T.ok && Nat.blt 0 d0⟩ : TM))
  (coef0 c D)

def opDiv (c : Ctx) (x y : TM) : TM := withT (opInv c y) fun r => refresh c (mul c x r)

/-! ## Square roots -/

/-- The implementation of `sqIt` for compiled code. -/
def sqItImpl (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => sqItImpl n k (Nat.shiftRight (Nat.add x (Nat.div n x)) 1)

/-- `k` steps of Newton's iteration for the square root of `n`, from `x`. -/
@[implemented_by sqItImpl] def sqIt (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x)
    (fun _ ih x => frc (Nat.shiftRight (Nat.add x (Nat.div n x)) 1) ih)

/-- An approximation of the square root of `n` from below. Nothing is proved about it: every use tests what it
needs. Seven steps from a power of two between the root and twice the root, then one correction. -/
def isqrt (n : Nat) : Nat :=
  frc (sqIt n 7 (Nat.pow 2 (Nat.add (Nat.shiftRight (Nat.log2 n) 1) 1))) fun r =>
    cond (Nat.blt n (Nat.mul r r)) (Nat.sub r 1) r

/-- The square root of a model `u` with a positive centre `c₀` and a range `ρ < c₀` of `u - c₀`.

With `r ≈ √c₀` the polynomial is `P = r + (u - c₀) / (2 r) - (u - c₀)² / (8 r³)` (only its coefficients matter),
`E` is the model of `u - P²` and `ε` its exact range. On the box `√u ≥ r (c₀ - ρ) / c₀` (as `r² ≤ c₀`) and
`P ≥ r - ‖V‖`, so `|√u - P| = |u - P²| / (√u + P) ≤ ε / L`. -/
def opSqrt (c : Ctx) (u : TM) : TM :=
  (fun (d : Bool × Nat) =>
    frc d.2 fun c0 =>
    withT (refresh c (addC c true c0 0 u)) fun U =>
    frc (Nat.add U.s U.e) fun rho =>
    frc (isqrt (Nat.mul c0 c.twoS)) fun r =>
    withT (refresh c (mul c U U)) fun U2 =>
    withT (refresh c (add c (smul c false (Nat.div (Nat.mul c.twoS c.twoS) (Nat.mul 2 r)) 0 U)
      (smul c true (Nat.div (Nat.pow c.twoS 4) (Nat.mul 8 (Nat.mul r (Nat.mul r r)))) 0 U2))) fun V =>
    withT (addC c false r 0 (polyOnly V)) fun P =>
    withT (add c u (neg c (mul c P P))) fun E =>
    frc (rangeX c E) fun eps =>
    frc (Nat.add (Nat.div (Nat.mul r (Nat.sub c0 rho)) c0) (Nat.sub r V.s)) fun L =>
    (⟨P.v, P.a, P.s, Nat.div (Nat.add (Nat.mul eps c.twoS) (Nat.sub L 1)) L,
      P.ok && E.ok && !d.1 && Nat.blt rho c0 && Nat.blt V.s r &&
        Nat.ble (Nat.mul r r) (Nat.mul c0 c.twoS)⟩ : TM))
  (coef0 c u)

/-! ## Arc tangents -/

/-- The implementation of `atG` for compiled code. -/
def atGImpl (one oo z : Nat) : Nat → Nat → Nat → Nat
  | 0, h, _ => h
  | k + 1, h, d =>
    atGImpl one oo z k (Nat.sub (Nat.div one (Nat.sub d 2)) (Nat.div (Nat.mul z h) oo)) (Nat.sub d 2)

/-- `k` steps of Horner's rule for `Σ (-ζ)^i / (2 i + 1)` with `ζ = z / oo`: `h ↦ 1 / (d - 2) - ζ h`, with the
denominators `d - 2`, `d - 4`, … (`h` in units `1 / one`). -/
@[implemented_by atGImpl] def atG (one oo z : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun h _ => h)
    (fun _ ih h d => frc (Nat.sub d 2) fun d' =>
      frc (Nat.sub (Nat.div one d') (Nat.div (Nat.mul z h) oo)) fun h' => ih h' d')

/-- `(θ, δ, ok)` for a number `x ≥ 0` in units `2^-S`: if `ok`, then `|atan (x 2^-S) - θ 2^-S| ≤ δ 2^-S`.

For `x > 1` the argument is `y = 1 / x`, else `y = x`. With `t ≈ tan (atan y / 2)` (any `t < 1` is admissible)
`2 atan t = atan (a₁ / b₁)` for `a₁ / b₁ = 2 t / (1 - t²)`, an exact identity of rational numbers, and
`|atan y - atan (a₁ / b₁)| ≤ |y - a₁ / b₁|`. The arc tangent of `t` is the series with `K + 1` terms. -/
def atanC (S K piM piD x : Nat) : Nat × Nat × Bool :=
  (fun (one : Nat) =>
    (fun (big : Bool) =>
      frc (cond big (Nat.div (Nat.mul one one) x) x) fun y =>
      frc (Nat.div (Nat.mul y one) (Nat.add one (isqrt (Nat.add (Nat.mul one one) (Nat.mul y y))))) fun t =>
      frc (Nat.mul (Nat.mul 2 t) one) fun a1 =>
      frc (Nat.sub (Nat.mul one one) (Nat.mul t t)) fun b1 =>
      frc (atG one (Nat.mul one one) (Nat.mul t t) K (Nat.div one (Nat.add (Nat.mul 2 K) 1))
        (Nat.add (Nat.mul 2 K) 1)) fun s =>
      frc (Nat.div (Nat.mul t s) one) fun half =>
      frc (Nat.add (Nat.div (Nat.div (Nat.pow t (Nat.add (Nat.mul 2 K) 3)) (Nat.pow one (Nat.add (Nat.mul 2 K) 2)))
        (Nat.add (Nat.mul 2 K) 3)) 1) fun trunc =>
      frc (Nat.div (Nat.add (Nat.add (Nat.sub (Nat.mul y b1) (Nat.mul a1 one))
        (Nat.sub (Nat.mul a1 one) (Nat.mul y b1))) (Nat.sub b1 1)) b1) fun dev =>
      frc (Nat.add (Nat.mul 2 (Nat.add (Nat.add (Nat.mul 2 K) 4) trunc)) dev) fun e0 =>
      (cond big (Nat.sub (Nat.shiftRight piM 1) (Nat.mul 2 half)) (Nat.mul 2 half),
       cond big (Nat.add e0 (Nat.add (Nat.shiftRight piD 1) 3)) e0,
       Nat.blt t one && Nat.blt 0 b1))
    (Nat.blt one x))
  (Nat.pow 2 S)

/-- The arc tangent of a model `u` with the centre `m = ± c₀` and the range `ρ` of `u - m`:
`atan m + (u - m) / (1 + m²) - m (u - m)² / (1 + m²)²`, with the remainder `|w|³ / 3 + m² ρ³ / ((1 + m²)² den)`,
where `den = 1 + m² - |m| ρ > 0` and `|w| ≤ ρ / den`. The flag is false if a test fails. -/
def atanCore (c : Ctx) (p : NPar) (u : TM) : TM :=
  (fun (d : Bool × Nat) =>
    frc d.2 fun c0 =>
    withT (refresh c (addC c (!d.1) c0 0 u)) fun U =>
    frc (Nat.add U.s U.e) fun rho =>
    frc (Nat.add (Nat.mul c.twoS c.twoS) (Nat.mul c0 c0)) fun Q =>
    frc (Nat.sub Q (Nat.mul c0 rho)) fun den =>
    withT (refresh c (mul c U U)) fun U2 =>
    (fun (A : Nat × Nat × Bool) =>
      frc (Nat.div (Nat.add (Nat.mul rho (Nat.mul c.twoS c.twoS)) (Nat.sub den 1)) den) fun wb =>
      frc (Nat.add (Nat.add
        (Nat.div (Nat.mul wb (Nat.mul wb wb)) (Nat.mul 3 (Nat.mul c.twoS c.twoS)))
        (Nat.div (Nat.mul (Nat.mul (Nat.mul c0 c0) (Nat.mul rho (Nat.mul rho rho))) (Nat.mul c.twoS c.twoS))
          (Nat.mul (Nat.mul Q Q) den))) 2) fun rem =>
      (fun (T : TM) => (⟨T.v, T.a, T.s, T.e, T.ok && A.2.2 && Nat.blt (Nat.mul c0 rho) Q⟩ : TM))
        (refresh c (widen (addC c d.1 A.1 A.2.1
          (add c (smul c false (Nat.div (Nat.pow c.twoS 3) Q) 1 U)
            (smul c (!d.1) (Nat.div (Nat.mul c0 (Nat.pow c.twoS 4)) (Nat.mul Q Q)) 1 U2))) rem)))
    (atanC c.S p.nA p.piM p.piD c0))
  (coef0 c u)

/-- The arc tangent of a model; the constant `0` with the error `π / 2` if the argument has no model or a test
of `atanCore` fails. -/
def opAtan (c : Ctx) (p : NPar) (u : TM) : TM :=
  withT (atanCore c p u) fun T => cond T.ok T (constTM c false 0 (piHalfUp p))

/-! ## The test of a leaf -/

/-- The model `T` is valid and its value is negative on the box (`strict`), or not positive: the constant
coefficient is `-c₀` and the range of the model without it is below `c₀` (at most `c₀`). -/
def leafOK (c : Ctx) (strict : Bool) (T : TM) : Bool :=
  (fun (d : Bool × Nat) =>
    frc d.2 fun c0 =>
    withT (addC c (!d.1) c0 0 T) fun U =>
    frc (rangeX c U) fun rho =>
    U.ok && d.1 && cond strict (Nat.blt rho c0) (Nat.ble rho c0))
  (coef0 c T)

/-! ## Boxes -/

/-- A box: the lower and the upper end of each of the six variables, in units `2^-S`. -/
structure Box where
  l0 : Nat
  h0 : Nat
  l1 : Nat
  h1 : Nat
  l2 : Nat
  h2 : Nat
  l3 : Nat
  h3 : Nat
  l4 : Nat
  h4 : Nat
  l5 : Nat
  h5 : Nat

/-- The centre of an interval, rounded down. -/
def mid (lo hi : Nat) : Nat := Nat.shiftRight (Nat.add lo hi) 1

/-- The lower half of the box in the variable `i` (the last variable for `i ≥ 5`): the upper end becomes the
centre. -/
def boxL (b : Box) (i : Nat) : Box :=
  cond (Nat.beq i 0) (frc (mid b.l0 b.h0) fun m => (⟨b.l0, m, b.l1, b.h1, b.l2, b.h2, b.l3, b.h3, b.l4, b.h4, b.l5, b.h5⟩ : Box))
    (cond (Nat.beq i 1) (frc (mid b.l1 b.h1) fun m => (⟨b.l0, b.h0, b.l1, m, b.l2, b.h2, b.l3, b.h3, b.l4, b.h4, b.l5, b.h5⟩ : Box))
    (cond (Nat.beq i 2) (frc (mid b.l2 b.h2) fun m => (⟨b.l0, b.h0, b.l1, b.h1, b.l2, m, b.l3, b.h3, b.l4, b.h4, b.l5, b.h5⟩ : Box))
    (cond (Nat.beq i 3) (frc (mid b.l3 b.h3) fun m => (⟨b.l0, b.h0, b.l1, b.h1, b.l2, b.h2, b.l3, m, b.l4, b.h4, b.l5, b.h5⟩ : Box))
    (cond (Nat.beq i 4) (frc (mid b.l4 b.h4) fun m => (⟨b.l0, b.h0, b.l1, b.h1, b.l2, b.h2, b.l3, b.h3, b.l4, m, b.l5, b.h5⟩ : Box))
    ((frc (mid b.l5 b.h5) fun m => (⟨b.l0, b.h0, b.l1, b.h1, b.l2, b.h2, b.l3, b.h3, b.l4, b.h4, b.l5, m⟩ : Box)))))))

/-- The upper half of the box in the variable `i`: the lower end becomes the centre. -/
def boxR (b : Box) (i : Nat) : Box :=
  cond (Nat.beq i 0) (frc (mid b.l0 b.h0) fun m => (⟨m, b.h0, b.l1, b.h1, b.l2, b.h2, b.l3, b.h3, b.l4, b.h4, b.l5, b.h5⟩ : Box))
    (cond (Nat.beq i 1) (frc (mid b.l1 b.h1) fun m => (⟨b.l0, b.h0, m, b.h1, b.l2, b.h2, b.l3, b.h3, b.l4, b.h4, b.l5, b.h5⟩ : Box))
    (cond (Nat.beq i 2) (frc (mid b.l2 b.h2) fun m => (⟨b.l0, b.h0, b.l1, b.h1, m, b.h2, b.l3, b.h3, b.l4, b.h4, b.l5, b.h5⟩ : Box))
    (cond (Nat.beq i 3) (frc (mid b.l3 b.h3) fun m => (⟨b.l0, b.h0, b.l1, b.h1, b.l2, b.h2, m, b.h3, b.l4, b.h4, b.l5, b.h5⟩ : Box))
    (cond (Nat.beq i 4) (frc (mid b.l4 b.h4) fun m => (⟨b.l0, b.h0, b.l1, b.h1, b.l2, b.h2, b.l3, b.h3, m, b.h4, b.l5, b.h5⟩ : Box))
    ((frc (mid b.l5 b.h5) fun m => (⟨b.l0, b.h0, b.l1, b.h1, b.l2, b.h2, b.l3, b.h3, b.l4, b.h4, m, b.h5⟩ : Box)))))))

/-- The model of the variable of the slot `sl` on `[lo, hi]` (units): the centre and the radius are rounded
down, which the error of two units covers. -/
def varT (c : Ctx) (sl lo hi : Nat) : TM :=
  (fun (M R : Nat) =>
    (fun (a : Nat) => (⟨a, a, Nat.add M R, 2, Nat.blt (Nat.add M R) c.twoB⟩ : TM))
      (Nat.add M (Nat.shiftLeft R (Nat.mul c.W sl))))
    (Nat.shiftRight (Nat.add lo hi) 1) (Nat.shiftRight (Nat.sub hi lo) 1)

/-- The type of the function of a program: the model of the result from the models of the six variables. -/
abbrev Ev := Ctx → NPar → TM → TM → TM → TM → TM → TM → TM

/-- The test of one disjunct on a box. -/
def leafK (c : Ctx) (p : NPar) (strict : Bool) (ev : Ev) (b : Box) : Bool :=
  withT (varT c 35 b.l0 b.h0) fun x0 =>
  withT (varT c 36 b.l1 b.h1) fun x1 =>
  withT (varT c 39 b.l2 b.h2) fun x2 =>
  withT (varT c 45 b.l3 b.h3) fun x3 =>
  withT (varT c 47 b.l4 b.h4) fun x4 =>
  withT (varT c 52 b.l5 b.h5) fun x5 =>
  leafOK c strict (ev c p x0 x1 x2 x3 x4 x5)

/-! ## The tree of bisections -/

/-- A tree: a leaf names a disjunct, an inner node bisects a variable. -/
inductive Tree where
  | leaf (d : Nat)
  | split (i : Nat) (l r : Tree)

/-- The implementation of `nthF` for compiled code. -/
def nthFImpl (fs : List (Box → Bool)) (d : Nat) (b : Box) : Bool :=
  match fs, d with
  | [], _ => false
  | f :: _, 0 => f b
  | _ :: t, j + 1 => nthFImpl t j b

/-- The test number `d` of the list on the box `b`; false beyond the end of the list. -/
@[implemented_by nthFImpl] def nthF (fs : List (Box → Bool)) (d : Nat) (b : Box) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun f _ ih d => Nat.rec (motive := fun _ => Bool) (f b) (fun j _ => ih j) d) fs d

/-- The implementation of `check` for compiled code. -/
def checkImpl (fs : List (Box → Bool)) : Tree → Box → Bool
  | .leaf d, b => nthFImpl fs d b
  | .split i l r, b => checkImpl fs l (boxL b i) && checkImpl fs r (boxR b i)

/-- The test of a tree on a box: the tests of the disjuncts that its leaves name, on the boxes of the leaves. -/
@[implemented_by checkImpl] def check (fs : List (Box → Bool)) : Tree → Box → Bool :=
  Tree.rec (motive := fun _ => Box → Bool) (fun d b => nthF fs d b)
    (fun i _ _ ihl ihr b =>
      Bool.rec (motive := fun _ => Bool) false (ihr (boxR b i)) (ihl (boxL b i)))

/-! ## Constants

A constant of a program is a closed expression in rational numbers, `π`, named real numbers, sums, products,
quotients, square roots and arc tangents. The instructions of a program contain a ball `± mag ± dq` (units
`2^-44`) for each constant that they use; `constsOK` tests these balls once, with the operations on models
without variables at the scale `2^-64`. -/

/-- A closed expression. -/
inductive CExpr where
  /-- the rational number `± n / d` -/
  | rat (ng : Bool) (n d : Nat)
  /-- `π` -/
  | pi
  /-- the named real number `id`, which lies within `dq` units of `± mag` units, for the unit `2^-64` -/
  | atom (ng : Bool) (mag dq id : Nat)
  | add (a b : CExpr)
  | sub (a b : CExpr)
  | mul (a b : CExpr)
  | div (a b : CExpr)
  | neg (a : CExpr)
  | sqrt (a : CExpr)
  | atan (a : CExpr)

/-! ## Operations with a constant -/

/-- The sum of a model and a constant in the ball `± mag ± dq`. -/
def opAddK (c : Ctx) (ng : Bool) (mag dq : Nat) (x : TM) : TM := refresh c (addC c ng mag dq x)

/-- The product of a model and a constant in the ball `± mag ± dq`. -/
def opMulK (c : Ctx) (ng : Bool) (mag dq : Nat) (x : TM) : TM := smul c ng mag dq x

/-- The model of a closed expression (a model without variables). -/
def CExpr.tm (c : Ctx) (p : NPar) : CExpr → TM
  | .rat ng n d => constTM c ng (ratMag c n d) 1
  | .pi => constTM c false p.piM p.piD
  | .atom ng mag dq _ => constTM c ng mag dq
  | .add a b => opAdd c (a.tm c p) (b.tm c p)
  | .sub a b => opSub c (a.tm c p) (b.tm c p)
  | .mul a b => opMul c (a.tm c p) (b.tm c p)
  | .div a b => opDiv c (a.tm c p) (b.tm c p)
  | .neg a => opNeg c (a.tm c p)
  | .sqrt a => opSqrt c (a.tm c p)
  | .atan a => opAtan c p (a.tm c p)

/-- The context of the constants: models without variables (one slot, which is kept) at the scale `2^-64`. -/
def cK : Ctx := mkCtxP 64 94 190 1 1 0 1

/-- The parameters of the constants: `π` to one unit of `2^-64`, 41 terms of the series of the arc tangent. -/
def parK : NPar := ⟨57952155664616982739, 1, 40⟩

/-- The value of the closed expression lies in the ball `± mag ± dq` in units `2^-44`: the model of the
expression at the scale `2^-64`, minus the centre of the ball, has a range of at most `dq 2^20`. -/
def constOK (e : CExpr) (ng : Bool) (mag dq : Nat) : Bool :=
  withT (e.tm cK parK) fun T =>
  withT (addC cK (!ng) (Nat.shiftLeft mag 20) 0 T) fun U =>
  U.ok && Nat.ble (rangeX cK U) (Nat.shiftLeft dq 20)

/-- The balls of a list of constants. -/
def constsOK : List (CExpr × Bool × Nat × Nat) → Bool
  | [] => true
  | x :: l => constOK x.1 x.2.1 x.2.2.1 x.2.2.2 && constsOK l

/-! ## Programs as lists of instructions -/

/-- An instruction defines the next register from earlier ones. A register is named by its distance from the
newest one (`0`: the register of the instruction before). The constant number `k` of the program lies in the
ball `± mag ± dq` (units). -/
inductive Instr where
  /-- the constant `k` -/
  | cst (ng : Bool) (mag dq k : Nat)
  /-- the register `a` plus the constant `k` -/
  | addK (ng : Bool) (mag dq k a : Nat)
  /-- the register `a` times the constant `k` -/
  | mulK (ng : Bool) (mag dq k a : Nat)
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  | div (a b : Nat)
  | neg (a : Nat)
  /-- the square -/
  | sq (a : Nat)
  /-- the reciprocal -/
  | inv (a : Nat)
  | sqrt (a : Nat)
  | atan (a : Nat)

/-- Entry `i` of a list of models, and `badT` beyond its end. -/
noncomputable def nthM (l : List TM) (i : Nat) : TM :=
  List.rec (motive := fun _ => Nat → TM) (fun _ => badT)
    (fun x _ ih i => Nat.rec (motive := fun _ => TM) x (fun j _ => ih j) i) l i

/-- The model of the register that an instruction defines, for the registers `env` (newest first). -/
noncomputable def step (c : Ctx) (p : NPar) (env : List TM) : Instr → TM :=
  Instr.rec (motive := fun _ => TM)
    (fun ng mag dq _ => constTM c ng mag dq)
    (fun ng mag dq _ a => opAddK c ng mag dq (nthM env a))
    (fun ng mag dq _ a => opMulK c ng mag dq (nthM env a))
    (fun a b => opAdd c (nthM env a) (nthM env b))
    (fun a b => opSub c (nthM env a) (nthM env b))
    (fun a b => opMul c (nthM env a) (nthM env b))
    (fun a b => opDiv c (nthM env a) (nthM env b))
    (fun a => opNeg c (nthM env a))
    (fun a => opMul c (nthM env a) (nthM env a))
    (fun a => opInv c (nthM env a))
    (fun a => opSqrt c (nthM env a))
    (fun a => opAtan c p (nthM env a))

/-- The model of the last register of a program, from the registers `env` (newest first). -/
noncomputable def run (c : Ctx) (p : NPar) : List Instr → List TM → TM :=
  List.rec (motive := fun _ => List TM → TM) (fun env => nthM env 0)
    (fun i _ ih env => withT (step c p env i) fun t => ih (t :: env))

/-- The function of a program in the form of `Ev`: the variables are the first six registers. -/
noncomputable def runEv (prog : List Instr) : Ev :=
  fun c p x0 x1 x2 x3 x4 x5 => run c p prog [x5, x4, x3, x2, x1, x0]

/-! ## The context of the models in six variables -/

/-- The slots of the six variables, packed with the slot width `160`: `Σ 2^(160 s_i)` for
`s = (0, 1, 4, 10, 12, 17)`. Sums of two of these six numbers determine the pair. -/
def lin6 : Nat :=
  Nat.add 1 (Nat.add (Nat.pow 2 160) (Nat.add (Nat.pow 2 640) (Nat.add (Nat.pow 2 1600)
    (Nat.add (Nat.pow 2 1920) (Nat.pow 2 2720)))))

/-- `Σ 2^(160 · 2 s_i)`: the slots of the squares, relative to the slot `70`. -/
def dbl6 : Nat :=
  Nat.add 1 (Nat.add (Nat.pow 2 320) (Nat.add (Nat.pow 2 1280) (Nat.add (Nat.pow 2 3200)
    (Nat.add (Nat.pow 2 3840) (Nat.pow 2 5440)))))

/-- The pattern of the kept slots: `0` for the constant, `35 + s_i` for the monomial `t_i` and `70 + s_i + s_j` for
`t_i t_j`. The square of `lin6` has the digit `2` in the slots `s_i + s_j` with `i ≠ j` and `1` in the slots
`2 s_i`. -/
def pat6 : Nat :=
  Nat.add 1 (Nat.add (Nat.shiftLeft lin6 5600)
    (Nat.shiftLeft (Nat.div (Nat.add (Nat.mul lin6 lin6) dbl6) 2) 11200))

/-- The context of the models: scale `2^-44`, sums of the bounds below `2^78`, slots of `160` bits, `209` slots
of which `28` are kept, the last one being the slot `104`. -/
def c6 : Ctx := mkCtxP 44 78 160 209 28 104 pat6

/-- The parameters: `π` to one unit of `2^-44`, sixteen terms of the series of the arc tangent. -/
def par6 : NPar := ⟨55267482437722, 1, 15⟩

end Kepler.Nonlinear
