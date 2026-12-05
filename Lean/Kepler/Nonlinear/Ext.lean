import Kepler.Nonlinear.Kernel

/-!
# (C1) Nonlinear inequalities: kernel code for sines, cosines and `matan`

Thirteen entries of the list use the sine, the cosine or the function `matan` (`MatanReal.lean`). Their programs
are lists of extended instructions (`XInstr`): an instruction of `Kernel.lean`, or one of the three operations of
this file. `Kernel.lean` is not changed.

* `opSin`, `opCos`: the series `sinTM`, `cosTM` (`CAP/TaylorModel/Trig.lean`) with ten terms, for arguments of modulus at most
  about `1` (the test of the library decides).
* `opMatan`: if the argument `u` lies in `[-1/8, 1/8]` on the box, the partial sum with fourteen terms of
  `Σ (-u)^i / (2 i + 1)` by Horner's rule on models (`maG`), with the bound `1 / (8^13 · 7 · 29)` of the rest;
  otherwise `atan (√u) / √u` from the operations of `Kernel.lean`, which is valid only for `u > 0` on the box.
-/

namespace Kepler.Nonlinear

open CAP.TaylorModel

/-! ## Sines and cosines -/

/-- The implementation of `altGo` for compiled code. -/
def altGoImpl (c : Ctx) (α β : Nat) (Z : TM) : Nat → Nat → TM
  | 0, _ => constTM c false c.twoS 0
  | n + 1, off => addC c false c.twoS 0
      (neg c (smul c false (ratMag c 1 (CAP.Interval.serK α β off)) 1
        (mul c Z (altGoImpl c α β Z n (Nat.succ off)))))

/-- The implementation of `serDenN` for compiled code. -/
def serDenNImpl (α β : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => Nat.mul (serDenNImpl α β j) (CAP.Interval.serK α β j)

/-- The implementation of `altSeries` for compiled code. -/
def altSeriesImpl (c : Ctx) (α β n : Nat) (Z0 : TM) : TM :=
  let Z := refresh c Z0
  let H := altGoImpl c α β Z n 0
  let rz := Nat.add Z.s Z.e
  let D := Nat.mul (Nat.pow c.twoS n) (serDenNImpl α β (Nat.succ n))
  ⟨H.v, H.a, H.s, Nat.add H.e (Nat.div (Nat.add (Nat.mul 2 (Nat.pow rz (Nat.succ n))) (Nat.sub D 1)) D),
    H.ok && Z.ok && Nat.ble (Nat.mul 2 rz) (Nat.mul (CAP.Interval.serK α β (Nat.succ n)) c.twoS)⟩

/-- The implementation of `opSin` for compiled code. -/
def opSinImpl (c : Ctx) (x : TM) : TM := refresh c (mul c x (altSeriesImpl c 2 3 9 (mul c x x)))

/-- The implementation of `opCos` for compiled code. -/
def opCosImpl (c : Ctx) (x : TM) : TM := refresh c (altSeriesImpl c 1 2 9 (mul c x x))

/-- The sine of a model: the series `sinTM` with ten terms. -/
@[implemented_by opSinImpl] def opSin (c : Ctx) (x : TM) : TM := refresh c (sinTM c 9 x)

/-- The cosine of a model: the series `cosTM` with ten terms. -/
@[implemented_by opCosImpl] def opCos (c : Ctx) (x : TM) : TM := refresh c (cosTM c 9 x)

/-! ## The function `matan` -/

/-- The implementation of `maG` for compiled code. -/
def maGImpl (c : Ctx) (u : TM) : Nat → Nat → TM
  | 0, i => constTM c false (ratMag c 1 (Nat.add (Nat.mul 2 i) 1)) 1
  | k + 1, i => refresh c (addC c false (ratMag c 1 (Nat.add (Nat.mul 2 i) 1)) 1
      (neg c (mul c u (maGImpl c u k (Nat.add i 1)))))

/-- Horner's rule for `Σ_{j ≤ k} (-u)^j / (2 (i + j) + 1)`: `h ↦ 1 / (2 i + 1) - u h`. -/
@[implemented_by maGImpl] def maG (c : Ctx) (u : TM) : Nat → Nat → TM :=
  Nat.rec (motive := fun _ => Nat → TM) (fun i => constTM c false (ratMag c 1 (Nat.add (Nat.mul 2 i) 1)) 1)
    (fun _ ih i => withT (ih (Nat.add i 1)) fun h =>
      refresh c (addC c false (ratMag c 1 (Nat.add (Nat.mul 2 i) 1)) 1 (neg c (mul c u h))))

/-- The bound of the rest of the series with fourteen terms on `[-1/8, 1/8]`, in units, rounded up. -/
def matanTail (c : Ctx) : Nat := Nat.add (Nat.div c.twoS (Nat.mul (Nat.pow 8 13) (Nat.mul 7 29))) 1

/-- `matan u` for a model `u` with the centre `± c₀` and the range `ρ` of `u - c₀`: the series if
`8 (c₀ + ρ) ≤ 1`, and `atan (√u) / √u` otherwise. -/
def opMatan (c : Ctx) (p : NPar) (u : TM) : TM :=
  (fun (d : Bool × Nat) =>
    frc d.2 fun c0 =>
    withT (refresh c (addC c (!d.1) c0 0 u)) fun U =>
    cond (Nat.ble (Nat.mul 8 (Nat.add c0 (Nat.add U.s U.e))) c.twoS)
      (withT (maG c u 13 0) fun H =>
        (⟨H.v, H.a, H.s, Nat.add H.e (matanTail c), H.ok && U.ok⟩ : TM))
      (withT (opSqrt c u) fun s => withT (opAtan c p s) fun a => opDiv c a s))
  (coef0 c u)

/-! ## Extended programs -/

/-- An extended instruction. -/
inductive XInstr where
  /-- an instruction of `Kernel.lean` -/
  | base (i : Instr)
  | sin (a : Nat)
  | cos (a : Nat)
  | matan (a : Nat)

/-- The model of the register that an extended instruction defines. -/
noncomputable def xstep (c : Ctx) (p : NPar) (env : List TM) : XInstr → TM :=
  XInstr.rec (motive := fun _ => TM)
    (fun i => step c p env i)
    (fun a => opSin c (nthM env a))
    (fun a => opCos c (nthM env a))
    (fun a => opMatan c p (nthM env a))

/-- The model of the last register of an extended program. -/
noncomputable def xrun (c : Ctx) (p : NPar) : List XInstr → List TM → TM :=
  List.rec (motive := fun _ => List TM → TM) (fun env => nthM env 0)
    (fun i _ ih env => withT (xstep c p env i) fun t => ih (t :: env))

/-- The function of an extended program in the form of `Ev`. -/
noncomputable def xrunEv (prog : List XInstr) : Ev :=
  fun c p x0 x1 x2 x3 x4 x5 => xrun c p prog [x5, x4, x3, x2, x1, x0]

end Kepler.Nonlinear
