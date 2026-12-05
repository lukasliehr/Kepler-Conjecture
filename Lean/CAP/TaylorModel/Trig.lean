module

public import CAP.TaylorModel.Core2
public import CAP.Interval.Series

/-!
# Taylor models: the cosine and the sine (kernel code, `Init` only)

For `α, β ≥ 1` the series with the terms `(-1)^i z^i / ∏_{j < i} (2 j + α) (2 j + β)` is the cosine of `x` for
`(α, β) = (1, 2)` and `sin x / x` for `(2, 3)`, at `z = x²` (`CAP/Interval/SeriesSound.lean`).

* `altGo`: the partial sum with `n + 1` terms at a model `Z` of `z`, by the nested rule
  `1 - (Z / k_0) (1 - (Z / k_1) (…))`. Every factor `Z / k_j` is small for a large index, so that the rounding of
  the inner steps is damped; Horner's rule with the coefficients `1 / (2 i)!` multiplies it with a power of `z`.
* `altSeries`: the partial sum with the bound `2 z^(n+1) / ∏_{j ≤ n} k_j` of the tail, which holds if
  `2 z ≤ k_(n+1)`: from there on every term is at most half of the term before it.
* `cosTM`, `sinTM`: the cosine and the sine of a model, without a reduction of the argument.

Soundness: `Sem.cosTM_sound`, `Sem.sinTM_sound` (`Sem.lean`).
-/

@[expose] public section

namespace CAP.TaylorModel

open CAP.Interval (serK)

/-- `∏_{j < n} serK α β j`: the denominator of the term `n`. -/
noncomputable def serDenN (α β : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun j ih => Nat.mul ih (serK α β j))

/-- The nested rule with `n` factors, the first of which has the denominator `serK α β off`. -/
noncomputable def altGo (c : Ctx) (α β : Nat) (Z : TM) : Nat → Nat → TM :=
  Nat.rec (motive := fun _ => Nat → TM) (fun _ => constTM c false c.twoS 0)
    (fun _ ih off => addC c false c.twoS 0
      (neg c (smul c false (ratMag c 1 (serK α β off)) 1 (mul c Z (ih (Nat.succ off))))))

/-- The sum of the series at a model `Z0` of `z = x²`. -/
noncomputable def altSeries (c : Ctx) (α β n : Nat) (Z0 : TM) : TM :=
  let Z := refresh c Z0
  let H := altGo c α β Z n 0
  let rz := Nat.add Z.s Z.e
  let D := Nat.mul (Nat.pow c.twoS n) (serDenN α β (Nat.succ n))
  ⟨H.v, H.a, H.s, Nat.add H.e (Nat.div (Nat.add (Nat.mul 2 (Nat.pow rz (Nat.succ n))) (Nat.sub D 1)) D),
    H.ok && Z.ok && Nat.ble (Nat.mul 2 rz) (Nat.mul (serK α β (Nat.succ n)) c.twoS)⟩

/-- `cos G`. -/
noncomputable def cosTM (c : Ctx) (n : Nat) (G : TM) : TM := altSeries c 1 2 n (mul c G G)

/-- `sin G`. -/
noncomputable def sinTM (c : Ctx) (n : Nat) (G : TM) : TM := mul c G (altSeries c 2 3 n (mul c G G))

end CAP.TaylorModel
