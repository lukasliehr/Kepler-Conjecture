module

public import CAP.TaylorModel.Trig
public import CAP.TaylorModel.Comp
public import CAP.Interval.SeriesSound

/-!
# The cosine and the sine of a model: identities and flags

`serDenN_eq`, `serDenN_succ`: the denominators of the series; `altGo_zero`, `altGo_succ`: the steps of the nested
rule; `altSeries_ok`, `cosTM_ok`, `sinTM_ok`: the flags; `mul_sinc`: `x · sinc x = sin x`. The soundness of the
cosine and the sine is `Sem.cosTM_sound`, `Sem.sinTM_sound` (`Sem.lean`).
-/

@[expose] public section

namespace CAP.TaylorModel

open CAP.Interval (serK serF serDen horR)

variable {N S B W : ℕ}

theorem serDenN_succ (α β n : ℕ) : serDenN α β (n + 1) = serDenN α β n * serK α β n := rfl

theorem serDenN_eq (α β : ℕ) : ∀ n : ℕ, ((serDenN α β n : ℕ) : ℝ) = serDen α β n
  | 0 => by
    show ((1 : ℕ) : ℝ) = serDen α β 0
    simp [serDen]
  | n + 1 => by
    rw [serDenN_succ, CAP.Interval.serDen_succ, ← serDenN_eq α β n]
    push_cast
    rfl

theorem altGo_zero (c : Ctx) (α β : ℕ) (Z : TM) (off : ℕ) : altGo c α β Z 0 off = constTM c false c.twoS 0 := rfl

theorem altGo_succ (c : Ctx) (α β : ℕ) (Z : TM) (n off : ℕ) :
    altGo c α β Z (n + 1) off = addC c false c.twoS 0
      (neg c (smul c false (ratMag c 1 (serK α β off)) 1 (mul c Z (altGo c α β Z n (off + 1))))) := rfl

theorem altSeries_ok {c : Ctx} {α β n : ℕ} {Z0 : TM} (h : (altSeries c α β n Z0).ok = true) :
    (altGo c α β (refresh c Z0) n 0).ok = true ∧ Z0.ok = true ∧
      2 * ((refresh c Z0).s + (refresh c Z0).e) ≤ serK α β (n + 1) * c.twoS := by
  have e : (altSeries c α β n Z0).ok = ((altGo c α β (refresh c Z0) n 0).ok && Z0.ok &&
      Nat.ble (2 * ((refresh c Z0).s + (refresh c Z0).e)) (serK α β (n + 1) * c.twoS)) := rfl
  rw [e] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem mul_sinc (x : ℝ) : x * Real.sinc x = Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.sinc_of_ne_zero hx]
    field_simp

theorem cosTM_ok {c : Ctx} {n : ℕ} {G : TM} (h : (cosTM c n G).ok = true) : G.ok = true :=
  (mul_ok (altSeries_ok (show (altSeries c 1 2 n (mul c G G)).ok = true from h)).2.1).1

theorem sinTM_ok {c : Ctx} {n : ℕ} {G : TM} (h : (sinTM c n G).ok = true) : G.ok = true :=
  (mul_ok (show (mul c G (altSeries c 2 3 n (mul c G G))).ok = true from h)).1

end CAP.TaylorModel
