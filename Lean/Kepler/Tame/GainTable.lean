import Kepler.Tame.Count

/-!
# (C2) Tame plane graphs: the table of gains

A vertex with `p`, `q`, `r` final triangles, quadrilaterals and larger faces and `nf` nonfinal faces can end, in
a final graph of the series `M`, with a type `(P, Q, R)` that satisfies `laterB`: no final face is lost, the
number of faces does not decrease, nothing changes if `nf = 0`, quadrilaterals need `M ≥ 4` and larger faces
`M ≥ 5`, and the degree is between 3 and 7. For every such type the entry `g` of the table satisfies `entryB`:

* `R = 0`: `b(P, Q)` is at least the target, or `g + d(4) q ≤ b(P, Q)`;
* `R ≥ 1` and degree at least 6: the type is not `(5, 0, 1)`, or `g ≤ 0.6295 + (d(5) if r = 0)`;
* `R ≥ 1` and degree at most 5: `g ≤ d(4) (Q - q) + d(5) (R - r)`;

and `g` is not the mark `BAD` in the second alternatives. So a vertex with the mark has no admissible type, and
the weight at a vertex with an admissible type is at least `g` above the weights `d` of its present final faces.
`tab_sound` is an evaluation of the four tables in the kernel.
-/

namespace Kepler.Tame

open Kepler.LP (frc sel band bor nb nth len BT frc_eq sel_true sel_false)

/-- `(P, Q, R)` is a possible type in a final graph for a vertex with the data `(p, q, r, nf)`. -/
def laterB (M p q r nf P Q R : ℕ) : Bool :=
  Nat.ble p P && (Nat.ble q Q && (Nat.ble r R && (Nat.ble (p + q + r + nf) (P + Q + R) &&
    ((!(Nat.beq nf 0) || (Nat.beq P p && (Nat.beq Q q && Nat.beq R r))) &&
      ((Nat.beq Q 0 || Nat.ble 4 M) && ((Nat.beq R 0 || Nat.ble 5 M) &&
        (Nat.ble 3 (P + Q + R) && Nat.ble (P + Q + R) 7)))))))

/-- The entry `g` of the table is right for the type `(P, Q, R)`. -/
noncomputable def entryB (g p q r P Q R : ℕ) : Bool :=
  if R = 0 then Nat.ble TGT (bOf P Q) || (Nat.blt g BAD && Nat.ble (g + 2058 * q) (bOf P Q))
  else if 6 ≤ P + Q + R then
    !(Nat.beq P 5 && (Nat.beq Q 0 && Nat.beq R 1)) ||
      (Nat.blt g BAD && Nat.ble g (A501 + if r = 0 then 4819 else 0))
  else Nat.blt g BAD && Nat.ble g ((Q - q) * 2058 + (R - r) * 4819)

/-- `f i` for all `i ≤ n`. -/
def allUpTo : ℕ → (ℕ → Bool) → Bool
  | 0, f => f 0
  | n + 1, f => f (n + 1) && allUpTo n f

theorem allUpTo_spec : ∀ (n : ℕ) (f : ℕ → Bool), allUpTo n f = true → ∀ i, i ≤ n → f i = true := by
  intro n
  induction n with
  | zero =>
    intro f h i hi
    have : i = 0 := by omega
    rw [this]
    exact h
  | succ n ih =>
    intro f h i hi
    have h' : (f (n + 1) && allUpTo n f) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_or_ge i (n + 1) with h1 | h1
    · exact ih f h'.2 i (by omega)
    · have : i = n + 1 := by omega
      rw [this]
      exact h'.1

/-- The entries of the table of the series `M` for the vertices with `p` triangles and `q` quadrilaterals. -/
noncomputable def tabOK (M p q : ℕ) : Bool :=
  allUpTo (7 - p - q) fun r => allUpTo (7 - p - q - r) fun nf =>
    allUpTo 7 fun P => allUpTo (7 - P) fun Q => allUpTo (7 - P - Q) fun R =>
      !(laterB M p q r nf P Q R) || entryB (gainOf M p q r nf) p q r P Q R

set_option maxRecDepth 100000 in
theorem tabOK_all (M p q : ℕ) (hM1 : 3 ≤ M) (hM2 : M ≤ 6) (hpq : p + q ≤ 7) : tabOK M p q = true := by
  have hp : p ≤ 7 := by omega
  have hq : q ≤ 7 := by omega
  interval_cases M <;> interval_cases p <;> interval_cases q <;> first | (exfalso; omega) | decide +kernel

/-- **The table of gains is right.** -/
theorem tab_sound {M p q r nf P Q R : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6)
    (hl : laterB M p q r nf P Q R = true) : entryB (gainOf M p q r nf) p q r P Q R = true := by
  have hl' := hl
  unfold laterB at hl'
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl'
  obtain ⟨h1, h2, h3, h4, _, _, _, _, h9⟩ := hl'
  have ht := tabOK_all M p q hM1 hM2 (by omega)
  unfold tabOK at ht
  have a1 := allUpTo_spec _ _ ht r (by omega)
  have a2 := allUpTo_spec _ _ a1 nf (by omega)
  have a3 := allUpTo_spec _ _ a2 P (by omega)
  have a4 := allUpTo_spec _ _ a3 Q (by omega)
  have a5 := allUpTo_spec _ _ a4 R (by omega)
  rw [hl] at a5
  simpa using a5

end Kepler.Tame
