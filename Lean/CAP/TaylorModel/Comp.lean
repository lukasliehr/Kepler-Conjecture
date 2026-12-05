module

public import CAP.TaylorModel.SoundMore
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import CAP.TaylorModel.Core2

/-!
# Taylor models: rational numbers, and the flags of the operations

* `qval`: the rational number `±n / d` of a triple `(sign, n, d)`; `ratMag_err`: the error of its magnitude at the
  scale of a context (`ratMag`).
* `add_ok`, `addC_ok`, `smul_ok`, `mul_ok`, `recip_ok`: if the result of an operation has the flag `ok`, so have
  its arguments.
-/

@[expose] public section

namespace CAP.TaylorModel
open Nat

variable {N S B W : ℕ}

/-! ## Rational numbers -/

/-- a rational `±n/d` -/
noncomputable def qval (a : Bool × ℕ × ℕ) : ℝ := if a.1 then -((a.2.1 : ℝ) / a.2.2) else (a.2.1 : ℝ) / a.2.2

theorem ratMag_err (a : Bool × ℕ × ℕ) :
    |qval a - (if a.1 then -((ratMag (mkCtx N S B W) a.2.1 a.2.2 : ℕ) : ℝ) else
      ((ratMag (mkCtx N S B W) a.2.1 a.2.2 : ℕ) : ℝ)) / 2 ^ S| ≤ ((1 : ℕ) : ℝ) / 2 ^ S := by
  obtain ⟨ng, n, d⟩ := a
  have hD : (0 : ℝ) < 2 ^ S := by positivity
  have key : |(n : ℝ) / d - ((ratMag (mkCtx N S B W) n d : ℕ) : ℝ) / 2 ^ S| ≤ 1 / 2 ^ S := by
    show |(n : ℝ) / d - (((n * 2 ^ S) / d : ℕ) : ℝ) / 2 ^ S| ≤ 1 / 2 ^ S
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have h1 : (n * 2 ^ S) / d * d ≤ n * 2 ^ S := Nat.div_mul_le_self _ _
      have h2 : n * 2 ^ S < ((n * 2 ^ S) / d + 1) * d := by
        rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hd
      generalize (n * 2 ^ S) / d = q at h1 h2 ⊢
      have h1' : (q : ℝ) * d ≤ n * 2 ^ S := by exact_mod_cast h1
      have h2' : (n : ℝ) * 2 ^ S ≤ (q + 1) * d := by exact_mod_cast h2.le
      have l1 : (q : ℝ) / 2 ^ S ≤ n / d := by rw [div_le_div_iff₀ hD hd']; linarith
      have l2 : (n : ℝ) / d ≤ (q + 1) / 2 ^ S := by rw [div_le_div_iff₀ hd' hD]; linarith
      have l3 : ((q : ℝ) + 1) / 2 ^ S = q / 2 ^ S + 1 / 2 ^ S := add_div _ _ _
      have l4 : (0 : ℝ) < 1 / 2 ^ S := by positivity
      rw [abs_le]; constructor <;> linarith
  push_cast
  cases ng
  · simpa [qval] using key
  · simp only [qval, if_true]
    rw [show -((n : ℝ) / d) - -((ratMag (mkCtx N S B W) n d : ℕ) : ℝ) / 2 ^ S =
      -((n : ℝ) / d - ((ratMag (mkCtx N S B W) n d : ℕ) : ℝ) / 2 ^ S) by ring, abs_neg]
    exact key

/-! ## `ok` propagation -/

theorem add_ok {c : Ctx} {A B : TM} (h : (add c A B).ok = true) : A.ok = true ∧ B.ok = true := by
  have e : (add c A B).ok = (A.ok && B.ok && Nat.blt (A.s + B.s) c.twoB) := rfl
  rw [e] at h; simp only [Bool.and_eq_true] at h; exact h.1

theorem mul_ok {c : Ctx} {A B : TM} (h : (mul c A B).ok = true) : A.ok = true ∧ B.ok = true := by
  have e : (mul c A B).ok = (A.ok && B.ok && Nat.blt (mul c A B).s c.twoB) := rfl
  rw [e] at h; simp only [Bool.and_eq_true] at h; exact h.1

theorem addC_ok {c : Ctx} {ng : Bool} {mag dq : ℕ} {A : TM} (h : (addC c ng mag dq A).ok = true) :
    A.ok = true := by
  have e : (addC c ng mag dq A).ok = (A.ok && Nat.blt (A.s + mag) c.twoB) := rfl
  rw [e] at h; simp only [Bool.and_eq_true] at h; exact h.1

theorem smul_ok {c : Ctx} {ng : Bool} {q dq : ℕ} {A : TM} (h : (smul c ng q dq A).ok = true) :
    A.ok = true := by
  have e : (smul c ng q dq A).ok = (A.ok && Nat.blt q c.twoB && Nat.blt (smul c ng q dq A).s c.twoB) := rfl
  rw [e] at h; simp only [Bool.and_eq_true] at h; exact h.1.1

theorem recip_ok {c : Ctx} {Q R : TM} (h : (recip c Q R).ok = true) :
    R.ok = true ∧ (mul c R Q).ok = true := by
  have e : (recip c Q R).ok = (R.ok && (addC c false c.twoS 0 (neg c (mul c R Q))).ok &&
      Nat.blt (2 * rangeX c (addC c false c.twoS 0 (neg c (mul c R Q)))) c.twoS) := rfl
  rw [e] at h; simp only [Bool.and_eq_true] at h
  have h3 : (neg c (mul c R Q)).ok = true := addC_ok h.1.2
  exact ⟨h.1.1, h3⟩

end CAP.TaylorModel
