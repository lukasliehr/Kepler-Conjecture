module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# Polynomials as coefficient lists (generic semiring)

`addL`, `scaleL`, `convL`: the sum, the scalar multiple and the product of coefficient lists over a semiring;
`horner t L = Σ Lᵢ tⁱ`. The Kronecker identity `horner_convL` covers both the packed integer encoding (`t = 2^W`)
and real evaluation (`t ∈ [-1,1]`). `Dom a α` is coefficientwise domination `|aₖ| ≤ αₖ`.
-/

@[expose] public section

namespace CAP.TaylorModel

universe u
variable {R : Type u}

def addL [Add R] : List R → List R → List R
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

def scaleL [Mul R] (a : R) : List R → List R
  | [] => []
  | x :: xs => (a * x) :: scaleL a xs

def convL [Semiring R] : List R → List R → List R
  | [], _ => []
  | x :: xs, ys => addL (scaleL x ys) (0 :: convL xs ys)

/-- `horner t L = Σ Lᵢ tⁱ` -/
def horner [Semiring R] (t : R) : List R → R
  | [] => 0
  | c :: cs => c + t * horner t cs

section Semiring
variable [Semiring R]

@[simp] theorem horner_nil (t : R) : horner t ([] : List R) = 0 := rfl
@[simp] theorem horner_cons (t c : R) (cs : List R) : horner t (c :: cs) = c + t * horner t cs := rfl

theorem length_addL : ∀ a b : List R, (addL a b).length = max a.length b.length
  | [], b => by simp [addL]
  | x :: xs, [] => by simp [addL]
  | x :: xs, y :: ys => by simp [addL, length_addL xs ys, Nat.succ_max_succ]

theorem length_scaleL (x : R) : ∀ a : List R, (scaleL x a).length = a.length
  | [] => rfl
  | y :: ys => by simp [scaleL, length_scaleL x ys]

theorem length_convL (b : List R) (hb : b ≠ []) :
    ∀ a : List R, a ≠ [] → (convL a b).length = a.length + b.length - 1
  | [], h => absurd rfl h
  | [x], _ => by
    have := List.length_pos_of_ne_nil hb
    simp only [convL, length_addL, length_scaleL, List.length_cons, List.length_nil]
    omega
  | x :: y :: ys, _ => by
    have ih := length_convL b hb (y :: ys) (by simp)
    have := List.length_pos_of_ne_nil hb
    rw [convL, length_addL, length_scaleL, List.length_cons, ih]
    simp only [List.length_cons]
    omega

theorem getD_addL : ∀ (a b : List R) (k : ℕ), (addL a b).getD k 0 = a.getD k 0 + b.getD k 0
  | [], b, k => by simp [addL]
  | x :: xs, [], k => by simp [addL]
  | x :: xs, y :: ys, 0 => by simp [addL]
  | x :: xs, y :: ys, k + 1 => by simp only [addL, List.getD_cons_succ]; exact getD_addL xs ys k

theorem getD_scaleL (x : R) : ∀ (a : List R) (k : ℕ), (scaleL x a).getD k 0 = x * a.getD k 0
  | [], k => by simp [scaleL]
  | y :: ys, 0 => by simp [scaleL]
  | y :: ys, k + 1 => by simp only [scaleL, List.getD_cons_succ]; exact getD_scaleL x ys k

end Semiring

section CommSemiring
variable [CommSemiring R]

theorem horner_addL (t : R) : ∀ a b : List R, horner t (addL a b) = horner t a + horner t b
  | [], b => by simp [addL]
  | x :: xs, [] => by simp [addL]
  | x :: xs, y :: ys => by simp only [addL, horner_cons, horner_addL t xs ys]; ring

theorem horner_scaleL (t x : R) : ∀ a : List R, horner t (scaleL x a) = x * horner t a
  | [] => by simp [scaleL]
  | y :: ys => by simp only [scaleL, horner_cons, horner_scaleL t x ys]; ring

/-- Kronecker identity (generalizes `BalancedProof.encode_conv`). -/
theorem horner_convL (t : R) : ∀ a b : List R, horner t (convL a b) = horner t a * horner t b
  | [], b => by simp [convL]
  | x :: xs, b => by
    simp only [convL, horner_addL, horner_scaleL, horner_cons, horner_convL t xs b]; ring

theorem horner_one (a : List R) : horner 1 a = a.sum := by
  induction a with
  | nil => simp
  | cons c cs ih => simp [ih]

theorem sum_convL (a b : List R) : (convL a b).sum = a.sum * b.sum := by
  rw [← horner_one, horner_convL, horner_one, horner_one]

end CommSemiring

section Map
variable {S : Type*} [Semiring R] [Semiring S] (f : R →+* S)

theorem map_addL : ∀ a b : List R, (addL a b).map f = addL (a.map f) (b.map f)
  | [], b => by simp [addL]
  | x :: xs, [] => by simp [addL]
  | x :: xs, y :: ys => by simp [addL, map_addL xs ys]

theorem map_scaleL (x : R) : ∀ a : List R, (scaleL x a).map f = scaleL (f x) (a.map f)
  | [] => by simp [scaleL]
  | y :: ys => by simp [scaleL, map_scaleL x ys]

theorem map_convL : ∀ a b : List R, (convL a b).map f = convL (a.map f) (b.map f)
  | [], b => by simp [convL]
  | x :: xs, b => by simp [convL, map_addL, map_scaleL, map_convL xs b]

end Map

/-! ## Coefficientwise domination -/

/-- `|aₖ| ≤ αₖ` for every index `k` (missing entries count as `0`). -/
def Dom (a : List ℤ) (α : List ℕ) : Prop := ∀ k, |a.getD k 0| ≤ ((α.getD k 0 : ℕ) : ℤ)

theorem Dom.addL {a b : List ℤ} {α β : List ℕ} (ha : Dom a α) (hb : Dom b β) :
    Dom (addL a b) (addL α β) := by
  intro k
  rw [getD_addL, getD_addL]
  push_cast
  exact (abs_add_le _ _).trans (add_le_add (ha k) (hb k))

theorem Dom.scaleL {x : ℤ} {y : ℕ} (hxy : |x| ≤ (y : ℤ)) {a : List ℤ} {α : List ℕ} (ha : Dom a α) :
    Dom (scaleL x a) (scaleL y α) := by
  intro k
  rw [getD_scaleL, getD_scaleL]
  push_cast
  rw [abs_mul]
  exact mul_le_mul hxy (ha k) (abs_nonneg _) (by positivity)

theorem Dom.cons0 {a : List ℤ} {α : List ℕ} (ha : Dom a α) : Dom (0 :: a) (0 :: α) := by
  intro k
  cases k with
  | zero => simp
  | succ k => simpa using ha k

theorem Dom.tail {x : ℤ} {y : ℕ} {a : List ℤ} {α : List ℕ} (h : Dom (x :: a) (y :: α)) :
    |x| ≤ (y : ℤ) ∧ Dom a α :=
  ⟨by simpa using h 0, fun k => by simpa using h (k + 1)⟩

theorem Dom.convL {b : List ℤ} {β : List ℕ} (hb : Dom b β) :
    ∀ (a : List ℤ) (α : List ℕ), a.length = α.length → Dom a α → Dom (convL a b) (convL α β)
  | [], [], _, _ => by intro k; simp [CAP.TaylorModel.convL]
  | x :: xs, y :: ys, hl, ha => by
    obtain ⟨hx, hxs⟩ := ha.tail
    have ih := Dom.convL hb xs ys (by simpa using hl) hxs
    simp only [CAP.TaylorModel.convL]
    exact (hb.scaleL hx).addL ih.cons0
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

end CAP.TaylorModel
