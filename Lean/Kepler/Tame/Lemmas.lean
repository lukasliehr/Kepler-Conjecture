import Mathlib.Tactic
import Kepler.Tame.Check

/-!
# (C2) Tame plane graphs: the kernel code in terms of lists

The functions of `Basic.lean` and `Check.lean` are recursors on numbers with fields. This file states what they
compute: the list functions are those of the library, the bit `v` of the code of a face says whether `v` is a
vertex of the face, and the fields of a code above the bit 16 are the length.
-/

namespace Kepler.Tame

open Kepler.LP (frc sel band bor nb nth len BT frc_eq sel_true sel_false)

/-! ## Notation of the kernel code -/

theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem nland (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem nlor (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem nshl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem nshr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl

theorem sel_eq {α : Type} (b : Bool) (x y : α) : sel b x y = if b = true then x else y := by
  cases b <;> rfl

theorem band_eq (a b : Bool) : band a b = (a && b) := by
  cases a <;> rfl

theorem bor_eq (a b : Bool) : bor a b = (a || b) := by
  cases a <;> rfl

theorem nb_eq (m i : ℕ) : nb m i = m.testBit i := by
  have h1 : nb m i = Nat.beq ((m >>> i) &&& 1) 1 := rfl
  rw [h1]
  unfold Nat.testBit
  rw [Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (m >>> i) with h | h <;> rw [h] <;> rfl

theorem nbeq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-! ## Lists -/

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show Nat.add (len l) 1 = (a :: l).length
    rw [ih]
    rfl

theorem app_eq (l acc : List ℕ) : app l acc = l ++ acc := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show a :: app l acc = a :: l ++ acc
    rw [ih]
    rfl

theorem dropN_eq (n : ℕ) (l : List ℕ) : dropN n l = l.drop n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a t =>
      show dropN n t = (a :: t).drop (n + 1)
      rw [ih]
      rfl

theorem takeN_eq (n : ℕ) (l acc : List ℕ) : takeN n l acc = l.take n ++ acc := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a t =>
      show a :: takeN n t acc = (a :: t).take (n + 1) ++ acc
      rw [ih]
      rfl

theorem rot_eq (l : List ℕ) (p : ℕ) : rot l p = l.drop p ++ l.take p := by
  unfold rot
  rw [app_eq, dropN_eq, takeN_eq, List.append_nil]

theorem revApp_eq (l acc : List ℕ) : revApp l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih =>
    show revApp l (a :: acc) = (a :: l).reverse ++ acc
    rw [ih, List.reverse_cons, List.append_assoc]
    rfl

theorem appFaces_eq (l acc : List Face) : appFaces l acc = l ++ acc := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show a :: appFaces l acc = a :: l ++ acc
    rw [ih]
    rfl

theorem revFaces_eq (l acc : List Face) : revFaces l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih =>
    show revFaces l (a :: acc) = (a :: l).reverse ++ acc
    rw [ih, List.reverse_cons, List.append_assoc]
    rfl

theorem hd_cons (a : ℕ) (l : List ℕ) : hd (a :: l) = a := rfl

theorem isNil_iff (l : List ℕ) : isNil l = true ↔ l = [] := by
  cases l with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons a t => exact ⟨fun h => Bool.noConfusion (show false = true from h), fun h => absurd h (by simp)⟩

/-! ## The code of a face -/

theorem maskOf_nil : maskOf [] = 0 := rfl

theorem maskOf_cons (a : ℕ) (l : List ℕ) : maskOf (a :: l) = (1 <<< a) ||| maskOf l := rfl

theorem testBit_maskOf (l : List ℕ) (v : ℕ) : (maskOf l).testBit v = decide (v ∈ l) := by
  induction l with
  | nil => simp [maskOf_nil]
  | cons a l ih =>
    rw [maskOf_cons, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : a = v
    · subst h
      simp
    · have h' : ¬ v = a := fun e => h e.symm
      simp [h, h']

theorem maskOf_lt (l : List ℕ) (h : ∀ v ∈ l, v < 16) : maskOf l < 2 ^ 16 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_maskOf]
  simp only [decide_eq_false_iff_not]
  intro hmem
  have := h i hmem
  omega

theorem mkF_eq (vs : List ℕ) : mkF vs = ⟨vs, codeOf vs⟩ := rfl

theorem codeOf_eq (vs : List ℕ) : codeOf vs = maskOf vs + 65536 * vs.length := by
  show Nat.add (maskOf vs) (Nat.mul 65536 (len vs)) = _
  rw [len_eq]
  rfl

/-- A face whose code belongs to its vertices, all below 16. -/
def Face.WF (f : Face) : Prop := f.code = codeOf f.vs ∧ ∀ v ∈ f.vs, v < 16

theorem mkF_WF (vs : List ℕ) (h : ∀ v ∈ vs, v < 16) : (mkF vs).WF := ⟨rfl, h⟩

theorem Face.len_eq {f : Face} (h : f.WF) : f.len = f.vs.length := by
  show Nat.shiftRight f.code 16 = _
  rw [h.1, codeOf_eq, nshr, Nat.shiftRight_eq_div_pow]
  have hm := maskOf_lt f.vs h.2
  omega

theorem Face.has_eq {f : Face} (h : f.WF) {v : ℕ} (hv : v < 16) : f.has v = decide (v ∈ f.vs) := by
  show nb f.code v = _
  rw [nb_eq, h.1, codeOf_eq]
  have hm := maskOf_lt f.vs h.2
  have e : maskOf f.vs + 65536 * f.vs.length = 2 ^ 16 * f.vs.length + maskOf f.vs := by ring
  rw [e, Nat.testBit_two_pow_mul_add _ hm, if_pos hv, testBit_maskOf]

theorem Face.mask_eq {f : Face} (h : f.WF) : Nat.land f.code 65535 = maskOf f.vs := by
  rw [nland, h.1, codeOf_eq]
  have hm := maskOf_lt f.vs h.2
  have e : (65535 : ℕ) = 2 ^ 16 - 1 := by norm_num
  rw [e, Nat.and_two_pow_sub_one_eq_mod]
  omega

end Kepler.Tame
