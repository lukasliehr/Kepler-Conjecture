import Kepler.Nonlinear.GPatSem
import Kepler.Nonlinear.KernelRfl
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# (C1) Nonlinear inequalities: the two semantics of the checker

* `P6`: the pattern of the models of order two in six variables. Its points are the sequences `t` with
  `|t i| ≤ 1`, the monomial of the slot `35 + s_i` is `t i` and that of `70 + s_i + s_j` is `t i · t j`
  (`slotVars`). The product rule on the kept slots is a finite statement about the table of the slots
  (`slot_mul`, by evaluation). Its context is `c6` by definition.
* `PK`: the pattern of the models without variables, for the constants. Its context is `cK`.
* `pi_par6`, `pi_parK`: the numbers for `π` of the two sets of parameters, from the bounds of Mathlib.
-/

namespace Kepler.Nonlinear

open CAP.TaylorModel

/-! ## The slots of the models in six variables -/

/-- The slots of the six variables, relative to the slot `35`. -/
def sid6 : List ℕ := [0, 1, 4, 10, 12, 17]

/-- The variables of the monomial of a kept slot: none for the slot `0`, the variable `a` for `35 + s_a`, the
variables `a ≤ b` for `70 + s_a + s_b`. -/
def slotVars (k : ℕ) : Option (List ℕ) :=
  if k = 0 then some []
  else match (List.range 6).find? (fun a => 35 + sid6.getD a 0 == k) with
    | some a => some [a]
    | none =>
      match ((List.range 6).flatMap fun a => (List.range 6).filterMap fun b =>
          if a ≤ b then some (a, b) else none).find?
          (fun ab => 70 + sid6.getD ab.1 0 + sid6.getD ab.2 0 == k) with
      | some ab => some [ab.1, ab.2]
      | none => none

/-- The kept slots. -/
def kp6 (k : ℕ) : Bool := decide (k < 105) && (slotVars k).isSome

/-- The variables of the monomial of a slot (no variable for a slot that is not kept). -/
def vars6 (k : ℕ) : List ℕ := (slotVars k).getD []

theorem kp6_lt {k : ℕ} (h : kp6 k = true) : k < 105 := by
  unfold kp6 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- The packed pattern of the kernel code is the vector of the kept slots. -/
theorem pat6_eq : pat6 = pk 160 209 (fun k => cond (kp6 k) 1 0) := by decide +kernel

theorem sm_kp6 : sm 209 (fun k => cond (kp6 k) 1 0) ≤ 28 := by decide +kernel

/-- The table of the products: if the slots `i`, `j` and `i + j` are kept, the variables of the slot `i + j` are
those of the slots `i` and `j` together. -/
theorem slot_mul_table :
    ((List.range 105).all fun i => (List.range 105).all fun j =>
      !(kp6 i && kp6 j && kp6 (i + j)) || (vars6 (i + j)).isPerm (vars6 i ++ vars6 j)) = true := by
  decide +kernel

theorem slot_mul {i j : ℕ} (hi : kp6 i = true) (hj : kp6 j = true) (hij : kp6 (i + j) = true) :
    (vars6 (i + j)).Perm (vars6 i ++ vars6 j) := by
  have h := slot_mul_table
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.mpr (kp6_lt hi))
  rw [List.all_eq_true] at h1
  have h2 := h1 j (List.mem_range.mpr (kp6_lt hj))
  rw [hi, hj, hij] at h2
  simp only [Bool.and_self, Bool.not_true, Bool.false_or] at h2
  exact List.isPerm_iff.mp h2

/-- The value of a monomial: the product of its variables. -/
noncomputable def mon6 (t : ℕ → ℝ) (k : ℕ) : ℝ := ((vars6 k).map t).prod

theorem abs_prod_le_one (t : ℕ → ℝ) (ht : ∀ i, |t i| ≤ 1) : ∀ l : List ℕ, |(l.map t).prod| ≤ 1
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.prod_cons, abs_mul]
    exact mul_le_one₀ (ht a) (abs_nonneg _) (abs_prod_le_one t ht l)

/-- **The pattern of the models of order two in six variables.** -/
noncomputable def P6 : GPat (ℕ → ℝ) where
  S := 44
  B := 78
  W := 160
  n := 209
  m := 28
  N := 104
  ℓ := 105
  kp := kp6
  pat := pat6
  D := {t | ∀ i, |t i| ≤ 1}
  mon := mon6
  B1 := by norm_num
  BW := by norm_num
  SW := by norm_num
  hn := by norm_num
  hℓ := fun _ h => kp6_lt h
  h0 := by decide
  hpat := pat6_eq
  hm := sm_kp6
  mon_le := fun t ht k => abs_prod_le_one t ht (vars6 k)
  mon_zero := fun _ _ => by
    have h : vars6 0 = [] := by decide
    simp [mon6, h]
  mon_mul := fun t _ i j hi hj hij => by
    unfold mon6
    rw [((slot_mul hi hj hij).map t).prod_eq, List.map_append, List.prod_append]

theorem P6_c : P6.c = c6 := by kernel_rfl

/-- The semantics of the models in six variables. -/
noncomputable def M6 : Sem (ℕ → ℝ) := P6.sem

theorem M6_c : M6.c = c6 := P6_c

theorem M6_S : M6.c.S = 44 := rfl

/-- The monomial of the slot of a variable is the variable. -/
theorem mon6_var (t : ℕ → ℝ) (a : ℕ) (ha : a < 6) : mon6 t (35 + sid6.getD a 0) = t a := by
  have h : ∀ a < 6, vars6 (35 + sid6.getD a 0) = [a] := by decide
  unfold mon6
  rw [h a ha]
  simp

/-! ## The models without variables -/

/-- **The pattern of the models without variables**: one slot, which is kept. -/
noncomputable def PK : GPat Unit where
  S := 64
  B := 94
  W := 190
  n := 1
  m := 1
  N := 0
  ℓ := 1
  kp := fun k => decide (k = 0)
  pat := 1
  D := Set.univ
  mon := fun _ _ => 1
  B1 := by norm_num
  BW := by norm_num
  SW := by norm_num
  hn := by norm_num
  hℓ := fun k h => by
    have : k = 0 := by simpa using h
    omega
  h0 := by decide
  hpat := by decide +kernel
  hm := by decide +kernel
  mon_le := fun _ _ _ => by simp
  mon_zero := fun _ _ => rfl
  mon_mul := fun _ _ _ _ _ _ _ => by simp

theorem PK_c : PK.c = cK := by kernel_rfl

/-- The semantics of the models of the constants. -/
noncomputable def MK : Sem Unit := PK.sem

theorem MK_c : MK.c = cK := PK_c

/-! ## The numbers for `π` -/

theorem pi_par6 : |Real.pi - (par6.piM : ℝ) / 2 ^ M6.c.S| ≤ (par6.piD : ℝ) / 2 ^ M6.c.S := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  show |Real.pi - ((55267482437722 : ℕ) : ℝ) / 2 ^ 44| ≤ ((1 : ℕ) : ℝ) / 2 ^ 44
  rw [abs_le]
  constructor <;> norm_num <;> linarith

theorem pi_parK : |Real.pi - (parK.piM : ℝ) / 2 ^ MK.c.S| ≤ (parK.piD : ℝ) / 2 ^ MK.c.S := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  show |Real.pi - ((57952155664616982739 : ℕ) : ℝ) / 2 ^ 64| ≤ ((1 : ℕ) : ℝ) / 2 ^ 64
  rw [abs_le]
  constructor <;> norm_num <;> linarith

end Kepler.Nonlinear
