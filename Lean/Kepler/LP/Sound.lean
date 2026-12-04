import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Kepler.LP.Check

/-!
# (C3) Linear programs: soundness of the test of a leaf, and the statement

**Statement.** The linear program of a branch `br` is the set of the rows `rowAt br id` (`Model.lean`) for all
names `id`, with the bounds `Var.loN`, `Var.hiN` of the variables (in units of `10⁻¹⁵`). `Feasible br`: some real
point of the box satisfies all rows. `Refutable br`: the branch has a finite tree of branches, obtained by the
deductions and the split rules of `Branch.lean`, every leaf of which is contradictory or has an infeasible
linear program. This is the claim of Section 9 of the text (Computation `comp:lp`) for the graph of the branch.

**Theorems.**
* `farkas_sound`: a branch that passes the test of a leaf has an infeasible linear program.
* `refutable_of_checked`: a checked graph (`Check.lean`) is refutable.
* `Refutable.not_realized`: how the analytic part uses the claim. If a property `R` of branches ("a
  contravening packing realizes the branch") survives the deductions, implies that the linear program is
  feasible, and passes to one of the branches of every applicable split, then no refutable branch has `R`.

**Proof of `farkas_sound`.** Let `z` be a point of the box that satisfies all rows. The sum of the rows of the
certificate with their multipliers is a pair of lists of terms `Tp`, `Tn` with
`RP - RN ≤ Σ Tp - Σ Tn` at `z`; the numbers `P`, `N` of the checker are the packed numbers of these lists
(`leafLoop_sound`). The sum `W` of all coefficients is below `2^w`, so every digit of `P` and `N` in the base
`2^w` is the sum of the coefficients of the terms with this slot. `peel` reads the digits from the slot `0` on:
after `s` slots the numbers are the packed numbers of the terms with a slot `≥ s`, shifted by `s` slots
(`shiftPack`), and `U - L` bounds the terms with a slot `< s` at `z` (in units of `10⁻¹⁵`). Different variables
in range have different slots (`slot_inj`), and the bounds of a slot are those of its variable (`loS_slot`,
`hiS_slot`). At the end no term with a nonzero coefficient is left, so `10¹⁵ (Σ Tp - Σ Tn) ≤ U - L`, and the
last comparison `U + 10¹⁵ RN < L + 10¹⁵ RP` is a contradiction.
-/

namespace Kepler.LP

noncomputable section

/-! ## The statement -/

/-- The lower bound of a variable, in units of `10⁻¹⁵`: lengths are at least `2`. -/
def Var.loN : Var → ℕ
  | .yn _ => bYnLo
  | .ye _ _ => bYnLo
  | .az _ _ => 0
  | .rh _ _ => 0
  | .sol _ => 0
  | .tau _ => 0

/-- The upper bound of a variable, in units of `10⁻¹⁵`: `2.52` for a node, `3` for an edge, `π` for an angle,
`π + sol₀` for an angle times `ρ`, `4π` for an area, `1.541` for `τ` (upper bounds of the constants). -/
def Var.hiN : Var → ℕ
  | .yn _ => bYnHi
  | .ye _ _ => bYeHi
  | .az _ _ => bAz
  | .rh _ _ => bRh
  | .sol _ => bSol
  | .tau _ => bTau

/-- The value of a list of terms at a point. -/
def evalT (z : Var → ℝ) (ts : List (Var × ℕ)) : ℝ := (ts.map fun vc => (vc.2 : ℝ) * z vc.1).sum

/-- The point `z` satisfies the row. -/
def Row.holds (r : Row) (z : Var → ℝ) : Prop := (r.rp : ℝ) - r.rn ≤ evalT z r.pos - evalT z r.neg

/-- The point `z` lies in the box of the variables. -/
def InBox (z : Var → ℝ) : Prop := ∀ v : Var, (v.loN : ℝ) ≤ S15 * z v ∧ (S15 : ℝ) * z v ≤ v.hiN

/-- **The linear program of the branch `br` is feasible.** -/
def Feasible (br : Branch) : Prop :=
  ∃ z : Var → ℝ, InBox z ∧ ∀ (id : RowId) (r : Row), rowAt br id = some r → r.holds z

/-- **The branch is refuted** (Computation `comp:lp` of the text): it has a tree of branches every leaf of
which is contradictory or has an infeasible linear program. -/
def Refutable : Branch → Prop := RefutableBy fun b => ¬ Feasible b

/-! ## Notation of the kernel code -/

theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem npow (a b : ℕ) : Nat.pow a b = a ^ b := rfl
theorem nland (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem nshl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem nshr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl

theorem sel_eq {α : Type} (b : Bool) (x y : α) : sel b x y = if b = true then x else y := by
  cases b <;> rfl

theorem band_eq (a b : Bool) : band a b = (a && b) := by
  cases a <;> rfl

theorem tri_eq (b : ℕ) : tri b = b * (b - 1) / 2 := rfl

theorem nbeq (a b : ℕ) : (Nat.beq a b = true) = (a = b) := by
  apply propext
  constructor
  · exact Nat.eq_of_beq_eq_true
  · intro h
    subst h
    exact Nat.beq_refl a

/-! ## Slots -/

theorem tri_lt {a b : ℕ} (hab : a < b) (hb : b < 16) : tri b + a < 120 := by
  interval_cases b <;> simp only [tri_eq] <;> omega

theorem tri_inj {a b a' b' : ℕ} (hab : a < b) (hb : b < 16) (hab' : a' < b') (hb' : b' < 16)
    (h : tri b + a = tri b' + a') : a = a' ∧ b = b' := by
  interval_cases b <;> interval_cases b' <;> simp only [tri_eq] at h <;> omega

theorem slot_yn_lt {i : ℕ} (h : (Var.yn i).slot < NS) : i < 16 ∧ (Var.yn i).slot = i := by
  have e : (Var.yn i).slot = if i < 16 then i else NS := by
    show sel (Nat.blt i 16) i NS = _
    rw [sel_eq]
    simp only [Nat.blt_eq]
  rw [e] at h ⊢
  split_ifs at h ⊢ with h1
  · exact ⟨h1, rfl⟩
  · exact absurd h (lt_irrefl _)

theorem slot_ye_lt {a b : ℕ} (h : (Var.ye a b).slot < NS) :
    a < b ∧ b < 16 ∧ (Var.ye a b).slot = 16 + (tri b + a) := by
  have e : (Var.ye a b).slot = if a < b then (if b < 16 then 16 + (tri b + a) else NS) else NS := by
    show sel (Nat.blt a b) (sel (Nat.blt b 16) (Nat.add 16 (Nat.add (tri b) a)) NS) NS = _
    rw [sel_eq, sel_eq]
    simp only [Nat.blt_eq, nadd]
  rw [e] at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨h1, h2, rfl⟩
  · exact absurd h (lt_irrefl _)
  · exact absurd h (lt_irrefl _)

theorem slot_az_lt {j t : ℕ} (h : (Var.az j t).slot < NS) :
    t < 6 ∧ j < 64 ∧ (Var.az j t).slot = 136 + (14 * j + t) := by
  have e : (Var.az j t).slot = if t < 6 then (if j < 64 then 136 + (14 * j + t) else NS) else NS := by
    show sel (Nat.blt t 6) (sel (Nat.blt j 64) (Nat.add 136 (Nat.add (Nat.mul 14 j) t)) NS) NS = _
    rw [sel_eq, sel_eq]
    simp only [Nat.blt_eq, nadd, nmul]
  rw [e] at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨h1, h2, rfl⟩
  · exact absurd h (lt_irrefl _)
  · exact absurd h (lt_irrefl _)

theorem slot_rh_lt {j t : ℕ} (h : (Var.rh j t).slot < NS) :
    t < 6 ∧ j < 64 ∧ (Var.rh j t).slot = 142 + (14 * j + t) := by
  have e : (Var.rh j t).slot = if t < 6 then (if j < 64 then 142 + (14 * j + t) else NS) else NS := by
    show sel (Nat.blt t 6) (sel (Nat.blt j 64) (Nat.add 142 (Nat.add (Nat.mul 14 j) t)) NS) NS = _
    rw [sel_eq, sel_eq]
    simp only [Nat.blt_eq, nadd, nmul]
  rw [e] at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨h1, h2, rfl⟩
  · exact absurd h (lt_irrefl _)
  · exact absurd h (lt_irrefl _)

theorem slot_sol_lt {j : ℕ} (h : (Var.sol j).slot < NS) : j < 64 ∧ (Var.sol j).slot = 148 + 14 * j := by
  have e : (Var.sol j).slot = if j < 64 then 148 + 14 * j else NS := by
    show sel (Nat.blt j 64) (Nat.add 148 (Nat.mul 14 j)) NS = _
    rw [sel_eq]
    simp only [Nat.blt_eq, nadd, nmul]
  rw [e] at h ⊢
  split_ifs at h ⊢ with h1
  · exact ⟨h1, rfl⟩
  · exact absurd h (lt_irrefl _)

theorem slot_tau_lt {j : ℕ} (h : (Var.tau j).slot < NS) : j < 64 ∧ (Var.tau j).slot = 149 + 14 * j := by
  have e : (Var.tau j).slot = if j < 64 then 149 + 14 * j else NS := by
    show sel (Nat.blt j 64) (Nat.add 149 (Nat.mul 14 j)) NS = _
    rw [sel_eq]
    simp only [Nat.blt_eq, nadd, nmul]
  rw [e] at h ⊢
  split_ifs at h ⊢ with h1
  · exact ⟨h1, rfl⟩
  · exact absurd h (lt_irrefl _)

/-- **Different variables in range have different slots.** -/
theorem slot_inj {v v' : Var} (h : v.slot = v'.slot) (hv : v.slot < NS) : v = v' := by
  have hv' : v'.slot < NS := h ▸ hv
  cases v with
  | yn i =>
    obtain ⟨h1, e⟩ := slot_yn_lt hv
    rw [e] at h
    cases v' with
    | yn i' => obtain ⟨_, e'⟩ := slot_yn_lt hv'; rw [e'] at h; rw [h]
    | ye a' b' => obtain ⟨_, _, e'⟩ := slot_ye_lt hv'; rw [e'] at h; omega
    | az j' t' => obtain ⟨_, _, e'⟩ := slot_az_lt hv'; rw [e'] at h; omega
    | rh j' t' => obtain ⟨_, _, e'⟩ := slot_rh_lt hv'; rw [e'] at h; omega
    | sol j' => obtain ⟨_, e'⟩ := slot_sol_lt hv'; rw [e'] at h; omega
    | tau j' => obtain ⟨_, e'⟩ := slot_tau_lt hv'; rw [e'] at h; omega
  | ye a b =>
    obtain ⟨h1, h2, e⟩ := slot_ye_lt hv
    have h3 := tri_lt h1 h2
    rw [e] at h
    cases v' with
    | yn i' => obtain ⟨_, e'⟩ := slot_yn_lt hv'; rw [e'] at h; omega
    | ye a' b' =>
      obtain ⟨h1', h2', e'⟩ := slot_ye_lt hv'
      rw [e'] at h
      obtain ⟨ha, hb⟩ := tri_inj h1 h2 h1' h2' (by omega)
      rw [ha, hb]
    | az j' t' => obtain ⟨_, _, e'⟩ := slot_az_lt hv'; rw [e'] at h; omega
    | rh j' t' => obtain ⟨_, _, e'⟩ := slot_rh_lt hv'; rw [e'] at h; omega
    | sol j' => obtain ⟨_, e'⟩ := slot_sol_lt hv'; rw [e'] at h; omega
    | tau j' => obtain ⟨_, e'⟩ := slot_tau_lt hv'; rw [e'] at h; omega
  | az j t =>
    obtain ⟨h1, h2, e⟩ := slot_az_lt hv
    rw [e] at h
    cases v' with
    | yn i' => obtain ⟨_, e'⟩ := slot_yn_lt hv'; rw [e'] at h; omega
    | ye a' b' =>
      obtain ⟨h1', h2', e'⟩ := slot_ye_lt hv'
      have h3 := tri_lt h1' h2'
      rw [e'] at h; omega
    | az j' t' =>
      obtain ⟨h1', h2', e'⟩ := slot_az_lt hv'
      rw [e'] at h
      have hj : j = j' := by omega
      have ht : t = t' := by omega
      rw [hj, ht]
    | rh j' t' => obtain ⟨_, _, e'⟩ := slot_rh_lt hv'; rw [e'] at h; omega
    | sol j' => obtain ⟨_, e'⟩ := slot_sol_lt hv'; rw [e'] at h; omega
    | tau j' => obtain ⟨_, e'⟩ := slot_tau_lt hv'; rw [e'] at h; omega
  | rh j t =>
    obtain ⟨h1, h2, e⟩ := slot_rh_lt hv
    rw [e] at h
    cases v' with
    | yn i' => obtain ⟨_, e'⟩ := slot_yn_lt hv'; rw [e'] at h; omega
    | ye a' b' =>
      obtain ⟨h1', h2', e'⟩ := slot_ye_lt hv'
      have h3 := tri_lt h1' h2'
      rw [e'] at h; omega
    | az j' t' => obtain ⟨_, _, e'⟩ := slot_az_lt hv'; rw [e'] at h; omega
    | rh j' t' =>
      obtain ⟨h1', h2', e'⟩ := slot_rh_lt hv'
      rw [e'] at h
      have hj : j = j' := by omega
      have ht : t = t' := by omega
      rw [hj, ht]
    | sol j' => obtain ⟨_, e'⟩ := slot_sol_lt hv'; rw [e'] at h; omega
    | tau j' => obtain ⟨_, e'⟩ := slot_tau_lt hv'; rw [e'] at h; omega
  | sol j =>
    obtain ⟨h1, e⟩ := slot_sol_lt hv
    rw [e] at h
    cases v' with
    | yn i' => obtain ⟨_, e'⟩ := slot_yn_lt hv'; rw [e'] at h; omega
    | ye a' b' =>
      obtain ⟨h1', h2', e'⟩ := slot_ye_lt hv'
      have h3 := tri_lt h1' h2'
      rw [e'] at h; omega
    | az j' t' => obtain ⟨_, _, e'⟩ := slot_az_lt hv'; rw [e'] at h; omega
    | rh j' t' => obtain ⟨_, _, e'⟩ := slot_rh_lt hv'; rw [e'] at h; omega
    | sol j' =>
      obtain ⟨_, e'⟩ := slot_sol_lt hv'
      rw [e'] at h
      have hj : j = j' := by omega
      rw [hj]
    | tau j' => obtain ⟨_, e'⟩ := slot_tau_lt hv'; rw [e'] at h; omega
  | tau j =>
    obtain ⟨h1, e⟩ := slot_tau_lt hv
    rw [e] at h
    cases v' with
    | yn i' => obtain ⟨_, e'⟩ := slot_yn_lt hv'; rw [e'] at h; omega
    | ye a' b' =>
      obtain ⟨h1', h2', e'⟩ := slot_ye_lt hv'
      have h3 := tri_lt h1' h2'
      rw [e'] at h; omega
    | az j' t' => obtain ⟨_, _, e'⟩ := slot_az_lt hv'; rw [e'] at h; omega
    | rh j' t' => obtain ⟨_, _, e'⟩ := slot_rh_lt hv'; rw [e'] at h; omega
    | sol j' => obtain ⟨_, e'⟩ := slot_sol_lt hv'; rw [e'] at h; omega
    | tau j' =>
      obtain ⟨_, e'⟩ := slot_tau_lt hv'
      rw [e'] at h
      have hj : j = j' := by omega
      rw [hj]

theorem loS_eq (s : ℕ) : loS s = if s < 136 then bYnLo else 0 := by
  show sel (Nat.blt s 136) bYnLo 0 = _
  rw [sel_eq]
  simp only [Nat.blt_eq]

theorem hiS_eq (s : ℕ) : hiS s = if s < 16 then bYnHi else if s < 136 then bYeHi else
    if (s - 136) % 14 < 6 then bAz else if (s - 136) % 14 < 12 then bRh else
    if (s - 136) % 14 = 12 then bSol else bTau := by
  show sel (Nat.blt s 16) bYnHi (sel (Nat.blt s 136) bYeHi
    (frc (Nat.mod (Nat.sub s 136) 14) fun r =>
      sel (Nat.blt r 6) bAz (sel (Nat.blt r 12) bRh (sel (Nat.beq r 12) bSol bTau)))) = _
  rw [frc_eq]
  simp only [sel_eq, Nat.blt_eq, nsub, nmod, nbeq]

/-- The bounds of a slot are the bounds of its variable. -/
theorem loS_slot {v : Var} (hv : v.slot < NS) : loS v.slot = v.loN := by
  rw [loS_eq]
  cases v with
  | yn i => obtain ⟨h1, e⟩ := slot_yn_lt hv; rw [e, if_pos (by omega)]; rfl
  | ye a b =>
    obtain ⟨h1, h2, e⟩ := slot_ye_lt hv
    have h3 := tri_lt h1 h2
    rw [e, if_pos (by omega)]; rfl
  | az j t => obtain ⟨h1, h2, e⟩ := slot_az_lt hv; rw [e, if_neg (by omega)]; rfl
  | rh j t => obtain ⟨h1, h2, e⟩ := slot_rh_lt hv; rw [e, if_neg (by omega)]; rfl
  | sol j => obtain ⟨h1, e⟩ := slot_sol_lt hv; rw [e, if_neg (by omega)]; rfl
  | tau j => obtain ⟨h1, e⟩ := slot_tau_lt hv; rw [e, if_neg (by omega)]; rfl

theorem hiS_slot {v : Var} (hv : v.slot < NS) : hiS v.slot = v.hiN := by
  rw [hiS_eq]
  cases v with
  | yn i => obtain ⟨h1, e⟩ := slot_yn_lt hv; rw [e, if_pos (by omega)]; rfl
  | ye a b =>
    obtain ⟨h1, h2, e⟩ := slot_ye_lt hv
    have h3 := tri_lt h1 h2
    rw [e, if_neg (by omega), if_pos (by omega)]; rfl
  | az j t =>
    obtain ⟨h1, h2, e⟩ := slot_az_lt hv
    rw [e, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; rfl
  | rh j t =>
    obtain ⟨h1, h2, e⟩ := slot_rh_lt hv
    rw [e, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; rfl
  | sol j =>
    obtain ⟨h1, e⟩ := slot_sol_lt hv
    rw [e, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; rfl
  | tau j =>
    obtain ⟨h1, e⟩ := slot_tau_lt hv
    rw [e, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl

/-! ## Lists of terms -/

@[simp] theorem evalT_nil (z : Var → ℝ) : evalT z [] = 0 := by simp [evalT]

@[simp] theorem evalT_cons (z : Var → ℝ) (vc : Var × ℕ) (l : List (Var × ℕ)) :
    evalT z (vc :: l) = (vc.2 : ℝ) * z vc.1 + evalT z l := by simp [evalT]

theorem evalT_append (z : Var → ℝ) (l1 l2 : List (Var × ℕ)) :
    evalT z (l1 ++ l2) = evalT z l1 + evalT z l2 := by simp [evalT]

theorem packN_nil (w : ℕ) : packN w [] = 0 := rfl

theorem packN_cons (w : ℕ) (vc : Var × ℕ) (l : List (Var × ℕ)) :
    packN w (vc :: l) = vc.2 * 2 ^ (w * vc.1.slot) + packN w l := by
  show Nat.add (Nat.shiftLeft vc.2 (Nat.mul w vc.1.slot)) (packN w l) = _
  rw [nadd, nshl, nmul, Nat.shiftLeft_eq]

theorem packN_append (w : ℕ) (l1 l2 : List (Var × ℕ)) : packN w (l1 ++ l2) = packN w l1 + packN w l2 := by
  induction l1 with
  | nil => simp [packN_nil]
  | cons vc l ih => rw [List.cons_append, packN_cons, packN_cons, ih, Nat.add_assoc]

theorem wtN_nil : wtN [] = 0 := rfl

theorem wtN_cons (vc : Var × ℕ) (l : List (Var × ℕ)) : wtN (vc :: l) = vc.2 + wtN l := rfl

theorem wtN_append (l1 l2 : List (Var × ℕ)) : wtN (l1 ++ l2) = wtN l1 + wtN l2 := by
  induction l1 with
  | nil => simp [wtN_nil]
  | cons vc l ih => rw [List.cons_append, wtN_cons, wtN_cons, ih, Nat.add_assoc]

/-- A list of terms times a number. -/
def scaleT (y : ℕ) (ts : List (Var × ℕ)) : List (Var × ℕ) := ts.map fun vc => (vc.1, y * vc.2)

theorem scaleT_cons (y : ℕ) (vc : Var × ℕ) (l : List (Var × ℕ)) :
    scaleT y (vc :: l) = (vc.1, y * vc.2) :: scaleT y l := rfl

theorem packN_scale (w y : ℕ) (l : List (Var × ℕ)) : packN w (scaleT y l) = y * packN w l := by
  induction l with
  | nil => simp [scaleT, packN_nil]
  | cons vc l ih => rw [scaleT_cons, packN_cons, packN_cons, ih]; ring

theorem wtN_scale (y : ℕ) (l : List (Var × ℕ)) : wtN (scaleT y l) = y * wtN l := by
  induction l with
  | nil => simp [scaleT, wtN_nil]
  | cons vc l ih => rw [scaleT_cons, wtN_cons, wtN_cons, ih]; ring

theorem evalT_scale (z : Var → ℝ) (y : ℕ) (l : List (Var × ℕ)) : evalT z (scaleT y l) = y * evalT z l := by
  induction l with
  | nil => simp [scaleT]
  | cons vc l ih => rw [scaleT_cons, evalT_cons, evalT_cons, ih]; push_cast; ring

/-! ## The sum of the rows -/

/-- The state of `leafLoop` is the sum of rows that hold at `z`. -/
def Acc (z : Var → ℝ) (w P N RP RN W : ℕ) : Prop :=
  ∃ Tp Tn : List (Var × ℕ), P = packN w Tp ∧ N = packN w Tn ∧ W = wtN Tp + wtN Tn ∧
    (RP : ℝ) - RN ≤ evalT z Tp - evalT z Tn

theorem leafLoop_succ (rowOf : ℕ → ℕ → ℕ → Option Row) (w n data P N RP RN W : ℕ)
    (K : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    leafLoop rowOf w (n + 1) data P N RP RN W K =
      Option.rec (motive := fun _ => Bool) false
        (fun r => leafAdd w (Nat.shiftRight (Nat.land data 4503599627370495) 20) r P N RP RN W
          (leafLoop rowOf w n (Nat.shiftRight data 52)) K)
        (itemRow rowOf (Nat.land data 4503599627370495)) := rfl

theorem leafLoop_sound (rowOf : ℕ → ℕ → ℕ → Option Row) (z : Var → ℝ)
    (hrows : ∀ k a b r, rowOf k a b = some r → r.holds z) (w : ℕ) :
    ∀ (n data P N RP RN W : ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℕ → Bool),
      leafLoop rowOf w n data P N RP RN W K = true → Acc z w P N RP RN W →
      ∃ P' N' RP' RN' W', K P' N' RP' RN' W' = true ∧ Acc z w P' N' RP' RN' W' := by
  intro n
  induction n with
  | zero =>
    intro data P N RP RN W K h hA
    exact ⟨P, N, RP, RN, W, h, hA⟩
  | succ n ih =>
    intro data P N RP RN W K h hA
    rw [leafLoop_succ] at h
    cases hr : itemRow rowOf (Nat.land data 4503599627370495) with
    | none =>
      rw [hr] at h
      exact absurd h (by simp)
    | some r =>
      rw [hr] at h
      obtain ⟨Tp, Tn, hP, hN, hW, hR⟩ := hA
      have hrow : r.holds z := hrows _ _ _ r hr
      refine ih _ _ _ _ _ _ K h ?_
      generalize Nat.shiftRight (Nat.land data 4503599627370495) 20 = y
      refine ⟨Tp ++ scaleT y r.pos, Tn ++ scaleT y r.neg, ?_, ?_, ?_, ?_⟩
      · rw [packN_append, packN_scale, hP]; rfl
      · rw [packN_append, packN_scale, hN]; rfl
      · rw [wtN_append, wtN_append, wtN_scale, wtN_scale, hW]
        simp only [nadd, nmul]
        ring
      · rw [evalT_append, evalT_append, evalT_scale, evalT_scale]
        simp only [nadd, nmul]
        push_cast
        have hy : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
        have h1 := mul_le_mul_of_nonneg_left hrow hy
        linarith

/-! ## The digits -/

/-- The packed number of the terms with a slot `≥ s`, shifted down by `s` slots. -/
def shiftPack (w : ℕ) (ts : List (Var × ℕ)) (s : ℕ) : ℕ :=
  (ts.map fun vc => if s ≤ vc.1.slot then vc.2 * 2 ^ (w * (vc.1.slot - s)) else 0).sum

/-- The sum of the coefficients of the terms with the slot `s`. -/
def coefAt (ts : List (Var × ℕ)) (s : ℕ) : ℕ := (ts.map fun vc => if vc.1.slot = s then vc.2 else 0).sum

/-- The value at `z` of the terms with a slot `≥ s`. -/
def tailE (z : Var → ℝ) (ts : List (Var × ℕ)) (s : ℕ) : ℝ :=
  (ts.map fun vc => if s ≤ vc.1.slot then (vc.2 : ℝ) * z vc.1 else 0).sum

/-- The value at `z` of the terms with the slot `s`. -/
def sliceE (z : Var → ℝ) (ts : List (Var × ℕ)) (s : ℕ) : ℝ :=
  (ts.map fun vc => if vc.1.slot = s then (vc.2 : ℝ) * z vc.1 else 0).sum

theorem shiftPack_cons (w : ℕ) (vc : Var × ℕ) (l : List (Var × ℕ)) (s : ℕ) :
    shiftPack w (vc :: l) s =
      (if s ≤ vc.1.slot then vc.2 * 2 ^ (w * (vc.1.slot - s)) else 0) + shiftPack w l s := by
  simp [shiftPack]

theorem coefAt_cons (vc : Var × ℕ) (l : List (Var × ℕ)) (s : ℕ) :
    coefAt (vc :: l) s = (if vc.1.slot = s then vc.2 else 0) + coefAt l s := by
  simp [coefAt]

theorem tailE_cons (z : Var → ℝ) (vc : Var × ℕ) (l : List (Var × ℕ)) (s : ℕ) :
    tailE z (vc :: l) s = (if s ≤ vc.1.slot then (vc.2 : ℝ) * z vc.1 else 0) + tailE z l s := by
  simp [tailE]

theorem sliceE_cons (z : Var → ℝ) (vc : Var × ℕ) (l : List (Var × ℕ)) (s : ℕ) :
    sliceE z (vc :: l) s = (if vc.1.slot = s then (vc.2 : ℝ) * z vc.1 else 0) + sliceE z l s := by
  simp [sliceE]

theorem shiftPack_zero (w : ℕ) (ts : List (Var × ℕ)) : shiftPack w ts 0 = packN w ts := by
  induction ts with
  | nil => simp [shiftPack, packN_nil]
  | cons vc l ih => rw [shiftPack_cons, packN_cons, ih, if_pos (Nat.zero_le _), Nat.sub_zero]

theorem tailE_zero (z : Var → ℝ) (ts : List (Var × ℕ)) : tailE z ts 0 = evalT z ts := by
  induction ts with
  | nil => simp [tailE]
  | cons vc l ih => rw [tailE_cons, evalT_cons, ih, if_pos (Nat.zero_le _)]

theorem term_succ (w c σ s : ℕ) :
    (if s ≤ σ then c * 2 ^ (w * (σ - s)) else 0) =
      (if σ = s then c else 0) + 2 ^ w * (if s + 1 ≤ σ then c * 2 ^ (w * (σ - (s + 1))) else 0) := by
  rcases lt_trichotomy σ s with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp
  · subst h
    rw [if_pos le_rfl, if_pos rfl, if_neg (by omega)]
    simp
  · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    have e : σ - s = (σ - (s + 1)) + 1 := by omega
    rw [e, Nat.mul_add, pow_add]
    ring

/-- The lowest digit and the rest. -/
theorem shiftPack_succ (w : ℕ) (ts : List (Var × ℕ)) (s : ℕ) :
    shiftPack w ts s = coefAt ts s + 2 ^ w * shiftPack w ts (s + 1) := by
  induction ts with
  | nil => simp [shiftPack, coefAt]
  | cons vc l ih =>
    rw [shiftPack_cons, shiftPack_cons, coefAt_cons, ih, term_succ]
    ring

theorem coefAt_le_wtN (ts : List (Var × ℕ)) (s : ℕ) : coefAt ts s ≤ wtN ts := by
  induction ts with
  | nil => simp [coefAt, wtN_nil]
  | cons vc l ih =>
    rw [coefAt_cons, wtN_cons]
    split_ifs <;> omega

theorem tailE_succ (z : Var → ℝ) (ts : List (Var × ℕ)) (s : ℕ) :
    tailE z ts s = sliceE z ts s + tailE z ts (s + 1) := by
  induction ts with
  | nil => simp [tailE, sliceE]
  | cons vc l ih =>
    rw [tailE_cons, tailE_cons, sliceE_cons, ih]
    rcases lt_trichotomy vc.1.slot s with h | h | h
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
    · rw [if_pos (by omega), if_pos h, if_neg (by omega)]
      ring
    · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
      ring

/-- If no digit is left, no term with a nonzero coefficient is left. -/
theorem tailE_eq_zero (z : Var → ℝ) (w : ℕ) (ts : List (Var × ℕ)) (s : ℕ) (h : shiftPack w ts s = 0) :
    tailE z ts s = 0 := by
  induction ts with
  | nil => simp [tailE]
  | cons vc l ih =>
    rw [shiftPack_cons] at h
    have h1 : (if s ≤ vc.1.slot then vc.2 * 2 ^ (w * (vc.1.slot - s)) else 0) = 0 := by omega
    have h2 : shiftPack w l s = 0 := by omega
    rw [tailE_cons, ih h2]
    by_cases hs : s ≤ vc.1.slot
    · rw [if_pos hs] at h1
      have hc : vc.2 = 0 := by
        rcases Nat.mul_eq_zero.mp h1 with h0 | h0
        · exact h0
        · exact absurd h0 (pow_ne_zero _ (by norm_num))
      rw [if_pos hs, hc]
      simp
    · rw [if_neg hs]
      simp

/-- The terms with the slot of the variable `v` have the variable `v`. -/
theorem sliceE_eq (z : Var → ℝ) (ts : List (Var × ℕ)) (v : Var) (hv : v.slot < NS) :
    sliceE z ts v.slot = (coefAt ts v.slot : ℝ) * z v := by
  induction ts with
  | nil => simp [sliceE, coefAt]
  | cons vc l ih =>
    rw [sliceE_cons, coefAt_cons, ih]
    by_cases h : vc.1.slot = v.slot
    · have e : vc.1 = v := slot_inj h (by rw [h]; exact hv)
      rw [if_pos h, if_pos h, e]
      push_cast
      ring
    · rw [if_neg h, if_neg h]
      push_cast
      ring

theorem sliceE_none (z : Var → ℝ) (ts : List (Var × ℕ)) (s : ℕ) (h : ¬ ∃ v : Var, v.slot = s) :
    sliceE z ts s = 0 ∧ coefAt ts s = 0 := by
  induction ts with
  | nil => simp [sliceE, coefAt]
  | cons vc l ih =>
    have hne : ¬ vc.1.slot = s := fun e => h ⟨vc.1, e⟩
    rw [sliceE_cons, coefAt_cons, if_neg hne, if_neg hne, ih.1, ih.2]
    simp

/-- The bound of one slot. -/
theorem slice_bound (z : Var → ℝ) (hbox : InBox z) (Tp Tn : List (Var × ℕ)) (s : ℕ) (hs : s < NS) :
    (S15 : ℝ) * (sliceE z Tp s - sliceE z Tn s) ≤
      if coefAt Tn s ≤ coefAt Tp s then ((coefAt Tp s - coefAt Tn s : ℕ) : ℝ) * (hiS s : ℝ)
      else -(((coefAt Tn s - coefAt Tp s : ℕ) : ℝ) * (loS s : ℝ)) := by
  by_cases hex : ∃ v : Var, v.slot = s
  · obtain ⟨v, hv⟩ := hex
    subst hv
    rw [sliceE_eq z Tp v hs, sliceE_eq z Tn v hs, loS_slot hs, hiS_slot hs]
    obtain ⟨hlo, hhi⟩ := hbox v
    split_ifs with hle
    · rw [Nat.cast_sub hle]
      have h0 : (0 : ℝ) ≤ (coefAt Tp v.slot : ℝ) - (coefAt Tn v.slot : ℝ) := by
        have : (coefAt Tn v.slot : ℝ) ≤ (coefAt Tp v.slot : ℝ) := Nat.cast_le.mpr hle
        linarith
      have h1 := mul_le_mul_of_nonneg_left hhi h0
      linarith
    · have hle' : coefAt Tp v.slot ≤ coefAt Tn v.slot := by omega
      rw [Nat.cast_sub hle']
      have h0 : (0 : ℝ) ≤ (coefAt Tn v.slot : ℝ) - (coefAt Tp v.slot : ℝ) := by
        have : (coefAt Tp v.slot : ℝ) ≤ (coefAt Tn v.slot : ℝ) := Nat.cast_le.mpr hle'
        linarith
      have h1 := mul_le_mul_of_nonneg_left hlo h0
      linarith
  · obtain ⟨e1, e2⟩ := sliceE_none z Tp s hex
    obtain ⟨e3, e4⟩ := sliceE_none z Tn s hex
    rw [e1, e2, e3, e4]
    simp

/-! ## The maximum over the box -/

theorem peel_zero (w m s P N U L : ℕ) (K : ℕ → ℕ → Bool) :
    peel w m 0 s P N U L K = sel (band (Nat.beq P 0) (Nat.beq N 0)) (K U L) false := rfl

theorem peel_succ (w m f s P N U L : ℕ) (K : ℕ → ℕ → Bool) :
    peel w m (f + 1) s P N U L K = sel (band (Nat.beq P 0) (Nat.beq N 0)) (K U L)
      (peelStep w (peel w m f) s P N U L K (Nat.land P m) (Nat.land N m)) := rfl

theorem zero_of_test {P N : ℕ} (h : band (Nat.beq P 0) (Nat.beq N 0) = true) : P = 0 ∧ N = 0 := by
  rw [band_eq] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩

theorem peel_done (z : Var → ℝ) (w : ℕ) (Tp Tn : List (Var × ℕ)) (s P N U L : ℕ)
    (hP : P = shiftPack w Tp s) (hN : N = shiftPack w Tn s) (hP0 : P = 0) (hN0 : N = 0)
    (hI : (S15 : ℝ) * (evalT z Tp - evalT z Tn) ≤ (U : ℝ) - L + S15 * (tailE z Tp s - tailE z Tn s)) :
    (S15 : ℝ) * (evalT z Tp - evalT z Tn) ≤ (U : ℝ) - L := by
  rw [tailE_eq_zero z w Tp s (hP.symm.trans hP0), tailE_eq_zero z w Tn s (hN.symm.trans hN0)] at hI
  linarith

theorem digit_low (w : ℕ) (T : List (Var × ℕ)) (s P : ℕ) (hP : P = shiftPack w T s) (hW : wtN T < 2 ^ w) :
    Nat.land P (2 ^ w - 1) = coefAt T s := by
  rw [nland, Nat.and_two_pow_sub_one_eq_mod, hP, shiftPack_succ, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (coefAt_le_wtN T s) hW)]

theorem digit_rest (w : ℕ) (T : List (Var × ℕ)) (s P : ℕ) (hP : P = shiftPack w T s) (hW : wtN T < 2 ^ w) :
    Nat.shiftRight P w = shiftPack w T (s + 1) := by
  rw [nshr, Nat.shiftRight_eq_div_pow, hP, shiftPack_succ, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (lt_of_le_of_lt (coefAt_le_wtN T s) hW), Nat.zero_add]

theorem peel_sound (z : Var → ℝ) (hbox : InBox z) (w : ℕ) (Tp Tn : List (Var × ℕ))
    (hW : wtN Tp + wtN Tn < 2 ^ w) :
    ∀ (fuel s P N U L : ℕ) (K : ℕ → ℕ → Bool),
      peel w (2 ^ w - 1) fuel s P N U L K = true → s + fuel = NS →
      P = shiftPack w Tp s → N = shiftPack w Tn s →
      (S15 : ℝ) * (evalT z Tp - evalT z Tn) ≤ (U : ℝ) - L + S15 * (tailE z Tp s - tailE z Tn s) →
      ∃ U' L', K U' L' = true ∧ (S15 : ℝ) * (evalT z Tp - evalT z Tn) ≤ (U' : ℝ) - L' := by
  intro fuel
  induction fuel with
  | zero =>
    intro s P N U L K h _ hP hN hI
    rw [peel_zero, sel_eq] at h
    split_ifs at h with hz
    · obtain ⟨hP0, hN0⟩ := zero_of_test hz
      exact ⟨U, L, h, peel_done z w Tp Tn s P N U L hP hN hP0 hN0 hI⟩
  | succ f ih =>
    intro s P N U L K h hs hP hN hI
    rw [peel_succ, sel_eq] at h
    split_ifs at h with hz
    · obtain ⟨hP0, hN0⟩ := zero_of_test hz
      exact ⟨U, L, h, peel_done z w Tp Tn s P N U L hP hN hP0 hN0 hI⟩
    · have hWp : wtN Tp < 2 ^ w := by omega
      have hWn : wtN Tn < 2 ^ w := by omega
      rw [digit_low w Tp s P hP hWp, digit_low w Tn s N hN hWn] at h
      have hP' := digit_rest w Tp s P hP hWp
      have hN' := digit_rest w Tn s N hN hWn
      have hs' : s < NS := by omega
      have hb := slice_bound z hbox Tp Tn s hs'
      rw [tailE_succ z Tp s, tailE_succ z Tn s] at hI
      unfold peelStep at h
      rw [sel_eq] at h
      split_ifs at h with hle
      · have hle' : coefAt Tn s ≤ coefAt Tp s := Nat.le_of_ble_eq_true hle
        rw [if_pos hle'] at hb
        refine ih (Nat.add s 1) _ _ _ _ K h (by rw [nadd]; omega) hP' hN' ?_
        simp only [nadd, nmul, nsub]
        push_cast
        linarith
      · have hle' : ¬ coefAt Tn s ≤ coefAt Tp s := fun hh => hle (Nat.ble_eq_true_of_le hh)
        rw [if_neg hle'] at hb
        refine ih (Nat.add s 1) _ _ _ _ K h (by rw [nadd]; omega) hP' hN' ?_
        simp only [nadd, nmul, nsub]
        push_cast
        linarith

/-! ## The test of a leaf -/

theorem farkasWith_sound (rowOf : ℕ → ℕ → ℕ → Option Row) (z : Var → ℝ) (hbox : InBox z)
    (hrows : ∀ k a b r, rowOf k a b = some r → r.holds z) {w n data : ℕ}
    (h : farkasWith rowOf w n data = true) : False := by
  unfold farkasWith at h
  have hA0 : Acc z w 0 0 0 0 0 := ⟨[], [], rfl, rfl, rfl, by simp⟩
  obtain ⟨P, N, RP, RN, W, hK, Tp, Tn, hP, hN, hW, hR⟩ := leafLoop_sound rowOf z hrows w n data 0 0 0 0 0 _ h hA0
  rw [sel_eq] at hK
  split_ifs at hK with hlt
  have hlt' : W < 2 ^ w := Nat.blt_eq.mp hlt
  have hI : (S15 : ℝ) * (evalT z Tp - evalT z Tn) ≤
      ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) + S15 * (tailE z Tp 0 - tailE z Tn 0) := by
    rw [tailE_zero, tailE_zero]
    simp
  obtain ⟨U, L, hF, hUL⟩ := peel_sound z hbox w Tp Tn (by omega) NS 0 P N 0 0 (finalOK RP RN) hK (by omega)
    (by rw [shiftPack_zero]; exact hP) (by rw [shiftPack_zero]; exact hN) hI
  have hF' : U + S15 * RN < L + S15 * RP := Nat.blt_eq.mp hF
  have hF'' : (U : ℝ) + S15 * RN < L + S15 * RP := by exact_mod_cast hF'
  have hS : (0 : ℝ) ≤ (S15 : ℝ) := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hR hS
  linarith

/-- **A branch that passes the test of a leaf has an infeasible linear program.** -/
theorem farkas_sound {br : Branch} {w n data : ℕ} (h : farkas br w n data = true) : ¬ Feasible br := by
  rintro ⟨z, hbox, hrows⟩
  unfold farkas at h
  rw [Branch.force_eq] at h
  exact farkasWith_sound _ z hbox (fun k a b r hr => hrows _ r hr) h

/-! ## The claim for a checked graph -/

theorem refutable_of_partOK {b : Branch} (h : PartOK b) : Refutable b :=
  RefutableBy.mono (fun _ hb => by
    obtain ⟨w, n, data, hf⟩ := hb
    exact farkas_sound hf) h

/-- **A checked graph is refuted**: its branch without data has a tree of branches every leaf of which is
contradictory or has an infeasible linear program. -/
theorem refutable_of_checked {g : List (List ℕ)} (h : Checked g) : Refutable (init g) :=
  refutable_of_partOK h

/-- **How the claim is used** (the proof of Theorem `main-estimate` in Section 9 of the text). Let `R` be a
property of branches such that a branch with `R` is not contradictory and keeps `R` with the deductions, has a
feasible linear program, and passes `R` to one of the branches of every split that applies. Then no refuted
branch has `R`. -/
theorem Refutable.not_realized {R : Branch → Prop}
    (hprop : ∀ br, R br → ∃ b, propagate br = some b ∧ R b)
    (hfeas : ∀ b, R b → Feasible b)
    (hsplit : ∀ b r kids, R b → applySplit b r = some kids → ∃ k, k ∈ kids ∧ R k)
    {br : Branch} (h : Refutable br) : ¬ R br := by
  unfold Refutable at h
  induction h with
  | empty h =>
    intro hr
    obtain ⟨b, hb, _⟩ := hprop _ hr
    rw [h] at hb
    exact absurd hb (by simp)
  | leaf h hp =>
    intro hr
    obtain ⟨b', hb, hr'⟩ := hprop _ hr
    rw [h] at hb
    have e := Option.some.inj hb
    subst e
    exact hp (hfeas _ hr')
  | split r h hs _ ih =>
    intro hr
    obtain ⟨b', hb, hr'⟩ := hprop _ hr
    rw [h] at hb
    have e := Option.some.inj hb
    subst e
    obtain ⟨k, hk1, hk2⟩ := hsplit _ r _ hr' hs
    exact ih k hk1 hk2

end

end Kepler.LP
