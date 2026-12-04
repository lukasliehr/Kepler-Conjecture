import Kepler.Nonlinear.Expr
import Kepler.Nonlinear.ExtSound

/-!
# (C1) Nonlinear inequalities: a program computes the body of its entry

The checker proves an inequality for the value `progVal` of a program: a list of instructions with shared
registers, in which constants are folded (`x - c` is `x + (-c)`, `x / c` is `(1 / c) x`, …). The statement of an
entry is an expression in the functions of the library (`RExpr`). `validate` tests, by evaluation in the kernel,
that a program computes an expression, and `validate_sound` proves `xprogVal … = RExpr.eval …` from the test.

* **Registers.** `build` goes through the program and gives every register a representative: the first
  register with the same instruction on representatives (`Desc`, with `x · x` written as a square). The table
  `tbl` lists the instruction of every representative.
* **Expressions.** `svF` evaluates an expression to a symbolic value `SV`: a rational number, a closed
  expression of the constants of the checker (`CExpr`), or a register. A sum, product, … of symbolic values is
  the rational number, the closed expression, or the register that the table has for this instruction
  (`sAdd`, `sMul`, …). These rules are those by which `certgen/ineqgen.py` writes the programs. A call of a
  function of the library evaluates the expression of the function at the symbolic values of the arguments.
* The test accepts if the value of the body is the representative of the last register.

A wrong rule here cannot make a false statement provable: `validate_sound` is a theorem about the test as it is
defined.
-/

namespace Kepler.Nonlinear

open CAP.TaylorModel

deriving instance DecidableEq for CExpr

/-! ## Instructions on registers -/

/-- An instruction with the registers of its arguments (numbers of registers, not distances). -/
inductive Desc where
  | cst (k : Nat)
  | addK (k a : Nat)
  | mulK (k a : Nat)
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  | div (a b : Nat)
  | neg (a : Nat)
  | sq (a : Nat)
  | inv (a : Nat)
  | sqrt (a : Nat)
  | atan (a : Nat)
  | sin (a : Nat)
  | cos (a : Nat)
  | matan (a : Nat)
  deriving DecidableEq

/-- The real value of an instruction, for the values `κ` of the constants and `ρ` of the registers. -/
noncomputable def Desc.val (κ ρ : ℕ → ℝ) : Desc → ℝ
  | .cst k => κ k
  | .addK k a => ρ a + κ k
  | .mulK k a => κ k * ρ a
  | .add a b => ρ a + ρ b
  | .sub a b => ρ a - ρ b
  | .mul a b => ρ a * ρ b
  | .div a b => ρ a / ρ b
  | .neg a => -ρ a
  | .sq a => ρ a * ρ a
  | .inv a => (ρ a)⁻¹
  | .sqrt a => Real.sqrt (ρ a)
  | .atan a => Real.arctan (ρ a)
  | .sin a => Real.sin (ρ a)
  | .cos a => Real.cos (ρ a)
  | .matan a => Kepler.Nonlinear.matan (ρ a)

/-- The registers of the arguments are below `n`. -/
def Desc.lt (n : Nat) : Desc → Prop
  | .cst _ => True
  | .addK _ a => a < n
  | .mulK _ a => a < n
  | .add a b => a < n ∧ b < n
  | .sub a b => a < n ∧ b < n
  | .mul a b => a < n ∧ b < n
  | .div a b => a < n ∧ b < n
  | .neg a => a < n
  | .sq a => a < n
  | .inv a => a < n
  | .sqrt a => a < n
  | .atan a => a < n
  | .sin a => a < n
  | .cos a => a < n
  | .matan a => a < n

theorem Desc.lt_mono {n m : ℕ} (hnm : n ≤ m) : ∀ d : Desc, d.lt n → d.lt m
  | .cst _, _ => trivial
  | .addK _ _, h => Nat.lt_of_lt_of_le h hnm
  | .mulK _ _, h => Nat.lt_of_lt_of_le h hnm
  | .add _ _, h => ⟨Nat.lt_of_lt_of_le h.1 hnm, Nat.lt_of_lt_of_le h.2 hnm⟩
  | .sub _ _, h => ⟨Nat.lt_of_lt_of_le h.1 hnm, Nat.lt_of_lt_of_le h.2 hnm⟩
  | .mul _ _, h => ⟨Nat.lt_of_lt_of_le h.1 hnm, Nat.lt_of_lt_of_le h.2 hnm⟩
  | .div _ _, h => ⟨Nat.lt_of_lt_of_le h.1 hnm, Nat.lt_of_lt_of_le h.2 hnm⟩
  | .neg _, h => Nat.lt_of_lt_of_le h hnm
  | .sq _, h => Nat.lt_of_lt_of_le h hnm
  | .inv _, h => Nat.lt_of_lt_of_le h hnm
  | .sqrt _, h => Nat.lt_of_lt_of_le h hnm
  | .atan _, h => Nat.lt_of_lt_of_le h hnm
  | .sin _, h => Nat.lt_of_lt_of_le h hnm
  | .cos _, h => Nat.lt_of_lt_of_le h hnm
  | .matan _, h => Nat.lt_of_lt_of_le h hnm

/-- The value of an instruction depends only on the registers of its arguments. -/
theorem Desc.val_congr {κ ρ ρ' : ℕ → ℝ} {n : ℕ} (h : ∀ r < n, ρ r = ρ' r) :
    ∀ d : Desc, d.lt n → d.val κ ρ = d.val κ ρ'
  | .cst _, _ => rfl
  | .addK k a, ha => by show ρ a + κ k = ρ' a + κ k; rw [h a ha]
  | .mulK k a, ha => by show κ k * ρ a = κ k * ρ' a; rw [h a ha]
  | .add a b, hab => by show ρ a + ρ b = ρ' a + ρ' b; rw [h a hab.1, h b hab.2]
  | .sub a b, hab => by show ρ a - ρ b = ρ' a - ρ' b; rw [h a hab.1, h b hab.2]
  | .mul a b, hab => by show ρ a * ρ b = ρ' a * ρ' b; rw [h a hab.1, h b hab.2]
  | .div a b, hab => by show ρ a / ρ b = ρ' a / ρ' b; rw [h a hab.1, h b hab.2]
  | .neg a, ha => by show -ρ a = -ρ' a; rw [h a ha]
  | .sq a, ha => by show ρ a * ρ a = ρ' a * ρ' a; rw [h a ha]
  | .inv a, ha => by show (ρ a)⁻¹ = (ρ' a)⁻¹; rw [h a ha]
  | .sqrt a, ha => by show Real.sqrt (ρ a) = Real.sqrt (ρ' a); rw [h a ha]
  | .atan a, ha => by show Real.arctan (ρ a) = Real.arctan (ρ' a); rw [h a ha]
  | .sin a, ha => by show Real.sin (ρ a) = Real.sin (ρ' a); rw [h a ha]
  | .cos a, ha => by show Real.cos (ρ a) = Real.cos (ρ' a); rw [h a ha]
  | .matan a, ha => by show Kepler.Nonlinear.matan (ρ a) = Kepler.Nonlinear.matan (ρ' a); rw [h a ha]

/-- The product of a register with itself is written as its square. -/
def Desc.norm : Desc → Desc
  | .mul a b => if a = b then .sq a else .mul a b
  | d => d

theorem Desc.norm_val (κ ρ : ℕ → ℝ) (d : Desc) : d.norm.val κ ρ = d.val κ ρ := by
  cases d with
  | mul a b =>
    show (if a = b then Desc.sq a else Desc.mul a b).val κ ρ = _
    split_ifs with h
    · subst h; rfl
    · rfl
  | _ => rfl

theorem Desc.norm_lt {n : ℕ} (d : Desc) (h : d.lt n) : d.norm.lt n := by
  cases d with
  | mul a b =>
    show (if a = b then Desc.sq a else Desc.mul a b).lt n
    split_ifs with hab
    · exact h.1
    · exact h
  | _ => exact h

/-! ## The table of the representatives -/

/-- A number of 64 bits for a natural number. Nothing is proved about it: it only orders the table. -/
def mix (x : Nat) : Nat := Nat.land (Nat.mul (Nat.add x 1) 11400714819323198485) 18446744073709551615

/-- A number for an instruction, by which the table is ordered. -/
def Desc.code : Desc → Nat
  | .cst k => mix (Nat.mul 16 k)
  | .addK k a => mix (Nat.add 1 (Nat.mul 16 (Nat.add k (Nat.mul 4096 a))))
  | .mulK k a => mix (Nat.add 2 (Nat.mul 16 (Nat.add k (Nat.mul 4096 a))))
  | .add a b => mix (Nat.add 3 (Nat.mul 16 (Nat.add a (Nat.mul 4096 b))))
  | .sub a b => mix (Nat.add 4 (Nat.mul 16 (Nat.add a (Nat.mul 4096 b))))
  | .mul a b => mix (Nat.add 5 (Nat.mul 16 (Nat.add a (Nat.mul 4096 b))))
  | .div a b => mix (Nat.add 6 (Nat.mul 16 (Nat.add a (Nat.mul 4096 b))))
  | .neg a => mix (Nat.add 7 (Nat.mul 16 a))
  | .sq a => mix (Nat.add 8 (Nat.mul 16 a))
  | .inv a => mix (Nat.add 9 (Nat.mul 16 a))
  | .sqrt a => mix (Nat.add 10 (Nat.mul 16 a))
  | .atan a => mix (Nat.add 11 (Nat.mul 16 a))
  | .sin a => mix (Nat.add 12 (Nat.mul 16 a))
  | .cos a => mix (Nat.add 13 (Nat.mul 16 a))
  | .matan a => mix (Nat.add 14 (Nat.mul 16 a))

/-- The table: a search tree of instructions with their registers, ordered by the numbers `c`. -/
inductive DT where
  | nil
  | node (l : DT) (c : Nat) (d : Desc) (r : Nat) (rt : DT)

/-- The register of the instruction `d` with the number `c` in the table. -/
def DT.find (c : Nat) (d : Desc) : DT → Option Nat
  | .nil => none
  | .node l c' d' r rt =>
    if Nat.blt c c' then l.find c d
    else if Nat.beq c c' && decide (d' = d) then some r
    else rt.find c d

/-- The table with one more instruction. -/
def DT.ins (c : Nat) (d : Desc) (r : Nat) : DT → DT
  | .nil => .node .nil c d r .nil
  | .node l c' d' r' rt =>
    if Nat.blt c c' then .node (l.ins c d r) c' d' r' rt else .node l c' d' r' (rt.ins c d r)

/-- The instruction `d` with the register `r` is in the table. -/
def DT.Mem (d : Desc) (r : Nat) : DT → Prop
  | .nil => False
  | .node l _ d' r' rt => l.Mem d r ∨ (d' = d ∧ r' = r) ∨ rt.Mem d r

theorem DT.find_mem {c : Nat} {d : Desc} {r : Nat} : ∀ {t : DT}, t.find c d = some r → t.Mem d r
  | .nil, h => by simp [DT.find] at h
  | .node l c' d' r' rt, h => by
    unfold DT.find at h
    split_ifs at h with h1 h2
    · exact Or.inl (DT.find_mem h)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have e : r' = r := by simpa using h
      exact Or.inr (Or.inl ⟨h2.2, e⟩)
    · exact Or.inr (Or.inr (DT.find_mem h))

theorem DT.ins_mem {c : Nat} {d : Desc} {r : Nat} {d' : Desc} {r' : Nat} :
    ∀ {t : DT}, (t.ins c d r).Mem d' r' → t.Mem d' r' ∨ (d = d' ∧ r = r')
  | .nil, h => by
    have h' : DT.Mem d' r' .nil ∨ (d = d' ∧ r = r') ∨ DT.Mem d' r' .nil := h
    rcases h' with h0 | h0 | h0
    · exact Or.inl h0
    · exact Or.inr h0
    · exact Or.inl h0
  | .node l c1 d1 r1 rt, h => by
    unfold DT.ins at h
    split_ifs at h with h1
    · have h' : (l.ins c d r).Mem d' r' ∨ (d1 = d' ∧ r1 = r') ∨ rt.Mem d' r' := h
      rcases h' with h0 | h0 | h0
      · rcases DT.ins_mem h0 with h2 | h2
        · exact Or.inl (Or.inl h2)
        · exact Or.inr h2
      · exact Or.inl (Or.inr (Or.inl h0))
      · exact Or.inl (Or.inr (Or.inr h0))
    · have h' : l.Mem d' r' ∨ (d1 = d' ∧ r1 = r') ∨ (rt.ins c d r).Mem d' r' := h
      rcases h' with h0 | h0 | h0
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr (Or.inl h0))
      · rcases DT.ins_mem h0 with h2 | h2
        · exact Or.inl (Or.inr (Or.inr h2))
        · exact Or.inr h2

/-- The value of the register `r` for the list of the values of the registers, newest first. -/
noncomputable def regOf (env : List ℝ) (r : Nat) : ℝ := env.getD (env.length - 1 - r) 0

theorem regOf_cons_lt (v : ℝ) (env : List ℝ) {r : ℕ} (h : r < env.length) :
    regOf (v :: env) r = regOf env r := by
  unfold regOf
  have e : (v :: env).length - 1 - r = (env.length - 1 - r) + 1 := by
    simp only [List.length_cons]
    omega
  rw [e, List.getD_cons_succ]

theorem regOf_cons_self (v : ℝ) (env : List ℝ) : regOf (v :: env) env.length = v := by
  unfold regOf
  have e : (v :: env).length - 1 - env.length = 0 := by
    simp only [List.length_cons]
    omega
  rw [e, List.getD_cons_zero]

/-- The instruction of the checker with the representatives `reps` of the registers (newest first). -/
def Instr.cdesc (reps : List Nat) : Instr → Option Desc
  | .cst _ _ _ k => some (.cst k)
  | .addK _ _ _ k a => reps[a]?.map (Desc.addK k)
  | .mulK _ _ _ k a => reps[a]?.map (Desc.mulK k)
  | .add a b => reps[a]?.bind fun x => reps[b]?.map (Desc.add x)
  | .sub a b => reps[a]?.bind fun x => reps[b]?.map (Desc.sub x)
  | .mul a b => reps[a]?.bind fun x => reps[b]?.map (Desc.mul x)
  | .div a b => reps[a]?.bind fun x => reps[b]?.map (Desc.div x)
  | .neg a => reps[a]?.map Desc.neg
  | .sq a => reps[a]?.map Desc.sq
  | .inv a => reps[a]?.map Desc.inv
  | .sqrt a => reps[a]?.map Desc.sqrt
  | .atan a => reps[a]?.map Desc.atan

/-- The extended instruction with the representatives of the registers. -/
def XInstr.cdesc (reps : List Nat) : XInstr → Option Desc
  | .base i => i.cdesc reps
  | .sin a => reps[a]?.map Desc.sin
  | .cos a => reps[a]?.map Desc.cos
  | .matan a => reps[a]?.map Desc.matan

/-- The state of `build` describes the registers `env`: every representative has the value of its register,
and every instruction of the table has the value of its register. -/
structure StOK (κ : ℕ → ℝ) (env : List ℝ) (tbl : DT) (reps : List Nat) : Prop where
  len : reps.length = env.length
  rep : ∀ d r, reps[d]? = some r → r < env.length ∧ regOf env r = env.getD d 0
  tbl : ∀ e r, tbl.Mem e r → r < env.length ∧ e.lt env.length ∧ regOf env r = e.val κ (regOf env)

theorem cdesc_un {κ : ℕ → ℝ} {env : List ℝ} {tbl : DT} {reps : List Nat}
    (h : StOK κ env tbl reps) {f : Nat → Desc} {a : ℕ} {d : Desc} (hd : reps[a]?.map f = some d) :
    ∃ x, d = f x ∧ x < env.length ∧ regOf env x = env.getD a 0 := by
  cases hx : reps[a]? with
  | none => rw [hx] at hd; simp at hd
  | some x =>
    rw [hx] at hd
    have e : f x = d := by simpa using hd
    exact ⟨x, e.symm, h.rep a x hx⟩

theorem cdesc_bin {κ : ℕ → ℝ} {env : List ℝ} {tbl : DT} {reps : List Nat}
    (h : StOK κ env tbl reps) {f : Nat → Nat → Desc} {a b : ℕ} {d : Desc}
    (hd : (reps[a]?.bind fun x => reps[b]?.map (f x)) = some d) :
    ∃ x y, d = f x y ∧ (x < env.length ∧ regOf env x = env.getD a 0) ∧
      (y < env.length ∧ regOf env y = env.getD b 0) := by
  cases hx : reps[a]? with
  | none => rw [hx] at hd; simp at hd
  | some x =>
    rw [hx] at hd
    have hd' : reps[b]?.map (f x) = some d := by simpa using hd
    cases hy : reps[b]? with
    | none => rw [hy] at hd'; simp at hd'
    | some y =>
      rw [hy] at hd'
      have e : f x y = d := by simpa using hd'
      exact ⟨x, y, e.symm, h.rep a x hx, h.rep b y hy⟩

/-- The instruction on representatives has the value of the instruction of the checker. -/
theorem Instr.cdesc_val {κ : ℕ → ℝ} {env : List ℝ} {tbl : DT} {reps : List Nat}
    (h : StOK κ env tbl reps) : ∀ (i : Instr) (d : Desc), i.cdesc reps = some d →
      d.lt env.length ∧ d.val κ (regOf env) = i.val κ env
  | .cst _ _ _ k, d, hd => by
    have e : Desc.cst k = d := by simpa [Instr.cdesc] using hd
    rw [← e]
    exact ⟨trivial, rfl⟩
  | .addK _ _ _ k a, d, hd => by
    obtain ⟨x, rfl, hx1, hx2⟩ := cdesc_un h (f := Desc.addK k) hd
    exact ⟨hx1, by show regOf env x + κ k = env.getD a 0 + κ k; rw [hx2]⟩
  | .mulK _ _ _ k a, d, hd => by
    obtain ⟨x, rfl, hx1, hx2⟩ := cdesc_un h (f := Desc.mulK k) hd
    exact ⟨hx1, by show κ k * regOf env x = κ k * env.getD a 0; rw [hx2]⟩
  | .add a b, d, hd => by
    obtain ⟨x, y, rfl, hx, hy⟩ := cdesc_bin h (f := Desc.add) hd
    exact ⟨⟨hx.1, hy.1⟩, by show regOf env x + regOf env y = env.getD a 0 + env.getD b 0; rw [hx.2, hy.2]⟩
  | .sub a b, d, hd => by
    obtain ⟨x, y, rfl, hx, hy⟩ := cdesc_bin h (f := Desc.sub) hd
    exact ⟨⟨hx.1, hy.1⟩, by show regOf env x - regOf env y = env.getD a 0 - env.getD b 0; rw [hx.2, hy.2]⟩
  | .mul a b, d, hd => by
    obtain ⟨x, y, rfl, hx, hy⟩ := cdesc_bin h (f := Desc.mul) hd
    exact ⟨⟨hx.1, hy.1⟩, by show regOf env x * regOf env y = env.getD a 0 * env.getD b 0; rw [hx.2, hy.2]⟩
  | .div a b, d, hd => by
    obtain ⟨x, y, rfl, hx, hy⟩ := cdesc_bin h (f := Desc.div) hd
    exact ⟨⟨hx.1, hy.1⟩, by show regOf env x / regOf env y = env.getD a 0 / env.getD b 0; rw [hx.2, hy.2]⟩
  | .neg a, d, hd => by
    obtain ⟨x, rfl, hx1, hx2⟩ := cdesc_un h (f := Desc.neg) hd
    exact ⟨hx1, by show -regOf env x = -env.getD a 0; rw [hx2]⟩
  | .sq a, d, hd => by
    obtain ⟨x, rfl, hx1, hx2⟩ := cdesc_un h (f := Desc.sq) hd
    exact ⟨hx1, by show regOf env x * regOf env x = env.getD a 0 * env.getD a 0; rw [hx2]⟩
  | .inv a, d, hd => by
    obtain ⟨x, rfl, hx1, hx2⟩ := cdesc_un h (f := Desc.inv) hd
    exact ⟨hx1, by show (regOf env x)⁻¹ = (env.getD a 0)⁻¹; rw [hx2]⟩
  | .sqrt a, d, hd => by
    obtain ⟨x, rfl, hx1, hx2⟩ := cdesc_un h (f := Desc.sqrt) hd
    exact ⟨hx1, by show Real.sqrt (regOf env x) = Real.sqrt (env.getD a 0); rw [hx2]⟩
  | .atan a, d, hd => by
    obtain ⟨x, rfl, hx1, hx2⟩ := cdesc_un h (f := Desc.atan) hd
    exact ⟨hx1, by show Real.arctan (regOf env x) = Real.arctan (env.getD a 0); rw [hx2]⟩

theorem XInstr.cdesc_val {κ : ℕ → ℝ} {env : List ℝ} {tbl : DT} {reps : List Nat}
    (h : StOK κ env tbl reps) : ∀ (i : XInstr) (d : Desc), i.cdesc reps = some d →
      d.lt env.length ∧ d.val κ (regOf env) = i.val κ env
  | .base i, d, hd => Instr.cdesc_val h i d hd
  | .sin a, d, hd => by
    obtain ⟨x, rfl, hx1, hx2⟩ := cdesc_un h (f := Desc.sin) hd
    exact ⟨hx1, by show Real.sin (regOf env x) = Real.sin (env.getD a 0); rw [hx2]⟩
  | .cos a, d, hd => by
    obtain ⟨x, rfl, hx1, hx2⟩ := cdesc_un h (f := Desc.cos) hd
    exact ⟨hx1, by show Real.cos (regOf env x) = Real.cos (env.getD a 0); rw [hx2]⟩
  | .matan a, d, hd => by
    obtain ⟨x, rfl, hx1, hx2⟩ := cdesc_un h (f := Desc.matan) hd
    exact ⟨hx1, by
      show Kepler.Nonlinear.matan (regOf env x) = Kepler.Nonlinear.matan (env.getD a 0)
      rw [hx2]⟩

/-- One instruction: its register gets the representative of the table, or becomes a new representative.
The state is the table, the representatives (newest first) and the number of registers. -/
def bstep (st : DT × List Nat × Nat) (i : XInstr) : Option (DT × List Nat × Nat) :=
  match i.cdesc st.2.1 with
  | none => none
  | some d =>
    frc d.norm.code fun c => frc (Nat.add st.2.2 1) fun n' =>
      match st.1.find c d.norm with
      | some r => some (st.1, r :: st.2.1, n')
      | none => some (st.1.ins c d.norm st.2.2, st.2.2 :: st.2.1, n')

/-- The table and the representatives of a program. -/
def build : List XInstr → DT × List Nat × Nat → Option (DT × List Nat × Nat)
  | [], st => some st
  | i :: is, st =>
    match bstep st i with
    | none => none
    | some st' => build is st'

theorem StOK.push {κ : ℕ → ℝ} {env : List ℝ} {tbl : DT} {reps : List Nat}
    (h : StOK κ env tbl reps) (v : ℝ) {r : ℕ} (hr : r < env.length + 1) (hv : regOf (v :: env) r = v) :
    StOK κ (v :: env) tbl (r :: reps) where
  len := by simp [h.len]
  rep := by
    intro d r' hd
    cases d with
    | zero =>
      have e : r = r' := by simpa using hd
      rw [← e]
      exact ⟨by simpa using hr, by rw [hv]; rfl⟩
    | succ m =>
      have hm : reps[m]? = some r' := by simpa using hd
      obtain ⟨h1, h2⟩ := h.rep m r' hm
      exact ⟨by simp only [List.length_cons]; omega, by rw [regOf_cons_lt v env h1, h2]; rfl⟩
  tbl := by
    intro e r' he
    obtain ⟨h1, h2, h3⟩ := h.tbl e r' he
    refine ⟨by simp only [List.length_cons]; omega, Desc.lt_mono (by simp) e h2, ?_⟩
    rw [regOf_cons_lt v env h1, h3]
    exact Desc.val_congr (fun r hr => (regOf_cons_lt v env hr).symm) e h2

theorem bstep_sound {κ : ℕ → ℝ} {env : List ℝ} {tbl : DT} {reps : List Nat} {n : ℕ}
    (h : StOK κ env tbl reps) (hn : n = env.length) {i : XInstr} {st' : DT × List Nat × Nat}
    (hs : bstep (tbl, reps, n) i = some st') :
    StOK κ (i.val κ env :: env) st'.1 st'.2.1 ∧ st'.2.2 = (i.val κ env :: env).length := by
  unfold bstep at hs
  cases hc : i.cdesc reps with
  | none =>
    have hc' : i.cdesc (tbl, reps, n).2.1 = none := hc
    rw [hc'] at hs
    simp at hs
  | some d =>
    have hc' : i.cdesc (tbl, reps, n).2.1 = some d := hc
    rw [hc'] at hs
    simp only [frc_eq] at hs
    obtain ⟨hlt, hval⟩ := XInstr.cdesc_val h i d hc
    cases ht : tbl.find d.norm.code d.norm with
    | some r =>
      rw [ht] at hs
      have e : (tbl, r :: reps, Nat.add n 1) = st' := by simpa using hs
      rw [← e]
      obtain ⟨h1, _, h3⟩ := h.tbl _ _ (DT.find_mem ht)
      refine ⟨h.push (i.val κ env) (by omega) ?_, by simp [hn]⟩
      rw [regOf_cons_lt _ env h1, h3, Desc.norm_val, hval]
    | none =>
      rw [ht] at hs
      have e : (tbl.ins d.norm.code d.norm n, n :: reps, Nat.add n 1) = st' := by simpa using hs
      rw [← e, hn]
      have hp := h.push (i.val κ env) (r := env.length) (by omega) (regOf_cons_self _ env)
      refine ⟨⟨hp.len, hp.rep, ?_⟩, by simp⟩
      intro e' r' he
      rcases DT.ins_mem he with h0 | h0
      · exact hp.tbl e' r' h0
      · rw [← h0.1, ← h0.2]
        refine ⟨by simp, Desc.lt_mono (by simp) _ (Desc.norm_lt d hlt), ?_⟩
        rw [regOf_cons_self, Desc.norm_val, ← hval]
        exact Desc.val_congr (fun r hr => (regOf_cons_lt _ env hr).symm) d hlt

/-- **The table of a program.** After `build` the state describes the registers of the program, the newest of
which has the value of the program, and the registers of the start keep their values. -/
theorem build_sound {κ : ℕ → ℝ} : ∀ (prog : List XInstr) {env : List ℝ} {tbl : DT}
    {reps : List Nat} {n : ℕ} {st' : DT × List Nat × Nat}, StOK κ env tbl reps → n = env.length →
    build prog (tbl, reps, n) = some st' →
    ∃ envF, StOK κ envF st'.1 st'.2.1 ∧ xprogVal κ prog env = envF.getD 0 0 ∧ env.length ≤ envF.length ∧
      ∀ r < env.length, regOf envF r = regOf env r
  | [], env, tbl, reps, n, st', h, _, hb => by
    have e : (tbl, reps, n) = st' := by simpa [build] using hb
    rw [← e]
    exact ⟨env, h, rfl, le_refl _, fun _ _ => rfl⟩
  | i :: is, env, tbl, reps, n, st', h, hn, hb => by
    unfold build at hb
    cases hs : bstep (tbl, reps, n) i with
    | none => rw [hs] at hb; simp at hb
    | some st1 =>
      rw [hs] at hb
      obtain ⟨h1, hn1⟩ := bstep_sound h hn hs
      obtain ⟨envF, hF, hval, hlen, hreg⟩ :=
        build_sound is (tbl := st1.1) (reps := st1.2.1) (n := st1.2.2) h1 hn1 hb
      refine ⟨envF, hF, hval, ?_, ?_⟩
      · have : (i.val κ env :: env).length = env.length + 1 := by simp
        omega
      · intro r hr
        rw [hreg r (by simp only [List.length_cons]; omega), regOf_cons_lt _ env hr]

/-! ## Symbolic values -/

/-- A symbolic value: a rational number, a closed expression that is not a rational number, or a register. -/
inductive SV where
  | c (q : ℚ)
  | k (e : CExpr)
  | r (i : Nat)

/-- The real value of a symbolic value. -/
noncomputable def SV.den (η ρ : ℕ → ℝ) : SV → ℝ
  | .c q => (q : ℝ)
  | .k e => e.val η
  | .r i => ρ i

/-- The closed expression of a rational number: sign, numerator and denominator in lowest terms. -/
def ratCE (q : ℚ) : CExpr := .rat (decide (q.num < 0)) q.num.natAbs q.den

theorem ratCE_val (η : ℕ → ℝ) (q : ℚ) : (ratCE q).val η = (q : ℝ) := by
  show qval (decide (q.num < 0), q.num.natAbs, q.den) = _
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  rw [hq]
  by_cases h : q.num < 0
  · have h1 : ((q.num.natAbs : ℕ) : ℤ) = -q.num := by
      have h2 := Int.natAbs_of_nonneg (show 0 ≤ -q.num by omega)
      rw [Int.natAbs_neg] at h2
      exact h2
    have habs : ((q.num.natAbs : ℕ) : ℝ) = -(q.num : ℝ) := by
      have h3 := congrArg (fun z : ℤ => (z : ℝ)) h1
      simp only [Int.cast_natCast, Int.cast_neg] at h3
      exact h3
    have e : qval (decide (q.num < 0), q.num.natAbs, q.den) =
        -(((q.num.natAbs : ℕ) : ℝ) / (q.den : ℝ)) := by
      unfold qval
      rw [if_pos (by simpa using h)]
    rw [e, habs]
    ring
  · have h1 : ((q.num.natAbs : ℕ) : ℤ) = q.num := Int.natAbs_of_nonneg (not_lt.mp h)
    have habs : ((q.num.natAbs : ℕ) : ℝ) = (q.num : ℝ) := by
      have h3 := congrArg (fun z : ℤ => (z : ℝ)) h1
      simp only [Int.cast_natCast] at h3
      exact h3
    have e : qval (decide (q.num < 0), q.num.natAbs, q.den) =
        ((q.num.natAbs : ℕ) : ℝ) / (q.den : ℝ) := by
      unfold qval
      rw [if_neg (by simpa using h)]
    rw [e, habs]

/-- The rational number `± n / d`. -/
def mkQ (ng : Bool) (n d : Nat) : ℚ := if ng then -((n : ℚ) / (d : ℚ)) else (n : ℚ) / (d : ℚ)

theorem mkQ_cast (ng : Bool) (n d : ℕ) : ((mkQ ng n d : ℚ) : ℝ) = qval (ng, n, d) := by
  unfold mkQ qval
  cases ng <;> simp

/-- The closed expression of the number `hminus`: a named number with its ball at the scale `2^-64`. -/
def hminusAtom : CExpr := .atom false 22721858585959856124 6 0

/-- The number of a closed expression in the list of the constants of an entry. -/
def cidx : List (CExpr × Bool × Nat × Nat) → CExpr → Nat → Option Nat
  | [], _, _ => none
  | c :: t, e, i => if c.1 = e then some i else cidx t e (i + 1)

theorem cidx_get : ∀ {t : List (CExpr × Bool × Nat × Nat)} {e : CExpr} {i k : Nat}, cidx t e i = some k →
    ∃ c, t[k - i]? = some c ∧ c.1 = e ∧ i ≤ k
  | [], _, _, _, h => by simp [cidx] at h
  | c :: t, e, i, k, h => by
    unfold cidx at h
    split_ifs at h with hc
    · have hik : i = k := by simpa using h
      subst hik
      exact ⟨c, by simp, hc, le_refl _⟩
    · obtain ⟨c', h1, h2, h3⟩ := cidx_get h
      refine ⟨c', ?_, h2, by omega⟩
      have e1 : k - i = (k - (i + 1)) + 1 := by omega
      rw [e1]
      simpa using h1

theorem cidx_val {consts : List (CExpr × Bool × Nat × Nat)} {e : CExpr} {k : ℕ} (η : ℕ → ℝ)
    (h : cidx consts e 0 = some k) : constVal consts η k = e.val η := by
  obtain ⟨c, h1, h2, _⟩ := cidx_get h
  rw [Nat.sub_zero] at h1
  unfold constVal
  rw [h1, ← h2]

/-- The constants of an entry and the table of a program. -/
structure VCtx where
  consts : List (CExpr × Bool × Nat × Nat)
  tbl : DT

/-- The register of an instruction. -/
def VCtx.reg (V : VCtx) (d : Desc) : Option SV :=
  frc d.norm.code fun c => (V.tbl.find c d.norm).map SV.r

/-- The register of an instruction with the constant `e`. -/
def VCtx.kreg (V : VCtx) (e : CExpr) (f : Nat → Desc) : Option SV :=
  match cidx V.consts e 0 with
  | none => none
  | some k => V.reg (f k)

/-- The table and the constants have the real values `ρ` and `κ`. -/
structure VCtx.Sound (V : VCtx) (η κ ρ : ℕ → ℝ) : Prop where
  tbl : ∀ d r, V.tbl.Mem d r → ρ r = d.val κ ρ
  cst : ∀ e k, cidx V.consts e 0 = some k → κ k = e.val η

section ops

variable {V : VCtx} {η κ ρ : ℕ → ℝ}

theorem VCtx.reg_den (hV : V.Sound η κ ρ) {d : Desc} {s : SV} (h : V.reg d = some s) :
    s.den η ρ = d.val κ ρ := by
  unfold VCtx.reg at h
  rw [frc_eq] at h
  cases ht : V.tbl.find d.norm.code d.norm with
  | none => rw [ht] at h; simp at h
  | some r =>
    rw [ht] at h
    have e : SV.r r = s := by simpa using h
    rw [← e]
    show ρ r = _
    rw [hV.tbl _ _ (DT.find_mem ht), Desc.norm_val]

theorem VCtx.kreg_den (hV : V.Sound η κ ρ) {e : CExpr} {f : Nat → Desc} {s : SV}
    (h : V.kreg e f = some s) : ∃ k, κ k = e.val η ∧ s.den η ρ = (f k).val κ ρ := by
  unfold VCtx.kreg at h
  cases hc : cidx V.consts e 0 with
  | none => rw [hc] at h; simp at h
  | some k =>
    rw [hc] at h
    exact ⟨k, hV.cst e k hc, VCtx.reg_den hV h⟩

/-! ### Sums -/

/-- The sum of two symbolic values. -/
def sAdd (V : VCtx) : SV → SV → Option SV
  | .c p, .c q => some (.c (p + q))
  | .c p, .k e => if p = 0 then some (.k e) else some (.k (.add (ratCE p) e))
  | .c p, .r y => if p = 0 then some (.r y) else V.kreg (ratCE p) fun k => .addK k y
  | .k e, .c q => if q = 0 then some (.k e) else some (.k (.add e (ratCE q)))
  | .k e, .k e' => some (.k (.add e e'))
  | .k e, .r y => V.kreg e fun k => .addK k y
  | .r x, .c q => if q = 0 then some (.r x) else V.kreg (ratCE q) fun k => .addK k x
  | .r x, .k e => V.kreg e fun k => .addK k x
  | .r x, .r y => V.reg (.add x y)

theorem sAdd_den (hV : V.Sound η κ ρ) : ∀ {a b s : SV}, sAdd V a b = some s →
    s.den η ρ = a.den η ρ + b.den η ρ
  | .c p, .c q, s, h => by
    have e : SV.c (p + q) = s := by simpa [sAdd] using h
    rw [← e]
    show ((p + q : ℚ) : ℝ) = (p : ℝ) + (q : ℝ)
    push_cast
    rfl
  | .c p, .k e, s, h => by
    by_cases hp : p = 0
    · have e1 : SV.k e = s := by simpa [sAdd, hp] using h
      rw [← e1, hp]
      show e.val η = ((0 : ℚ) : ℝ) + e.val η
      simp
    · have e1 : SV.k (.add (ratCE p) e) = s := by simpa [sAdd, hp] using h
      rw [← e1]
      show (ratCE p).val η + e.val η = (p : ℝ) + e.val η
      rw [ratCE_val]
  | .c p, .r y, s, h => by
    by_cases hp : p = 0
    · have e1 : SV.r y = s := by simpa [sAdd, hp] using h
      rw [← e1, hp]
      show ρ y = ((0 : ℚ) : ℝ) + ρ y
      simp
    · have h' : V.kreg (ratCE p) (fun k => Desc.addK k y) = some s := by simpa [sAdd, hp] using h
      obtain ⟨k, hk, hs⟩ := VCtx.kreg_den hV h'
      rw [hs]
      show ρ y + κ k = (p : ℝ) + ρ y
      rw [hk, ratCE_val]
      ring
  | .k e, .c q, s, h => by
    by_cases hq : q = 0
    · have e1 : SV.k e = s := by simpa [sAdd, hq] using h
      rw [← e1, hq]
      show e.val η = e.val η + ((0 : ℚ) : ℝ)
      simp
    · have e1 : SV.k (.add e (ratCE q)) = s := by simpa [sAdd, hq] using h
      rw [← e1]
      show e.val η + (ratCE q).val η = e.val η + (q : ℝ)
      rw [ratCE_val]
  | .k e, .k e', s, h => by
    have e1 : SV.k (.add e e') = s := by simpa [sAdd] using h
    rw [← e1]
    rfl
  | .k e, .r y, s, h => by
    have h' : V.kreg e (fun k => Desc.addK k y) = some s := by simpa [sAdd] using h
    obtain ⟨k, hk, hs⟩ := VCtx.kreg_den hV h'
    rw [hs]
    show ρ y + κ k = e.val η + ρ y
    rw [hk]
    ring
  | .r x, .c q, s, h => by
    by_cases hq : q = 0
    · have e1 : SV.r x = s := by simpa [sAdd, hq] using h
      rw [← e1, hq]
      show ρ x = ρ x + ((0 : ℚ) : ℝ)
      simp
    · have h' : V.kreg (ratCE q) (fun k => Desc.addK k x) = some s := by simpa [sAdd, hq] using h
      obtain ⟨k, hk, hs⟩ := VCtx.kreg_den hV h'
      rw [hs]
      show ρ x + κ k = ρ x + (q : ℝ)
      rw [hk, ratCE_val]
  | .r x, .k e, s, h => by
    have h' : V.kreg e (fun k => Desc.addK k x) = some s := by simpa [sAdd] using h
    obtain ⟨k, hk, hs⟩ := VCtx.kreg_den hV h'
    rw [hs]
    show ρ x + κ k = ρ x + e.val η
    rw [hk]
  | .r x, .r y, s, h => by
    have h' : V.reg (.add x y) = some s := by simpa [sAdd] using h
    rw [VCtx.reg_den hV h']
    rfl

/-! ### Negatives -/

/-- The negative of a symbolic value. -/
def sNeg (V : VCtx) : SV → Option SV
  | .c p => some (.c (-p))
  | .k e => some (.k (.neg e))
  | .r x => V.reg (.neg x)

theorem sNeg_den (hV : V.Sound η κ ρ) : ∀ {a s : SV}, sNeg V a = some s → s.den η ρ = -a.den η ρ
  | .c p, s, h => by
    have e : SV.c (-p) = s := by simpa [sNeg] using h
    rw [← e]
    show ((-p : ℚ) : ℝ) = -(p : ℝ)
    push_cast
    rfl
  | .k e, s, h => by
    have e1 : SV.k (.neg e) = s := by simpa [sNeg] using h
    rw [← e1]
    rfl
  | .r x, s, h => by
    have h' : V.reg (.neg x) = some s := by simpa [sNeg] using h
    rw [VCtx.reg_den hV h']
    rfl

/-! ### Differences -/

/-- The register of `e + y` for the register `y` of a negative. -/
def addKreg (V : VCtx) (e : CExpr) : SV → Option SV
  | .r n => V.kreg e fun k => .addK k n
  | _ => none

theorem addKreg_den (hV : V.Sound η κ ρ) {e : CExpr} : ∀ {a s : SV}, addKreg V e a = some s →
    s.den η ρ = a.den η ρ + e.val η
  | .c _, _, h => by simp [addKreg] at h
  | .k _, _, h => by simp [addKreg] at h
  | .r n, s, h => by
    have h' : V.kreg e (fun k => Desc.addK k n) = some s := by simpa [addKreg] using h
    obtain ⟨k, hk, hs⟩ := VCtx.kreg_den hV h'
    rw [hs]
    show ρ n + κ k = ρ n + e.val η
    rw [hk]

/-- The difference of two symbolic values. -/
def sSub (V : VCtx) : SV → SV → Option SV
  | .c p, .c q => some (.c (p - q))
  | .c p, .k e => some (.k (.sub (ratCE p) e))
  | .c p, .r y => (V.reg (.neg y)).bind (addKreg V (ratCE p))
  | .k e, .c q => if q = 0 then some (.k e) else some (.k (.sub e (ratCE q)))
  | .k e, .k e' => some (.k (.sub e e'))
  | .k e, .r y => (V.reg (.neg y)).bind (addKreg V e)
  | .r x, .c q => if q = 0 then some (.r x) else V.kreg (ratCE (-q)) fun k => .addK k x
  | .r x, .k e => V.kreg (.neg e) fun k => .addK k x
  | .r x, .r y => V.reg (.sub x y)

theorem bind_some {α β : Type} {oa : Option α} {f : α → Option β} {s : β} (h : oa.bind f = some s) :
    ∃ x, oa = some x ∧ f x = some s := by
  cases oa with
  | none => simp at h
  | some x => exact ⟨x, rfl, by simpa using h⟩

theorem sSub_den (hV : V.Sound η κ ρ) : ∀ {a b s : SV}, sSub V a b = some s →
    s.den η ρ = a.den η ρ - b.den η ρ
  | .c p, .c q, s, h => by
    have e : SV.c (p - q) = s := by simpa [sSub] using h
    rw [← e]
    show ((p - q : ℚ) : ℝ) = (p : ℝ) - (q : ℝ)
    push_cast
    rfl
  | .c p, .k e, s, h => by
    have e1 : SV.k (.sub (ratCE p) e) = s := by simpa [sSub] using h
    rw [← e1]
    show (ratCE p).val η - e.val η = (p : ℝ) - e.val η
    rw [ratCE_val]
  | .c p, .r y, s, h => by
    have h' : (V.reg (.neg y)).bind (addKreg V (ratCE p)) = some s := by simpa [sSub] using h
    obtain ⟨nb, h1, h2⟩ := bind_some h'
    rw [addKreg_den hV h2, VCtx.reg_den hV h1, ratCE_val]
    show -ρ y + (p : ℝ) = (p : ℝ) - ρ y
    ring
  | .k e, .c q, s, h => by
    by_cases hq : q = 0
    · have e1 : SV.k e = s := by simpa [sSub, hq] using h
      rw [← e1, hq]
      show e.val η = e.val η - ((0 : ℚ) : ℝ)
      simp
    · have e1 : SV.k (.sub e (ratCE q)) = s := by simpa [sSub, hq] using h
      rw [← e1]
      show e.val η - (ratCE q).val η = e.val η - (q : ℝ)
      rw [ratCE_val]
  | .k e, .k e', s, h => by
    have e1 : SV.k (.sub e e') = s := by simpa [sSub] using h
    rw [← e1]
    rfl
  | .k e, .r y, s, h => by
    have h' : (V.reg (.neg y)).bind (addKreg V e) = some s := by simpa [sSub] using h
    obtain ⟨nb, h1, h2⟩ := bind_some h'
    rw [addKreg_den hV h2, VCtx.reg_den hV h1]
    show -ρ y + e.val η = e.val η - ρ y
    ring
  | .r x, .c q, s, h => by
    by_cases hq : q = 0
    · have e1 : SV.r x = s := by simpa [sSub, hq] using h
      rw [← e1, hq]
      show ρ x = ρ x - ((0 : ℚ) : ℝ)
      simp
    · have h' : V.kreg (ratCE (-q)) (fun k => Desc.addK k x) = some s := by simpa [sSub, hq] using h
      obtain ⟨k, hk, hs⟩ := VCtx.kreg_den hV h'
      rw [hs]
      show ρ x + κ k = ρ x - (q : ℝ)
      rw [hk, ratCE_val]
      push_cast
      ring
  | .r x, .k e, s, h => by
    have h' : V.kreg (.neg e) (fun k => Desc.addK k x) = some s := by simpa [sSub] using h
    obtain ⟨k, hk, hs⟩ := VCtx.kreg_den hV h'
    rw [hs]
    show ρ x + κ k = ρ x - e.val η
    rw [hk]
    show ρ x + -e.val η = ρ x - e.val η
    ring
  | .r x, .r y, s, h => by
    have h' : V.reg (.sub x y) = some s := by simpa [sSub] using h
    rw [VCtx.reg_den hV h']
    rfl

/-! ### Products -/

/-- The product of two symbolic values. -/
def sMul (V : VCtx) : SV → SV → Option SV
  | .c p, .c q => some (.c (p * q))
  | .c p, .k e => if p = 1 then some (.k e) else if p = 0 then some (.c 0) else some (.k (.mul (ratCE p) e))
  | .c p, .r y => if p = 1 then some (.r y) else if p = 0 then some (.c 0) else
      V.kreg (ratCE p) fun k => .mulK k y
  | .k e, .c q => if q = 1 then some (.k e) else if q = 0 then some (.c 0) else some (.k (.mul e (ratCE q)))
  | .k e, .k e' => some (.k (.mul e e'))
  | .k e, .r y => V.kreg e fun k => .mulK k y
  | .r x, .c q => if q = 1 then some (.r x) else if q = 0 then some (.c 0) else
      V.kreg (ratCE q) fun k => .mulK k x
  | .r x, .k e => V.kreg e fun k => .mulK k x
  | .r x, .r y => V.reg (.mul x y)

theorem sMul_den (hV : V.Sound η κ ρ) : ∀ {a b s : SV}, sMul V a b = some s →
    s.den η ρ = a.den η ρ * b.den η ρ
  | .c p, .c q, s, h => by
    have e : SV.c (p * q) = s := by simpa [sMul] using h
    rw [← e]
    show ((p * q : ℚ) : ℝ) = (p : ℝ) * (q : ℝ)
    push_cast
    rfl
  | .c p, .k e, s, h => by
    by_cases hp : p = 1
    · have e1 : SV.k e = s := by simpa [sMul, hp] using h
      rw [← e1, hp]
      show e.val η = ((1 : ℚ) : ℝ) * e.val η
      simp
    · by_cases hp0 : p = 0
      · have e1 : SV.c 0 = s := by simpa [sMul, hp, hp0] using h
        rw [← e1, hp0]
        show ((0 : ℚ) : ℝ) = ((0 : ℚ) : ℝ) * e.val η
        simp
      · have e1 : SV.k (.mul (ratCE p) e) = s := by simpa [sMul, hp, hp0] using h
        rw [← e1]
        show (ratCE p).val η * e.val η = (p : ℝ) * e.val η
        rw [ratCE_val]
  | .c p, .r y, s, h => by
    by_cases hp : p = 1
    · have e1 : SV.r y = s := by simpa [sMul, hp] using h
      rw [← e1, hp]
      show ρ y = ((1 : ℚ) : ℝ) * ρ y
      simp
    · by_cases hp0 : p = 0
      · have e1 : SV.c 0 = s := by simpa [sMul, hp, hp0] using h
        rw [← e1, hp0]
        show ((0 : ℚ) : ℝ) = ((0 : ℚ) : ℝ) * ρ y
        simp
      · have h' : V.kreg (ratCE p) (fun k => Desc.mulK k y) = some s := by simpa [sMul, hp, hp0] using h
        obtain ⟨k, hk, hs⟩ := VCtx.kreg_den hV h'
        rw [hs]
        show κ k * ρ y = (p : ℝ) * ρ y
        rw [hk, ratCE_val]
  | .k e, .c q, s, h => by
    by_cases hq : q = 1
    · have e1 : SV.k e = s := by simpa [sMul, hq] using h
      rw [← e1, hq]
      show e.val η = e.val η * ((1 : ℚ) : ℝ)
      simp
    · by_cases hq0 : q = 0
      · have e1 : SV.c 0 = s := by simpa [sMul, hq, hq0] using h
        rw [← e1, hq0]
        show ((0 : ℚ) : ℝ) = e.val η * ((0 : ℚ) : ℝ)
        simp
      · have e1 : SV.k (.mul e (ratCE q)) = s := by simpa [sMul, hq, hq0] using h
        rw [← e1]
        show e.val η * (ratCE q).val η = e.val η * (q : ℝ)
        rw [ratCE_val]
  | .k e, .k e', s, h => by
    have e1 : SV.k (.mul e e') = s := by simpa [sMul] using h
    rw [← e1]
    rfl
  | .k e, .r y, s, h => by
    have h' : V.kreg e (fun k => Desc.mulK k y) = some s := by simpa [sMul] using h
    obtain ⟨k, hk, hs⟩ := VCtx.kreg_den hV h'
    rw [hs]
    show κ k * ρ y = e.val η * ρ y
    rw [hk]
  | .r x, .c q, s, h => by
    by_cases hq : q = 1
    · have e1 : SV.r x = s := by simpa [sMul, hq] using h
      rw [← e1, hq]
      show ρ x = ρ x * ((1 : ℚ) : ℝ)
      simp
    · by_cases hq0 : q = 0
      · have e1 : SV.c 0 = s := by simpa [sMul, hq, hq0] using h
        rw [← e1, hq0]
        show ((0 : ℚ) : ℝ) = ρ x * ((0 : ℚ) : ℝ)
        simp
      · have h' : V.kreg (ratCE q) (fun k => Desc.mulK k x) = some s := by simpa [sMul, hq, hq0] using h
        obtain ⟨k, hk, hs⟩ := VCtx.kreg_den hV h'
        rw [hs]
        show κ k * ρ x = ρ x * (q : ℝ)
        rw [hk, ratCE_val]
        ring
  | .r x, .k e, s, h => by
    have h' : V.kreg e (fun k => Desc.mulK k x) = some s := by simpa [sMul] using h
    obtain ⟨k, hk, hs⟩ := VCtx.kreg_den hV h'
    rw [hs]
    show κ k * ρ x = ρ x * e.val η
    rw [hk]
    ring
  | .r x, .r y, s, h => by
    have h' : V.reg (.mul x y) = some s := by simpa [sMul] using h
    rw [VCtx.reg_den hV h']
    rfl

/-- The product of two symbolic values of which one may be missing: zero times a missing value is zero. (The
programs do not compute a factor of a product with the constant `0`.) -/
def mulOpt (V : VCtx) : Option SV → Option SV → Option SV
  | some x, some y => sMul V x y
  | some (.c q), none => if q = 0 then some (.c 0) else none
  | none, some (.c q) => if q = 0 then some (.c 0) else none
  | _, _ => none

/-! ### Quotients -/

/-- The register of `e · y` for the register `y` of a reciprocal. -/
def mulKreg (V : VCtx) (e : CExpr) : SV → Option SV
  | .r n => V.kreg e fun k => .mulK k n
  | _ => none

theorem mulKreg_den (hV : V.Sound η κ ρ) {e : CExpr} : ∀ {a s : SV}, mulKreg V e a = some s →
    s.den η ρ = e.val η * a.den η ρ
  | .c _, _, h => by simp [mulKreg] at h
  | .k _, _, h => by simp [mulKreg] at h
  | .r n, s, h => by
    have h' : V.kreg e (fun k => Desc.mulK k n) = some s := by simpa [mulKreg] using h
    obtain ⟨k, hk, hs⟩ := VCtx.kreg_den hV h'
    rw [hs]
    show κ k * ρ n = e.val η * ρ n
    rw [hk]

/-- The quotient of two symbolic values. A quotient by a rational number is the product with its
reciprocal. -/
def sDiv (V : VCtx) : SV → SV → Option SV
  | .c p, .c q => if q = 0 then none else some (.c (p / q))
  | .k e, .c q => if q = 0 then none else if q = 1 then some (.k e) else sMul V (.k e) (.c q⁻¹)
  | .r x, .c q => if q = 0 then none else if q = 1 then some (.r x) else sMul V (.r x) (.c q⁻¹)
  | .c p, .k e' => some (.k (.div (ratCE p) e'))
  | .k e, .k e' => some (.k (.div e e'))
  | .r x, .k e' => V.kreg (.div (.rat false 1 1) e') fun k => .mulK k x
  | .c p, .r y => if p = 1 then V.reg (.inv y) else (V.reg (.inv y)).bind (mulKreg V (ratCE p))
  | .k e, .r y => (V.reg (.inv y)).bind (mulKreg V e)
  | .r x, .r y => V.reg (.div x y)

theorem qval_one : qval (false, 1, 1) = 1 := by simp [qval]

theorem sDiv_den (hV : V.Sound η κ ρ) : ∀ {a b s : SV}, sDiv V a b = some s →
    s.den η ρ = a.den η ρ / b.den η ρ
  | .c p, .c q, s, h => by
    by_cases hq : q = 0
    · simp [sDiv, hq] at h
    · have e : SV.c (p / q) = s := by simpa [sDiv, hq] using h
      rw [← e]
      show ((p / q : ℚ) : ℝ) = (p : ℝ) / (q : ℝ)
      push_cast
      rfl
  | .k e, .c q, s, h => by
    by_cases hq : q = 0
    · simp [sDiv, hq] at h
    · by_cases hq1 : q = 1
      · have e1 : SV.k e = s := by simpa [sDiv, hq, hq1] using h
        rw [← e1, hq1]
        show e.val η = e.val η / ((1 : ℚ) : ℝ)
        simp
      · have h' : sMul V (.k e) (.c q⁻¹) = some s := by simpa [sDiv, hq, hq1] using h
        rw [sMul_den hV h']
        show e.val η * ((q⁻¹ : ℚ) : ℝ) = e.val η / (q : ℝ)
        push_cast
        rw [div_eq_mul_inv]
  | .r x, .c q, s, h => by
    by_cases hq : q = 0
    · simp [sDiv, hq] at h
    · by_cases hq1 : q = 1
      · have e1 : SV.r x = s := by simpa [sDiv, hq, hq1] using h
        rw [← e1, hq1]
        show ρ x = ρ x / ((1 : ℚ) : ℝ)
        simp
      · have h' : sMul V (.r x) (.c q⁻¹) = some s := by simpa [sDiv, hq, hq1] using h
        rw [sMul_den hV h']
        show ρ x * ((q⁻¹ : ℚ) : ℝ) = ρ x / (q : ℝ)
        push_cast
        rw [div_eq_mul_inv]
  | .c p, .k e', s, h => by
    have e1 : SV.k (.div (ratCE p) e') = s := by simpa [sDiv] using h
    rw [← e1]
    show (ratCE p).val η / e'.val η = (p : ℝ) / e'.val η
    rw [ratCE_val]
  | .k e, .k e', s, h => by
    have e1 : SV.k (.div e e') = s := by simpa [sDiv] using h
    rw [← e1]
    rfl
  | .r x, .k e', s, h => by
    have h' : V.kreg (.div (.rat false 1 1) e') (fun k => Desc.mulK k x) = some s := by simpa [sDiv] using h
    obtain ⟨k, hk, hs⟩ := VCtx.kreg_den hV h'
    rw [hs]
    show κ k * ρ x = ρ x / e'.val η
    rw [hk]
    show qval (false, 1, 1) / e'.val η * ρ x = ρ x / e'.val η
    rw [qval_one]
    ring
  | .c p, .r y, s, h => by
    by_cases hp : p = 1
    · have h' : V.reg (.inv y) = some s := by simpa [sDiv, hp] using h
      rw [VCtx.reg_den hV h', hp]
      show (ρ y)⁻¹ = ((1 : ℚ) : ℝ) / ρ y
      simp
    · have h' : (V.reg (.inv y)).bind (mulKreg V (ratCE p)) = some s := by simpa [sDiv, hp] using h
      obtain ⟨ib, h1, h2⟩ := bind_some h'
      rw [mulKreg_den hV h2, VCtx.reg_den hV h1, ratCE_val]
      show (p : ℝ) * (ρ y)⁻¹ = (p : ℝ) / ρ y
      rw [div_eq_mul_inv]
  | .k e, .r y, s, h => by
    have h' : (V.reg (.inv y)).bind (mulKreg V e) = some s := by simpa [sDiv] using h
    obtain ⟨ib, h1, h2⟩ := bind_some h'
    rw [mulKreg_den hV h2, VCtx.reg_den hV h1]
    show e.val η * (ρ y)⁻¹ = e.val η / ρ y
    rw [div_eq_mul_inv]
  | .r x, .r y, s, h => by
    have h' : V.reg (.div x y) = some s := by simpa [sDiv] using h
    rw [VCtx.reg_den hV h']
    rfl

/-! ### Powers -/

/-- The power of a rational number. -/
def qpow (q : ℚ) : Nat → ℚ
  | 0 => 1
  | n + 1 => qpow q n * q

theorem qpow_cast (q : ℚ) : ∀ n : ℕ, ((qpow q n : ℚ) : ℝ) = (q : ℝ) ^ n
  | 0 => by simp [qpow]
  | n + 1 => by
    show ((qpow q n * q : ℚ) : ℝ) = _
    rw [Rat.cast_mul, qpow_cast q n, pow_succ]

/-- The power `e^(n+1)` of a closed expression as a product. -/
def cpow (e : CExpr) : Nat → CExpr
  | 0 => e
  | n + 1 => .mul (cpow e n) e

theorem cpow_val (η : ℕ → ℝ) (e : CExpr) : ∀ n : ℕ, (cpow e n).val η = e.val η ^ (n + 1)
  | 0 => by simp [cpow]
  | n + 1 => by
    show (cpow e n).val η * e.val η = _
    rw [cpow_val η e n]
    exact (pow_succ _ _).symm

/-- `n` further products of the register `r` with the register `x`. -/
def rpow (V : VCtx) (x : Nat) : Nat → SV → Option SV
  | 0, s => some s
  | n + 1, .r r => (V.reg (.mul r x)).bind (rpow V x n)
  | _ + 1, _ => none

theorem rpow_den (hV : V.Sound η κ ρ) (x : ℕ) : ∀ (n : ℕ) {a s : SV}, rpow V x n a = some s →
    s.den η ρ = a.den η ρ * ρ x ^ n
  | 0, a, s, h => by
    have e : a = s := by simpa [rpow] using h
    rw [e]
    simp
  | n + 1, .r r, s, h => by
    have h' : (V.reg (.mul r x)).bind (rpow V x n) = some s := by simpa [rpow] using h
    obtain ⟨m, h1, h2⟩ := bind_some h'
    rw [rpow_den hV x n h2, VCtx.reg_den hV h1]
    show ρ r * ρ x * ρ x ^ n = ρ r * ρ x ^ (n + 1)
    ring
  | n + 1, .c _, s, h => by simp [rpow] at h
  | n + 1, .k _, s, h => by simp [rpow] at h

/-- The power of a symbolic value. -/
def sPow (V : VCtx) : SV → Nat → Option SV
  | .c p, n => some (.c (qpow p n))
  | .k _, 0 => some (.c 1)
  | .k e, 1 => some (.k e)
  | .k e, n + 2 => some (.k (cpow e (n + 1)))
  | .r _, 0 => some (.c 1)
  | .r x, 1 => some (.r x)
  | .r x, n + 2 => (V.reg (.sq x)).bind (rpow V x n)

theorem sPow_den (hV : V.Sound η κ ρ) : ∀ {a : SV} {n : ℕ} {s : SV}, sPow V a n = some s →
    s.den η ρ = a.den η ρ ^ n
  | .c p, n, s, h => by
    have e : SV.c (qpow p n) = s := by simpa [sPow] using h
    rw [← e]
    exact qpow_cast p n
  | .k e, 0, s, h => by
    have e1 : SV.c 1 = s := by simpa [sPow] using h
    rw [← e1]
    show ((1 : ℚ) : ℝ) = _
    simp
  | .k e, 1, s, h => by
    have e1 : SV.k e = s := by simpa [sPow] using h
    rw [← e1]
    simp
  | .k e, n + 2, s, h => by
    have e1 : SV.k (cpow e (n + 1)) = s := by simpa [sPow] using h
    rw [← e1]
    exact cpow_val η e (n + 1)
  | .r x, 0, s, h => by
    have e1 : SV.c 1 = s := by simpa [sPow] using h
    rw [← e1]
    show ((1 : ℚ) : ℝ) = _
    simp
  | .r x, 1, s, h => by
    have e1 : SV.r x = s := by simpa [sPow] using h
    rw [← e1]
    simp
  | .r x, n + 2, s, h => by
    have h' : (V.reg (.sq x)).bind (rpow V x n) = some s := by simpa [sPow] using h
    obtain ⟨m, h1, h2⟩ := bind_some h'
    rw [rpow_den hV x n h2, VCtx.reg_den hV h1]
    show ρ x * ρ x * ρ x ^ n = ρ x ^ (n + 2)
    ring

/-! ### Square roots, arc tangents and the operations on registers only -/

/-- The square root of a symbolic value; the root of a rational number whose numerator and denominator are
squares is a rational number. -/
def isSq (p : ℚ) : Bool :=
  decide (0 ≤ p.num) && (decide (isqrt p.num.natAbs * isqrt p.num.natAbs = p.num.natAbs) &&
    decide (isqrt p.den * isqrt p.den = p.den))

def sSqrt (V : VCtx) : SV → Option SV
  | .c p =>
    if isSq p then some (.c ((isqrt p.num.natAbs : ℚ) / (isqrt p.den : ℚ)))
    else some (.k (.sqrt (ratCE p)))
  | .k e => some (.k (.sqrt e))
  | .r x => V.reg (.sqrt x)

theorem sSqrt_den (hV : V.Sound η κ ρ) : ∀ {a s : SV}, sSqrt V a = some s →
    s.den η ρ = Real.sqrt (a.den η ρ)
  | .c p, s, h => by
    by_cases hc : isSq p = true
    · have e : SV.c ((isqrt p.num.natAbs : ℚ) / (isqrt p.den : ℚ)) = s := by simpa [sSqrt, hc] using h
      rw [← e]
      unfold isSq at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨h0, hn, hd⟩ := hc
      show (((isqrt p.num.natAbs : ℚ) / (isqrt p.den : ℚ) : ℚ) : ℝ) = Real.sqrt (p : ℝ)
      have hp : (p : ℝ) = (p.num : ℝ) / (p.den : ℝ) := Rat.cast_def p
      have hnum : (p.num : ℝ) = ((isqrt p.num.natAbs : ℕ) : ℝ) * ((isqrt p.num.natAbs : ℕ) : ℝ) := by
        have h1 : ((p.num.natAbs : ℕ) : ℤ) = p.num := Int.natAbs_of_nonneg h0
        have h2 : (p.num : ℝ) = ((p.num.natAbs : ℕ) : ℝ) := by
          have h3 := congrArg (fun z : ℤ => (z : ℝ)) h1
          simp only [Int.cast_natCast] at h3
          exact h3.symm
        rw [h2, ← Nat.cast_mul, hn]
      have hden : ((p.den : ℕ) : ℝ) = ((isqrt p.den : ℕ) : ℝ) * ((isqrt p.den : ℕ) : ℝ) := by
        rw [← Nat.cast_mul, hd]
      have hsq : (p : ℝ) = (((isqrt p.num.natAbs : ℕ) : ℝ) / ((isqrt p.den : ℕ) : ℝ)) ^ 2 := by
        rw [hp, hnum, hden, div_pow, sq, sq]
      rw [hsq, Real.sqrt_sq (by positivity)]
      push_cast
      rfl
    · have e : SV.k (.sqrt (ratCE p)) = s := by simpa [sSqrt, hc] using h
      rw [← e]
      show Real.sqrt ((ratCE p).val η) = Real.sqrt (p : ℝ)
      rw [ratCE_val]
  | .k e, s, h => by
    have e1 : SV.k (.sqrt e) = s := by simpa [sSqrt] using h
    rw [← e1]
    rfl
  | .r x, s, h => by
    have h' : V.reg (.sqrt x) = some s := by simpa [sSqrt] using h
    rw [VCtx.reg_den hV h']
    rfl

/-- The arc tangent of a symbolic value. -/
def sAtan (V : VCtx) : SV → Option SV
  | .c p => if p = 0 then some (.c 0) else some (.k (.atan (ratCE p)))
  | .k e => some (.k (.atan e))
  | .r x => V.reg (.atan x)

theorem sAtan_den (hV : V.Sound η κ ρ) : ∀ {a s : SV}, sAtan V a = some s →
    s.den η ρ = Real.arctan (a.den η ρ)
  | .c p, s, h => by
    by_cases hp : p = 0
    · have e : SV.c 0 = s := by simpa [sAtan, hp] using h
      rw [← e, hp]
      show ((0 : ℚ) : ℝ) = Real.arctan ((0 : ℚ) : ℝ)
      simp
    · have e : SV.k (.atan (ratCE p)) = s := by simpa [sAtan, hp] using h
      rw [← e]
      show Real.arctan ((ratCE p).val η) = Real.arctan (p : ℝ)
      rw [ratCE_val]
  | .k e, s, h => by
    have e1 : SV.k (.atan e) = s := by simpa [sAtan] using h
    rw [← e1]
    rfl
  | .r x, s, h => by
    have h' : V.reg (.atan x) = some s := by simpa [sAtan] using h
    rw [VCtx.reg_den hV h']
    rfl

/-- The register of a symbolic value: a closed expression is the constant of an instruction `cst`. -/
def toReg (V : VCtx) : SV → Option SV
  | .c p => V.kreg (ratCE p) fun k => .cst k
  | .k e => V.kreg e fun k => .cst k
  | .r x => some (.r x)

theorem toReg_den (hV : V.Sound η κ ρ) : ∀ {a s : SV}, toReg V a = some s → s.den η ρ = a.den η ρ
  | .c p, s, h => by
    have h' : V.kreg (ratCE p) (fun k => Desc.cst k) = some s := by simpa [toReg] using h
    obtain ⟨k, hk, hs⟩ := VCtx.kreg_den hV h'
    rw [hs]
    show κ k = (p : ℝ)
    rw [hk, ratCE_val]
  | .k e, s, h => by
    have h' : V.kreg e (fun k => Desc.cst k) = some s := by simpa [toReg] using h
    obtain ⟨k, hk, hs⟩ := VCtx.kreg_den hV h'
    rw [hs]
    exact hk
  | .r x, s, h => by
    have e : SV.r x = s := by simpa [toReg] using h
    rw [← e]

/-- An operation that the checker has on registers only (sine, cosine, `matan`). -/
def sExt (V : VCtx) (f : Nat → Desc) (a : SV) : Option SV :=
  (toReg V a).bind fun s => match s with
    | .r n => V.reg (f n)
    | _ => none

theorem sExt_den (hV : V.Sound η κ ρ) {f : Nat → Desc} {g : ℝ → ℝ} (hf : ∀ n, (f n).val κ ρ = g (ρ n))
    {a s : SV} (h : sExt V f a = some s) : s.den η ρ = g (a.den η ρ) := by
  obtain ⟨t, h1, h2⟩ := bind_some h
  rw [← toReg_den hV h1]
  cases t with
  | c _ => simp at h2
  | k _ => simp at h2
  | r n =>
    have h2' : V.reg (f n) = some s := h2
    rw [VCtx.reg_den hV h2', hf]
    rfl

end ops

/-! ## Expressions -/

mutual
/-- The symbolic value of an expression; `rec` evaluates the expression of a function of the library. -/
def svStep (V : VCtx) (lib : List RExpr) (rec : RExpr → List SV → Option SV) (env : List SV) :
    RExpr → Option SV
  | .var i => env[i]?
  | .rat ng n d => if d = 0 then none else some (.c (mkQ ng n d))
  | .pi => some (.k .pi)
  | .hminus => some (.k hminusAtom)
  | .add a b => (svStep V lib rec env a).bind fun x => (svStep V lib rec env b).bind fun y => sAdd V x y
  | .sub a b => (svStep V lib rec env a).bind fun x => (svStep V lib rec env b).bind fun y => sSub V x y
  | .mul a b => mulOpt V (svStep V lib rec env a) (svStep V lib rec env b)
  | .div a b => (svStep V lib rec env a).bind fun x => (svStep V lib rec env b).bind fun y => sDiv V x y
  | .neg a => (svStep V lib rec env a).bind fun x => sNeg V x
  | .pow a n => (svStep V lib rec env a).bind fun x => sPow V x n
  | .sqrt a => (svStep V lib rec env a).bind fun x => sSqrt V x
  | .atan a => (svStep V lib rec env a).bind fun x => sAtan V x
  | .matan a => (svStep V lib rec env a).bind fun x => sExt V Desc.matan x
  | .sin a => (svStep V lib rec env a).bind fun x => sExt V Desc.sin x
  | .cos a => (svStep V lib rec env a).bind fun x => sExt V Desc.cos x
  | .call f args => (svSteps V lib rec env args).bind fun xs =>
      match lib[f]? with
      | some b => rec b xs
      | none => none
/-- The symbolic values of a list of expressions. -/
def svSteps (V : VCtx) (lib : List RExpr) (rec : RExpr → List SV → Option SV) (env : List SV) :
    List RExpr → Option (List SV)
  | [] => some []
  | a :: as => (svStep V lib rec env a).bind fun x => (svSteps V lib rec env as).bind fun xs => some (x :: xs)
end

/-- The symbolic value of an expression, with calls of functions of the library to the depth `fuel`. -/
def svF (V : VCtx) (lib : List RExpr) : Nat → RExpr → List SV → Option SV
  | 0 => fun _ _ => none
  | n + 1 => fun e env => svStep V lib (svF V lib n) env e

/-- The symbolic values `envS` of the variables have the real values `envR`. -/
def EnvRel (η ρ : ℕ → ℝ) (envS : List SV) (envR : List ℝ) : Prop :=
  List.Forall₂ (fun s v => s.den η ρ = v) envS envR

theorem EnvRel.get {η ρ : ℕ → ℝ} : ∀ {envS : List SV} {envR : List ℝ}, EnvRel η ρ envS envR →
    ∀ (i : ℕ) (s : SV), envS[i]? = some s → s.den η ρ = envR.getD i 0
  | [], _, _, i, s, h => by simp at h
  | x :: xs, [], hE, _, _, _ => by cases hE
  | x :: xs, v :: vs, hE, 0, s, h => by
    cases hE with
    | cons h1 _ =>
      have e : x = s := by simpa using h
      rw [← e, h1]
      rfl
  | x :: xs, v :: vs, hE, i + 1, s, h => by
    cases hE with
    | cons _ h2 =>
      have h' : xs[i]? = some s := by simpa using h
      rw [EnvRel.get h2 i s h']
      rfl

section sound

variable {V : VCtx} {η κ ρ : ℕ → ℝ} {lib : List RExpr} {L : ℕ → List ℝ → ℝ}
  {rec : RExpr → List SV → Option SV}

theorem bind2_some {α β γ : Type} {oa : Option α} {ob : Option β} {f : α → β → Option γ} {s : γ}
    (h : (oa.bind fun x => ob.bind fun y => f x y) = some s) :
    ∃ x y, oa = some x ∧ ob = some y ∧ f x y = some s := by
  obtain ⟨x, h1, h2⟩ := bind_some h
  obtain ⟨y, h3, h4⟩ := bind_some h2
  exact ⟨x, y, h1, h3, h4⟩

mutual
/-- **The symbolic value of an expression has the real value of the expression.** -/
theorem svStep_sound (hV : V.Sound η κ ρ) (hη : η 0 = hminus) (hlib : LibOK lib L)
    (hrec : ∀ (b : RExpr) (xs : List SV) (vs : List ℝ) (s : SV), EnvRel η ρ xs vs → rec b xs = some s →
      s.den η ρ = b.eval L vs)
    {envS : List SV} {envR : List ℝ} (hE : EnvRel η ρ envS envR) :
    ∀ (e : RExpr) (s : SV), svStep V lib rec envS e = some s → s.den η ρ = e.eval L envR
  | .var i, s, h => by
    have h' : envS[i]? = some s := by simpa [svStep] using h
    rw [RExpr.eval]
    exact hE.get i s h'
  | .rat ng n d, s, h => by
    by_cases hd : d = 0
    · simp [svStep, hd] at h
    · have e : SV.c (mkQ ng n d) = s := by simpa [svStep, hd] using h
      rw [← e, RExpr.eval]
      exact mkQ_cast ng n d
  | .pi, s, h => by
    have e : SV.k .pi = s := by simpa [svStep] using h
    rw [← e, RExpr.eval]
    rfl
  | .hminus, s, h => by
    have e : SV.k hminusAtom = s := by simpa [svStep] using h
    rw [← e, RExpr.eval]
    exact hη
  | .add a b, s, h => by
    have h' : ((svStep V lib rec envS a).bind fun x => (svStep V lib rec envS b).bind fun y => sAdd V x y) =
        some s := by rw [svStep] at h; exact h
    obtain ⟨x, y, ha, hb, hs⟩ := bind2_some h'
    rw [RExpr.eval, ← svStep_sound hV hη hlib hrec hE a x ha, ← svStep_sound hV hη hlib hrec hE b y hb]
    exact sAdd_den hV hs
  | .sub a b, s, h => by
    have h' : ((svStep V lib rec envS a).bind fun x => (svStep V lib rec envS b).bind fun y => sSub V x y) =
        some s := by rw [svStep] at h; exact h
    obtain ⟨x, y, ha, hb, hs⟩ := bind2_some h'
    rw [RExpr.eval, ← svStep_sound hV hη hlib hrec hE a x ha, ← svStep_sound hV hη hlib hrec hE b y hb]
    exact sSub_den hV hs
  | .mul a b, s, h => by
    have h' : mulOpt V (svStep V lib rec envS a) (svStep V lib rec envS b) = some s := by
      rw [svStep] at h; exact h
    rw [RExpr.eval]
    cases ha : svStep V lib rec envS a with
    | none =>
      cases hb : svStep V lib rec envS b with
      | none => rw [ha, hb] at h'; simp [mulOpt] at h'
      | some y =>
        rw [ha, hb] at h'
        have hy := svStep_sound hV hη hlib hrec hE b y hb
        cases y with
        | c q =>
          by_cases hq : q = 0
          · have e : SV.c 0 = s := by simpa [mulOpt, hq] using h'
            rw [← e, ← hy, hq]
            show ((0 : ℚ) : ℝ) = a.eval L envR * ((0 : ℚ) : ℝ)
            simp
          · simp [mulOpt, hq] at h'
        | k e => simp [mulOpt] at h'
        | r i => simp [mulOpt] at h'
    | some x =>
      have hx := svStep_sound hV hη hlib hrec hE a x ha
      cases hb : svStep V lib rec envS b with
      | none =>
        rw [ha, hb] at h'
        cases x with
        | c q =>
          by_cases hq : q = 0
          · have e : SV.c 0 = s := by simpa [mulOpt, hq] using h'
            rw [← e, ← hx, hq]
            show ((0 : ℚ) : ℝ) = ((0 : ℚ) : ℝ) * b.eval L envR
            simp
          · simp [mulOpt, hq] at h'
        | k e => simp [mulOpt] at h'
        | r i => simp [mulOpt] at h'
      | some y =>
        rw [ha, hb] at h'
        have hy := svStep_sound hV hη hlib hrec hE b y hb
        have hs : sMul V x y = some s := h'
        rw [← hx, ← hy]
        exact sMul_den hV hs
  | .div a b, s, h => by
    have h' : ((svStep V lib rec envS a).bind fun x => (svStep V lib rec envS b).bind fun y => sDiv V x y) =
        some s := by rw [svStep] at h; exact h
    obtain ⟨x, y, ha, hb, hs⟩ := bind2_some h'
    rw [RExpr.eval, ← svStep_sound hV hη hlib hrec hE a x ha, ← svStep_sound hV hη hlib hrec hE b y hb]
    exact sDiv_den hV hs
  | .neg a, s, h => by
    have h' : ((svStep V lib rec envS a).bind fun x => sNeg V x) = some s := by rw [svStep] at h; exact h
    obtain ⟨x, ha, hs⟩ := bind_some h'
    rw [RExpr.eval, ← svStep_sound hV hη hlib hrec hE a x ha]
    exact sNeg_den hV hs
  | .pow a n, s, h => by
    have h' : ((svStep V lib rec envS a).bind fun x => sPow V x n) = some s := by rw [svStep] at h; exact h
    obtain ⟨x, ha, hs⟩ := bind_some h'
    rw [RExpr.eval, ← svStep_sound hV hη hlib hrec hE a x ha]
    exact sPow_den hV hs
  | .sqrt a, s, h => by
    have h' : ((svStep V lib rec envS a).bind fun x => sSqrt V x) = some s := by rw [svStep] at h; exact h
    obtain ⟨x, ha, hs⟩ := bind_some h'
    rw [RExpr.eval, ← svStep_sound hV hη hlib hrec hE a x ha]
    exact sSqrt_den hV hs
  | .atan a, s, h => by
    have h' : ((svStep V lib rec envS a).bind fun x => sAtan V x) = some s := by rw [svStep] at h; exact h
    obtain ⟨x, ha, hs⟩ := bind_some h'
    rw [RExpr.eval, ← svStep_sound hV hη hlib hrec hE a x ha]
    exact sAtan_den hV hs
  | .matan a, s, h => by
    have h' : ((svStep V lib rec envS a).bind fun x => sExt V Desc.matan x) = some s := by
      rw [svStep] at h; exact h
    obtain ⟨x, ha, hs⟩ := bind_some h'
    rw [RExpr.eval, ← svStep_sound hV hη hlib hrec hE a x ha]
    exact sExt_den hV (g := Kepler.Nonlinear.matan) (fun _ => rfl) hs
  | .sin a, s, h => by
    have h' : ((svStep V lib rec envS a).bind fun x => sExt V Desc.sin x) = some s := by
      rw [svStep] at h; exact h
    obtain ⟨x, ha, hs⟩ := bind_some h'
    rw [RExpr.eval, ← svStep_sound hV hη hlib hrec hE a x ha]
    exact sExt_den hV (g := Real.sin) (fun _ => rfl) hs
  | .cos a, s, h => by
    have h' : ((svStep V lib rec envS a).bind fun x => sExt V Desc.cos x) = some s := by
      rw [svStep] at h; exact h
    obtain ⟨x, ha, hs⟩ := bind_some h'
    rw [RExpr.eval, ← svStep_sound hV hη hlib hrec hE a x ha]
    exact sExt_den hV (g := Real.cos) (fun _ => rfl) hs
  | .call f args, s, h => by
    have h' : ((svSteps V lib rec envS args).bind fun xs =>
        match lib[f]? with
        | some b => rec b xs
        | none => none) = some s := by rw [svStep] at h; exact h
    obtain ⟨xs, hx, hs⟩ := bind_some h'
    have hrel := svSteps_sound hV hη hlib hrec hE args xs hx
    rw [RExpr.eval]
    cases hb : lib[f]? with
    | none => rw [hb] at hs; simp at hs
    | some b =>
      rw [hb] at hs
      rw [hrec b xs _ s hrel hs]
      exact hlib f b hb _
theorem svSteps_sound (hV : V.Sound η κ ρ) (hη : η 0 = hminus) (hlib : LibOK lib L)
    (hrec : ∀ (b : RExpr) (xs : List SV) (vs : List ℝ) (s : SV), EnvRel η ρ xs vs → rec b xs = some s →
      s.den η ρ = b.eval L vs)
    {envS : List SV} {envR : List ℝ} (hE : EnvRel η ρ envS envR) :
    ∀ (es : List RExpr) (xs : List SV), svSteps V lib rec envS es = some xs →
      EnvRel η ρ xs (RExpr.evals L envR es)
  | [], xs, h => by
    have e : [] = xs := by simpa [svSteps] using h
    rw [← e, RExpr.evals]
    exact List.Forall₂.nil
  | a :: as, xs, h => by
    have h' : ((svStep V lib rec envS a).bind fun x => (svSteps V lib rec envS as).bind fun ys =>
        some (x :: ys)) = some xs := by rw [svSteps] at h; exact h
    obtain ⟨x, ys, ha, hb, hs⟩ := bind2_some h'
    have e : x :: ys = xs := by simpa using hs
    rw [← e, RExpr.evals]
    exact List.Forall₂.cons (svStep_sound hV hη hlib hrec hE a x ha) (svSteps_sound hV hη hlib hrec hE as ys hb)
end

theorem svF_sound (hV : V.Sound η κ ρ) (hη : η 0 = hminus) (hlib : LibOK lib L) :
    ∀ (fuel : ℕ) (e : RExpr) (xs : List SV) (vs : List ℝ) (s : SV), EnvRel η ρ xs vs →
      svF V lib fuel e xs = some s → s.den η ρ = e.eval L vs
  | 0, _, _, _, _, _, h => by simp [svF] at h
  | n + 1, e, xs, vs, s, hE, h =>
    svStep_sound hV hη hlib (svF_sound hV hη hlib n) hE e s h

end sound

/-! ## The test -/

/-- The value `s` of the body is the last register `last` of the program: the same representative, or the
program ends with the product by the constant `1` (the program of a body that is a variable), or the program is
the constant of the body. -/
def rootOK (V : VCtx) (last : Nat) : SV → Bool
  | .r a => decide (a = last) ||
      (match cidx V.consts (.rat false 1 1) 0 with
        | some k => decide (V.tbl.find (Desc.mulK k a).code (.mulK k a) = some last)
        | none => false)
  | .c p =>
      (match cidx V.consts (ratCE p) 0 with
        | some k => decide (V.tbl.find (Desc.cst k).code (.cst k) = some last)
        | none => false)
  | .k e =>
      (match cidx V.consts e 0 with
        | some k => decide (V.tbl.find (Desc.cst k).code (.cst k) = some last)
        | none => false)

/-- **The test**: the program computes the expression `body` in the variables `x₁, …, x₆`. -/
def validate (lib : List RExpr) (consts : List (CExpr × Bool × Nat × Nat)) (prog : List XInstr)
    (body : RExpr) : Bool :=
  match build prog (.nil, [5, 4, 3, 2, 1, 0], 6) with
  | none => false
  | some st =>
    match st.2.1 with
    | [] => false
    | last :: _ =>
      match svF ⟨consts, st.1⟩ lib 8 body [.r 0, .r 1, .r 2, .r 3, .r 4, .r 5] with
      | none => false
      | some s => rootOK ⟨consts, st.1⟩ last s

theorem stOK_init (κ : ℕ → ℝ) (x : ℕ → ℝ) : StOK κ [x 5, x 4, x 3, x 2, x 1, x 0] .nil [5, 4, 3, 2, 1, 0] where
  len := rfl
  rep := by
    intro d r h
    match d, h with
    | 0, h => have e : 5 = r := by simpa using h
              rw [← e]; exact ⟨by norm_num, rfl⟩
    | 1, h => have e : 4 = r := by simpa using h
              rw [← e]; exact ⟨by norm_num, rfl⟩
    | 2, h => have e : 3 = r := by simpa using h
              rw [← e]; exact ⟨by norm_num, rfl⟩
    | 3, h => have e : 2 = r := by simpa using h
              rw [← e]; exact ⟨by norm_num, rfl⟩
    | 4, h => have e : 1 = r := by simpa using h
              rw [← e]; exact ⟨by norm_num, rfl⟩
    | 5, h => have e : 0 = r := by simpa using h
              rw [← e]; exact ⟨by norm_num, rfl⟩
    | n + 6, h => simp at h
  tbl := by
    intro e r h
    exact absurd h (by simp [DT.Mem])

/-- **A program that passes the test computes the body.** -/
theorem validate_sound {lib : List RExpr} {L : ℕ → List ℝ → ℝ} (hlib : LibOK lib L)
    {consts : List (CExpr × Bool × Nat × Nat)} {prog : List XInstr} {body : RExpr}
    (h : validate lib consts prog body = true) (η : ℕ → ℝ) (hη : η 0 = hminus) (x : ℕ → ℝ) :
    xprogVal (constVal consts η) prog [x 5, x 4, x 3, x 2, x 1, x 0] =
      body.eval L [x 0, x 1, x 2, x 3, x 4, x 5] := by
  unfold validate at h
  cases hb : build prog (.nil, [5, 4, 3, 2, 1, 0], 6) with
  | none => rw [hb] at h; simp at h
  | some st =>
    rw [hb] at h
    dsimp only at h
    obtain ⟨envF, hF, hval, hlen, hreg⟩ := build_sound (κ := constVal consts η) prog (stOK_init _ x) rfl hb
    have hlen6 : 6 ≤ envF.length := hlen
    cases hr : st.2.1 with
    | nil => rw [hr] at h; simp at h
    | cons last rest =>
      rw [hr] at h
      dsimp only at h
      cases hs : svF ⟨consts, st.1⟩ lib 8 body [.r 0, .r 1, .r 2, .r 3, .r 4, .r 5] with
      | none => rw [hs] at h; simp at h
      | some s =>
        rw [hs] at h
        have hroot : rootOK ⟨consts, st.1⟩ last s = true := h
        -- the table and the constants have their real values
        have hV : VCtx.Sound (⟨consts, st.1⟩ : VCtx) η (constVal consts η) (regOf envF) :=
          ⟨fun d r hd => (hF.tbl d r hd).2.2, fun e k hk => cidx_val η hk⟩
        -- the variables
        have hx : ∀ i < 6, regOf envF i = regOf [x 5, x 4, x 3, x 2, x 1, x 0] i := fun i hi => hreg i hi
        have hE : EnvRel η (regOf envF) [.r 0, .r 1, .r 2, .r 3, .r 4, .r 5] [x 0, x 1, x 2, x 3, x 4, x 5] :=
          List.Forall₂.cons (hx 0 (by norm_num))
            (List.Forall₂.cons (hx 1 (by norm_num))
              (List.Forall₂.cons (hx 2 (by norm_num))
                (List.Forall₂.cons (hx 3 (by norm_num))
                  (List.Forall₂.cons (hx 4 (by norm_num))
                    (List.Forall₂.cons (hx 5 (by norm_num)) List.Forall₂.nil)))))
        have hden := svF_sound hV hη hlib 8 body _ _ s hE hs
        -- the last register
        have hlast : regOf envF last = envF.getD 0 0 := by
          have h0 : st.2.1[0]? = some last := by rw [hr]; rfl
          exact (hF.rep 0 last h0).2
        rw [hval, ← hlast, ← hden]
        -- the value of the body is the last register
        cases s with
        | r a =>
          have hroot' : (decide (a = last) ||
              (match cidx consts (.rat false 1 1) 0 with
                | some k => decide (st.1.find (Desc.mulK k a).code (.mulK k a) = some last)
                | none => false)) = true := hroot
          rw [Bool.or_eq_true] at hroot'
          rcases hroot' with h1 | h1
          · have e : a = last := of_decide_eq_true h1
            rw [e]
            rfl
          · cases hk : cidx consts (.rat false 1 1) 0 with
            | none => rw [hk] at h1; simp at h1
            | some k =>
              rw [hk] at h1
              have ht : st.1.find (Desc.mulK k a).code (.mulK k a) = some last := of_decide_eq_true h1
              have h2 := (hF.tbl _ _ (DT.find_mem ht)).2.2
              rw [h2]
              show constVal consts η k * regOf envF a = regOf envF a
              rw [cidx_val η hk]
              show qval (false, 1, 1) * regOf envF a = regOf envF a
              rw [qval_one, one_mul]
        | c p =>
          have hroot' : (match cidx consts (ratCE p) 0 with
              | some k => decide (st.1.find (Desc.cst k).code (.cst k) = some last)
              | none => false) = true := hroot
          cases hk : cidx consts (ratCE p) 0 with
          | none => rw [hk] at hroot'; simp at hroot'
          | some k =>
            rw [hk] at hroot'
            have ht : st.1.find (Desc.cst k).code (.cst k) = some last := of_decide_eq_true hroot'
            have h2 := (hF.tbl _ _ (DT.find_mem ht)).2.2
            rw [h2]
            show constVal consts η k = (p : ℝ)
            rw [cidx_val η hk, ratCE_val]
        | k e =>
          have hroot' : (match cidx consts e 0 with
              | some k => decide (st.1.find (Desc.cst k).code (.cst k) = some last)
              | none => false) = true := hroot
          cases hk : cidx consts e 0 with
          | none => rw [hk] at hroot'; simp at hroot'
          | some k =>
            rw [hk] at hroot'
            have ht : st.1.find (Desc.cst k).code (.cst k) = some last := of_decide_eq_true hroot'
            have h2 := (hF.tbl _ _ (DT.find_mem ht)).2.2
            rw [h2]
            show constVal consts η k = e.val η
            exact cidx_val η hk

/-- The test for a program of `Kernel.lean`. -/
theorem validate_sound_base {lib : List RExpr} {L : ℕ → List ℝ → ℝ} (hlib : LibOK lib L)
    {consts : List (CExpr × Bool × Nat × Nat)} {prog : List Instr} {body : RExpr}
    (h : validate lib consts (prog.map XInstr.base) body = true) (η : ℕ → ℝ) (hη : η 0 = hminus)
    (x : ℕ → ℝ) :
    progVal (constVal consts η) prog [x 5, x 4, x 3, x 2, x 1, x 0] =
      body.eval L [x 0, x 1, x 2, x 3, x 4, x 5] := by
  rw [← xprogVal_base]
  exact validate_sound hlib h η hη x

end Kepler.Nonlinear
