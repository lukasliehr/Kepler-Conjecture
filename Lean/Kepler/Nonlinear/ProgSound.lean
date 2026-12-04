import Kepler.Nonlinear.AtanSound
import Kepler.Nonlinear.Six

/-!
# (C1) Nonlinear inequalities: the values of programs and the soundness of `run`

* `CExpr.val`: the real value of a closed expression, for an assignment `η` of the named numbers;
  `CExpr.tm_sound`: its model encloses it; `constOK_sound`: a ball that `constOK` accepts contains it.
* `Instr.val`, `progVal`: the real value of an instruction and of a program, for the values `κ` of the constants
  and the values of the registers (newest first).
* `run_sound`: if the models of the registers enclose functions, the model of `run` encloses the function of the
  program, for every semantics.
* `leafOK_sound`: the test of a leaf.
-/

namespace Kepler.Nonlinear

open CAP.TaylorModel

/-! ## Closed expressions -/

/-- The real value of a closed expression; `η` gives the values of the named numbers. -/
noncomputable def CExpr.val (η : ℕ → ℝ) : CExpr → ℝ
  | .rat ng n d => qval (ng, n, d)
  | .pi => Real.pi
  | .atom _ _ _ id => η id
  | .add a b => a.val η + b.val η
  | .sub a b => a.val η - b.val η
  | .mul a b => a.val η * b.val η
  | .div a b => a.val η / b.val η
  | .neg a => -a.val η
  | .sqrt a => Real.sqrt (a.val η)
  | .atan a => Real.arctan (a.val η)

/-- The named numbers of a closed expression lie in their balls (units `2^-S`). -/
def CExpr.atomsOK (S : ℕ) (η : ℕ → ℝ) : CExpr → Prop
  | .rat _ _ _ => True
  | .pi => True
  | .atom ng mag dq id => |η id - (if ng then -(mag : ℝ) else mag) / 2 ^ S| ≤ (dq : ℝ) / 2 ^ S
  | .add a b => a.atomsOK S η ∧ b.atomsOK S η
  | .sub a b => a.atomsOK S η ∧ b.atomsOK S η
  | .mul a b => a.atomsOK S η ∧ b.atomsOK S η
  | .div a b => a.atomsOK S η ∧ b.atomsOK S η
  | .neg a => a.atomsOK S η
  | .sqrt a => a.atomsOK S η
  | .atan a => a.atomsOK S η

variable {X : Type*} (M : Sem X)

/-- **The model of a closed expression** encloses the constant function of its value. -/
theorem CExpr.tm_sound {p : NPar} (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ M.c.S| ≤ (p.piD : ℝ) / 2 ^ M.c.S)
    (η : ℕ → ℝ) : ∀ e : CExpr, e.atomsOK M.c.S η → Valid M (e.tm M.c p) (fun _ => e.val η)
  | .rat ng n d, _ => cst_sound M ng (ratMag M.c n d) 1 _ (M.ratMag_err (ng, n, d))
  | .pi, _ => cst_sound M false p.piM p.piD Real.pi (by simpa using hπ)
  | .atom ng mag dq _, h => cst_sound M ng mag dq _ h
  | .add a b, h => opAdd_sound M (CExpr.tm_sound hπ η a h.1) (CExpr.tm_sound hπ η b h.2)
  | .sub a b, h => opSub_sound M (CExpr.tm_sound hπ η a h.1) (CExpr.tm_sound hπ η b h.2)
  | .mul a b, h => opMul_sound M (CExpr.tm_sound hπ η a h.1) (CExpr.tm_sound hπ η b h.2)
  | .div a b, h => opDiv_sound M (CExpr.tm_sound hπ η a h.1) (CExpr.tm_sound hπ η b h.2)
  | .neg a, h => opNeg_sound M (CExpr.tm_sound hπ η a h)
  | .sqrt a, h => opSqrt_sound M (CExpr.tm_sound hπ η a h)
  | .atan a, h => opAtan_sound M hπ (CExpr.tm_sound hπ η a h)

/-! ## Instructions and programs -/

/-- The real value of the register that an instruction defines; `κ` gives the values of the constants and
`env` the values of the registers (newest first). -/
noncomputable def Instr.val (κ : ℕ → ℝ) (env : List ℝ) : Instr → ℝ
  | .cst _ _ _ k => κ k
  | .addK _ _ _ k a => env.getD a 0 + κ k
  | .mulK _ _ _ k a => κ k * env.getD a 0
  | .add a b => env.getD a 0 + env.getD b 0
  | .sub a b => env.getD a 0 - env.getD b 0
  | .mul a b => env.getD a 0 * env.getD b 0
  | .div a b => env.getD a 0 / env.getD b 0
  | .neg a => -env.getD a 0
  | .sq a => env.getD a 0 * env.getD a 0
  | .inv a => (env.getD a 0)⁻¹
  | .sqrt a => Real.sqrt (env.getD a 0)
  | .atan a => Real.arctan (env.getD a 0)

/-- The constant of an instruction lies in the ball of the instruction (units `2^-S`). -/
def Instr.ballOK (S : ℕ) (κ : ℕ → ℝ) : Instr → Prop
  | .cst ng mag dq k => |κ k - (if ng then -(mag : ℝ) else mag) / 2 ^ S| ≤ (dq : ℝ) / 2 ^ S
  | .addK ng mag dq k _ => |κ k - (if ng then -(mag : ℝ) else mag) / 2 ^ S| ≤ (dq : ℝ) / 2 ^ S
  | .mulK ng mag dq k _ => |κ k - (if ng then -(mag : ℝ) else mag) / 2 ^ S| ≤ (dq : ℝ) / 2 ^ S
  | _ => True

/-- The real value of the last register of a program, from the values `env` of the registers (newest first). -/
noncomputable def progVal (κ : ℕ → ℝ) : List Instr → List ℝ → ℝ
  | [], env => env.getD 0 0
  | i :: is, env => progVal κ is (i.val κ env :: env)

theorem nthM_nil (i : ℕ) : nthM [] i = badT := rfl
theorem nthM_zero (x : TM) (l : List TM) : nthM (x :: l) 0 = x := rfl
theorem nthM_succ (x : TM) (l : List TM) (i : ℕ) : nthM (x :: l) (i + 1) = nthM l i := rfl

theorem run_nil (c : Ctx) (p : NPar) (env : List TM) : run c p [] env = nthM env 0 := rfl

theorem run_cons (c : Ctx) (p : NPar) (i : Instr) (is : List Instr) (env : List TM) :
    run c p (i :: is) env = run c p is (step c p env i :: env) := by
  show withT (step c p env i) (fun t => run c p is (t :: env)) = _
  rw [withT_eq]

/-- The registers: models and the functions that they enclose. -/
def EnvValid (envT : List TM) (envF : List (X → ℝ)) : Prop := List.Forall₂ (Valid M) envT envF

theorem nthM_valid : ∀ {envT : List TM} {envF : List (X → ℝ)}, EnvValid M envT envF → ∀ a : ℕ,
    Valid M (nthM envT a) (fun t => (envF.map (fun g => g t)).getD a 0)
  | [], _, _, a => by
    intro hok
    rw [nthM_nil] at hok
    exact absurd hok (by decide)
  | T :: envT, [], h, _ => by cases h
  | T :: envT, g :: envF, h, 0 => by
    cases h with
    | cons h1 _ => simpa [nthM_zero] using h1
  | T :: envT, g :: envF, h, a + 1 => by
    cases h with
    | cons _ h2 =>
      rw [nthM_succ]
      simpa using nthM_valid h2 a

/-- **One instruction.** -/
theorem step_sound {p : NPar} (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ M.c.S| ≤ (p.piD : ℝ) / 2 ^ M.c.S)
    {κ : ℕ → ℝ} {envT : List TM} {envF : List (X → ℝ)} (h : EnvValid M envT envF) :
    ∀ i : Instr, i.ballOK M.c.S κ →
      Valid M (step M.c p envT i) (fun t => i.val κ (envF.map (fun g => g t)))
  | .cst ng mag dq _, hb => cst_sound M ng mag dq _ hb
  | .addK ng mag dq _ a, hb => opAddK_sound M (nthM_valid M h a) ng mag dq _ hb
  | .mulK ng mag dq _ a, hb => opMulK_sound M (nthM_valid M h a) ng mag dq _ hb
  | .add a b, _ => opAdd_sound M (nthM_valid M h a) (nthM_valid M h b)
  | .sub a b, _ => opSub_sound M (nthM_valid M h a) (nthM_valid M h b)
  | .mul a b, _ => opMul_sound M (nthM_valid M h a) (nthM_valid M h b)
  | .div a b, _ => opDiv_sound M (nthM_valid M h a) (nthM_valid M h b)
  | .neg a, _ => opNeg_sound M (nthM_valid M h a)
  | .sq a, _ => opMul_sound M (nthM_valid M h a) (nthM_valid M h a)
  | .inv a, _ => opInv_sound M (nthM_valid M h a)
  | .sqrt a, _ => opSqrt_sound M (nthM_valid M h a)
  | .atan a, _ => opAtan_sound M hπ (nthM_valid M h a)

/-- **A program.** If the models of the registers enclose functions, the model of the last register of the
program encloses the function of the program. -/
theorem run_sound {p : NPar} (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ M.c.S| ≤ (p.piD : ℝ) / 2 ^ M.c.S)
    {κ : ℕ → ℝ} : ∀ (prog : List Instr) {envT : List TM} {envF : List (X → ℝ)},
    EnvValid M envT envF → (∀ i ∈ prog, i.ballOK M.c.S κ) →
      Valid M (run M.c p prog envT) (fun t => progVal κ prog (envF.map (fun g => g t)))
  | [], envT, envF, h, _ => by
    rw [run_nil]
    exact nthM_valid M h 0
  | i :: is, envT, envF, h, hb => by
    rw [run_cons]
    have hs := step_sound M hπ (κ := κ) h i (hb i (List.mem_cons_self))
    have h' : EnvValid M (step M.c p envT i :: envT) ((fun t => i.val κ (envF.map (fun g => g t))) :: envF) :=
      List.Forall₂.cons hs h
    have ih := run_sound hπ is h' (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    exact ih

/-! ## The test of a leaf -/

theorem leafOK_eq (c : Ctx) (strict : Bool) (T : TM) : leafOK c strict T =
    ((addC c (!(coef0 c T).1) (coef0 c T).2 0 T).ok && (coef0 c T).1 &&
      cond strict (Nat.blt (rangeX c (addC c (!(coef0 c T).1) (coef0 c T).2 0 T)) (coef0 c T).2)
        (Nat.ble (rangeX c (addC c (!(coef0 c T).1) (coef0 c T).2 0 T)) (coef0 c T).2)) := by
  simp only [leafOK, frc_eq, withT_eq]

/-- **The test of a leaf**: the function is negative on the points of the semantics (not positive, if the
disjunct is not strict). -/
theorem leafOK_sound {T : TM} {f : X → ℝ} (hT : Valid M T f) {strict : Bool}
    (h : leafOK M.c strict T = true) : ∀ t ∈ M.D, if strict = true then f t < 0 else f t ≤ 0 := by
  rw [leafOK_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hUok, hneg⟩, hcmp⟩ := h
  have hTok : T.ok = true := addC_ok hUok
  have hD : (0 : ℝ) < 2 ^ M.c.S := by positivity
  have hκ : |((coef0 M.c T).2 : ℝ) / 2 ^ M.c.S -
      (if (!(coef0 M.c T).1) = true then -((coef0 M.c T).2 : ℝ) else ((coef0 M.c T).2 : ℝ)) / 2 ^ M.c.S| ≤
      ((0 : ℕ) : ℝ) / 2 ^ M.c.S := by
    rw [hneg]
    simp
  have eU := M.addC (hT hTok) (!(coef0 M.c T).1) (coef0 M.c T).2 0 _ hκ hUok
  intro t ht
  have hr := M.rangeX eU t ht
  have hr' := (abs_le.mp hr).2
  cases strict
  · simp only [cond_false, Nat.ble_eq] at hcmp
    have hc : ((rangeX M.c (addC M.c (!(coef0 M.c T).1) (coef0 M.c T).2 0 T) : ℕ) : ℝ) ≤
        ((coef0 M.c T).2 : ℝ) := by exact_mod_cast hcmp
    have h1 := div_le_div_of_nonneg_right hc hD.le
    simp only [Bool.false_eq_true, if_false]
    linarith
  · simp only [cond_true, Nat.blt_eq] at hcmp
    have hc : ((rangeX M.c (addC M.c (!(coef0 M.c T).1) (coef0 M.c T).2 0 T) : ℕ) : ℝ) <
        ((coef0 M.c T).2 : ℝ) := by exact_mod_cast hcmp
    have h1 := div_lt_div_of_pos_right hc hD
    simp only [if_true]
    linarith

end Kepler.Nonlinear
