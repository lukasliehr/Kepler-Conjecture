import Kepler.Nonlinear.Link
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# (C1) Nonlinear inequalities: derivatives of expressions, and the corner cases

Five cases of the sharp inequalities hold with equality at a corner of their box. They are proved from the
signs of the partial derivatives: an expression whose partial derivative in every variable has the right sign
on a box is at most its value at the corner (`corner_le`).

* `RExpr.subst`, `inlineF`: the calls of the functions of the library are replaced by their expressions
  (`inlineF_eval`: the value does not change).
* `RExpr.matanFix`: `matan u` is written as `atan (√u) / √u`, which is `matan u` for `u > 0`.
* `RExpr.diff`: the derivative of an expression with respect to a variable, by the rules of calculus.
* `RExpr.obls`: the conditions under which the rules hold: a square root of a positive number, a denominator
  that is not zero (for the subexpressions that contain a variable).
* `RExpr.hasDerivAt_eval`: under the conditions, `diff` is the derivative.
* `corner_le`: the value at a point of the box is at most the value at the corner.

The signs of the derivatives and the conditions are statements of the ordinary kind (a program, a tree, a test
in the kernel) for the expressions `F.diff k` and the expressions of `F.obls`.
-/

namespace Kepler.Nonlinear

open CAP.TaylorModel (qval)

theorem qval_zero : qval (false, 0, 1) = 0 := by simp [qval]

theorem qval_nat (k : ℕ) : qval (false, k, 1) = (k : ℝ) := by simp [qval]

/-! ## Substitution and the expressions of the functions -/

mutual
/-- The expression with the expressions `args` for its variables. -/
def RExpr.subst (args : List RExpr) : RExpr → RExpr
  | .var i => args.getD i (.rat false 0 1)
  | .rat ng n d => .rat ng n d
  | .pi => .pi
  | .hminus => .hminus
  | .add a b => .add (a.subst args) (b.subst args)
  | .sub a b => .sub (a.subst args) (b.subst args)
  | .mul a b => .mul (a.subst args) (b.subst args)
  | .div a b => .div (a.subst args) (b.subst args)
  | .neg a => .neg (a.subst args)
  | .pow a k => .pow (a.subst args) k
  | .sqrt a => .sqrt (a.subst args)
  | .atan a => .atan (a.subst args)
  | .matan a => .matan (a.subst args)
  | .sin a => .sin (a.subst args)
  | .cos a => .cos (a.subst args)
  | .call f as => .call f (RExpr.substs args as)
def RExpr.substs (args : List RExpr) : List RExpr → List RExpr
  | [] => []
  | a :: as => a.subst args :: RExpr.substs args as
end

theorem evals_getD (L : ℕ → List ℝ → ℝ) (env : List ℝ) : ∀ (args : List RExpr) (i : ℕ),
    (args.getD i (.rat false 0 1)).eval L env = (RExpr.evals L env args).getD i 0
  | [], i => by
    rw [RExpr.evals]
    simp [RExpr.eval, qval]
  | a :: as, 0 => by
    rw [RExpr.evals]
    rfl
  | a :: as, i + 1 => by
    rw [RExpr.evals]
    simpa using evals_getD L env as i

mutual
theorem RExpr.subst_eval (L : ℕ → List ℝ → ℝ) (env : List ℝ) (args : List RExpr) : ∀ e : RExpr,
    (e.subst args).eval L env = e.eval L (RExpr.evals L env args)
  | .var i => by
    rw [RExpr.subst, RExpr.eval]
    exact evals_getD L env args i
  | .rat ng n d => by rw [RExpr.subst, RExpr.eval, RExpr.eval]
  | .pi => by rw [RExpr.subst, RExpr.eval, RExpr.eval]
  | .hminus => by rw [RExpr.subst, RExpr.eval, RExpr.eval]
  | .add a b => by
    rw [RExpr.subst, RExpr.eval, RExpr.eval, RExpr.subst_eval L env args a, RExpr.subst_eval L env args b]
  | .sub a b => by
    rw [RExpr.subst, RExpr.eval, RExpr.eval, RExpr.subst_eval L env args a, RExpr.subst_eval L env args b]
  | .mul a b => by
    rw [RExpr.subst, RExpr.eval, RExpr.eval, RExpr.subst_eval L env args a, RExpr.subst_eval L env args b]
  | .div a b => by
    rw [RExpr.subst, RExpr.eval, RExpr.eval, RExpr.subst_eval L env args a, RExpr.subst_eval L env args b]
  | .neg a => by rw [RExpr.subst, RExpr.eval, RExpr.eval, RExpr.subst_eval L env args a]
  | .pow a k => by rw [RExpr.subst, RExpr.eval, RExpr.eval, RExpr.subst_eval L env args a]
  | .sqrt a => by rw [RExpr.subst, RExpr.eval, RExpr.eval, RExpr.subst_eval L env args a]
  | .atan a => by rw [RExpr.subst, RExpr.eval, RExpr.eval, RExpr.subst_eval L env args a]
  | .matan a => by rw [RExpr.subst, RExpr.eval, RExpr.eval, RExpr.subst_eval L env args a]
  | .sin a => by rw [RExpr.subst, RExpr.eval, RExpr.eval, RExpr.subst_eval L env args a]
  | .cos a => by rw [RExpr.subst, RExpr.eval, RExpr.eval, RExpr.subst_eval L env args a]
  | .call f as => by rw [RExpr.subst, RExpr.eval, RExpr.eval, RExpr.substs_eval L env args as]
theorem RExpr.substs_eval (L : ℕ → List ℝ → ℝ) (env : List ℝ) (args : List RExpr) : ∀ es : List RExpr,
    RExpr.evals L env (RExpr.substs args es) = RExpr.evals L (RExpr.evals L env args) es
  | [] => by rw [RExpr.substs, RExpr.evals, RExpr.evals]
  | a :: as => by
    rw [RExpr.substs, RExpr.evals, RExpr.evals, RExpr.subst_eval L env args a, RExpr.substs_eval L env args as]
end

mutual
/-- The calls of the functions of the library are replaced by their expressions; `rec` treats the expression
of a function. -/
def inlineStep (lib : List RExpr) (rec : RExpr → RExpr) : RExpr → RExpr
  | .var i => .var i
  | .rat ng n d => .rat ng n d
  | .pi => .pi
  | .hminus => .hminus
  | .add a b => .add (inlineStep lib rec a) (inlineStep lib rec b)
  | .sub a b => .sub (inlineStep lib rec a) (inlineStep lib rec b)
  | .mul a b => .mul (inlineStep lib rec a) (inlineStep lib rec b)
  | .div a b => .div (inlineStep lib rec a) (inlineStep lib rec b)
  | .neg a => .neg (inlineStep lib rec a)
  | .pow a k => .pow (inlineStep lib rec a) k
  | .sqrt a => .sqrt (inlineStep lib rec a)
  | .atan a => .atan (inlineStep lib rec a)
  | .matan a => .matan (inlineStep lib rec a)
  | .sin a => .sin (inlineStep lib rec a)
  | .cos a => .cos (inlineStep lib rec a)
  | .call f as =>
    match lib[f]? with
    | some b => (rec b).subst (inlineSteps lib rec as)
    | none => .call f (inlineSteps lib rec as)
def inlineSteps (lib : List RExpr) (rec : RExpr → RExpr) : List RExpr → List RExpr
  | [] => []
  | a :: as => inlineStep lib rec a :: inlineSteps lib rec as
end

/-- The expression without calls, for calls nested to the depth `fuel`. -/
def inlineF (lib : List RExpr) : Nat → RExpr → RExpr
  | 0 => fun e => e
  | n + 1 => inlineStep lib (inlineF lib n)

mutual
theorem inlineStep_eval {lib : List RExpr} {L : ℕ → List ℝ → ℝ} (hlib : LibOK lib L) {rec : RExpr → RExpr}
    (hrec : ∀ (b : RExpr) (env : List ℝ), (rec b).eval L env = b.eval L env) (env : List ℝ) :
    ∀ e : RExpr, (inlineStep lib rec e).eval L env = e.eval L env
  | .var i => by rw [inlineStep]
  | .rat ng n d => by rw [inlineStep]
  | .pi => by rw [inlineStep]
  | .hminus => by rw [inlineStep]
  | .add a b => by
    rw [inlineStep, RExpr.eval, RExpr.eval, inlineStep_eval hlib hrec env a, inlineStep_eval hlib hrec env b]
  | .sub a b => by
    rw [inlineStep, RExpr.eval, RExpr.eval, inlineStep_eval hlib hrec env a, inlineStep_eval hlib hrec env b]
  | .mul a b => by
    rw [inlineStep, RExpr.eval, RExpr.eval, inlineStep_eval hlib hrec env a, inlineStep_eval hlib hrec env b]
  | .div a b => by
    rw [inlineStep, RExpr.eval, RExpr.eval, inlineStep_eval hlib hrec env a, inlineStep_eval hlib hrec env b]
  | .neg a => by rw [inlineStep, RExpr.eval, RExpr.eval, inlineStep_eval hlib hrec env a]
  | .pow a k => by rw [inlineStep, RExpr.eval, RExpr.eval, inlineStep_eval hlib hrec env a]
  | .sqrt a => by rw [inlineStep, RExpr.eval, RExpr.eval, inlineStep_eval hlib hrec env a]
  | .atan a => by rw [inlineStep, RExpr.eval, RExpr.eval, inlineStep_eval hlib hrec env a]
  | .matan a => by rw [inlineStep, RExpr.eval, RExpr.eval, inlineStep_eval hlib hrec env a]
  | .sin a => by rw [inlineStep, RExpr.eval, RExpr.eval, inlineStep_eval hlib hrec env a]
  | .cos a => by rw [inlineStep, RExpr.eval, RExpr.eval, inlineStep_eval hlib hrec env a]
  | .call f as => by
    rw [inlineStep]
    cases hb : lib[f]? with
    | none =>
      show (RExpr.call f (inlineSteps lib rec as)).eval L env = _
      rw [RExpr.eval, RExpr.eval, inlineSteps_eval hlib hrec env as]
    | some b =>
      show ((rec b).subst (inlineSteps lib rec as)).eval L env = _
      rw [RExpr.subst_eval, hrec, inlineSteps_eval hlib hrec env as, RExpr.eval]
      exact hlib f b hb _
theorem inlineSteps_eval {lib : List RExpr} {L : ℕ → List ℝ → ℝ} (hlib : LibOK lib L) {rec : RExpr → RExpr}
    (hrec : ∀ (b : RExpr) (env : List ℝ), (rec b).eval L env = b.eval L env) (env : List ℝ) :
    ∀ es : List RExpr, RExpr.evals L env (inlineSteps lib rec es) = RExpr.evals L env es
  | [] => by rw [inlineSteps]
  | a :: as => by
    rw [inlineSteps, RExpr.evals, RExpr.evals, inlineStep_eval hlib hrec env a, inlineSteps_eval hlib hrec env as]
end

/-- **The expression without calls has the same value.** -/
theorem inlineF_eval {lib : List RExpr} {L : ℕ → List ℝ → ℝ} (hlib : LibOK lib L) :
    ∀ (n : ℕ) (e : RExpr) (env : List ℝ), (inlineF lib n e).eval L env = e.eval L env
  | 0, _, _ => rfl
  | n + 1, e, env => inlineStep_eval hlib (inlineF_eval hlib n) env e

/-! ## Closed expressions, `matan`, the derivative and its conditions -/

/-- The expression contains no variable and no call. -/
def RExpr.closed : RExpr → Bool
  | .var _ => false
  | .rat _ _ _ => true
  | .pi => true
  | .hminus => true
  | .add a b => a.closed && b.closed
  | .sub a b => a.closed && b.closed
  | .mul a b => a.closed && b.closed
  | .div a b => a.closed && b.closed
  | .neg a => a.closed
  | .pow a _ => a.closed
  | .sqrt a => a.closed
  | .atan a => a.closed
  | .matan a => a.closed
  | .sin a => a.closed
  | .cos a => a.closed
  | .call _ _ => false

theorem RExpr.closed_eval (L : ℕ → List ℝ → ℝ) (env env' : List ℝ) : ∀ e : RExpr, e.closed = true →
    e.eval L env = e.eval L env'
  | .var _, h => by simp [RExpr.closed] at h
  | .rat _ _ _, _ => by rw [RExpr.eval, RExpr.eval]
  | .pi, _ => by rw [RExpr.eval, RExpr.eval]
  | .hminus, _ => by rw [RExpr.eval, RExpr.eval]
  | .add a b, h => by
    simp only [RExpr.closed, Bool.and_eq_true] at h
    rw [RExpr.eval, RExpr.eval, RExpr.closed_eval L env env' a h.1, RExpr.closed_eval L env env' b h.2]
  | .sub a b, h => by
    simp only [RExpr.closed, Bool.and_eq_true] at h
    rw [RExpr.eval, RExpr.eval, RExpr.closed_eval L env env' a h.1, RExpr.closed_eval L env env' b h.2]
  | .mul a b, h => by
    simp only [RExpr.closed, Bool.and_eq_true] at h
    rw [RExpr.eval, RExpr.eval, RExpr.closed_eval L env env' a h.1, RExpr.closed_eval L env env' b h.2]
  | .div a b, h => by
    simp only [RExpr.closed, Bool.and_eq_true] at h
    rw [RExpr.eval, RExpr.eval, RExpr.closed_eval L env env' a h.1, RExpr.closed_eval L env env' b h.2]
  | .neg a, h => by rw [RExpr.eval, RExpr.eval, RExpr.closed_eval L env env' a h]
  | .pow a _, h => by rw [RExpr.eval, RExpr.eval, RExpr.closed_eval L env env' a h]
  | .sqrt a, h => by rw [RExpr.eval, RExpr.eval, RExpr.closed_eval L env env' a h]
  | .atan a, h => by rw [RExpr.eval, RExpr.eval, RExpr.closed_eval L env env' a h]
  | .matan a, h => by rw [RExpr.eval, RExpr.eval, RExpr.closed_eval L env env' a h]
  | .sin a, h => by rw [RExpr.eval, RExpr.eval, RExpr.closed_eval L env env' a h]
  | .cos a, h => by rw [RExpr.eval, RExpr.eval, RExpr.closed_eval L env env' a h]
  | .call _ _, h => by simp [RExpr.closed] at h

/-- `matan u` is written as `atan (√u) / √u` where `u` contains a variable. -/
def RExpr.matanFix : RExpr → RExpr
  | .var i => .var i
  | .rat ng n d => .rat ng n d
  | .pi => .pi
  | .hminus => .hminus
  | .add a b => .add a.matanFix b.matanFix
  | .sub a b => .sub a.matanFix b.matanFix
  | .mul a b => .mul a.matanFix b.matanFix
  | .div a b => .div a.matanFix b.matanFix
  | .neg a => .neg a.matanFix
  | .pow a k => .pow a.matanFix k
  | .sqrt a => .sqrt a.matanFix
  | .atan a => .atan a.matanFix
  | .matan a => if a.closed then .matan a else .div (.atan (.sqrt a.matanFix)) (.sqrt a.matanFix)
  | .sin a => .sin a.matanFix
  | .cos a => .cos a.matanFix
  | .call f as => .call f as

/-- The derivative with respect to the variable `i` can be formed: no call, and `matan` only of closed
expressions. -/
def RExpr.diffable : RExpr → Bool
  | .var _ => true
  | .rat _ _ _ => true
  | .pi => true
  | .hminus => true
  | .add a b => a.diffable && b.diffable
  | .sub a b => a.diffable && b.diffable
  | .mul a b => a.diffable && b.diffable
  | .div a b => a.diffable && b.diffable
  | .neg a => a.diffable
  | .pow a _ => a.diffable
  | .sqrt a => a.diffable
  | .atan a => a.diffable
  | .matan a => a.closed
  | .sin a => a.diffable
  | .cos a => a.diffable
  | .call _ _ => false

/-- The derivative of an expression with respect to the variable `i`. -/
def RExpr.diff (i : Nat) : RExpr → RExpr
  | .var j => if j = i then .rat false 1 1 else .rat false 0 1
  | .rat _ _ _ => .rat false 0 1
  | .pi => .rat false 0 1
  | .hminus => .rat false 0 1
  | .add a b => .add (a.diff i) (b.diff i)
  | .sub a b => .sub (a.diff i) (b.diff i)
  | .mul a b => .add (.mul (a.diff i) b) (.mul a (b.diff i))
  | .div a b => .div (.sub (.mul (a.diff i) b) (.mul a (b.diff i))) (.mul b b)
  | .neg a => .neg (a.diff i)
  | .pow a k => .mul (.mul (.rat false k 1) (.pow a (k - 1))) (a.diff i)
  | .sqrt a => .div (a.diff i) (.mul (.rat false 2 1) (.sqrt a))
  | .atan a => .div (a.diff i) (.add (.rat false 1 1) (.mul a a))
  | .matan _ => .rat false 0 1
  | .sin a => .mul (.cos a) (a.diff i)
  | .cos a => .neg (.mul (.sin a) (a.diff i))
  | .call _ _ => .rat false 0 1

/-- The conditions of the rules of `diff`: `(true, a)` for a square root of `a` (`a` is positive), `(false, b)`
for a denominator `b` (`b` is not zero); none for closed `a`, `b`. -/
def RExpr.obls : RExpr → List (Bool × RExpr)
  | .var _ => []
  | .rat _ _ _ => []
  | .pi => []
  | .hminus => []
  | .add a b => a.obls ++ b.obls
  | .sub a b => a.obls ++ b.obls
  | .mul a b => a.obls ++ b.obls
  | .div a b => a.obls ++ b.obls ++ (if b.closed then [] else [(false, b)])
  | .neg a => a.obls
  | .pow a _ => a.obls
  | .sqrt a => a.obls ++ (if a.closed then [] else [(true, a)])
  | .atan a => a.obls
  | .matan a => a.obls
  | .sin a => a.obls
  | .cos a => a.obls
  | .call _ _ => []

/-- A condition holds at a point. -/
def oblHolds (L : ℕ → List ℝ → ℝ) (env : List ℝ) (ob : Bool × RExpr) : Prop :=
  if ob.1 = true then 0 < ob.2.eval L env else ob.2.eval L env ≠ 0

theorem oblHolds_of_pos {L : ℕ → List ℝ → ℝ} {env : List ℝ} {ob : Bool × RExpr}
    (h : (RExpr.neg ob.2).eval L env < 0) : oblHolds L env ob := by
  have h' : -(ob.2.eval L env) < 0 := h
  unfold oblHolds
  split_ifs
  · linarith
  · exact ne_of_gt (by linarith)

theorem oblHolds_of_neg {L : ℕ → List ℝ → ℝ} {env : List ℝ} {ob : Bool × RExpr} (hk : ob.1 = false)
    (h : ob.2.eval L env < 0) : oblHolds L env ob := by
  unfold oblHolds
  rw [hk]
  simp only [Bool.false_eq_true, if_false]
  exact ne_of_lt h

theorem RExpr.matanFix_closed : ∀ e : RExpr, e.matanFix.closed = e.closed
  | .var _ => rfl
  | .rat _ _ _ => rfl
  | .pi => rfl
  | .hminus => rfl
  | .add a b => by simp only [RExpr.matanFix, RExpr.closed, RExpr.matanFix_closed a, RExpr.matanFix_closed b]
  | .sub a b => by simp only [RExpr.matanFix, RExpr.closed, RExpr.matanFix_closed a, RExpr.matanFix_closed b]
  | .mul a b => by simp only [RExpr.matanFix, RExpr.closed, RExpr.matanFix_closed a, RExpr.matanFix_closed b]
  | .div a b => by simp only [RExpr.matanFix, RExpr.closed, RExpr.matanFix_closed a, RExpr.matanFix_closed b]
  | .neg a => by simp only [RExpr.matanFix, RExpr.closed, RExpr.matanFix_closed a]
  | .pow a _ => by simp only [RExpr.matanFix, RExpr.closed, RExpr.matanFix_closed a]
  | .sqrt a => by simp only [RExpr.matanFix, RExpr.closed, RExpr.matanFix_closed a]
  | .atan a => by simp only [RExpr.matanFix, RExpr.closed, RExpr.matanFix_closed a]
  | .matan a => by
    by_cases h : a.closed = true
    · simp only [RExpr.matanFix, h, if_true, RExpr.closed]
    · have h' : a.closed = false := by simpa using h
      simp only [RExpr.matanFix, h', Bool.false_eq_true, if_false, RExpr.closed, RExpr.matanFix_closed a,
        Bool.and_self]
  | .sin a => by simp only [RExpr.matanFix, RExpr.closed, RExpr.matanFix_closed a]
  | .cos a => by simp only [RExpr.matanFix, RExpr.closed, RExpr.matanFix_closed a]
  | .call _ _ => rfl

/-- **`matanFix` does not change the value where its conditions hold.** -/
theorem RExpr.matanFix_eval (L : ℕ → List ℝ → ℝ) (env : List ℝ) : ∀ e : RExpr,
    (∀ ob ∈ e.matanFix.obls, oblHolds L env ob) → e.matanFix.eval L env = e.eval L env
  | .var _, _ => rfl
  | .rat _ _ _, _ => rfl
  | .pi, _ => rfl
  | .hminus, _ => rfl
  | .add a b, h => by
    have h' : ∀ ob ∈ a.matanFix.obls ++ b.matanFix.obls, oblHolds L env ob := h
    show a.matanFix.eval L env + b.matanFix.eval L env = a.eval L env + b.eval L env
    rw [RExpr.matanFix_eval L env a (fun ob hob => h' ob (List.mem_append_left _ hob)),
      RExpr.matanFix_eval L env b (fun ob hob => h' ob (List.mem_append_right _ hob))]
  | .sub a b, h => by
    have h' : ∀ ob ∈ a.matanFix.obls ++ b.matanFix.obls, oblHolds L env ob := h
    show a.matanFix.eval L env - b.matanFix.eval L env = a.eval L env - b.eval L env
    rw [RExpr.matanFix_eval L env a (fun ob hob => h' ob (List.mem_append_left _ hob)),
      RExpr.matanFix_eval L env b (fun ob hob => h' ob (List.mem_append_right _ hob))]
  | .mul a b, h => by
    have h' : ∀ ob ∈ a.matanFix.obls ++ b.matanFix.obls, oblHolds L env ob := h
    show a.matanFix.eval L env * b.matanFix.eval L env = a.eval L env * b.eval L env
    rw [RExpr.matanFix_eval L env a (fun ob hob => h' ob (List.mem_append_left _ hob)),
      RExpr.matanFix_eval L env b (fun ob hob => h' ob (List.mem_append_right _ hob))]
  | .div a b, h => by
    have h' : ∀ ob ∈ a.matanFix.obls ++ b.matanFix.obls ++
        (if b.matanFix.closed = true then [] else [(false, b.matanFix)]), oblHolds L env ob := h
    show a.matanFix.eval L env / b.matanFix.eval L env = a.eval L env / b.eval L env
    rw [RExpr.matanFix_eval L env a (fun ob hob => h' ob
        (List.mem_append_left _ (List.mem_append_left _ hob))),
      RExpr.matanFix_eval L env b (fun ob hob => h' ob
        (List.mem_append_left _ (List.mem_append_right _ hob)))]
  | .neg a, h => by
    show -a.matanFix.eval L env = -a.eval L env
    rw [RExpr.matanFix_eval L env a h]
  | .pow a k, h => by
    show a.matanFix.eval L env ^ k = a.eval L env ^ k
    rw [RExpr.matanFix_eval L env a h]
  | .sqrt a, h => by
    have h' : ∀ ob ∈ a.matanFix.obls ++ (if a.matanFix.closed = true then [] else [(true, a.matanFix)]),
        oblHolds L env ob := h
    show Real.sqrt (a.matanFix.eval L env) = Real.sqrt (a.eval L env)
    rw [RExpr.matanFix_eval L env a (fun ob hob => h' ob (List.mem_append_left _ hob))]
  | .atan a, h => by
    show Real.arctan (a.matanFix.eval L env) = Real.arctan (a.eval L env)
    rw [RExpr.matanFix_eval L env a h]
  | .matan a, h => by
    by_cases hc : a.closed = true
    · have e : (RExpr.matan a).matanFix = .matan a := by simp only [RExpr.matanFix, hc, if_true]
      rw [e]
    · have hc' : a.closed = false := by simpa using hc
      have e : (RExpr.matan a).matanFix = .div (.atan (.sqrt a.matanFix)) (.sqrt a.matanFix) := by
        simp only [RExpr.matanFix, hc', Bool.false_eq_true, if_false]
      rw [e] at h ⊢
      have hmc : a.matanFix.closed = false := by rw [RExpr.matanFix_closed, hc']
      have h' : ∀ ob ∈ (a.matanFix.obls ++ (if a.matanFix.closed = true then [] else [(true, a.matanFix)])) ++
          (a.matanFix.obls ++ (if a.matanFix.closed = true then [] else [(true, a.matanFix)])) ++
          (if (RExpr.sqrt a.matanFix).closed = true then [] else [(false, RExpr.sqrt a.matanFix)]),
          oblHolds L env ob := h
      have hpos : oblHolds L env (true, a.matanFix) := by
        apply h'
        apply List.mem_append_left
        apply List.mem_append_left
        apply List.mem_append_right
        rw [hmc]
        simp
      have hpos' : 0 < a.matanFix.eval L env := by
        unfold oblHolds at hpos
        simpa using hpos
      have ha := RExpr.matanFix_eval L env a (fun ob hob => h' ob
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hob))))
      show Real.arctan (Real.sqrt (a.matanFix.eval L env)) / Real.sqrt (a.matanFix.eval L env) =
        Kepler.Nonlinear.matan (a.eval L env)
      rw [← ha, matan_of_pos hpos']
  | .sin a, h => by
    show Real.sin (a.matanFix.eval L env) = Real.sin (a.eval L env)
    rw [RExpr.matanFix_eval L env a h]
  | .cos a, h => by
    show Real.cos (a.matanFix.eval L env) = Real.cos (a.eval L env)
    rw [RExpr.matanFix_eval L env a h]
  | .call _ _, _ => rfl

/-- The derivative of a closed expression has the value `0`. -/
theorem RExpr.closed_diff_eval (L : ℕ → List ℝ → ℝ) (env : List ℝ) (i : ℕ) : ∀ e : RExpr, e.closed = true →
    (e.diff i).eval L env = 0
  | .var _, h => by simp [RExpr.closed] at h
  | .rat _ _ _, _ => qval_zero
  | .pi, _ => qval_zero
  | .hminus, _ => qval_zero
  | .add a b, h => by
    simp only [RExpr.closed, Bool.and_eq_true] at h
    show (a.diff i).eval L env + (b.diff i).eval L env = 0
    rw [RExpr.closed_diff_eval L env i a h.1, RExpr.closed_diff_eval L env i b h.2, add_zero]
  | .sub a b, h => by
    simp only [RExpr.closed, Bool.and_eq_true] at h
    show (a.diff i).eval L env - (b.diff i).eval L env = 0
    rw [RExpr.closed_diff_eval L env i a h.1, RExpr.closed_diff_eval L env i b h.2, sub_zero]
  | .mul a b, h => by
    simp only [RExpr.closed, Bool.and_eq_true] at h
    show (a.diff i).eval L env * b.eval L env + a.eval L env * (b.diff i).eval L env = 0
    rw [RExpr.closed_diff_eval L env i a h.1, RExpr.closed_diff_eval L env i b h.2]
    ring
  | .div a b, h => by
    simp only [RExpr.closed, Bool.and_eq_true] at h
    show ((a.diff i).eval L env * b.eval L env - a.eval L env * (b.diff i).eval L env) /
      (b.eval L env * b.eval L env) = 0
    rw [RExpr.closed_diff_eval L env i a h.1, RExpr.closed_diff_eval L env i b h.2]
    simp
  | .neg a, h => by
    show -(a.diff i).eval L env = 0
    rw [RExpr.closed_diff_eval L env i a h, neg_zero]
  | .pow a k, h => by
    show qval (false, k, 1) * a.eval L env ^ (k - 1) * (a.diff i).eval L env = 0
    rw [RExpr.closed_diff_eval L env i a h, mul_zero]
  | .sqrt a, h => by
    show (a.diff i).eval L env / (qval (false, 2, 1) * Real.sqrt (a.eval L env)) = 0
    rw [RExpr.closed_diff_eval L env i a h, zero_div]
  | .atan a, h => by
    show (a.diff i).eval L env / (qval (false, 1, 1) + a.eval L env * a.eval L env) = 0
    rw [RExpr.closed_diff_eval L env i a h, zero_div]
  | .matan _, _ => qval_zero
  | .sin a, h => by
    show Real.cos (a.eval L env) * (a.diff i).eval L env = 0
    rw [RExpr.closed_diff_eval L env i a h, mul_zero]
  | .cos a, h => by
    show -(Real.sin (a.eval L env) * (a.diff i).eval L env) = 0
    rw [RExpr.closed_diff_eval L env i a h, mul_zero, neg_zero]
  | .call _ _, h => by simp [RExpr.closed] at h

theorem getD_set_self (l : List ℝ) {i : ℕ} (h : i < l.length) (a : ℝ) : (l.set i a).getD i 0 = a := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_set_ne (l : List ℝ) {i j : ℕ} (h : i ≠ j) (a : ℝ) : (l.set i a).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

/-- **The derivative of an expression.** At a point where the conditions hold, the value of the expression as a
function of the variable `i` has the derivative `diff`. -/
theorem RExpr.hasDerivAt_eval (L : ℕ → List ℝ → ℝ) (env : List ℝ) (i : ℕ) (hi : i < env.length) (t : ℝ) :
    ∀ e : RExpr, e.diffable = true → (∀ ob ∈ e.obls, oblHolds L (env.set i t) ob) →
      HasDerivAt (fun s => e.eval L (env.set i s)) ((e.diff i).eval L (env.set i t)) t
  | .var j, _, _ => by
    by_cases hj : j = i
    · subst hj
      have e1 : (fun s => (RExpr.var j).eval L (env.set j s)) = fun s => s := by
        funext s
        rw [RExpr.eval]
        exact getD_set_self env hi s
      have e2 : ((RExpr.var j).diff j).eval L (env.set j t) = 1 := by
        have e3 : (RExpr.var j).diff j = .rat false 1 1 := by simp [RExpr.diff]
        rw [e3]
        exact qval_one
      rw [e1, e2]
      exact hasDerivAt_id t
    · have e1 : (fun s => (RExpr.var j).eval L (env.set i s)) = fun _ => env.getD j 0 := by
        funext s
        rw [RExpr.eval]
        exact getD_set_ne env (Ne.symm hj) s
      have e2 : ((RExpr.var j).diff i).eval L (env.set i t) = 0 := by
        have e3 : (RExpr.var j).diff i = .rat false 0 1 := by simp [RExpr.diff, hj]
        rw [e3]
        exact qval_zero
      rw [e1, e2]
      exact hasDerivAt_const t _
  | .rat ng n d, _, _ => by
    have e2 : ((RExpr.rat ng n d).diff i).eval L (env.set i t) = 0 := qval_zero
    rw [e2]
    exact hasDerivAt_const t _
  | .pi, _, _ => by
    have e2 : (RExpr.pi.diff i).eval L (env.set i t) = 0 := qval_zero
    rw [e2]
    exact hasDerivAt_const t _
  | .hminus, _, _ => by
    have e2 : (RExpr.hminus.diff i).eval L (env.set i t) = 0 := qval_zero
    rw [e2]
    exact hasDerivAt_const t _
  | .add a b, hd, hob => by
    simp only [RExpr.diffable, Bool.and_eq_true] at hd
    have hob' : ∀ ob ∈ a.obls ++ b.obls, oblHolds L (env.set i t) ob := hob
    have ha := RExpr.hasDerivAt_eval L env i hi t a hd.1 (fun ob h => hob' ob (List.mem_append_left _ h))
    have hb := RExpr.hasDerivAt_eval L env i hi t b hd.2 (fun ob h => hob' ob (List.mem_append_right _ h))
    exact ha.add hb
  | .sub a b, hd, hob => by
    simp only [RExpr.diffable, Bool.and_eq_true] at hd
    have hob' : ∀ ob ∈ a.obls ++ b.obls, oblHolds L (env.set i t) ob := hob
    have ha := RExpr.hasDerivAt_eval L env i hi t a hd.1 (fun ob h => hob' ob (List.mem_append_left _ h))
    have hb := RExpr.hasDerivAt_eval L env i hi t b hd.2 (fun ob h => hob' ob (List.mem_append_right _ h))
    exact ha.sub hb
  | .mul a b, hd, hob => by
    simp only [RExpr.diffable, Bool.and_eq_true] at hd
    have hob' : ∀ ob ∈ a.obls ++ b.obls, oblHolds L (env.set i t) ob := hob
    have ha := RExpr.hasDerivAt_eval L env i hi t a hd.1 (fun ob h => hob' ob (List.mem_append_left _ h))
    have hb := RExpr.hasDerivAt_eval L env i hi t b hd.2 (fun ob h => hob' ob (List.mem_append_right _ h))
    exact ha.mul hb
  | .div a b, hd, hob => by
    simp only [RExpr.diffable, Bool.and_eq_true] at hd
    have hob' : ∀ ob ∈ a.obls ++ b.obls ++ (if b.closed = true then [] else [(false, b)]),
        oblHolds L (env.set i t) ob := hob
    have ha := RExpr.hasDerivAt_eval L env i hi t a hd.1
      (fun ob h => hob' ob (List.mem_append_left _ (List.mem_append_left _ h)))
    by_cases hbc : b.closed = true
    · have hconst : ∀ s, b.eval L (env.set i s) = b.eval L (env.set i t) :=
        fun s => RExpr.closed_eval L _ _ b hbc
      have hDb : (b.diff i).eval L (env.set i t) = 0 := RExpr.closed_diff_eval L _ i b hbc
      have h1 := ha.div_const (b.eval L (env.set i t))
      have e1 : (fun s => (RExpr.div a b).eval L (env.set i s)) =
          fun s => a.eval L (env.set i s) / b.eval L (env.set i t) := by
        funext s
        show a.eval L (env.set i s) / b.eval L (env.set i s) = _
        rw [hconst s]
      have e2 : ((RExpr.div a b).diff i).eval L (env.set i t) =
          (a.diff i).eval L (env.set i t) / b.eval L (env.set i t) := by
        show ((a.diff i).eval L (env.set i t) * b.eval L (env.set i t) -
          a.eval L (env.set i t) * (b.diff i).eval L (env.set i t)) /
          (b.eval L (env.set i t) * b.eval L (env.set i t)) = _
        rw [hDb]
        by_cases hc : b.eval L (env.set i t) = 0
        · rw [hc]
          simp
        · field_simp
          ring
      rw [e1, e2]
      exact h1
    · have hb := RExpr.hasDerivAt_eval L env i hi t b hd.2
        (fun ob h => hob' ob (List.mem_append_left _ (List.mem_append_right _ h)))
      have hbn : b.eval L (env.set i t) ≠ 0 := by
        have h0 : oblHolds L (env.set i t) (false, b) := by
          apply hob'
          apply List.mem_append_right
          simp [hbc]
        unfold oblHolds at h0
        simpa using h0
      have h1 := ha.div hb hbn
      have e2 : ((RExpr.div a b).diff i).eval L (env.set i t) =
          ((a.diff i).eval L (env.set i t) * b.eval L (env.set i t) -
            a.eval L (env.set i t) * (b.diff i).eval L (env.set i t)) / b.eval L (env.set i t) ^ 2 := by
        show _ / (b.eval L (env.set i t) * b.eval L (env.set i t)) = _
        rw [sq]
        rfl
      rw [e2]
      exact h1
  | .neg a, hd, hob => by
    have ha := RExpr.hasDerivAt_eval L env i hi t a hd hob
    exact ha.neg
  | .pow a k, hd, hob => by
    have ha := RExpr.hasDerivAt_eval L env i hi t a hd hob
    have h1 := ha.pow k
    have e2 : ((RExpr.pow a k).diff i).eval L (env.set i t) =
        (k : ℝ) * a.eval L (env.set i t) ^ (k - 1) * (a.diff i).eval L (env.set i t) := by
      show qval (false, k, 1) * a.eval L (env.set i t) ^ (k - 1) * (a.diff i).eval L (env.set i t) = _
      rw [qval_nat]
    rw [e2]
    exact h1
  | .sqrt a, hd, hob => by
    have hob' : ∀ ob ∈ a.obls ++ (if a.closed = true then [] else [(true, a)]),
        oblHolds L (env.set i t) ob := hob
    by_cases hac : a.closed = true
    · have e1 : (fun s => (RExpr.sqrt a).eval L (env.set i s)) =
          fun _ => Real.sqrt (a.eval L (env.set i t)) := by
        funext s
        show Real.sqrt (a.eval L (env.set i s)) = _
        rw [RExpr.closed_eval L _ (env.set i t) a hac]
      have e2 : ((RExpr.sqrt a).diff i).eval L (env.set i t) = 0 := by
        show (a.diff i).eval L (env.set i t) / (qval (false, 2, 1) * Real.sqrt (a.eval L (env.set i t))) = 0
        rw [RExpr.closed_diff_eval L _ i a hac, zero_div]
      rw [e1, e2]
      exact hasDerivAt_const t _
    · have ha := RExpr.hasDerivAt_eval L env i hi t a hd
        (fun ob h => hob' ob (List.mem_append_left _ h))
      have hpos : 0 < a.eval L (env.set i t) := by
        have h0 : oblHolds L (env.set i t) (true, a) := by
          apply hob'
          apply List.mem_append_right
          simp [hac]
        unfold oblHolds at h0
        simpa using h0
      have h1 := ha.sqrt (ne_of_gt hpos)
      have e2 : ((RExpr.sqrt a).diff i).eval L (env.set i t) =
          (a.diff i).eval L (env.set i t) / (2 * Real.sqrt (a.eval L (env.set i t))) := by
        show _ / (qval (false, 2, 1) * Real.sqrt (a.eval L (env.set i t))) = _
        rw [qval_nat]
        norm_num
      rw [e2]
      exact h1
  | .atan a, hd, hob => by
    have ha := RExpr.hasDerivAt_eval L env i hi t a hd hob
    have h1 := ha.arctan
    have e2 : ((RExpr.atan a).diff i).eval L (env.set i t) =
        1 / (1 + a.eval L (env.set i t) ^ 2) * (a.diff i).eval L (env.set i t) := by
      show (a.diff i).eval L (env.set i t) /
        (qval (false, 1, 1) + a.eval L (env.set i t) * a.eval L (env.set i t)) = _
      rw [qval_one, sq]
      ring
    rw [e2]
    exact h1
  | .matan a, hd, _ => by
    have hac : a.closed = true := hd
    have e1 : (fun s => (RExpr.matan a).eval L (env.set i s)) =
        fun _ => Kepler.Nonlinear.matan (a.eval L (env.set i t)) := by
      funext s
      show Kepler.Nonlinear.matan (a.eval L (env.set i s)) = _
      rw [RExpr.closed_eval L _ (env.set i t) a hac]
    have e2 : ((RExpr.matan a).diff i).eval L (env.set i t) = 0 := qval_zero
    rw [e1, e2]
    exact hasDerivAt_const t _
  | .sin a, hd, hob => by
    have ha := RExpr.hasDerivAt_eval L env i hi t a hd hob
    exact ha.sin
  | .cos a, hd, hob => by
    have ha := RExpr.hasDerivAt_eval L env i hi t a hd hob
    have h1 := ha.cos
    have e2 : ((RExpr.cos a).diff i).eval L (env.set i t) =
        -Real.sin (a.eval L (env.set i t)) * (a.diff i).eval L (env.set i t) := by
      show -(Real.sin (a.eval L (env.set i t)) * (a.diff i).eval L (env.set i t)) = _
      ring
    rw [e2]
    exact h1
  | .call _ _, hd, _ => by simp [RExpr.diffable] at hd

/-- A property of all members of a list, from the property of its entries by number. -/
theorem forall_mem_of_getD {α : Type} {l : List α} {P : α → Prop} (d : α) {n : ℕ} (hlen : l.length = n)
    (h : ∀ j, j < n → P (l.getD j d)) : ∀ a ∈ l, P a := by
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  have h1 := h j (hlen ▸ hj)
  have e : l.getD j d = l[j] := by simp [List.getD_eq_getElem?_getD, hj]
  rw [e] at h1
  exact h1

/-! ## The corner of a box -/

/-- The six coordinates of a point. -/
def envOf (p : ℕ → ℝ) : List ℝ := [p 0, p 1, p 2, p 3, p 4, p 5]

theorem envOf_update (p : ℕ → ℝ) {k : ℕ} (hk : k < 6) (s : ℝ) :
    envOf (Function.update p k s) = (envOf p).set k s := by
  interval_cases k <;> simp [envOf, Function.update]

/-- One coordinate: if the derivative in the variable `k` is not positive on `[a, b]` (flag `true`), the value
does not decrease when the coordinate moves to `a`; if it is not negative (flag `false`), when it moves to
`b`. -/
theorem mono_step (L : ℕ → List ℝ → ℝ) (F : RExpr) (hF : F.diffable = true) (p : ℕ → ℝ) {k : ℕ}
    (hk : k < 6) {a b : ℝ} (hpa : a ≤ p k) (hpb : p k ≤ b) (flag : Bool)
    (hob : ∀ s, a ≤ s → s ≤ b → ∀ ob ∈ F.obls, oblHolds L (envOf (Function.update p k s)) ob)
    (hsign : ∀ s, a ≤ s → s ≤ b →
      if flag = true then (F.diff k).eval L (envOf (Function.update p k s)) ≤ 0
      else 0 ≤ (F.diff k).eval L (envOf (Function.update p k s))) :
    F.eval L (envOf p) ≤ F.eval L (envOf (Function.update p k (if flag = true then a else b))) := by
  have hlen : k < (envOf p).length := hk
  have hd : ∀ s, a ≤ s → s ≤ b → HasDerivAt (fun s => F.eval L ((envOf p).set k s))
      ((F.diff k).eval L ((envOf p).set k s)) s := by
    intro s h1 h2
    refine RExpr.hasDerivAt_eval L (envOf p) k hlen s F hF ?_
    rw [← envOf_update p hk s]
    exact hob s h1 h2
  have hself : envOf p = (envOf p).set k (p k) := by
    rw [← envOf_update p hk (p k), Function.update_eq_self]
  rw [envOf_update p hk]
  cases flag with
  | true =>
    simp only [if_true]
    have hneg : ∀ s ∈ Set.Icc a (p k), HasDerivAt (fun s => -F.eval L ((envOf p).set k s))
        (-(F.diff k).eval L ((envOf p).set k s)) s :=
      fun s hs => (hd s hs.1 (hs.2.trans hpb)).neg
    have h := le_of_hasDerivAt_nonneg (f := fun s => -F.eval L ((envOf p).set k s))
      (f' := fun s => -(F.diff k).eval L ((envOf p).set k s)) hpa hneg (fun s hs => by
        have h0 := hsign s hs.1 (hs.2.trans hpb)
        simp only [if_true] at h0
        rw [envOf_update p hk s] at h0
        linarith)
    have h' : -F.eval L ((envOf p).set k a) ≤ -F.eval L ((envOf p).set k (p k)) := h
    rw [← hself] at h'
    linarith
  | false =>
    simp only [Bool.false_eq_true, if_false]
    have hpos : ∀ s ∈ Set.Icc (p k) b, HasDerivAt (fun s => F.eval L ((envOf p).set k s))
        ((F.diff k).eval L ((envOf p).set k s)) s :=
      fun s hs => hd s (hpa.trans hs.1) hs.2
    have h := le_of_hasDerivAt_nonneg (f := fun s => F.eval L ((envOf p).set k s))
      (f' := fun s => (F.diff k).eval L ((envOf p).set k s)) hpb hpos (fun s hs => by
        have h0 := hsign s (hpa.trans hs.1) hs.2
        simp only [Bool.false_eq_true, if_false] at h0
        rw [envOf_update p hk s] at h0
        exact h0)
    have h' : F.eval L ((envOf p).set k (p k)) ≤ F.eval L ((envOf p).set k b) := h
    rw [← hself] at h'
    exact h'

/-- **The corner of a box.** If on the box `[lo, hi]` the conditions of `diff` hold and, for every variable
`k` with `lo k < hi k`, the derivative in `k` is not positive (flag `true`) or not negative (flag `false`), the
value at a point of the box is at most the value at the corner with the coordinates `lo k` (flag `true`) and
`hi k` (flag `false`). -/
theorem corner_le (L : ℕ → List ℝ → ℝ) (F : RExpr) (hF : F.diffable = true) (lo hi : ℕ → ℝ)
    (flags : ℕ → Bool)
    (hsign : ∀ k < 6, lo k = hi k ∨ ∀ p : ℕ → ℝ, (∀ j < 6, lo j ≤ p j ∧ p j ≤ hi j) →
      if flags k = true then (F.diff k).eval L (envOf p) ≤ 0 else 0 ≤ (F.diff k).eval L (envOf p))
    (hob : ∀ p : ℕ → ℝ, (∀ j < 6, lo j ≤ p j ∧ p j ≤ hi j) → ∀ ob ∈ F.obls, oblHolds L (envOf p) ob)
    (x : ℕ → ℝ) (hx : ∀ j < 6, lo j ≤ x j ∧ x j ≤ hi j) :
    F.eval L (envOf x) ≤ F.eval L (envOf fun j => if flags j = true then lo j else hi j) := by
  have hlh : ∀ j < 6, lo j ≤ hi j := fun j hj => (hx j hj).1.trans (hx j hj).2
  -- the point whose first `k` coordinates are those of the corner
  have key : ∀ k, k ≤ 6 → F.eval L (envOf x) ≤
      F.eval L (envOf fun j => if j < k then (if flags j = true then lo j else hi j) else x j) := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : (fun j => if j < 0 then (if flags j = true then lo j else hi j) else x j) = x := by
        funext j
        simp
      rw [e]
    | succ k ih =>
      intro hk
      have hk6 : k < 6 := hk
      refine (ih (Nat.le_of_succ_le hk)).trans ?_
      set p : ℕ → ℝ := fun j => if j < k then (if flags j = true then lo j else hi j) else x j with hp
      have hpbox : ∀ j < 6, lo j ≤ p j ∧ p j ≤ hi j := by
        intro j hj
        rw [hp]
        by_cases hjk : j < k
        · simp only [hjk, if_true]
          by_cases hf : flags j = true
          · simp only [hf, if_true]
            exact ⟨le_refl _, hlh j hj⟩
          · simp only [hf]
            exact ⟨hlh j hj, le_refl _⟩
        · simp only [hjk, if_false]
          exact hx j hj
      have hpk : p k = x k := by
        rw [hp]
        simp
      have hnext : (fun j => if j < k + 1 then (if flags j = true then lo j else hi j) else x j) =
          Function.update p k (if flags k = true then lo k else hi k) := by
        funext j
        by_cases hjk : j = k
        · subst hjk
          simp
        · rw [Function.update_of_ne hjk, hp]
          by_cases h1 : j < k
          · have h2 : j < k + 1 := Nat.lt_succ_of_lt h1
            simp [h1, h2]
          · have h2 : ¬ j < k + 1 := by omega
            simp [h1, h2]
      rw [hnext]
      have hupd : ∀ s, lo k ≤ s → s ≤ hi k → ∀ j < 6,
          lo j ≤ Function.update p k s j ∧ Function.update p k s j ≤ hi j := by
        intro s h1 h2 j hj
        by_cases hjk : j = k
        · subst hjk
          rw [Function.update_self]
          exact ⟨h1, h2⟩
        · rw [Function.update_of_ne hjk]
          exact hpbox j hj
      rcases hsign k hk6 with heq | hs
      · -- the variable is fixed
        have e : Function.update p k (if flags k = true then lo k else hi k) = p := by
          have hxk := hx k hk6
          have h1 : x k = lo k := le_antisymm (by rw [heq]; exact hxk.2) hxk.1
          have h2 : (if flags k = true then lo k else hi k) = p k := by
            rw [hpk, h1]
            split_ifs
            · rfl
            · exact heq.symm
          rw [h2, Function.update_eq_self]
        rw [e]
      · exact mono_step L F hF p hk6 (hpk ▸ (hx k hk6).1) (hpk ▸ (hx k hk6).2) (flags k)
          (fun s h1 h2 => hob _ (hupd s h1 h2)) (fun s h1 h2 => hs _ (hupd s h1 h2))
  have h6 := key 6 (le_refl 6)
  have e : envOf (fun j => if j < 6 then (if flags j = true then lo j else hi j) else x j) =
      envOf fun j => if flags j = true then lo j else hi j := by
    simp [envOf]
  rw [e] at h6
  exact h6

end Kepler.Nonlinear
