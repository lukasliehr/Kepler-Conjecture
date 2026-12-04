import Kepler.Nonlinear.MatanReal
import CAP.TaylorModel.Comp

/-!
# (C1) Nonlinear inequalities: expressions

The bodies of the entries of the list are expressions in the six variables, rational numbers, `π`, the number
`hminus`, the four operations of arithmetic, powers, square roots, arc tangents, `matan`, sines, cosines, and
calls of the functions of the library (`Lib.lean`). `RExpr` is the type of these expressions and `RExpr.eval`
their real value, for a table `L` of the real functions of the library and the values `env` of the variables.

A function of the library is itself given by an expression in its arguments (`var i` is the argument `i`), and
the comparison of a program of the checker with a body (`Validate.lean`) evaluates calls by these expressions.
-/

namespace Kepler.Nonlinear

open CAP.TaylorModel (qval)

/-- An expression. -/
inductive RExpr where
  /-- the variable `i` (in a body: `x_(i+1)`; in a function of the library: the argument `i`) -/
  | var (i : Nat)
  /-- the rational number `± n / d` -/
  | rat (ng : Bool) (n d : Nat)
  | pi
  | hminus
  | add (a b : RExpr)
  | sub (a b : RExpr)
  | mul (a b : RExpr)
  | div (a b : RExpr)
  | neg (a : RExpr)
  | pow (a : RExpr) (k : Nat)
  | sqrt (a : RExpr)
  | atan (a : RExpr)
  | matan (a : RExpr)
  | sin (a : RExpr)
  | cos (a : RExpr)
  /-- the function `f` of the library at the arguments `args` -/
  | call (f : Nat) (args : List RExpr)

mutual
/-- The real value of an expression. -/
noncomputable def RExpr.eval (L : ℕ → List ℝ → ℝ) (env : List ℝ) : RExpr → ℝ
  | .var i => env.getD i 0
  | .rat ng n d => qval (ng, n, d)
  | .pi => Real.pi
  | .hminus => Kepler.Nonlinear.hminus
  | .add a b => a.eval L env + b.eval L env
  | .sub a b => a.eval L env - b.eval L env
  | .mul a b => a.eval L env * b.eval L env
  | .div a b => a.eval L env / b.eval L env
  | .neg a => -a.eval L env
  | .pow a k => a.eval L env ^ k
  | .sqrt a => Real.sqrt (a.eval L env)
  | .atan a => Real.arctan (a.eval L env)
  | .matan a => Kepler.Nonlinear.matan (a.eval L env)
  | .sin a => Real.sin (a.eval L env)
  | .cos a => Real.cos (a.eval L env)
  | .call f args => L f (RExpr.evals L env args)
/-- The real values of a list of expressions. -/
noncomputable def RExpr.evals (L : ℕ → List ℝ → ℝ) (env : List ℝ) : List RExpr → List ℝ
  | [] => []
  | a :: as => a.eval L env :: RExpr.evals L env as
end

/-- The expressions of the functions of a library compute the real functions of the table. -/
def LibOK (lib : List RExpr) (L : ℕ → List ℝ → ℝ) : Prop :=
  ∀ (f : ℕ) (b : RExpr), lib[f]? = some b → ∀ args : List ℝ, b.eval L args = L f args

end Kepler.Nonlinear
