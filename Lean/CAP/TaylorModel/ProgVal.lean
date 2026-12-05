module

public import CAP.TaylorModel.Trig
public import CAP.TaylorModel.Core2
public import CAP.Interval.Expr
public import CAP.TaylorModel.TrigSound
public import CAP.TaylorModel.Comp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import CAP.Interval.ExprSound
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The values of a list of expressions

`progVal`: the values of a list of expressions (`Ex`) in which each expression may use the earlier ones as
variables.
-/

@[expose] public section

namespace CAP.TaylorModel

open CAP.Interval (Ex)
open MeasureTheory

variable {N S B W : ℕ}

/-- The values of a list of expressions that use the earlier ones as variables, for values of the variables. -/
noncomputable def progVal : List Ex → ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [], _, v => v
  | t :: l, n, v => progVal l (n + 1) (fun i => if i = n then t.eval v else v i)

end CAP.TaylorModel
