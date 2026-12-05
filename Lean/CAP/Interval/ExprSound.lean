module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import CAP.Interval.SeriesSound
public import CAP.Interval.Series
public import Mathlib.Analysis.SpecialFunctions.Exp
public import CAP.Interval.Expr

/-!
# The value of an expression

`Ex.eval ρ e` is the real number of the expression `e` for the values `ρ` of the variables.
-/

@[expose] public section

namespace CAP.Interval

/-- The real number of an expression. -/
noncomputable def Ex.eval (ρ : ℕ → ℝ) : Ex → ℝ
  | .var i => ρ i
  | .nat n => (n : ℝ)
  | .rat a d => (a : ℝ) / (d : ℝ)
  | .pi => Real.pi
  | .fact n => (n.factorial : ℝ)
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ
  | .div a b => a.eval ρ / b.eval ρ
  | .pow a n => a.eval ρ ^ n
  | .sqrt a _ => Real.sqrt (a.eval ρ)
  | .cos a => Real.cos (a.eval ρ)
  | .sin a => Real.sin (a.eval ρ)
  | .max a b => Max.max (a.eval ρ) (b.eval ρ)
  | .e => Real.exp 1
  | .log a _ => Real.log (a.eval ρ)
  | .asin a _ _ => Real.arcsin (a.eval ρ)
  | .expn a => Real.exp (-(a.eval ρ))

end CAP.Interval
