module

public import CAP.Interval.Series

/-!
# Expressions (`Init` only)

`Ex`: the expressions in natural numbers, quotients of natural numbers, factorials, `π`, `e`, variables, sums,
differences, products, quotients, powers, square roots, cosines, sines, maxima, logarithms, inverse sines and
exponentials `exp(-a)`. Their values are `Ex.eval` (`ExprSound.lean`).
-/

@[expose] public section

namespace CAP.Interval

/-- An expression. -/
inductive Ex where
  /-- the variable `i` -/
  | var (i : Nat)
  /-- a natural number -/
  | nat (n : Nat)
  /-- the quotient `a / d` of natural numbers -/
  | rat (a d : Nat)
  /-- `π` -/
  | pi
  /-- the factorial of `n` -/
  | fact (n : Nat)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | div (a b : Ex)
  /-- the power with the exponent `n` -/
  | pow (a : Ex) (n : Nat)
  /-- the square root (`t` is a witness for a computation of it; the value ignores it) -/
  | sqrt (a : Ex) (t : Nat)
  | cos (a : Ex)
  | sin (a : Ex)
  /-- the maximum -/
  | max (a b : Ex)
  /-- `e` -/
  | e
  /-- the logarithm (`N` is a number of terms of its series for a computation; the value ignores it) -/
  | log (a : Ex) (N : Nat)
  /-- the inverse sine (`(w, ρ)` is a witness for a computation of it; the value ignores it) -/
  | asin (a : Ex) (w ρ : Nat)
  /-- `exp (-a)` -/
  | expn (a : Ex)

end CAP.Interval
