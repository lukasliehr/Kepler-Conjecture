import Kepler.Nonlinear.Lib

/-!
# (C1) Nonlinear inequalities: the axioms of the theorems of the checker

The build prints the axioms on which the theorems of the checker depend: the theorem of an entry
(`entry_sound`, and `xentry_sound` for extended programs), the comparison of a program with a body
(`validate_sound`), the statement of an entry (`entry_statement`, `xentry_statement`) and the library of the
functions (`Lib.lib_ok`). They are `propext`, `Classical.choice` and `Quot.sound`: no `sorryAx`, no
`Lean.ofReduceBool` (the axiom of `native_decide`). Every generated statement `ineq` prints its axioms in its
own module.
-/

#print axioms Kepler.Nonlinear.entry_sound
#print axioms Kepler.Nonlinear.xentry_sound
#print axioms Kepler.Nonlinear.validate_sound
#print axioms Kepler.Nonlinear.entry_statement
#print axioms Kepler.Nonlinear.xentry_statement
#print axioms Kepler.Nonlinear.Lib.lib_ok
