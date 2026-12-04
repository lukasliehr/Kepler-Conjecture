import Lean
import Kepler.Nonlinear.Kernel

/-!
# (C1) Nonlinear inequalities: equality by reduction in the kernel

`kernel_rfl` closes a goal `a = b` with the term `Eq.refl a`. The elaborator does not compare `a` and `b`; the
kernel does, when it checks the theorem, by reduction. It is used for the equality of the two forms of a program:
the term with one bound variable for each register, and `run` on the list of instructions. Both sides contain
the models of the variables as free variables, so the kernel unfolds `run` and `step` on the list and compares
the operations; no number is computed.
-/

namespace Kepler.Nonlinear

open Lean Elab Tactic Meta in
/-- Closes `a = b` with `Eq.refl a`, leaving the comparison to the kernel. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, a, _) := t.eq? | throwError "kernel_rfl: the goal is not an equality"
  g.assign (← mkEqRefl a)

end Kepler.Nonlinear
