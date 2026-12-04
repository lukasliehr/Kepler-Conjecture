import Kepler.LP.Sound
import Kepler.LP.Gen.All

/-!
# (C3) Linear programs: the claim

`Gen/All.lean` (written by `certgen/lpgen.py`) has the list `Gen.archive` of the graphs, in parts, and the
theorem that every graph of the list is checked by the kernel. With the soundness of the test of a leaf
(`Sound.lean`) this is Computation `comp:lp` of the text: every graph of the list is refuted.
-/

namespace Kepler.LP

/-- **Computation `comp:lp`.** For every graph of the list, the branch without data has a finite tree of
branches, obtained by the deductions and the split rules, every leaf of which is contradictory or has an
infeasible linear program. -/
theorem lp_claim : ∀ l, l ∈ Gen.archive → ∀ g, g ∈ l → Refutable (init g) :=
  fun l hl g hg => refutable_of_checked (Gen.archive_checked l hl g hg)

end Kepler.LP

#print axioms Kepler.LP.farkas_sound
#print axioms Kepler.LP.lp_claim
