import Kepler.Tame.Claim
import Kepler.Tame.Gen.LinkAll
import Kepler.LP.Sound

/-!
# (C2) and (C3) together

`Gen/LinkAll.lean` (an evaluation): the graph with the number `k` of the list of `Archive.lean` is the graph
`Kepler.LP.Gen.g<k>` of the linear programs, which is checked there. So a tame final graph of the generation is
isomorphic to a graph whose linear programs are refuted.
-/

namespace Kepler.Tame

/-- **The classification and the linear programs.** A tame final graph `g` that arises from the seed of a
series `M = 3, 4, 5, 6` is isomorphic (`isoOK`) to the graph `k` of the list; this graph is given by a list `a`
of faces (`archNum a = arch k`), and the branch without data of `a` is refuted (Computation `comp:lp`). -/
theorem tame_refuted {M : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6) {g : PG} (hr : Reach M (seed M) g)
    (hf : isFinal g = true) (ht : Tame g) :
    ∃ k ph a, isoOK g k ph = true ∧ archNum a = arch k ∧ Kepler.LP.Refutable (Kepler.LP.init a) := by
  obtain ⟨k, ph, hk, h⟩ := classification hM1 hM2 hr hf ht
  obtain ⟨a, ha, hc⟩ := Gen.link_all k hk
  exact ⟨k, ph, a, h, ha, Kepler.LP.refutable_of_checked hc⟩

end Kepler.Tame

#print axioms Kepler.Tame.tame_refuted
