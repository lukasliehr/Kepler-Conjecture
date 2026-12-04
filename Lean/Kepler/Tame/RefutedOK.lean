import Kepler.Tame.Claim
import Kepler.Tame.Gen.LinkOKAll
import Kepler.LP.Sound

/-!
# (C2) and (C3) together, with the bounds on the list graph

`tame_refuted` (`Refuted.lean`) with one more conclusion: the list graph `a` passes `Kepler.Glue.listOK` (every
face has at most `6` nodes, all below `16`, and there are fewer than `256` faces), the hypotheses `ha6`, `ha256` of
`Kepler.realizes_of_final` (via `Kepler.Glue.listOK_spec`). The test is an evaluation in the kernel for every graph
`Kepler.LP.Gen.g<k>` (`Gen/LinkOK*.lean`, written by `certgen/tamegen.py linkok`, on the server of the runs).
-/

namespace Kepler.Tame

/-- **The classification and the linear programs, with the bounds on the list graph.** A tame final graph `g`
that arises from the seed of a series `M = 3, 4, 5, 6` is isomorphic (`isoOK`) to the graph `k` of the list; this
graph is given by a list `a` of faces (`archNum a = arch k`) that passes `Kepler.Glue.listOK`, and the branch
without data of `a` is refuted (Computation `comp:lp`). -/
theorem tame_refuted_ok {M : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6) {g : PG} (hr : Reach M (seed M) g)
    (hf : isFinal g = true) (ht : Tame g) :
    ∃ k ph a, isoOK g k ph = true ∧ archNum a = arch k ∧ Kepler.LP.Refutable (Kepler.LP.init a) ∧
      Kepler.Glue.listOK a = true := by
  obtain ⟨k, ph, hk, h⟩ := classification hM1 hM2 hr hf ht
  obtain ⟨a, ha, hc, hok⟩ := Gen.link_all_ok k hk
  exact ⟨k, ph, a, h, ha, Kepler.LP.refutable_of_checked hc, hok⟩

end Kepler.Tame

#print axioms Kepler.Tame.tame_refuted_ok
