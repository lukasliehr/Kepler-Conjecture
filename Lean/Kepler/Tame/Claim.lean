import Kepler.Tame.Seed
import Kepler.Tame.Gen.All

/-!
# (C2) Tame plane graphs: the classification

`Gen/Top<M>_*.lean` (written by `certgen/tamegen.py`) have the theorems `seed<M>_explored`: the kernel has walked
the trees of the generation from the seeds of the series `M = 3, 4, 5, 6`. With `explored_sound` this is the
classification for the graphs of the generation.

What is not part of this theorem: that every tame plane graph arises in the generation (the completeness
theorem of the generation of Nipkow, Bauer and Schultz, for the choice of face and vertex of `Basic.lean`).
-/

namespace Kepler.Tame

/-- **Computation `comp:classification`, for the graphs of the generation.** A tame final graph that arises
from the seed of a series `M = 3, 4, 5, 6` by the steps of the generation is isomorphic to one of the 19,482
graphs of the list. -/
theorem classification {M : ℕ} (hM1 : 3 ≤ M) (hM2 : M ≤ 6) {g : PG} (hr : Reach M (seed M) g)
    (hf : isFinal g = true) (ht : Tame g) : ∃ k ph, k < archN ∧ isoOK g k ph = true := by
  have he : Explored M (seed M) := by
    interval_cases M
    · exact Gen.seed3_explored
    · exact Gen.seed4_explored
    · exact Gen.seed5_explored
    · exact Gen.seed6_explored
  obtain ⟨k, ph, h⟩ := explored_sound hM1 hM2 he (seed_WF M hM1 hM2) g hr hf ht
  have h13 := ht.nv13
  exact ⟨k, ph, iso_lt h (by omega), h⟩

end Kepler.Tame

#print axioms Kepler.Tame.explored_sound
#print axioms Kepler.Tame.classification
