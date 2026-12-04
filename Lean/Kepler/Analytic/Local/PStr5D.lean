import Kepler.Analytic.Local.PStr5C

/-!
# `P5str`: a diagonal `≤ 3.01` at a pentagon with one straight vertex (Section 7)

**`ps5_cut`**: in the normal form `P5NF`, if some diagonal is `≤ 3.01`, then `τ ≥ 0.616`: the diagonals `v 0 v 2`,
`v 2 v 4` by `ps5_cut02`, `ps5_cut24`, the diagonals `v 0 v 3`, `v 1 v 3` by the same lemmas for the reflection `pr5`,
and `v 1 v 4 > 3.01` by `ps_far`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- **A diagonal `≤ 3.01`** at a pentagon with one straight vertex. -/
theorem ps5_cut (h057 : Ineq.Entry0057) (h132 : Ineq.Entry0132) (hM6 : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4)
    (hM7 : ∀ x ∈ QG lo7 hi7 3.01, 0.513 ≤ tauD x 4) (hM8 : ∀ x ∈ QG lo8 hi8 3.01, 0.513 ≤ tauD x 4)
    {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β)
    (hc : dist (v 0) (v 2) ≤ 3.01 ∨ dist (v 1) (v 3) ≤ 3.01 ∨ dist (v 2) (v 4) ≤ 3.01 ∨ dist (v 0) (v 3) ≤ 3.01 ∨
      dist (v 1) (v 4) ≤ 3.01) : 0.616 ≤ tauD v 5 := by
  have hr := h.refl
  have hτ : tauD (pr5 v) 5 = tauD v 5 := pr5_tauD h.per
  rcases hc with c | c | c | c | c
  · exact ps5_cut02 h057 h132 hM6 hM7 hM8 h (le_antisymm c (h.diag 0))
  · have e : dist (pr5 v 2) (pr5 v 4) = 3.01 := by
      rw [pr5_2, pr5_4, pr5_dist, dist_comm]
      exact le_antisymm c (h.diag 1)
    rw [← hτ]
    exact ps5_cut24 h057 h132 hM6 hM7 hM8 hr e
  · exact ps5_cut24 h057 h132 hM6 hM7 hM8 h (le_antisymm c (h.diag 2))
  · have e : dist (pr5 v 0) (pr5 v 2) = 3.01 := by
      rw [pr5_0, pr5_2, pr5_dist]
      exact le_antisymm c (h.diag3 0)
    rw [← hτ]
    exact ps5_cut02 h057 h132 hM6 hM7 hM8 hr e
  · exfalso
    have hf := ps_far h.ha h.hb h.str (h.nrm 4) (h.nrm 1) (h.nrm 0)
      (by rw [dist_comm]; exact h.e40.1) (h.edge 0).1
    rw [dist_comm] at hf
    linarith

end Kepler

#print axioms Kepler.ps5_cut
