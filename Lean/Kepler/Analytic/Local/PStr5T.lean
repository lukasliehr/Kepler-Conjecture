import Kepler.Analytic.Local.PStr5M

/-!
# `P5str`: the straight vertex at a minimizer (Section 7, Lemma `straight vertices`)

* `ps5_rotB`: the reflection of `ps5_rotA`;
* **`ps5_Sterm`**: at a minimizer in the normal form with all diagonals `> 3.01`, `|v 0| = 2` or both edges at `v 0`
  are `2`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

theorem ps5_rotB {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l))) (hN : 2 < ‖v 0‖)
    (hB : dist (v 0) (v 1) = 2) : dist (v 4) (v 0) = 2 := by
  have e1 : dist (pr5 v 4) (pr5 v 0) = dist (v 0) (v 1) := by rw [pr5_4, pr5_0, pr5_dist, dist_comm]
  have e2 : dist (pr5 v 0) (pr5 v 1) = dist (v 4) (v 0) := by rw [pr5_0, pr5_1, pr5_dist, dist_comm]
  have := ps5_rotA h.refl (pr5_min h.mem hmin) (ps5_hsd_refl h.per hsd) (by rw [pr5_0, norm_neg]; exact hN)
    (by rw [e1, hB])
  rwa [e2] at this

/-- **The straight vertex at a minimizer**: `|v 0| = 2` or both edges at `v 0` are `2`. -/
theorem ps5_Sterm {m : ℕ} {v : ℕ → R3} {α β : ℝ} (h : P5NF m v α β)
    (hmin : ∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5)
    (hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l))) :
    ‖v 0‖ = 2 ∨ (dist (v 4) (v 0) = 2 ∧ dist (v 0) (v 1) = 2) := by
  by_cases hN : ‖v 0‖ = 2
  · exact Or.inl hN
  have hN' : 2 < ‖v 0‖ := lt_of_le_of_ne (h.nrm 0).1 (Ne.symm hN)
  right
  rcases ps5_radial h hmin hsd with h0 | hA | hB
  · exact absurd h0 hN
  · exact ⟨hA, ps5_rotA h hmin hsd hN' hA⟩
  · exact ⟨ps5_rotB h hmin hsd hN' hB, hB⟩

end Kepler

#print axioms Kepler.ps5_Sterm
