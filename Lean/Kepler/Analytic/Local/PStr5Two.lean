import Kepler.Analytic.Local.PStr5A

/-!
# `P5str`: the split into one and two straight vertices (Section 7)

In the normal form of `P5str` (`Local/PStr5A.lean`: a minimizer `v` of `τ` on `PG 5 loP (hiS m) 3.01` whose vertex
`v 0` is straight, `v 0 = α v 4 + β v 1` with `α, β > 0`; the distinguished edge of `5M2` is the edge `n` with
`(n + m) % 5 = 0`):

* **`P5Two`**: if a second corner determinant vanishes (`v 1`, `v 2`, `v 3` or `v 4` straight as well, the planar
  case included), then `τ ≥ 0.616`;
* **`P5One`**: if `v 0` is the only straight vertex (the other four corner determinants are positive, i.e. the
  quadrilateral `(v 1, v 2, v 3, v 4)` is strictly convex), then `τ ≥ 0.616`;
* **`p5str_of_parts`**: `P5str` from `P5One` and `P5Two`.

Tools: `ps5_tau` (`τ(v) = τ(v 1, …, v 4) + (ρ(|v 0|) - 1) π - σ₀`), `ps5_planar` (all corner determinants zero:
`τ ≥ 1`), `ps_far` / `ps_beyond` (`Local/PStr5G.lean`: the neighbours of a straight vertex are at distance `> 3.01`,
and it lies beyond their chord), `ps_cone` / `ps_straight` / `ps_tau_remove` (`Local/PStrBase.lean`),
`ps5_split02` (`Local/PStr5S.lean`: the slice along `v 0 v 2`).
-/

namespace Kepler

/-- **Two straight vertices** in the normal form of `P5str`. -/
def P5Two : Prop :=
  ∀ (m : ℕ), ∀ v ∈ PG 5 loP (hiS m) 3.01, (∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5) →
    ∀ α β : ℝ, 0 < α → 0 < β → v 0 = α • v 4 + β • v 1 →
    (det3 (v 0) (v 1) (v 2) = 0 ∨ det3 (v 1) (v 2) (v 3) = 0 ∨ det3 (v 2) (v 3) (v 4) = 0 ∨
      det3 (v 3) (v 4) (v 0) = 0) → 0.616 ≤ tauD v 5

/-- **One straight vertex** in the normal form of `P5str`. -/
def P5One : Prop :=
  ∀ (m : ℕ), ∀ v ∈ PG 5 loP (hiS m) 3.01, (∀ w ∈ PG 5 loP (hiS m) 3.01, tauD v 5 ≤ tauD w 5) →
    ∀ α β : ℝ, 0 < α → 0 < β → v 0 = α • v 4 + β • v 1 →
    0 < det3 (v 0) (v 1) (v 2) → 0 < det3 (v 1) (v 2) (v 3) → 0 < det3 (v 2) (v 3) (v 4) →
      0 < det3 (v 3) (v 4) (v 0) → 0.616 ≤ tauD v 5

/-- **`P5str` from the cases of one and of two straight vertices.** -/
theorem p5str_of_parts (h1 : P5One) (h2 : P5Two) : P5str := by
  refine p5str_of_N fun m _ _ v hv hmin α β hα hβ h0 => ?_
  have hdet := hv.2.2.2.2
  have d0 : 0 ≤ det3 (v 0) (v 1) (v 2) := hdet 0 2 le_rfl (by norm_num)
  have d1 : 0 ≤ det3 (v 1) (v 2) (v 3) := hdet 1 2 le_rfl (by norm_num)
  have d2 : 0 ≤ det3 (v 2) (v 3) (v 4) := hdet 2 2 le_rfl (by norm_num)
  have d3 : 0 ≤ det3 (v 3) (v 4) (v 0) := by
    have h := hdet 3 2 le_rfl (by norm_num)
    have v5 : v 5 = v 0 := by simpa using hv.1 0
    rwa [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 2 = 5 from rfl, v5] at h
  by_cases hz : det3 (v 0) (v 1) (v 2) = 0 ∨ det3 (v 1) (v 2) (v 3) = 0 ∨ det3 (v 2) (v 3) (v 4) = 0 ∨
      det3 (v 3) (v 4) (v 0) = 0
  · exact h2 m v hv hmin α β hα hβ h0 hz
  · push Not at hz
    obtain ⟨z0, z1, z2, z3⟩ := hz
    exact h1 m v hv hmin α β hα hβ h0 (lt_of_le_of_ne d0 (Ne.symm z0)) (lt_of_le_of_ne d1 (Ne.symm z1))
      (lt_of_le_of_ne d2 (Ne.symm z2)) (lt_of_le_of_ne d3 (Ne.symm z3))

end Kepler

#print axioms Kepler.p5str_of_parts
