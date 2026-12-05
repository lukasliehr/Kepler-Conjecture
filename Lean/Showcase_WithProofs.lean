import Mathlib
import Kepler.Final
import Kepler.Analytic.Hales.Density

/-!
# The Kepler conjecture

Theorem 1 is the Kepler conjecture as stated by Hales: no packing of congruent balls in Euclidean three space has
density greater than that of the face-centered cubic packing; this density is `π / √18 ≈ 0.74`. Theorem 2 is the
quantitative form: for every packing of unit balls, the density in the ball of radius `r` about the origin exceeds
`π / √18` by at most `c / r`.

All definitions needed to read the statements are included here.
This companion supplies the complete proofs of the statements in `Showcase.lean`.
-/

noncomputable section

open MeasureTheory Metric Filter Real
open scoped Topology

namespace KeplerConjecture

/-- Three-dimensional Euclidean space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A packing of congruent balls of radius `R`, given by the set `V` of their centres: distinct centres have
distance at least `2R`, so the open balls `B(v, R)`, `v ∈ V`, are disjoint. -/
def IsBallPacking (R : ℝ) (V : Set R3) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, u ≠ v → 2 * R ≤ dist u v

/-- The density of the packing in the ball `B(x, r)`: the fraction of the volume of `B(x, r)` that the balls
`B(v, R)`, `v ∈ V`, cover. Here `volume` is the Lebesgue measure and `ball x r` is the open ball. -/
def ballDensity (R : ℝ) (V : Set R3) (x : R3) (r : ℝ) : ℝ :=
  (volume (ball x r ∩ ⋃ v ∈ V, ball v R)).toReal / (volume (ball x r)).toReal

/-- The density of the packing: the upper limit of its density in `B(x, r)` as `r → ∞`. The values of
`ballDensity` lie in `[0, 1]`, so `limsup` is the usual upper limit. -/
def packingDensity (R : ℝ) (V : Set R3) (x : R3) : ℝ :=
  limsup (ballDensity R V x) atTop

/-- The face-centred cubic packing of balls of radius `R`: the centres `R √2 (a, b, c)` with `a, b, c ∈ ℤ` and
`a + b + c` even. Here `!₂[x, y, z]` is the point of `R3` with coordinates `(x, y, z)`. -/
def fcc (R : ℝ) : Set R3 :=
  {p | ∃ a b c : ℤ, Even (a + b + c) ∧ p = (R * √2) • !₂[(a : ℝ), b, c]}

/-! ## The proofs

The proof in the folder `Kepler` has its own copies of these definitions: `Kepler.IsBallPacking`,
`Kepler.ballDensity`, `Kepler.packingDensity` and `Kepler.fcc` in `Kepler/StatementHales.lean`, and, for unit balls
and the origin, `Kepler.IsPacking` and `Kepler.density` in `Kepler/Statement.lean`. They agree with the definitions
above by definition: each `show` below states a theorem in the definitions of the proof, and Lean checks that it is
the statement above. -/

/-- **Theorem 1** (Hales, *A proof of the Kepler conjecture*, Ann. of Math. 162 (2005)). -/
theorem kepler_conjecture :
    (∀ R : ℝ, 0 < R → IsBallPacking R (fcc R)) ∧
    (∀ R : ℝ, 0 < R → ∀ x : R3, Tendsto (ballDensity R (fcc R) x) atTop (𝓝 (π / √18))) ∧
    (∀ R : ℝ, 0 < R → ∀ V : Set R3, IsBallPacking R V → ∀ x : R3,
      packingDensity R V x ≤ packingDensity R (fcc R) x) := by
  show Kepler.KeplerConjectureHales
  -- Theorem 1 follows from Theorem 2, `Kepler.kepler : Kepler.KeplerConjecture` (`Kepler/Final.lean`), by scaling
  -- and by the density of the face-centred cubic packing (`Kepler/Analytic/Hales/Density.lean`).
  exact Kepler.hales_of_kepler Kepler.kepler

/-- **Theorem 2** (Hales, *Dense Sphere Packings: A Blueprint for Formal Proofs*, Cambridge University Press
(2012)). -/
theorem kepler_conjecture_quantitative :
    ∀ V : Set R3, IsBallPacking 1 V →
      ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r → ballDensity 1 V 0 r ≤ π / √18 + c / r := by
  intro V hV
  show ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r → Kepler.density V r ≤ π / √18 + c / r
  -- `Kepler.kepler : Kepler.KeplerConjecture` (`Kepler/Final.lean`, Theorem 1.1 of the text), for the packing `V`
  -- with distances at least `2` (`Kepler.IsPacking V`).
  exact Kepler.kepler V (Kepler.isPacking_of_isBallPacking_one hV)

end KeplerConjecture

/-- info: 'KeplerConjecture.kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KeplerConjecture.kepler_conjecture

/-- info: 'KeplerConjecture.kepler_conjecture_quantitative' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms KeplerConjecture.kepler_conjecture_quantitative
