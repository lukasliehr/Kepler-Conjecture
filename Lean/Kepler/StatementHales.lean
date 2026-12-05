import Kepler.Statement

/-!
# The Kepler conjecture as stated by Hales

T. C. Hales, *A proof of the Kepler conjecture*, Ann. of Math. 162 (2005), Theorem 1.1:

> No packing of congruent balls in Euclidean three space has density greater than that of the face-centered cubic
> packing. This density is `π / √18 ≈ 0.74`.

This module contains the definitions and the statement only, so that it can be read without the proof.

* A packing of congruent balls of radius `R > 0` is given by the set `V` of their centres; any two centres have
  distance at least `2R`, i.e. the open balls `B(v, R)`, `v ∈ V`, are disjoint (`IsBallPacking`).
* Its density in the ball `B(x, r)` is the part of the volume of `B(x, r)` that the balls `B(v, R)` cover
  (`ballDensity`), and the density of the packing is the upper limit of this as `r → ∞` (`packingDensity`). The
  values of `ballDensity` lie in `[0, 1]`, so `limsup` is the usual upper limit.
* The face-centred cubic packing of balls of radius `R` has the centres `R √2 (a, b, c)` with `a, b, c ∈ ℤ` and
  `a + b + c` even (`fcc`).

`KeplerConjectureHales` states: the face-centred cubic packing is a packing, its density in `B(x, r)` tends to
`π / √18`, and no packing has a larger density, for every radius `R` and every centre `x`. It follows from the
quantitative form `Kepler.KeplerConjecture` of `Kepler/Statement.lean` by `Kepler.hales_of_kepler`
(`Kepler/Analytic/Hales/Density.lean`). The two forms are Theorems 1 and 2 of `Showcase.lean`, proved in
`Showcase_WithProofs.lean`.
-/

namespace Kepler

open MeasureTheory Metric Filter
open scoped Topology

/-- A packing of congruent balls of radius `R`, given by the set `V` of their centres: any two centres have distance
at least `2R`, that is, the open balls `B(v, R)`, `v ∈ V`, are disjoint. -/
def IsBallPacking (R : ℝ) (V : Set R3) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, u ≠ v → 2 * R ≤ dist u v

/-- The density of the packing in the ball `B(x, r)`: the volume of the part of `B(x, r)` that the balls `B(v, R)`,
`v ∈ V`, cover, divided by the volume of `B(x, r)`. -/
noncomputable def ballDensity (R : ℝ) (V : Set R3) (x : R3) (r : ℝ) : ℝ :=
  (volume (ball x r ∩ ⋃ v ∈ V, ball v R)).toReal / (volume (ball x r)).toReal

/-- The density of the packing: the upper limit of its density in `B(x, r)` as `r → ∞`. -/
noncomputable def packingDensity (R : ℝ) (V : Set R3) (x : R3) : ℝ :=
  limsup (ballDensity R V x) atTop

/-- The face-centred cubic packing of balls of radius `R`: the centres `R √2 (a, b, c)` with `a, b, c ∈ ℤ` and
`a + b + c` even. -/
def fcc (R : ℝ) : Set R3 :=
  {p | ∃ a b c : ℤ, Even (a + b + c) ∧ p = (R * Real.sqrt 2) • WithLp.toLp 2 ![(a : ℝ), b, c]}

/-- **The Kepler conjecture** as stated by Hales: no packing of congruent balls in Euclidean three space has density
greater than that of the face-centred cubic packing, and this density is `π / √18`. -/
def KeplerConjectureHales : Prop :=
  (∀ R : ℝ, 0 < R → IsBallPacking R (fcc R)) ∧
  (∀ R : ℝ, 0 < R → ∀ x : R3, Tendsto (ballDensity R (fcc R) x) atTop (𝓝 (Real.pi / Real.sqrt 18))) ∧
  (∀ R : ℝ, 0 < R → ∀ V : Set R3, IsBallPacking R V → ∀ x : R3,
    packingDensity R V x ≤ packingDensity R (fcc R) x)

end Kepler
