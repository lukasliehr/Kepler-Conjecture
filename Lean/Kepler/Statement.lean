import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The statement of the Kepler conjecture

This module contains the statement and nothing else, so that it can be read without the proof. It is Theorem 1.1
of the text (`AnalyticArguments/sections/s1_intro.tex`):

A *packing* is a set `V ⊆ ℝ³` with `|u - v| ≥ 2` for all distinct `u, v ∈ V`, that is, the set of the centres
of balls of radius `1` with disjoint interiors. The density of `V` in the ball `B(0, r)` is the part of the
volume of `B(0, r)` that the balls `B(v, 1)`, `v ∈ V`, cover.

**Kepler conjecture.** For every packing `V` there is a constant `c` with
`δ(V, r) ≤ π / √18 + c / r` for all `r ≥ 1`.

The volume is the Lebesgue measure of `EuclideanSpace ℝ (Fin 3)`, and `Metric.ball` is the open ball.
-/

namespace Kepler

open MeasureTheory Metric

/-- The space `ℝ³` with the Euclidean distance. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A packing: distinct points have distance at least `2`. -/
def IsPacking (V : Set R3) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, u ≠ v → 2 ≤ dist u v

/-- The density of `V` in the ball of radius `r` around the origin: the volume of the part of the ball that the
unit balls around the points of `V` cover, divided by the volume of the ball. -/
noncomputable def density (V : Set R3) (r : ℝ) : ℝ :=
  (volume (ball (0 : R3) r ∩ ⋃ v ∈ V, ball v 1)).toReal / (volume (ball (0 : R3) r)).toReal

/-- **The Kepler conjecture**: no packing of balls of equal size in space has a density above `π / √18`, the
density of the face-centred cubic packing. -/
def KeplerConjecture : Prop :=
  ∀ V : Set R3, IsPacking V → ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r → density V r ≤ Real.pi / Real.sqrt 18 + c / r

end Kepler
