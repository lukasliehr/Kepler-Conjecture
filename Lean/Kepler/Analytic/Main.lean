import Kepler.Analytic.Reduction
import Kepler.Analytic.Constants
import Kepler.Analytic.Geom.Girard

/-!
# The structure of the proof

The Kepler conjecture (`Kepler.KeplerConjecture`) follows from two theorems of the text:

* **`MainEstimate`** (Theorem `main-estimate`): `𝓛(V, v) = Σ_{w ∈ V, w ≠ v} L(|w - v| / 2) ≤ 12` for every
  packing `V` and every `v ∈ V`; proved in Sections 6 to 9 with the computations (C1) to (C3).
* **`NegligibleG`**: for every saturated packing `V` the function `G` of Lemma `accounting` with `f = L`,
  `G(v) = -vol Ω(V, v) + 8 m₁ - 8 m₂ 𝓛(V, v)`, is negligible; proved in Sections 4 and 5 (Marchal cells and the
  cell and cluster inequalities, Theorem `G`).

`kepler_of_main` is the end of Section 5 of the text: the main estimate makes `G` fcc-compatible (Lemma
`accounting` (1)), and Section 3 (`kepler_of_G`) gives the density bound.
-/

namespace Kepler

open MeasureTheory Metric
open scoped Real

/-- `𝓛(V, v) = Σ_{w ∈ V \ {v}} L(|w - v| / 2)` (only the points with `|w - v| < 2 h₀` contribute). -/
noncomputable def calL (V : Set R3) (v : R3) : ℝ := ∑ᶠ w ∈ V \ {v}, Lfun (dist w v / 2)

/-- **Theorem `main-estimate`.** -/
def MainEstimate : Prop := ∀ V : Set R3, IsPacking V → ∀ v ∈ V, calL V v ≤ 12

/-- The function `G` of Lemma `accounting` with `f = L`. -/
noncomputable def Gfun (V : Set R3) (v : R3) : ℝ :=
  -(volume (voronoi V v)).toReal + 8 * Ineq.mm1 - 8 * Ineq.mm2 * calL V v

/-- **Theorem `G` (negligibility).** For every saturated packing, `G` is negligible. -/
def NegligibleG : Prop := ∀ V : Set R3, IsPacking V → IsSaturated V → Negligible V (Gfun V)

/-- **Lemma `accounting` (1).** The main estimate makes `G` fcc-compatible. -/
theorem fcc_of_main (hM : MainEstimate) {V : Set R3} (hV : IsPacking V) : FccCompatible V (Gfun V) := by
  intro v hv
  have h12 := hM V hV v hv
  have hm2 := mm2_pos
  have hid := mm1_mm2
  unfold Gfun
  nlinarith

/-- **The Kepler conjecture follows from the main estimate and the negligibility of `G`.** -/
theorem kepler_of_main (hM : MainEstimate) (hN : NegligibleG) : KeplerConjecture :=
  kepler_of_G fun V hV hS => ⟨Gfun V, hN V hV hS, fcc_of_main hM hV⟩

end Kepler

#print axioms Kepler.kepler_of_main
#print axioms Kepler.dihV_eq_dihatn
#print axioms Kepler.solid_triCone
#print axioms Kepler.solid_wedgeA
