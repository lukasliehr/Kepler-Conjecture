import Kepler.Analytic.Geom.ConvPoly
import Kepler.Analytic.Annulus.Graph

/-!
# Theorem `main-local` of the text (Section 7): the statement

A polygon is a `k`-periodic sequence `x : ℕ → R3`. Its interior angle at `x (i+1)` is
`azim (x (i+1)) (x (i+2)) (x i)` (as for the faces of a plane graph, `GGraph.cornerA`), and

  `τ(x) = Σ_{i<k} ρ(|x (i+1)|) ∠_{i+1} - (π + σ₀)(k - 2)`   (`tauP`).

`LFan x k`: the vertices lie in `𝔹` (norms in `[2, 2h0]`), are pairwise at distance `≥ 2`, and their radial
projections are the vertices of a strictly convex spherical polygon in counterclockwise order (`ConvPoly`). These
are the nonreflexive local fans of the text with all interior angles `< π`; the faces of the plane graph of a
contravening packing and the pieces of Section 9 are of this kind. `MainLocal` is Theorem `main-local` for them
(the text proves it for all nonreflexive local fans); parts (3) and (4) are stated with the protracted edge at
`x 0 x 1`.
-/

namespace Kepler

open scoped Real RealInnerProductSpace

/-- `τ` of a polygon. -/
noncomputable def tauP (x : ℕ → R3) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, rho ‖x (i + 1)‖ * azim (x (i + 1)) (x (i + 2)) (x i) - (π + Ineq.sol0) * (k - 2)

/-- A nonreflexive local fan with all interior angles `< π`. -/
structure LFan (x : ℕ → R3) (k : ℕ) : Prop where
  conv : ConvPoly x k
  norm_ge : ∀ i, 2 ≤ ‖x i‖
  norm_le : ∀ i, ‖x i‖ ≤ 2 * h0
  sep : ∀ i j, i < k → j < k → i ≠ j → 2 ≤ dist (x i) (x j)

/-- All diagonals (pairs of vertices that are not cyclically adjacent) have length at least `c`. -/
def DiagGe (x : ℕ → R3) (k : ℕ) (c : ℝ) : Prop :=
  ∀ i j, i + 2 ≤ j → j < k → ¬ (i = 0 ∧ j + 1 = k) → c ≤ dist (x i) (x j)

/-- All edges are standard (`≤ 2h0`; they are `≥ 2` by `LFan.sep`). -/
def EdgesStd (x : ℕ → R3) : Prop := ∀ i, dist (x i) (x (i + 1)) ≤ 2 * h0

/-- The edge `x 0 x 1` is protracted, the others are standard. -/
def EdgesPro (x : ℕ → R3) (k : ℕ) : Prop :=
  2 * h0 ≤ dist (x 0) (x 1) ∧ dist (x 0) (x 1) ≤ √8 ∧ ∀ i, 1 ≤ i → i < k → dist (x i) (x (i + 1)) ≤ 2 * h0

/-- The constants `d(k)` of Theorem `main-local` (1). -/
noncomputable def dLoc : ℕ → ℝ
  | 3 => 0
  | 4 => 0.206
  | 5 => 0.4819
  | _ => 0.712

/-- **Theorem `main-local`** (the main estimate for faces), for strictly convex local fans. -/
def MainLocal : Prop :=
  (∀ x k, LFan x k → k ≤ 6 → EdgesStd x → DiagGe x k (2 * h0) → dLoc k ≤ tauP x k) ∧
  (∀ x, LFan x 5 → EdgesStd x → DiagGe x 5 √8 → 0.616 ≤ tauP x 5) ∧
  (∀ x, LFan x 5 → EdgesPro x 5 → DiagGe x 5 (2 * h0) → 0.616 ≤ tauP x 5) ∧
  (∀ x, LFan x 4 → EdgesPro x 4 → DiagGe x 4 √8 → 0.477 ≤ tauP x 4) ∧
  (∀ x, LFan x 4 → EdgesStd x → DiagGe x 4 3 → 0.467 ≤ tauP x 4)

end Kepler
