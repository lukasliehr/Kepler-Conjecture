import Kepler.Analytic.Local.PolyGen

/-!
# Open claims at the minimizers of `5M2` and of hexagons (Section 7): statements

The reductions `P5M2 ⇐ 5T1` and `P6M ⇐ 6T1` (`Local/P5Red.lean`, `Local/P6Red.lean`) minimize `τ` (`tauD`) over the
compact systems (`Local/PolyGen.lean`)

* `5M2`: `PG 5 loP hiP5 3.01`: pentagons, norms in `[2, 2h₀]`, the edge `v 0 v 1 ∈ [2, 3.01]`, the other edges in
  `[2, 2h₀]`, all diagonals `≥ 3.01`, `det(v n, v (n+1), v (n+l)) ≥ 0`;
* hexagons: `PG 6 loP hiP6 3.01`: all edges in `[2, 2h₀]`, all diagonals `≥ 3.01`, `det ≥ 0`.

At a minimizer `v` the following cases are left open; each is stated with the minimality of `v` as a hypothesis, so
that deformation arguments (Lemmas `straight vertices`, `lateral motions` of the text) may be used.

* **`P5str`**, **`P6str`** (straight vertices): a minimizer with a vanishing determinant has `τ ≥ 0.616` (resp.
  `≥ 0.712`). Numerical evidence (random search with local optimisation, `det(v (s-1), v s, v (s+1)) = 0` imposed for
  each position `s`, all other constraints kept): on `5M2` the minimum of `τ` over the configurations with a straight
  vertex is about `1.56` (`s = 3`; about `1.59`, `1.61`, `1.69`, `1.72` for `s = 4, 0, 2, 1`), while the minimum over
  all of `5M2` is about `0.898`; on hexagons it is about `2.53` (overall minimum about `1.72`). So the claims hold
  with a large margin even without the minimality.
* **`P5e`** (Lemma `lateral motions` (3), "684" with `k = 5`): a strictly convex minimizer of `5M2` whose diagonals
  all exceed `3.01`, whose four standard edges are `2` and whose distinguished edge is `3.01` has `τ ≥ 0.616`.
  Numerically `τ ≥ 1.50` on all configurations with the edges `3.01, 2, 2, 2, 2` and diagonals `≥ 3.01`. The text's
  argument: turn the ear `v 4, v 0` rigidly about the axis `ℝ v 3` (`|v 3 - v 4| = |v 4 - v 0| = 2` and the norms
  stay fixed); in the fan from `v 3` only `τ_tri(v 3, v 0, v 1)` changes, through the edge `|v 0 - v 1|`, and it
  increases with that edge by entry `6843920790` (`Ineq.Entry0134`: `num1 > 0` with the projected fixed edge
  `|v 3 - v 0|` and the projected diagonal `|v 3 - v 1|` in `[2.38, √15.53]`, the latter bounds from entry
  `6459846571`: two consecutive edges `2` force the opposite diagonal `≤ 3.915`); decreasing the distinguished edge
  then decreases `τ`, contradicting minimality.
-/

namespace Kepler

/-- The lower bounds of the edges: `2`. -/
noncomputable def loP (_ : ℕ) : ℝ := 2

/-- The upper bounds of the edges of `5M2`: `3.01` for the distinguished edge `v 0 v 1`, `2h₀` for the others. -/
noncomputable def hiP5 (n : ℕ) : ℝ := if n % 5 = 0 then 3.01 else 2 * h0

/-- The upper bounds of the edges of hexagons: `2h₀`. -/
noncomputable def hiP6 (_ : ℕ) : ℝ := 2 * h0

/-- **Straight vertices at a minimizer of `5M2`.** -/
def P5str : Prop :=
  ∀ v ∈ PG 5 loP hiP5 3.01, (∀ w ∈ PG 5 loP hiP5 3.01, tauD v 5 ≤ tauD w 5) →
    (∃ n l, 2 ≤ l ∧ l + 1 ≤ 5 ∧ det3 (v n) (v (n + 1)) (v (n + l)) = 0) → 0.616 ≤ tauD v 5

/-- **The distinguished edge `3.01` at a minimizer of `5M2`** (all diagonals `> 3.01`, the other edges `2`). -/
def P5e : Prop :=
  ∀ v ∈ PG 5 loP hiP5 3.01, (∀ w ∈ PG 5 loP hiP5 3.01, tauD v 5 ≤ tauD w 5) → ConvPoly v 5 →
    (∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l))) → dist (v 0) (v 1) = 3.01 →
    (∀ i, 1 ≤ i → i < 5 → dist (v i) (v (i + 1)) = 2) → 0.616 ≤ tauD v 5

/-- **Straight vertices at a minimizer of the hexagon system.** -/
def P6str : Prop :=
  ∀ v ∈ PG 6 loP hiP6 3.01, (∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6) →
    (∃ n l, 2 ≤ l ∧ l + 1 ≤ 6 ∧ det3 (v n) (v (n + 1)) (v (n + l)) = 0) → 0.712 ≤ tauD v 6

theorem loP_per (n : ℕ) (k : ℕ) : loP (n + k) = loP n := rfl

theorem hiP5_per (n : ℕ) : hiP5 (n + 5) = hiP5 n := by simp only [hiP5, Nat.add_mod_right]

theorem hiP6_per (n : ℕ) (k : ℕ) : hiP6 (n + k) = hiP6 n := rfl

end Kepler
