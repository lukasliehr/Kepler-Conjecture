import Kepler.Analytic.Local.Statement

/-!
# The open cores of Theorem `main-local` for pentagons and hexagons (Section 7): statements

After slicing along a diagonal `≤ 3.01` (`Local/QuadMore.lean`, `Local/PentMain.lean`, `Local/HexMain.lean`),
Theorem `main-local` (1)–(3) for `k = 5, 6` reduces to the following systems of the text (Table `init`), in which all
diagonals are `≥ 3.01` (`x 0 x 1` is the distinguished edge, `h₀ = 1.26`):

* **`Q4M7`** (`4M7`): a quadrilateral with two adjacent edges `x 3 x 0`, `x 0 x 1 ∈ [2h₀, 3.01]`, the others
  standard: `τ ≥ 0.513`;
* **`Q4M8`** (`4M8`): a quadrilateral with two opposite edges `x 0 x 1`, `x 2 x 3 ∈ [2h₀, 3.01]`, the others
  standard: `τ ≥ 0.513`;
* **`P5M2`** (`5M2`): a pentagon with the edge `x 0 x 1 ≤ 3.01`, the others standard: `τ ≥ 0.616` (the text reduces
  it to `5T1`, all edges `2`, and to `4M6`, `4M7`, `4M8` with triangles);
* **`P6M`** (`6I1` with all diagonals `> 3.01`): a hexagon with standard edges: `τ ≥ 0.712` (the text reduces it to
  `6T1`, all edges `2`).

The local fans are those of `Local/Statement.lean` (`LFan`: norms in `[2, 2h₀]`, pairwise distances `≥ 2`,
strictly convex).
-/

namespace Kepler

/-- **`4M7`**: two adjacent nonstandard edges `x 3 x 0`, `x 0 x 1 ∈ [2h₀, 3.01]`, the others standard, both
diagonals `≥ 3.01`: `τ ≥ 0.513`. -/
def Q4M7 : Prop :=
  ∀ x : ℕ → R3, LFan x 4 → (2 * h0 ≤ dist (x 0) (x 1) ∧ dist (x 0) (x 1) ≤ 3.01) →
    (2 * h0 ≤ dist (x 3) (x 0) ∧ dist (x 3) (x 0) ≤ 3.01) → dist (x 1) (x 2) ≤ 2 * h0 →
    dist (x 2) (x 3) ≤ 2 * h0 → DiagGe x 4 3.01 → 0.513 ≤ tauP x 4

/-- **`4M8`**: two opposite nonstandard edges `x 0 x 1`, `x 2 x 3 ∈ [2h₀, 3.01]`, the others standard, both
diagonals `≥ 3.01`: `τ ≥ 0.513`. -/
def Q4M8 : Prop :=
  ∀ x : ℕ → R3, LFan x 4 → (2 * h0 ≤ dist (x 0) (x 1) ∧ dist (x 0) (x 1) ≤ 3.01) →
    (2 * h0 ≤ dist (x 2) (x 3) ∧ dist (x 2) (x 3) ≤ 3.01) → dist (x 1) (x 2) ≤ 2 * h0 →
    dist (x 3) (x 0) ≤ 2 * h0 → DiagGe x 4 3.01 → 0.513 ≤ tauP x 4

/-- **`5M2`**: a pentagon with the edge `x 0 x 1 ≤ 3.01`, the other edges standard and all diagonals `≥ 3.01`:
`τ ≥ 0.616`. -/
def P5M2 : Prop :=
  ∀ x : ℕ → R3, LFan x 5 → dist (x 0) (x 1) ≤ 3.01 → (∀ i, 1 ≤ i → i < 5 → dist (x i) (x (i + 1)) ≤ 2 * h0) →
    DiagGe x 5 3.01 → 0.616 ≤ tauP x 5

/-- **Hexagons with all diagonals `≥ 3.01`**: standard edges give `τ ≥ 0.712`. -/
def P6M : Prop :=
  ∀ x : ℕ → R3, LFan x 6 → EdgesStd x → DiagGe x 6 3.01 → 0.712 ≤ tauP x 6

end Kepler
