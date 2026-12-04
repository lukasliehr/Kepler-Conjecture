import Kepler.Analytic.Local.PolyStr

/-!
# Lemma `6T1` for weakly convex hexagons (Section 7): the statement

`P6T1w`: a configuration of the closed hexagon system `PG 6 loP hiP6 3.01` (norms and edges in `[2, 2h₀]`, all
diagonals `≥ 3.01`, all determinants `det(v n, v (n+1), v (n+l)) ≥ 0`, so straight vertices are allowed) with all
edges `2` has `τ ≥ 0.712`. It extends `P6T1` (`Local/Hex6T1Stmt.lean`, strictly convex hexagons) to the closure;
the claim `P6str` (straight vertices at a minimizer of the hexagon system) uses it.
-/

namespace Kepler

/-- **Lemma `6T1` for weakly convex hexagons**: all edges `2`, all diagonals `≥ 3.01`, determinants `≥ 0`:
`τ ≥ 0.712`. -/
def P6T1w : Prop :=
  ∀ v ∈ PG 6 loP hiP6 3.01, (∀ i, dist (v i) (v (i + 1)) = 2) → 0.712 ≤ tauD v 6

end Kepler
