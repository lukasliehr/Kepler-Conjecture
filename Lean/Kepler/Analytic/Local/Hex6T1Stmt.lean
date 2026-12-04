import Kepler.Analytic.Local.Statement

/-!
# Lemma `6T1` (Section 7): the statement

The terminal hexagon system `6T1`: a convex hexagon (`LFan x 6`) with all edges of length `2` and all diagonals
`≥ 3.01` has `τ ≥ 0.712`. The proof is `p6T1` in `Local/Hex6T1.lean`.
-/

namespace Kepler
/-- Lemma `6T1`: a convex hexagon with edges 2 and diagonals ≥ 3.01 has τ ≥ 0.712. -/
def P6T1 : Prop := ∀ x : ℕ → R3, LFan x 6 → (∀ i, dist (x i) (x (i + 1)) = 2) → DiagGe x 6 3.01 → 0.712 ≤ tauP x 6
end Kepler
