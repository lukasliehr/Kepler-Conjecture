import Kepler.Analytic.Local.QuadM6

/-!
# Lemma `G` (Section 7, straight vertices of `4M6`): the statement

`QG lo6 hi6 3.01` (`Local/QuadM6.lean`) is the system `4M6`: the `4`-periodic `v : ℕ → R3` with
* norms `|v n| ∈ [2, 2h₀]` (`h₀ = 1.26`),
* the distinguished edge `|v 0 - v 1| ∈ [2h₀, 3.01]`, the other edges `|v 1 - v 2|`, `|v 2 - v 3|`, `|v 3 - v 0|` in
  `[2, 2h₀]`,
* both diagonals `|v 0 - v 2|`, `|v 1 - v 3| ≥ 3.01`,
* `det(v n, v (n+1), v (n+2)) ≥ 0` for all `n`.

**`Q4G`** (a purely geometric statement, no `τ`): no configuration of `4M6` has the vertex `v 2` straight, in the
cone of its neighbours (`v 2 = a v 1 + b v 3` with `a, b > 0`), with `det(v 3, v 0, v 1) > 0` and the edge
`|v 3 - v 0| = 2`.

**`Q4G'`** is the mirror image (`v 3 = a v 2 + b v 0`, `det(v 0, v 1, v 2) > 0`, `|v 1 - v 2| = 2`). It follows from
`Q4G` by the reflection `v ↦ (-v 1, -v 0, -v 3, -v 2)` (`q4G'_of_G`, `Local/QuadRefl.lean`).

**Both are proved**: `q4G : Q4G` (`Local/QuadGProof.lean`; it uses only the norms, `|v 0 - v 1| ≤ 3.01`,
`|v 1 - v 2| ≥ 2`, `|v 0 - v 2| ≥ 3.01` and the cone condition), hence `Q4G'` by `q4G'_of_G`.

Use: at a minimizer of `τ` on `4M6` with a straight vertex, the lateral motion of a vertex of the distinguished edge
(which keeps the straight vertex straight) forces the adjacent standard edge to be `2` or the diagonal to be `3.01`;
the latter is `4T5`, the former is excluded by `Q4G` / `Q4G'` (`Local/QuadStr.lean`).

Numerical evidence (random search with local optimisation over the configurations of `4M6` with `v 2` straight, all
constraints including the determinants and `|v 1 - v 3| ≥ 3.01`): `min |v 3 - v 0| ≈ 2.377`, so the margin to `2` is
large; at the extremes `|v 0 - v 1| ≈ 3.01`. Also `min |v 2| ≈ 2.384`, `|v 0 - v 2| ≤ 3.126` and `τ ≥ 1.01` on these
configurations; the two dihedral angles at `v 2` (towards `v 1, v 0` and towards `v 3, v 0`) reach about `1.85` and
(when `|v 3 - v 0| = 2`) `1.055`. Without the determinant and `|v 1 - v 3|` constraints the statement fails, and the
planar case (`det(v 3, v 0, v 1) = 0`) is impossible in `4M6` anyway.
-/

namespace Kepler

/-- **Lemma `G`**: in `4M6`, a vertex `v 2` in the open cone of its neighbours `v 1`, `v 3` (with
`det(v 3, v 0, v 1) > 0`) is incompatible with `|v 3 - v 0| = 2`. -/
def Q4G : Prop :=
  ∀ v ∈ QG lo6 hi6 3.01, ∀ a b : ℝ, 0 < a → 0 < b → v 2 = a • v 1 + b • v 3 →
    0 < det3 (v 3) (v 0) (v 1) → dist (v 3) (v 0) = 2 → False

/-- **Lemma `G`, mirror image**: in `4M6`, a vertex `v 3` in the open cone of its neighbours `v 2`, `v 0` (with
`det(v 0, v 1, v 2) > 0`) is incompatible with `|v 1 - v 2| = 2`. -/
def Q4G' : Prop :=
  ∀ v ∈ QG lo6 hi6 3.01, ∀ a b : ℝ, 0 < a → 0 < b → v 3 = a • v 2 + b • v 0 →
    0 < det3 (v 0) (v 1) (v 2) → dist (v 1) (v 2) = 2 → False

end Kepler
