import Kepler.Analytic.Local.P5TwoC

/-!
# `P5TwoR2`: the final geometric facts (Section 7, two non-adjacent straight vertices)

In the normal form `P5TN` (`v 0 = α v 4 + β v 1`, `v 2 = γ v 1 + δ v 3`, `Local/P5TwoA.lean`), at a minimizer with all
diagonals `> 3.01` the four standard edges have length `2` (the edge lemmas of `Local/P5N*.lean`). The remaining
pure-geometry facts, by the position of the distinguished edge (the edge `n` with `(n + m) % 5 = 0`):

* **`P5NGeoD02`** (distinguished edge `v 3 v 4`): if the four edges at the straight vertices have length `2`, then
  `|v 0 - v 2| ≤ |v 3 - v 4|` (equality at all norms `2`: then `v 0`, `v 2` are the midpoints of the arcs of
  `120°` from `v 1`, and `cos 120° = -cos 60°`), so `|v 0 - v 2| ≤ 3.01`;
* **`P5NGeo01`** (distinguished edge `v 0 v 1`; the edge `v 1 v 2` by the reflection about `v 1`): the other four
  edges of length `2` and all diagonals `> 3.01` are impossible (numerically `min(|v 0 - v 2|, |v 0 - v 3|) ≤ 2.771`);
* **`P5NGeo23`** (distinguished edge `v 2 v 3`; the edge `v 4 v 0` by the reflection): likewise (numerically
  `|v 0 - v 2| ≤ 2.345`).
-/

namespace Kepler

/-- **The distinguished edge `v 3 v 4`**: the four edges at the straight vertices of length `2` give
`|v 0 - v 2| ≤ |v 3 - v 4|`. -/
def P5NGeoD02 : Prop :=
  ∀ (m : ℕ) (v : ℕ → R3) (α β γ δ : ℝ), P5TN m v α β γ δ →
    dist (v 0) (v 1) = 2 → dist (v 4) (v 0) = 2 → dist (v 1) (v 2) = 2 → dist (v 2) (v 3) = 2 →
    dist (v 0) (v 2) ≤ dist (v 3) (v 4)

/-- **The distinguished edge `v 0 v 1`**: the other four edges of length `2` and all diagonals `> 3.01` are
impossible. -/
def P5NGeo01 : Prop :=
  ∀ (m : ℕ) (v : ℕ → R3) (α β γ δ : ℝ), P5TN m v α β γ δ →
    dist (v 1) (v 2) = 2 → dist (v 2) (v 3) = 2 → dist (v 3) (v 4) = 2 → dist (v 4) (v 0) = 2 →
    3.01 < dist (v 0) (v 2) → 3.01 < dist (v 0) (v 3) → 3.01 < dist (v 2) (v 4) → False

/-- **The distinguished edge `v 2 v 3`**: the other four edges of length `2` and all diagonals `> 3.01` are
impossible. -/
def P5NGeo23 : Prop :=
  ∀ (m : ℕ) (v : ℕ → R3) (α β γ δ : ℝ), P5TN m v α β γ δ →
    dist (v 0) (v 1) = 2 → dist (v 1) (v 2) = 2 → dist (v 3) (v 4) = 2 → dist (v 4) (v 0) = 2 →
    3.01 < dist (v 0) (v 2) → 3.01 < dist (v 0) (v 3) → 3.01 < dist (v 2) (v 4) → False

end Kepler
