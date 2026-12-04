import Kepler.Analytic.Local.P6StrCut2

/-!
# Straight vertices at a minimizer of the hexagon system (Section 7): the reduction of `P6str`

Let `v` minimize `τ` (`tauD`) on the closed hexagon system `PG 6 loP hiP6 3.01` and have a vanishing determinant
(a straight vertex, `ps_corner`). Write `p6sZ v s` for `det(v s, v (s+1), v (s+2)) = 0` (the vertex `v (s+1)` is
straight).

* **Case I**: some diagonal is `3.01`: `τ ≥ 0.712` (`p6s_caseI`, no minimality needed).
* **Case II**: all diagonals exceed `3.01`. It is split by the pattern of the straight vertices:
  - `P6sIIsep`: no two straight vertices at distance `1` or `2` (one straight vertex, or two opposite ones);
  - `P6sIIrest`: two straight vertices at distance `1` or `2` (two adjacent ones, two at distance `2`, or three or
    more).

**`p6str_of`**: `P6str` from the closed-set bounds of `5M2` and `4M6`, entry `3603097872` and the two claims.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- The vertex `v (s+1)` is straight (the corner determinant at `v (s+1)` vanishes). -/
def p6sZ (v : ℕ → R3) (s : ℕ) : Prop := det3 (v s) (v (s + 1)) (v (s + 2)) = 0

/-- **Case II, separated straight vertices**: a minimizer with all diagonals `> 3.01`, a straight vertex, and no
two straight vertices at distance `1` or `2`. -/
def P6sIIsep : Prop :=
  ∀ v ∈ PG 6 loP hiP6 3.01, (∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6) →
    (∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l))) → (∃ s, p6sZ v s) →
    (∀ s, p6sZ v s → ¬ p6sZ v (s + 1) ∧ ¬ p6sZ v (s + 2)) → 0.712 ≤ tauD v 6

/-- **Case II, close straight vertices**: a minimizer with all diagonals `> 3.01` and two straight vertices at
distance `1` or `2`. -/
def P6sIIrest : Prop :=
  ∀ v ∈ PG 6 loP hiP6 3.01, (∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6) →
    (∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l))) →
    (∃ s, p6sZ v s ∧ (p6sZ v (s + 1) ∨ p6sZ v (s + 2))) → 0.712 ≤ tauD v 6

/-- **`P6str` from Case I and the two claims of Case II.** -/
theorem p6str_of (G5 : ∀ x ∈ PG 5 loP hiP5 3.01, 0.616 ≤ tauD x 5)
    (G4 : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4) (h057 : Ineq.Entry0057) (hsep : P6sIIsep)
    (hrest : P6sIIrest) : P6str := by
  intro v hv hmin hz
  -- a diagonal `3.01`: Case I
  by_cases hI : ∃ n l, 2 ≤ l ∧ l + 2 ≤ 6 ∧ dist (v n) (v (n + l)) = 3.01
  · exact p6s_caseI G5 G4 h057 hv hI
  push Not at hI
  have hd : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l)) := fun n l h1 h2 =>
    lt_of_le_of_ne (hv.2.2.2.1 n l h1 h2) (Ne.symm (hI n l h1 h2))
  -- a straight vertex
  obtain ⟨n, l, hl1, hl2, h0⟩ := hz
  obtain ⟨s, hs⟩ := ps_corner (fun _ => le_refl (2 : ℝ)) p6s_hi301 (le_refl (3.01 : ℝ)) hv hl1 hl2 h0
  by_cases hc : ∃ s, p6sZ v s ∧ (p6sZ v (s + 1) ∨ p6sZ v (s + 2))
  · exact hrest v hv hmin hd hc
  · push Not at hc
    exact hsep v hv hmin hd ⟨s, hs⟩ fun t ht => hc t ht

end Kepler

#print axioms Kepler.p6str_of
