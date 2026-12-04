import Kepler.Analytic.Local.QuadDeform
import Kepler.Analytic.Local.QuadTerm

/-!
# Theorem `main-local` (5) and (1) for quadrilaterals (Section 7)

**`main_local_quad5`** (Theorem `main-local` (5); `4I2 ⇒ {4T1, 4T2}` of Proposition `completeness`): a strictly convex
local fan with four vertices, standard edges and diagonals `≥ 3` has `τ ≥ 0.467`. Suppose not. `τ` attains its
minimum on the compact set `QK` of such configurations (with `det ≥ 0` in place of strict convexity; they are
strictly convex by entry `2485876245a`, `Local/QuadBasic.lean`), at some `v` with `τ(v) < 0.467`.

* If a diagonal of `v` is `> 3`, the lateral motions of its two endpoints (`q4_min_edges`, entry `4828966562`) make
  all four edges `2`, which is impossible with diagonals `≥ 3` (`4T1`, `q4_T1`).
* Otherwise both diagonals are `3`, and `τ(v) > 0.467` (`4T2`, `q4_T2`).

**`main_local_quad1`** (Theorem `main-local` (1), `k = 4`: `4I1 ⇒ {4I2, D(4I1, {0, 2})}`): standard edges and diagonals
`≥ 2h₀` give `τ ≥ 0.206`: if both diagonals are `≥ 3` this is (5); otherwise slice along a diagonal `< 3`, and both
triangles have `τ_tri > 0.103` (`q4_slice`: entries `3603097872`, `5541487347`).
-/

namespace Kepler

open Set
open scoped Real

/-- At a minimizer of `τ` on `QK`, a diagonal `v (m+1) v (m+3)` longer than `3` forces the edges at `v (m+1)` to be
`2` (the minimizer shifted by `m`). -/
theorem q4_long_diag (h036 : Ineq.Entry0036) (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ QK)
    (hmin : ∀ w ∈ QK, tauP v 4 ≤ tauP w 4) (m : ℕ) (h : 3 < dist (v (m + 1)) (v (m + 3))) :
    dist (v m) (v (m + 1)) = 2 ∧ dist (v (m + 1)) (v (m + 2)) = 2 := by
  have hv' := q4_shift hv m
  have hmin' : ∀ w ∈ QK, tauP (fun n => v (n + m)) 4 ≤ tauP w 4 := by
    intro w hw
    rw [tauP_shift (q4_conv h036 hv) m]
    exact hmin w hw
  have h' : 3 < dist (v (1 + m)) (v (3 + m)) := by
    rw [add_comm 1 m, add_comm 3 m]
    exact h
  have key := q4_min_edges h036 h087 hv' hmin' h'
  have a1 : dist (v (0 + m)) (v (1 + m)) = 2 := key.1
  have a2 : dist (v (1 + m)) (v (2 + m)) = 2 := key.2
  rw [zero_add, add_comm 1 m] at a1
  rw [add_comm 1 m, add_comm 2 m] at a2
  exact ⟨a1, a2⟩

/-- **Theorem `main-local` (5)**: a strictly convex local fan with four vertices, standard edges and both diagonals
`≥ 3` has `τ ≥ 0.467`. -/
theorem main_local_quad5 (h036 : Ineq.Entry0036) (h087 : Ineq.Entry0087) (h107 : Ineq.Entry0107)
    (h220 : Ineq.Entry0220) (h221 : Ineq.Entry0221) (h222 : Ineq.Entry0222) :
    ∀ x : ℕ → R3, LFan x 4 → EdgesStd x → DiagGe x 4 3 → 0.467 ≤ tauP x 4 := by
  intro x hL hE hD
  by_contra hlt
  push Not at hlt
  have hx := q4_mem_of_lfan hL hE hD
  obtain ⟨v, hv, hmin⟩ := q4_exists_min h036 ⟨x, hx⟩
  have hvx := hmin x hx
  have hc := q4_conv h036 hv
  have hp := hv.1
  have hd := hv.2.2.2.1
  -- a diagonal longer than `3` makes all edges `2` (`4T1`)
  have T1 : ∀ m, ¬ 3 < dist (v (m + 1)) (v (m + 3)) := by
    intro m h
    obtain ⟨e1, e2⟩ := q4_long_diag h036 h087 hv hmin m h
    have h' : 3 < dist (v (m + 2 + 1)) (v (m + 2 + 3)) := by
      rw [show m + 2 + 1 = m + 3 by ring, show m + 2 + 3 = m + 1 + 4 by ring, hp, dist_comm]
      exact h
    obtain ⟨e3, e4⟩ := q4_long_diag h036 h087 hv hmin (m + 2) h'
    rw [show m + 2 + 1 = m + 3 by ring] at e3
    rw [show m + 2 + 1 = m + 3 by ring, show m + 2 + 2 = m + 4 by ring, hp] at e4
    exact q4_T1 e1 e2 e3 e4 (hd m) h.le
  -- both diagonals are `3` (`4T2`)
  have d13 : dist (v 1) (v 3) = 3 := le_antisymm (not_lt.mp (T1 0)) (hd 1)
  have v4 : v 4 = v 0 := hp 0
  have d02 : dist (v 0) (v 2) = 3 := by
    have h : dist (v 2) (v 4) ≤ 3 := not_lt.mp (T1 1)
    rw [v4, dist_comm] at h
    exact le_antisymm h (hd 0)
  have := q4_T2 h107 h220 h221 h222 hv hc d02 d13
  linarith

/-- **Theorem `main-local` (1) for quadrilaterals**: a strictly convex local fan with four vertices, standard edges
and diagonals `≥ 2h₀` has `τ ≥ 0.206`. -/
theorem main_local_quad1 (h036 : Ineq.Entry0036) (h087 : Ineq.Entry0087) (h107 : Ineq.Entry0107)
    (h220 : Ineq.Entry0220) (h221 : Ineq.Entry0221) (h222 : Ineq.Entry0222) (h057 : Ineq.Entry0057)
    (h100 : Ineq.Entry0100) :
    ∀ x : ℕ → R3, LFan x 4 → EdgesStd x → DiagGe x 4 (2 * h0) → 0.206 ≤ tauP x 4 := by
  intro x hL hE hD
  have hn : ∀ n, 2 ≤ ‖x n‖ ∧ ‖x n‖ ≤ 2 * h0 := fun n => ⟨hL.norm_ge n, hL.norm_le n⟩
  have he : ∀ n, 2 ≤ dist (x n) (x (n + 1)) ∧ dist (x n) (x (n + 1)) ≤ 2 * h0 :=
    fun n => ⟨lfan_sep_mod hL (by omega), hE n⟩
  by_cases h02 : dist (x 0) (x 2) < 3
  · exact (q4_slice h057 h100 hL.conv hn he (lfan_diag2 hL hD 0) (by linarith)).le
  by_cases h13 : dist (x 1) (x 3) < 3
  · -- slice along `x 1 x 3`: the polygon started at `x 1`
    rw [← tauP_shift hL.conv 1]
    have hd1 : 2 * h0 ≤ dist (x (0 + 1)) (x (2 + 1)) := lfan_diag2 hL hD 1
    exact (q4_slice h057 h100 (hL.conv.shift 1) (fun n => hn _) (fun n => he (n + 1)) hd1
      (by show dist (x (0 + 1)) (x (2 + 1)) ≤ 3.01; exact le_trans h13.le (by norm_num))).le
  push Not at h02 h13
  have hD3 : DiagGe x 4 3 := by
    intro i j hij hj hn0
    rcases (by omega : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h02
    · exact h13
  have := main_local_quad5 h036 h087 h107 h220 h221 h222 x hL hE hD3
  linarith

end Kepler

#print axioms Kepler.main_local_quad5
#print axioms Kepler.main_local_quad1
