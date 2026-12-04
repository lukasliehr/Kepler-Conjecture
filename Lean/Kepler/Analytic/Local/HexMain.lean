import Kepler.Analytic.Local.PentMain

/-!
# Theorem `main-local` (1) for hexagons (Section 7): slicing along a short diagonal

A convex hexagon with a diagonal `≤ 3.01` is cut along it: a diagonal `x s x (s+2)` gives a triangle (`3M1`) and a
pentagon of the system `5M1` (`hex_split2`, `p5M1`), a diagonal `x s x (s+3)` two quadrilaterals of the system `4M2`
(`hex_split3`, `q4M2`). Otherwise all diagonals are `≥ 3.01` (`P6M`, `Local/CoreProps.lean`).

**`h6I1`**: standard edges and diagonals `≥ 2h₀` give `τ ≥ 0.712`.
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

/-- The diagonals of a hexagon from the diagonals `x s x (s+2)` and `x s x (s+3)`. -/
theorem hex_diag_of {x : ℕ → R3} (hL : LFan x 6) {c : ℝ} (h2 : ∀ s, s < 6 → c ≤ dist (x s) (x (s + 2)))
    (h3 : ∀ s, s < 3 → c ≤ dist (x s) (x (s + 3))) : DiagGe x 6 c := by
  have x6 : x 6 = x 0 := hL.conv.per 0
  have x7 : x 7 = x 1 := hL.conv.per 1
  intro i j hij hj hn0
  rcases (by omega : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨
      (i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 4) ∨ (i = 2 ∧ j = 5) ∨ (i = 3 ∧ j = 5))
    with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
  · exact h2 0 (by norm_num)
  · exact h3 0 (by norm_num)
  · have h := h2 4 (by norm_num)
    rw [show 4 + 2 = 6 from rfl, x6, dist_comm] at h
    exact h
  · exact h2 1 (by norm_num)
  · exact h3 1 (by norm_num)
  · have h := h2 5 (by norm_num)
    rw [show 5 + 2 = 7 from rfl, x7, dist_comm] at h
    exact h
  · exact h2 2 (by norm_num)
  · exact h3 2 (by norm_num)
  · exact h2 3 (by norm_num)

/-- The shifted hexagon. -/
theorem h6_shift {x : ℕ → R3} (hL : LFan x 6) {c : ℝ} (hD : DiagGe x 6 c) (s : ℕ) :
    LFan (fun n => x (n + s)) 6 ∧ DiagGe (fun n => x (n + s)) 6 c ∧ tauP (fun n => x (n + s)) 6 = tauP x 6 := by
  have hd2 := lfan_diag6a hL hD
  have hd3 := lfan_diag6b hL hD
  refine ⟨lfan_shift hL s, ?_, tauP_shift hL.conv s⟩
  refine hex_diag_of (lfan_shift hL s) (fun m _ => ?_) (fun m _ => ?_)
  · show c ≤ dist (x (m + s)) (x (m + 2 + s))
    rw [show m + 2 + s = m + s + 2 by ring]; exact hd2 (m + s)
  · show c ≤ dist (x (m + s)) (x (m + 3 + s))
    rw [show m + 3 + s = m + s + 3 by ring]; exact hd3 (m + s)

theorem h6_edges_shift {x : ℕ → R3} (hE : EdgesStd x) (s : ℕ) : EdgesStd (fun n => x (n + s)) := fun n => by
  show dist (x (n + s)) (x (n + 1 + s)) ≤ 2 * h0
  rw [show n + 1 + s = n + s + 1 by ring]; exact hE (n + s)

/-- A hexagon with the diagonal `x 0 x 2 ≤ 3.01`: `3M1 + 5M1`. -/
theorem h6_cut2 (h057 : Ineq.Entry0057) (h100 : Ineq.Entry0100) (h132 : Ineq.Entry0132) (h065 : Ineq.Entry0065)
    (hM6 : Q4M6b) (hM7 : Q4M7) (hM8 : Q4M8) (hC5 : P5M2) {x : ℕ → R3} (hL : LFan x 6) (hE : EdgesStd x)
    (hD : DiagGe x 6 (2 * h0)) (c02 : dist (x 0) (x 2) ≤ 3.01) : 0.712 < tauP x 6 := by
  have hn : ∀ n, 2 ≤ ‖x n‖ ∧ ‖x n‖ ≤ 2 * h0 := fun n => ⟨hL.norm_ge n, hL.norm_le n⟩
  have hl := lfan_edge hL (by norm_num)
  have hd2 := lfan_diag6a hL hD
  have hd3 := lfan_diag6b hL hD
  have x6 : x 6 = x 0 := hL.conv.per 0
  rw [hex_split2 hL]
  have t1 := q4_tri_cut h057 h100 (hn 1) (hn 0) (hn 2) ⟨by rw [dist_comm]; exact hl 0, by rw [dist_comm]; exact hE 0⟩
    ⟨hl 1, hE 1⟩ (hd2 0) c02
  have hP := lfan_hp hL
  have t2 := p5M1 h057 h100 h132 h065 hM6 hM7 hM8 hC5 (hexP x) hP
    (show 2 * h0 ≤ dist (x 6) (x 2) ∧ dist (x 6) (x 2) ≤ 3.01 by rw [x6]; exact ⟨hd2 0, c02⟩)
    (fun i h1 h2 => by
      interval_cases i
      · exact hE 2
      · exact hE 3
      · exact hE 4
      · exact hE 5)
    (pent_diag_of hP (show 2 * h0 ≤ dist (x 6) (x 3) by rw [x6]; exact hd3 0) (hd2 2) (hd2 3) (hd2 4)
      (show 2 * h0 ≤ dist (x 5) (x 2) by rw [dist_comm]; exact hd3 2))
  linarith

/-- A hexagon with the diagonal `x 0 x 3 ≤ 3.01`: `4M2 + 4M2`. -/
theorem h6_cut3 (h057 : Ineq.Entry0057) (h100 : Ineq.Entry0100) (h132 : Ineq.Entry0132) (hM6 : Q4M6b)
    {x : ℕ → R3} (hL : LFan x 6) (hE : EdgesStd x) (hD : DiagGe x 6 (2 * h0)) (c03 : dist (x 0) (x 3) ≤ 3.01) :
    0.712 < tauP x 6 := by
  have hd2 := lfan_diag6a hL hD
  have hd3 := lfan_diag6b hL hD
  have x6 : x 6 = x 0 := hL.conv.per 0
  rw [hex_split3 hL]
  have t1 := q4M2 h057 h100 h132 hM6 (hexQ1 x) (lfan_hq1 hL)
    (show 2 * h0 ≤ dist (x 3) (x 0) ∧ dist (x 3) (x 0) ≤ 3.01 by
      rw [dist_comm]; exact ⟨hd3 0, c03⟩)
    (fun i h1 h2 => by
      interval_cases i
      · exact hE 0
      · exact hE 1
      · exact hE 2)
    (q4_diag_of (show 2 * h0 ≤ dist (x 3) (x 1) by rw [dist_comm]; exact hd2 1) (hd2 0))
  have t2 := q4M2 h057 h100 h132 hM6 (hexQ2 x) (lfan_hq2 hL)
    (show 2 * h0 ≤ dist (x 6) (x 3) ∧ dist (x 6) (x 3) ≤ 3.01 by rw [x6]; exact ⟨hd3 0, c03⟩)
    (fun i h1 h2 => by
      interval_cases i
      · exact hE 3
      · exact hE 4
      · exact hE 5)
    (q4_diag_of (show 2 * h0 ≤ dist (x 6) (x 4) by rw [dist_comm]; exact hd2 4) (hd2 3))
  linarith

/-- **`6I1`**, Theorem `main-local` (1) for hexagons: standard edges, diagonals `≥ 2h₀`: `τ ≥ 0.712`. -/
theorem h6I1 (h057 : Ineq.Entry0057) (h100 : Ineq.Entry0100) (h132 : Ineq.Entry0132) (h065 : Ineq.Entry0065)
    (hM6 : Q4M6b) (hM7 : Q4M7) (hM8 : Q4M8) (hC5 : P5M2) (hC6 : P6M) :
    ∀ x : ℕ → R3, LFan x 6 → EdgesStd x → DiagGe x 6 (2 * h0) → 0.712 ≤ tauP x 6 := by
  intro x hL hE hD
  by_cases h2 : ∃ s, s < 6 ∧ dist (x s) (x (s + 2)) ≤ 3.01
  · obtain ⟨s, -, hs⟩ := h2
    obtain ⟨hL', hD', ht⟩ := h6_shift hL hD s
    have := h6_cut2 h057 h100 h132 h065 hM6 hM7 hM8 hC5 hL' (h6_edges_shift hE s) hD'
      (show dist (x (0 + s)) (x (2 + s)) ≤ 3.01 by rw [zero_add, add_comm]; exact hs)
    rw [← ht]
    exact this.le
  by_cases h3 : ∃ s, s < 3 ∧ dist (x s) (x (s + 3)) ≤ 3.01
  · obtain ⟨s, -, hs⟩ := h3
    obtain ⟨hL', hD', ht⟩ := h6_shift hL hD s
    have := h6_cut3 h057 h100 h132 hM6 hL' (h6_edges_shift hE s) hD'
      (show dist (x (0 + s)) (x (3 + s)) ≤ 3.01 by rw [zero_add, add_comm]; exact hs)
    rw [← ht]
    exact this.le
  push Not at h2 h3
  exact hC6 x hL hE (hex_diag_of hL (fun s hs => (h2 s hs).le) (fun s hs => (h3 s hs).le))

end Kepler

#print axioms Kepler.h6I1
