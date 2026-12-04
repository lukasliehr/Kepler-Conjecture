import Kepler.Analytic.Local.QuadMore

/-!
# Theorem `main-local` for pentagons (Section 7): slicing along a short diagonal

A convex pentagon with a diagonal `≤ 3.01` is cut along it into a triangle and a quadrilateral (`pent_split`,
`pent_split3`); otherwise all diagonals are `≥ 3.01`, the system `5M2` (`P5M2`, `Local/CoreProps.lean`).

* **`p5M1`** (`5M1`): the edge `x 0 x 1 ∈ [2h₀, 3.01]`, the others standard, diagonals `≥ 2h₀`: `τ ≥ 0.616`
  (`3T4 + 4M2`, `3M1 + 4M4`, `3M1 + 4M5`, or `5M2`);
* **`p5I1`** (`5I1`, Theorem `main-local` (1), `k = 5`): standard edges, diagonals `≥ 2h₀`: `τ ≥ 0.4819`
  (`3M1 + 4M2`, or `5M2`);
* **`p5I2`** (`5I2`, Theorem `main-local` (2)): standard edges, diagonals `≥ √8`: `τ ≥ 0.616` (`3T1 + 4M3`, or `5M2`);
* **`p5I3`** (`5I3`, Theorem `main-local` (3)): a protracted edge: `τ ≥ 0.616` (from `5M1`).
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

/-- A convex pentagon sliced along `x 0 x 3`: the quadrilateral `x 0, …, x 3` and the triangle `x 3, x 4, x 0`. -/
theorem pent_split3 {x : ℕ → R3} (hL : LFan x 5) :
    tauP x 5 = tauP (subP x 0 3) 4 + tauTri (sx (x 4) (x 3) (x 0)) := by
  have hs := tauP_split hL.conv (m := 3) (by norm_num) (by norm_num)
  norm_num at hs
  have hB := hL.conv.sub (a := 3) (b := 5) (by norm_num) (by norm_num)
  have tB := ConvPoly.tri_tau_eq hB 0
  have b0 : subP x 3 5 0 = x 3 := by rw [subP_of_le (by norm_num)]
  have b1 : subP x 3 5 (0 + 1) = x 4 := by rw [subP_of_le (by norm_num)]
  have b2 : subP x 3 5 (0 + 2) = x 0 := by rw [subP_of_le (by norm_num)]; exact hL.conv.x_k
  rw [b0, b1, b2, tauTri_swap] at tB
  rw [hs, tB]

theorem lfan_sub03 {x : ℕ → R3} (hL : LFan x 5) : LFan (subP x 0 3) 4 :=
  lfan_subP hL (a := 0) (b := 3) (by norm_num) (by norm_num)

/-- The diagonals of a pentagon from the five diagonals `x s x (s+2)`. -/
theorem pent_diag_of {x : ℕ → R3} (hL : LFan x 5) {c : ℝ} (h0 : c ≤ dist (x 0) (x 2)) (h1 : c ≤ dist (x 1) (x 3))
    (h2 : c ≤ dist (x 2) (x 4)) (h3 : c ≤ dist (x 3) (x 5)) (h4 : c ≤ dist (x 4) (x 6)) : DiagGe x 5 c := by
  have x5 : x 5 = x 0 := hL.conv.per 0
  have x6 : x 6 = x 1 := hL.conv.per 1
  rw [x5] at h3
  rw [x6] at h4
  intro i j hij hj hn0
  rcases (by omega : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4))
    with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h0
  · rw [dist_comm]; exact h3
  · exact h1
  · rw [dist_comm]; exact h4
  · exact h2

/-- The data of a pentagon local fan. -/
theorem p5_data {x : ℕ → R3} (hL : LFan x 5) {c : ℝ} (hD : DiagGe x 5 c) :
    (∀ n, 2 ≤ ‖x n‖ ∧ ‖x n‖ ≤ 2 * h0) ∧ (∀ n, 2 ≤ dist (x n) (x (n + 1))) ∧
      (∀ n, c ≤ dist (x n) (x (n + 2))) :=
  ⟨fun n => ⟨hL.norm_ge n, hL.norm_le n⟩, lfan_edge hL (by norm_num), lfan_diag5 hL hD⟩

set_option maxHeartbeats 1000000 in
/-- **`5M1`**: the edge `x 0 x 1 ∈ [2h₀, 3.01]`, the others standard, diagonals `≥ 2h₀`: `τ ≥ 0.616`. -/
theorem p5M1 (h057 : Ineq.Entry0057) (h100 : Ineq.Entry0100) (h132 : Ineq.Entry0132) (h065 : Ineq.Entry0065)
    (hM6 : Q4M6b) (hM7 : Q4M7) (hM8 : Q4M8) (hC5 : P5M2) :
    ∀ x : ℕ → R3, LFan x 5 → (2 * h0 ≤ dist (x 0) (x 1) ∧ dist (x 0) (x 1) ≤ 3.01) →
      (∀ i, 1 ≤ i → i < 5 → dist (x i) (x (i + 1)) ≤ 2 * h0) → DiagGe x 5 (2 * h0) → 0.616 ≤ tauP x 5 := by
  intro x hL e01 hE hD
  obtain ⟨hn, hl, hd⟩ := p5_data hL hD
  have hp : ∀ n, x (n + 5) = x n := hL.conv.per
  have x5 : x 5 = x 0 := hp 0
  have x6 : x 6 = x 1 := hp 1
  have x7 : x 7 = x 2 := hp 2
  have x8 : x 8 = x 3 := hp 3
  have x9 : x 9 = x 4 := hp 4
  have e12 : 2 ≤ dist (x 1) (x 2) ∧ dist (x 1) (x 2) ≤ 2 * h0 := ⟨hl 1, hE 1 le_rfl (by norm_num)⟩
  have e23 : 2 ≤ dist (x 2) (x 3) ∧ dist (x 2) (x 3) ≤ 2 * h0 := ⟨hl 2, hE 2 (by norm_num) (by norm_num)⟩
  have e34 : 2 ≤ dist (x 3) (x 4) ∧ dist (x 3) (x 4) ≤ 2 * h0 := ⟨hl 3, hE 3 (by norm_num) (by norm_num)⟩
  have e45 : 2 ≤ dist (x 4) (x 5) ∧ dist (x 4) (x 5) ≤ 2 * h0 := ⟨hl 4, hE 4 (by norm_num) (by norm_num)⟩
  have e40 : 2 ≤ dist (x 4) (x 0) ∧ dist (x 4) (x 0) ≤ 2 * h0 := by rw [← x5]; exact e45
  have d02 : 2 * h0 ≤ dist (x 0) (x 2) := hd 0
  have d13 : 2 * h0 ≤ dist (x 1) (x 3) := hd 1
  have d24 : 2 * h0 ≤ dist (x 2) (x 4) := hd 2
  have d30 : 2 * h0 ≤ dist (x 3) (x 0) := by rw [← x5]; exact hd 3
  have d41 : 2 * h0 ≤ dist (x 4) (x 1) := by rw [← x6]; exact hd 4
  -- the diagonal `x 0 x 2`: `3T4 + 4M2`
  by_cases c02 : dist (x 0) (x 2) ≤ 3.01
  · rw [pent_split hL]
    have t1 : 0.2759 < tauTri (sx (x 1) (x 0) (x 2)) := by
      rw [q4_tauTri_cyc]
      exact tri_3T4 h132 (hn 0) (hn 2) (hn 1) (qs_swap e12) ⟨d02, c02⟩ e01
    have t2 := q4M2 h057 h100 h132 hM6 (pentQ x) (lfan_pq hL)
      (show 2 * h0 ≤ dist (x 5) (x 2) ∧ dist (x 5) (x 2) ≤ 3.01 by rw [x5]; exact ⟨d02, c02⟩)
      (fun i h1 h2 => by
        interval_cases i
        · exact e23.2
        · exact e34.2
        · exact e45.2)
      (q4_diag_of (show 2 * h0 ≤ dist (x 5) (x 3) by rw [x5, dist_comm]; exact d30) d24)
    linarith
  -- the diagonal `x 4 x 1`: `3T4 + 4M2`
  by_cases c41 : dist (x 4) (x 1) ≤ 3.01
  · have hL4 := lfan_shift hL 4
    have hs : tauP x 5 = tauTri (sx (x 5) (x 4) (x 6)) + tauP (pentQ (fun n => x (n + 4))) 4 := by
      rw [← tauP_shift hL.conv 4]; exact pent_split hL4
    rw [hs]
    have t1 : 0.2759 < tauTri (sx (x 5) (x 4) (x 6)) := by
      rw [x5, x6, q4_tauTri_cyc, q4_tauTri_cyc]
      exact tri_3T4 h132 (hn 1) (hn 0) (hn 4) (qs_swap e40) (qs_swap e01) (qs_swap ⟨d41, c41⟩)
    have t2 := q4M2 h057 h100 h132 hM6 (pentQ (fun n => x (n + 4))) (lfan_pq hL4)
      (show 2 * h0 ≤ dist (x 9) (x 6) ∧ dist (x 9) (x 6) ≤ 3.01 by rw [x9, x6]; exact ⟨d41, c41⟩)
      (fun i h1 h2 => by
        interval_cases i
        · show dist (x 6) (x 7) ≤ 2 * h0
          rw [x6, x7]; exact e12.2
        · show dist (x 7) (x 8) ≤ 2 * h0
          rw [x7, x8]; exact e23.2
        · show dist (x 8) (x 9) ≤ 2 * h0
          rw [x8, x9]; exact e34.2)
      (q4_diag_of (show 2 * h0 ≤ dist (x 9) (x 7) by rw [x9, x7, dist_comm]; exact d24)
        (show 2 * h0 ≤ dist (x 6) (x 8) by rw [x6, x8]; exact d13))
    linarith
  -- the diagonal `x 1 x 3`: `3M1 + 4M4`
  by_cases c13 : dist (x 1) (x 3) ≤ 3.01
  · have hL1 := lfan_shift hL 1
    have hs : tauP x 5 = tauTri (sx (x 2) (x 1) (x 3)) + tauP (pentQ (fun n => x (n + 1))) 4 := by
      rw [← tauP_shift hL.conv 1]; exact pent_split hL1
    rw [hs]
    have t1 : 0.103 < tauTri (sx (x 2) (x 1) (x 3)) :=
      q4_tri_cut h057 h100 (hn 2) (hn 1) (hn 3) (qs_swap e12) e23 d13 c13
    have t2 := q4M4 h057 h100 h132 h065 hM7 (pentQ (fun n => x (n + 1))) (lfan_pq hL1)
      (show 2 * h0 ≤ dist (x 6) (x 3) ∧ dist (x 6) (x 3) ≤ 3.01 by rw [x6]; exact ⟨d13, c13⟩)
      (show 2 * h0 ≤ dist (x 5) (x 6) ∧ dist (x 5) (x 6) ≤ 3.01 by rw [x5, x6]; exact e01)
      (show dist (x 3) (x 4) ≤ 2 * h0 from e34.2) (show dist (x 4) (x 5) ≤ 2 * h0 from e45.2)
      (q4_diag_of (show 2 * h0 ≤ dist (x 6) (x 4) by rw [x6, dist_comm]; exact d41)
        (show 2 * h0 ≤ dist (x 3) (x 5) by rw [x5]; exact d30))
    linarith
  -- the diagonal `x 3 x 0`: `4M4 + 3M1`
  by_cases c30 : dist (x 3) (x 0) ≤ 3.01
  · rw [pent_split3 hL]
    have t1 : 0.103 < tauTri (sx (x 4) (x 3) (x 0)) :=
      q4_tri_cut h057 h100 (hn 4) (hn 3) (hn 0) (qs_swap e34) e40 d30 c30
    have t2 := q4M4 h057 h100 h132 h065 hM7 (subP x 0 3) (lfan_sub03 hL)
      (show 2 * h0 ≤ dist (x 0) (x 1) ∧ dist (x 0) (x 1) ≤ 3.01 from e01)
      (show 2 * h0 ≤ dist (x 3) (x 0) ∧ dist (x 3) (x 0) ≤ 3.01 from ⟨d30, c30⟩)
      (show dist (x 1) (x 2) ≤ 2 * h0 from e12.2) (show dist (x 2) (x 3) ≤ 2 * h0 from e23.2)
      (q4_diag_of (show 2 * h0 ≤ dist (x 0) (x 2) from d02) (show 2 * h0 ≤ dist (x 1) (x 3) from d13))
    linarith
  -- the diagonal `x 2 x 4`: `3M1 + 4M5`
  by_cases c24 : dist (x 2) (x 4) ≤ 3.01
  · have hL2 := lfan_shift hL 2
    have hs : tauP x 5 = tauTri (sx (x 3) (x 2) (x 4)) + tauP (pentQ (fun n => x (n + 2))) 4 := by
      rw [← tauP_shift hL.conv 2]; exact pent_split hL2
    rw [hs]
    have t1 : 0.103 < tauTri (sx (x 3) (x 2) (x 4)) :=
      q4_tri_cut h057 h100 (hn 3) (hn 2) (hn 4) (qs_swap e23) e34 d24 c24
    have t2 := q4M5 h132 hM8 (pentQ (fun n => x (n + 2))) (lfan_pq hL2)
      (show 2 * h0 ≤ dist (x 7) (x 4) ∧ dist (x 7) (x 4) ≤ 3.01 by rw [x7]; exact ⟨d24, c24⟩)
      (show 2 * h0 ≤ dist (x 5) (x 6) ∧ dist (x 5) (x 6) ≤ 3.01 by rw [x5, x6]; exact e01)
      (show dist (x 4) (x 5) ≤ 2 * h0 from e45.2)
      (show dist (x 6) (x 7) ≤ 2 * h0 by rw [x6, x7]; exact e12.2)
      (q4_diag_of (show 2 * h0 ≤ dist (x 7) (x 5) by rw [x7, x5, dist_comm]; exact d02)
        (show 2 * h0 ≤ dist (x 4) (x 6) by rw [x6]; exact d41))
    linarith
  -- all diagonals `> 3.01`: `5M2`
  push Not at c02 c41 c13 c30 c24
  exact hC5 x hL e01.2 hE (pent_diag_of hL c02.le c13.le c24.le (by rw [x5]; exact c30.le)
    (by rw [x6]; exact c41.le))

/-- The shifted pentagon. -/
theorem p5_shift {x : ℕ → R3} (hL : LFan x 5) {c : ℝ} (hD : DiagGe x 5 c) (s : ℕ) :
    LFan (fun n => x (n + s)) 5 ∧ DiagGe (fun n => x (n + s)) 5 c ∧ tauP (fun n => x (n + s)) 5 = tauP x 5 := by
  have hd := lfan_diag5 hL hD
  refine ⟨lfan_shift hL s, ?_, tauP_shift hL.conv s⟩
  have hL' := lfan_shift hL s
  have e : ∀ m, c ≤ dist (x (m + s)) (x (m + 2 + s)) := fun m => by
    rw [show m + 2 + s = m + s + 2 by ring]; exact hd (m + s)
  exact pent_diag_of hL' (e 0) (e 1) (e 2) (e 3) (e 4)

/-- `5I1` with the diagonal `x 0 x 2 ≤ 3.01`: `3M1 + 4M2`. -/
theorem p5I1_cut (h057 : Ineq.Entry0057) (h100 : Ineq.Entry0100) (h132 : Ineq.Entry0132) (hM6 : Q4M6b)
    {x : ℕ → R3} (hL : LFan x 5) (hE : EdgesStd x) (hD : DiagGe x 5 (2 * h0)) (c02 : dist (x 0) (x 2) ≤ 3.01) :
    0.4819 < tauP x 5 := by
  obtain ⟨hn, hl, hd⟩ := p5_data hL hD
  have x5 : x 5 = x 0 := hL.conv.per 0
  rw [pent_split hL]
  have t1 := q4_tri_cut h057 h100 (hn 1) (hn 0) (hn 2) ⟨by rw [dist_comm]; exact hl 0, by rw [dist_comm]; exact hE 0⟩
    ⟨hl 1, hE 1⟩ (hd 0) c02
  have t2 := q4M2 h057 h100 h132 hM6 (pentQ x) (lfan_pq hL)
    (show 2 * h0 ≤ dist (x 5) (x 2) ∧ dist (x 5) (x 2) ≤ 3.01 by rw [x5]; exact ⟨hd 0, c02⟩)
    (fun i h1 h2 => by
      interval_cases i
      · exact hE 2
      · exact hE 3
      · exact hE 4)
    (q4_diag_of (show 2 * h0 ≤ dist (x 5) (x 3) by rw [dist_comm]; exact hd 3) (hd 2))
  linarith

/-- **`5I1`**, Theorem `main-local` (1) for pentagons: standard edges, diagonals `≥ 2h₀`: `τ ≥ 0.4819`. -/
theorem p5I1 (h057 : Ineq.Entry0057) (h100 : Ineq.Entry0100) (h132 : Ineq.Entry0132) (hM6 : Q4M6b)
    (hC5 : P5M2) : ∀ x : ℕ → R3, LFan x 5 → EdgesStd x → DiagGe x 5 (2 * h0) → 0.4819 ≤ tauP x 5 := by
  intro x hL hE hD
  have hh : h0 = 1.26 := rfl
  by_cases h : ∃ s, s < 5 ∧ dist (x s) (x (s + 2)) ≤ 3.01
  · obtain ⟨s, -, hs⟩ := h
    obtain ⟨hL', hD', ht⟩ := p5_shift hL hD s
    have hE' : EdgesStd (fun n => x (n + s)) := fun n => by
      show dist (x (n + s)) (x (n + 1 + s)) ≤ 2 * h0
      rw [show n + 1 + s = n + s + 1 by ring]; exact hE (n + s)
    have := p5I1_cut h057 h100 h132 hM6 hL' hE' hD'
      (show dist (x (0 + s)) (x (2 + s)) ≤ 3.01 by rw [zero_add, add_comm]; exact hs)
    rw [← ht]
    exact this.le
  · push Not at h
    have := hC5 x hL (by linarith [hE 0]) (fun i _ _ => hE i)
      (pent_diag_of hL (h 0 (by norm_num)).le (h 1 (by norm_num)).le (h 2 (by norm_num)).le
        (h 3 (by norm_num)).le (h 4 (by norm_num)).le)
    linarith

/-- `5I2` with the diagonal `x 0 x 2 ≤ 3.01`: `3T1 + 4M3`. -/
theorem p5I2_cut (h057 : Ineq.Entry0057) (h092 : Ineq.Entry0092) (hM6 : Q4M6b)
    {x : ℕ → R3} (hL : LFan x 5) (hE : EdgesStd x) (hD : DiagGe x 5 √8) (c02 : dist (x 0) (x 2) ≤ 3.01) :
    0.616 < tauP x 5 := by
  obtain ⟨hn, hl, hd⟩ := p5_data hL hD
  have x5 : x 5 = x 0 := hL.conv.per 0
  rw [pent_split hL]
  have t1 := q4_tri_ear h057 (hn 1) (hn 0) (hn 2) ⟨by rw [dist_comm]; exact hl 0, by rw [dist_comm]; exact hE 0⟩
    ⟨hl 1, hE 1⟩ (hd 0) c02
  have t2 := q4M3 h057 h092 hM6 (pentQ x) (lfan_pq hL)
    (show √8 ≤ dist (x 5) (x 2) ∧ dist (x 5) (x 2) ≤ 3.01 by rw [x5]; exact ⟨hd 0, c02⟩)
    (fun i h1 h2 => by
      interval_cases i
      · exact hE 2
      · exact hE 3
      · exact hE 4)
    (q4_diag_of (show √8 ≤ dist (x 5) (x 3) by rw [dist_comm]; exact hd 3) (hd 2))
  linarith

/-- **`5I2`**, Theorem `main-local` (2): standard edges, diagonals `≥ √8`: `τ ≥ 0.616`. -/
theorem p5I2 (h057 : Ineq.Entry0057) (h092 : Ineq.Entry0092) (hM6 : Q4M6b) (hC5 : P5M2) :
    ∀ x : ℕ → R3, LFan x 5 → EdgesStd x → DiagGe x 5 √8 → 0.616 ≤ tauP x 5 := by
  intro x hL hE hD
  have hh : h0 = 1.26 := rfl
  by_cases h : ∃ s, s < 5 ∧ dist (x s) (x (s + 2)) ≤ 3.01
  · obtain ⟨s, -, hs⟩ := h
    obtain ⟨hL', hD', ht⟩ := p5_shift hL hD s
    have hE' : EdgesStd (fun n => x (n + s)) := fun n => by
      show dist (x (n + s)) (x (n + 1 + s)) ≤ 2 * h0
      rw [show n + 1 + s = n + s + 1 by ring]; exact hE (n + s)
    have := p5I2_cut h057 h092 hM6 hL' hE' hD'
      (show dist (x (0 + s)) (x (2 + s)) ≤ 3.01 by rw [zero_add, add_comm]; exact hs)
    rw [← ht]
    exact this.le
  · push Not at h
    exact hC5 x hL (by linarith [hE 0]) (fun i _ _ => hE i)
      (pent_diag_of hL (h 0 (by norm_num)).le (h 1 (by norm_num)).le (h 2 (by norm_num)).le
        (h 3 (by norm_num)).le (h 4 (by norm_num)).le)

/-- **`5I3`**, Theorem `main-local` (3): a protracted edge, diagonals `≥ 2h₀`: `τ ≥ 0.616`. -/
theorem p5I3 (h057 : Ineq.Entry0057) (h100 : Ineq.Entry0100) (h132 : Ineq.Entry0132) (h065 : Ineq.Entry0065)
    (hM6 : Q4M6b) (hM7 : Q4M7) (hM8 : Q4M8) (hC5 : P5M2) :
    ∀ x : ℕ → R3, LFan x 5 → EdgesPro x 5 → DiagGe x 5 (2 * h0) → 0.616 ≤ tauP x 5 :=
  fun x hL hP hD => p5M1 h057 h100 h132 h065 hM6 hM7 hM8 hC5 x hL ⟨hP.1, le_trans hP.2.1 sqrt8_le⟩ hP.2.2 hD

end Kepler

#print axioms Kepler.p5M1
#print axioms Kepler.p5I1
#print axioms Kepler.p5I2
#print axioms Kepler.p5I3
