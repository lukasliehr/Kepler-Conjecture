import Kepler.Analytic.Local.PentMain
import Kepler.Analytic.Local.PolyGen

/-!
# `5M2` with a diagonal `≤ 3.01` (Section 7)

A convex pentagon of `5M2` (the edge `x 0 x 1 ≤ 3.01`, the others standard, all diagonals `≥ 3.01`) with a diagonal
`≤ 3.01` is sliced along it (Proposition `completeness`):

* `p5_cut_std`: the edge `x 0 x 1` standard: `3T1 + 4M3` (`p5I2_cut`);
* `p5_cut_pro`: the edge `x 0 x 1 ∈ [2h₀, 3.01]`: the slices of `5M1` (`3T4 + 4M2`, `3M1 + 4M4`, `3M1 + 4M5`), i.e.
  the cases of `p5M1` with a diagonal `≤ 3.01`;
* **`p5M2_cut`**: `τ ≥ 0.616` in both cases.
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

/-- One of the five diagonals of a pentagon is `≤ c`, given that some `x n x (n + l)` (`l = 2, 3`) is. -/
theorem p5_diag_cases {x : ℕ → R3} (hp : ∀ n, x (n + 5) = x n) {n l : ℕ} (h1 : 2 ≤ l) (h2 : l + 2 ≤ 5) {c : ℝ}
    (h : dist (x n) (x (n + l)) ≤ c) :
    dist (x 0) (x 2) ≤ c ∨ dist (x 1) (x 3) ≤ c ∨ dist (x 2) (x 4) ≤ c ∨ dist (x 3) (x 0) ≤ c ∨
      dist (x 4) (x 1) ≤ c := by
  have x5 : x 5 = x 0 := hp 0
  have x6 : x 6 = x 1 := hp 1
  have x7 : x 7 = x 2 := hp 2
  have hm0 : x n = x (n % 5) := by simpa using pg_rep_mod hp n 0
  rw [hm0, pg_rep_mod hp n l] at h
  have hn : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hl : l = 2 ∨ l = 3 := by omega
  generalize n % 5 = r at h hn
  rcases hl with rfl | rfl <;> interval_cases r
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← x5]; exact h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [← x6]; exact h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [dist_comm]; exact h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [dist_comm]; exact h))))
  · exact Or.inl (by rw [dist_comm, ← x5]; exact h)
  · exact Or.inr (Or.inl (by rw [dist_comm, ← x6]; exact h))
  · exact Or.inr (Or.inr (Or.inl (by rw [dist_comm, ← x7]; exact h)))

/-- `5M2` with all edges standard and a diagonal `≤ 3.01`: `3T1 + 4M3`. -/
theorem p5_cut_std (h057 : Ineq.Entry0057) (h092 : Ineq.Entry0092) (hM6 : Q4M6b) {x : ℕ → R3} (hL : LFan x 5)
    (hE : EdgesStd x) (hD : DiagGe x 5 3.01)
    (hcut : dist (x 0) (x 2) ≤ 3.01 ∨ dist (x 1) (x 3) ≤ 3.01 ∨ dist (x 2) (x 4) ≤ 3.01 ∨
      dist (x 3) (x 0) ≤ 3.01 ∨ dist (x 4) (x 1) ≤ 3.01) : 0.616 ≤ tauP x 5 := by
  have hD8 : DiagGe x 5 √8 := fun i j h1 h2 h3 => le_trans sqrt8_le (hD i j h1 h2 h3)
  have x5 : x 5 = x 0 := hL.conv.per 0
  have x6 : x 6 = x 1 := hL.conv.per 1
  have key : ∀ s, dist (x s) (x (s + 2)) ≤ 3.01 → 0.616 ≤ tauP x 5 := by
    intro s hs
    obtain ⟨hL', hD', ht⟩ := p5_shift hL hD8 s
    have hE' : EdgesStd (fun n => x (n + s)) := fun n => by
      show dist (x (n + s)) (x (n + 1 + s)) ≤ 2 * h0
      rw [show n + 1 + s = n + s + 1 by ring]; exact hE (n + s)
    have := p5I2_cut h057 h092 hM6 hL' hE' hD'
      (show dist (x (0 + s)) (x (2 + s)) ≤ 3.01 by rw [zero_add, add_comm]; exact hs)
    rw [← ht]
    exact this.le
  rcases hcut with h | h | h | h | h
  · exact key 0 h
  · exact key 1 h
  · exact key 2 h
  · exact key 3 (by rw [show (3 : ℕ) + 2 = 5 from rfl, x5]; exact h)
  · exact key 4 (by rw [show (4 : ℕ) + 2 = 6 from rfl, x6]; exact h)

set_option maxHeartbeats 1000000 in
/-- `5M2` with the edge `x 0 x 1 ∈ [2h₀, 3.01]` and a diagonal `≤ 3.01`: the slices of `5M1`. -/
theorem p5_cut_pro (h057 : Ineq.Entry0057) (h100 : Ineq.Entry0100) (h132 : Ineq.Entry0132)
    (h065 : Ineq.Entry0065) (hM6 : Q4M6b) (hM7 : Q4M7) (hM8 : Q4M8) {x : ℕ → R3} (hL : LFan x 5)
    (e01 : 2 * h0 ≤ dist (x 0) (x 1) ∧ dist (x 0) (x 1) ≤ 3.01)
    (hE : ∀ i, 1 ≤ i → i < 5 → dist (x i) (x (i + 1)) ≤ 2 * h0) (hD : DiagGe x 5 (2 * h0))
    (hcut : dist (x 0) (x 2) ≤ 3.01 ∨ dist (x 1) (x 3) ≤ 3.01 ∨ dist (x 2) (x 4) ≤ 3.01 ∨
      dist (x 3) (x 0) ≤ 3.01 ∨ dist (x 4) (x 1) ≤ 3.01) : 0.616 ≤ tauP x 5 := by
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
  -- no diagonal `≤ 3.01`: excluded by `hcut`
  exfalso
  rcases hcut with h | h | h | h | h
  · exact c02 h
  · exact c13 h
  · exact c24 h
  · exact c30 h
  · exact c41 h

/-- **`5M2` with a diagonal `≤ 3.01`**: `τ ≥ 0.616`. -/
theorem p5M2_cut (h057 : Ineq.Entry0057) (h100 : Ineq.Entry0100) (h132 : Ineq.Entry0132)
    (h065 : Ineq.Entry0065) (h092 : Ineq.Entry0092) (hM6 : Q4M6b) (hM7 : Q4M7) (hM8 : Q4M8) {x : ℕ → R3}
    (hL : LFan x 5) (h01 : dist (x 0) (x 1) ≤ 3.01) (hE : ∀ i, 1 ≤ i → i < 5 → dist (x i) (x (i + 1)) ≤ 2 * h0)
    (hD : DiagGe x 5 3.01)
    (hcut : dist (x 0) (x 2) ≤ 3.01 ∨ dist (x 1) (x 3) ≤ 3.01 ∨ dist (x 2) (x 4) ≤ 3.01 ∨
      dist (x 3) (x 0) ≤ 3.01 ∨ dist (x 4) (x 1) ≤ 3.01) : 0.616 ≤ tauP x 5 := by
  have hh : h0 = 1.26 := rfl
  rcases le_or_gt (dist (x 0) (x 1)) (2 * h0) with hs | hs
  · have hES : EdgesStd x := by
      intro i
      have hm0 : x i = x (i % 5) := by simpa using pg_rep_mod hL.conv.per i 0
      rw [hm0, pg_rep_mod hL.conv.per i 1]
      have h5 : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
      rcases Nat.eq_zero_or_pos (i % 5) with h | h
      · rw [h]
        exact hs
      · exact hE _ h h5
    exact p5_cut_std h057 h092 hM6 hL hES hD hcut
  · have hD' : DiagGe x 5 (2 * h0) :=
      fun i j h1 h2 h3 => le_trans (by rw [hh]; norm_num) (hD i j h1 h2 h3)
    exact p5_cut_pro h057 h100 h132 h065 hM6 hM7 hM8 hL ⟨hs.le, h01⟩ hE hD' hcut

end Kepler

#print axioms Kepler.p5M2_cut
