import Kepler.Analytic.Local.P5Red
import Kepler.Analytic.Local.Hex6T1Stmt

/-!
# `6I1 ⇒ 6T1` for hexagons with all diagonals `≥ 3.01` (Section 7, Proposition `completeness`, hexagons)

**`p6M_of`**: the claim `P6M` (`Local/CoreProps.lean`) from `6T1` (`P6T1`, `Local/Hex6T1Stmt.lean`), `5M2`
(`P5M2`), the quadrilateral systems `4M6`, `4M7`, `4M8`, the entries and the open claim `P6str`
(`Local/PolyStr.lean`). Suppose a hexagon with standard edges and diagonals `≥ 3.01` has `τ < 0.712`, and let `v`
minimize `τ` (`tauD`) on the compact system `PG 6 loP hiP6 3.01`.

* A vanishing determinant is excluded by `P6str`, so `v` is a strictly convex local fan.
* A diagonal equal to `3.01` gives `3M1 + 5M1` (`h6_cut2`) or `4M2 + 4M2` (`h6_cut3`).
* Otherwise all diagonals exceed `3.01` and all edges are `2` (Lemma `lateral motions` (1), `pg_edge_min`, entry
  `4828966562`): `6T1`.
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 1000000 in
/-- **`6I1 ⇒ 6T1`**: `P6M` from `6T1`, `5M2`, `4M6`, `4M7`, `4M8`, the entries and `P6str`. -/
theorem p6M_of (h087 : Ineq.Entry0087) (h057 : Ineq.Entry0057) (h100 : Ineq.Entry0100)
    (h132 : Ineq.Entry0132) (h065 : Ineq.Entry0065) (hT6 : P6T1) (hC5 : P5M2) (hM6 : Q4M6b) (hM7 : Q4M7)
    (hM8 : Q4M8) (hstr : P6str) : P6M := by
  intro x hL hE hD
  by_contra hlt
  push Not at hlt
  have hh : h0 = 1.26 := rfl
  have hlo : ∀ n, loP (n + 6) = loP n := fun n => rfl
  have hhi : ∀ n, hiP6 (n + 6) = hiP6 n := fun n => rfl
  have hlo2 : ∀ n, 2 ≤ loP n := fun n => le_refl (2 : ℝ)
  have hhi4 : ∀ n, hiP6 n < 4 := fun n => by show 2 * h0 < 4; rw [hh]; norm_num
  -- `x` is a configuration of the system
  have hx : x ∈ PG 6 loP hiP6 3.01 :=
    pg_mem_lfan (by norm_num) hlo hhi hL (fun n _ => ⟨lfan_edge hL (by norm_num) n, hE n⟩) hD
  -- a minimizer
  obtain ⟨v, hv, hmin⟩ := pg_exists_min hlo2 hhi4 ⟨x, hx⟩
  have hvx : tauD v 6 ≤ tauP x 6 := by rw [← tauD_eq_tauP hL.conv]; exact hmin x hx
  -- it is strictly convex (`P6str`)
  have hpos : ∀ n < 6, ∀ l, 2 ≤ l → l + 1 ≤ 6 → 0 < det3 (v n) (v (n + 1)) (v (n + l)) := by
    intro n _ l h1 h2
    refine lt_of_le_of_ne (hv.2.2.2.2 n l h1 h2) (Ne.symm fun h0 => ?_)
    have := hstr v hv hmin ⟨n, l, h1, h2, h0⟩
    linarith
  have hc := pg_conv_of_pos (by norm_num) hv.1 hpos
  have hτv : tauP v 6 < 0.712 := by rw [← tauD_eq_tauP hc]; linarith
  have hminP : ∀ w ∈ PG 6 loP hiP6 3.01, ConvPoly w 6 → tauP v 6 ≤ tauP w 6 := fun w hw hwc => by
    rw [← tauD_eq_tauP hc, ← tauD_eq_tauP hwc]
    exact hmin w hw
  have hLv : LFan v 6 := pg_lfan hv hc hlo2 (by norm_num)
  have hDv : DiagGe v 6 3.01 := pg_diagGe hv
  have hEv : EdgesStd v := fun n => (hv.2.2.1 n).2
  have hD2 : DiagGe v 6 (2 * h0) := fun i j h1 h2 h3 => le_trans (by rw [hh]; norm_num) (hDv i j h1 h2 h3)
  have hp := hv.1
  -- a diagonal `≤ 3.01`: the slices
  by_cases h2 : ∃ s, s < 6 ∧ dist (v s) (v (s + 2)) ≤ 3.01
  · obtain ⟨s, -, hs⟩ := h2
    obtain ⟨hL', hD', ht⟩ := h6_shift hLv hD2 s
    have := h6_cut2 h057 h100 h132 h065 hM6 hM7 hM8 hC5 hL' (h6_edges_shift hEv s) hD'
      (show dist (v (0 + s)) (v (2 + s)) ≤ 3.01 by rw [zero_add, add_comm]; exact hs)
    rw [ht] at this
    linarith
  by_cases h3 : ∃ s, s < 3 ∧ dist (v s) (v (s + 3)) ≤ 3.01
  · obtain ⟨s, -, hs⟩ := h3
    obtain ⟨hL', hD', ht⟩ := h6_shift hLv hD2 s
    have := h6_cut3 h057 h100 h132 hM6 hL' (h6_edges_shift hEv s) hD'
      (show dist (v (0 + s)) (v (3 + s)) ≤ 3.01 by rw [zero_add, add_comm]; exact hs)
    rw [ht] at this
    linarith
  push Not at h2 h3
  -- all diagonals exceed `3.01`
  have v6 : v 6 = v 0 := hp 0
  have v7 : v 7 = v 1 := hp 1
  have v8 : v 8 = v 2 := hp 2
  have v9 : v 9 = v 3 := hp 3
  have hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l)) := by
    intro n l hl1 hl2
    have hm0 : v n = v (n % 6) := by simpa using pg_rep_mod hp n 0
    rw [hm0, pg_rep_mod hp n l]
    have hn : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have hl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
    generalize n % 6 = r at hn ⊢
    rcases hl with rfl | rfl | rfl <;> interval_cases r
    · exact h2 0 (by norm_num)
    · exact h2 1 (by norm_num)
    · exact h2 2 (by norm_num)
    · exact h2 3 (by norm_num)
    · exact h2 4 (by norm_num)
    · exact h2 5 (by norm_num)
    · exact h3 0 (by norm_num)
    · exact h3 1 (by norm_num)
    · exact h3 2 (by norm_num)
    · have e : v (3 + 3) = v 0 := v6
      rw [e, dist_comm]
      exact h3 0 (by norm_num)
    · have e : v (4 + 3) = v 1 := v7
      rw [e, dist_comm]
      exact h3 1 (by norm_num)
    · have e : v (5 + 3) = v 2 := v8
      rw [e, dist_comm]
      exact h3 2 (by norm_num)
    · rw [dist_comm, ← v6]
      exact h2 4 (by norm_num)
    · rw [dist_comm, ← v7]
      exact h2 5 (by norm_num)
    · have e : v (2 + 4) = v 0 := v6
      rw [e, dist_comm]
      exact h2 0 (by norm_num)
    · have e : v (3 + 4) = v 1 := v7
      rw [e, dist_comm]
      exact h2 1 (by norm_num)
    · have e : v (4 + 4) = v 2 := v8
      rw [e, dist_comm]
      exact h2 2 (by norm_num)
    · have e : v (5 + 4) = v 3 := v9
      rw [e, dist_comm]
      exact h2 3 (by norm_num)
  -- all edges are `2`
  have edge : ∀ m, m < 6 → dist (v (m + 1)) (v (m + 2)) = 2 := fun m hm =>
    pg_edge_min h087 (by norm_num) hlo hhi hv hc hminP hsd hm (hlo2 m)
      (show 2 * h0 ≤ 3.01 by rw [hh]; norm_num) (hlo2 (m + 1)) le_rfl
  have hall : ∀ i, dist (v i) (v (i + 1)) = 2 := by
    intro i
    have hm0 : v i = v (i % 6) := by simpa using pg_rep_mod hp i 0
    rw [hm0, pg_rep_mod hp i 1]
    have h6 : i % 6 < 6 := Nat.mod_lt _ (by norm_num)
    rcases Nat.eq_zero_or_pos (i % 6) with h | h
    · rw [h]
      have e : dist (v 6) (v 7) = 2 := edge 5 (by norm_num)
      rwa [v6, v7] at e
    · have e := edge (i % 6 - 1) (by omega)
      rwa [show i % 6 - 1 + 1 = i % 6 by omega, show i % 6 - 1 + 2 = i % 6 + 1 by omega] at e
  have := hT6 v hLv hall hDv
  linarith

end Kepler

#print axioms Kepler.p6M_of
