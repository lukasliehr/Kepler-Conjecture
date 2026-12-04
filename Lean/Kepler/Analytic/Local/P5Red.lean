import Kepler.Analytic.Local.P5Cut
import Kepler.Analytic.Local.PolyMin
import Kepler.Analytic.Local.PolyStr
import Kepler.Analytic.Local.T5Main

/-!
# `5M2 ⇒ 5T1` (Section 7, Proposition `completeness`, pentagons)

**`p5M2_of`**: the claim `P5M2` (`Local/CoreProps.lean`) from `5T1` (`P5T1`, proved in `Local/T5Main.lean`), the
quadrilateral systems `4M6` (`Q4M6b`), `4M7`, `4M8`, the entries, and the open claims `P5str`, `P5e`
(`Local/PolyStr.lean`). Suppose a pentagon of `5M2` has `τ < 0.616`, and let `v` minimize `τ` (`tauD`) on the compact
system `PG 5 loP hiP5 3.01` (`pg_exists_min`).

* A vanishing determinant (a straight vertex) is excluded by `P5str`, so `v` is a strictly convex local fan.
* A diagonal equal to `3.01` gives the slices of `p5M2_cut` (`3T1 + 4M3`, `3T4 + 4M2`, `3M1 + 4M4`, `3M1 + 4M5`).
* Otherwise all diagonals exceed `3.01`; the four standard edges are `2` (Lemma `lateral motions` (1),
  `pg_edge_min`, entry `4828966562`), and the edge `v 0 v 1` is `2` or `3.01` (Lemma `lateral motions` (2), `pg_ext`,
  entry `1834976363`). The edge `2` gives `5T1`, the edge `3.01` is excluded by `P5e`.
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

theorem pg_diagGe {k : ℕ} {lo hi : ℕ → ℝ} {dl : ℝ} {v : ℕ → R3} (hv : v ∈ PG k lo hi dl) : DiagGe v k dl := by
  intro i j h1 h2 h3
  have h := hv.2.2.2.1 i (j - i) (by omega) (by omega)
  rwa [show i + (j - i) = j by omega] at h

theorem hiP5_0 : hiP5 0 = 3.01 := if_pos rfl

theorem hiP5_ne {n : ℕ} (h : n % 5 ≠ 0) : hiP5 n = 2 * h0 := if_neg h

set_option maxHeartbeats 1000000 in
/-- **A minimizer of `τ` on `5M2` has `τ ≥ 0.616`** (from `5T1`, `4M6`, `4M7`, `4M8`, the entries and `P5str`, `P5e`). -/
theorem p5_min (h087 : Ineq.Entry0087) (h019 : Ineq.Entry0019) (h057 : Ineq.Entry0057)
    (h100 : Ineq.Entry0100) (h132 : Ineq.Entry0132) (h065 : Ineq.Entry0065) (h092 : Ineq.Entry0092)
    (hT1 : P5T1) (hM6 : Q4M6b) (hM7 : Q4M7) (hM8 : Q4M8) (hstr : P5str) (he : P5e) {v : ℕ → R3} (hv : v ∈ PG 5 loP hiP5 3.01)
    (hmin : ∀ w ∈ PG 5 loP hiP5 3.01, tauD v 5 ≤ tauD w 5) : 0.616 ≤ tauD v 5 := by
  by_contra hlt
  push Not at hlt
  have hh : h0 = 1.26 := rfl
  have hlo : ∀ n, loP (n + 5) = loP n := fun n => rfl
  have hlo2 : ∀ n, 2 ≤ loP n := fun n => le_refl (2 : ℝ)
  have hhi4 : ∀ n, hiP5 n < 4 := fun n => by unfold hiP5; split_ifs <;> norm_num [hh]
  have hhi301 : ∀ n, hiP5 n ≤ 3.01 := fun n => by unfold hiP5; split_ifs <;> norm_num [hh]
  -- it is strictly convex (`P5str`)
  have hpos : ∀ n < 5, ∀ l, 2 ≤ l → l + 1 ≤ 5 → 0 < det3 (v n) (v (n + 1)) (v (n + l)) := by
    intro n _ l h1 h2
    refine lt_of_le_of_ne (hv.2.2.2.2 n l h1 h2) (Ne.symm fun h0 => ?_)
    have := hstr v hv hmin ⟨n, l, h1, h2, h0⟩
    linarith
  have hc := pg_conv_of_pos (by norm_num) hv.1 hpos
  have hτv : tauP v 5 < 0.616 := by rw [← tauD_eq_tauP hc]; linarith
  have hminP : ∀ w ∈ PG 5 loP hiP5 3.01, ConvPoly w 5 → tauP v 5 ≤ tauP w 5 := fun w hw hwc => by
    rw [← tauD_eq_tauP hc, ← tauD_eq_tauP hwc]
    exact hmin w hw
  have hLv : LFan v 5 := pg_lfan hv hc hlo2 (by norm_num)
  have hDv : DiagGe v 5 3.01 := pg_diagGe hv
  have hp := hv.1
  have v01 : dist (v 0) (v 1) ≤ 3.01 := by
    have h := (hv.2.2.1 0).2
    rwa [hiP5_0] at h
  have hEv : ∀ i, 1 ≤ i → i < 5 → dist (v i) (v (i + 1)) ≤ 2 * h0 := fun i h1 h2 => by
    have h := (hv.2.2.1 i).2
    rwa [hiP5_ne (by omega)] at h
  -- a diagonal `≤ 3.01`: the slices
  by_cases hcut : dist (v 0) (v 2) ≤ 3.01 ∨ dist (v 1) (v 3) ≤ 3.01 ∨ dist (v 2) (v 4) ≤ 3.01 ∨
      dist (v 3) (v 0) ≤ 3.01 ∨ dist (v 4) (v 1) ≤ 3.01
  · have := p5M2_cut h057 h100 h132 h065 h092 hM6 hM7 hM8 hLv v01 hEv hDv hcut
    linarith
  have hsd : ∀ n l, 2 ≤ l → l + 2 ≤ 5 → 3.01 < dist (v n) (v (n + l)) := by
    intro n l h1 h2
    by_contra hle
    push Not at hle
    exact hcut (p5_diag_cases hp h1 h2 hle)
  -- the standard edges are `2`
  have edge : ∀ m, m < 4 → dist (v (m + 1)) (v (m + 2)) = 2 := fun m hm =>
    pg_edge_min h087 (by norm_num) hlo hiP5_per hv hc hminP hsd (by omega) (hlo2 m) (hhi301 m) (hlo2 (m + 1))
      (by rw [hiP5_ne (by omega)])
  have s12 : dist (v 1) (v 2) = 2 := edge 0 (by norm_num)
  have s23 : dist (v 2) (v 3) = 2 := edge 1 (by norm_num)
  have s34 : dist (v 3) (v 4) = 2 := edge 2 (by norm_num)
  have s45 : dist (v 4) (v 5) = 2 := edge 3 (by norm_num)
  have hs4 : ∀ i, 1 ≤ i → i < 5 → dist (v i) (v (i + 1)) = 2 := by
    intro i h1 h2
    interval_cases i
    · exact s12
    · exact s23
    · exact s34
    · exact s45
  -- the edge `v 0 v 1` is at an end of its range
  have hd1 : ∀ j, 3 ≤ j → j + 1 ≤ 5 → (3.01 : ℝ) < dist (v 1) (v j) := by
    intro j h3 hj
    have h := hsd 1 (j - 1) (by omega) (by omega)
    rwa [show 1 + (j - 1) = j by omega] at h
  have e0 : loP 0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ hiP5 0 := hv.2.2.1 0
  rcases eq_or_lt_of_le e0.1 with h2 | h2
  · -- all edges `2`: `5T1`
    have hall : ∀ i, dist (v i) (v (i + 1)) = 2 := by
      intro i
      have hm0 : v i = v (i % 5) := by simpa using pg_rep_mod hp i 0
      rw [hm0, pg_rep_mod hp i 1]
      have h5 : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
      rcases Nat.eq_zero_or_pos (i % 5) with h | h
      · rw [h]
        exact h2.symm
      · exact hs4 _ h h5
    have := hT1 v hLv hall hDv
    linarith
  rcases eq_or_lt_of_le e0.2 with h3 | h3
  · -- the edge `3.01`: `P5e`
    rw [hiP5_0] at h3
    have := he v hv hmin hc hsd h3 hs4
    linarith
  · exact pg_ext h019 (by norm_num) hlo hiP5_per hv hc hminP (by norm_num) hd1 (hlo2 0) (by linarith [hhi301 0])
      (hlo2 1) (by rw [hiP5_ne (by norm_num)]) h2 h3

set_option maxHeartbeats 1000000 in
/-- **`5M2 ⇒ 5T1`**: `P5M2` from `5T1`, `4M6`, `4M7`, `4M8`, the entries and `P5str`, `P5e`. -/
theorem p5M2_of (h087 : Ineq.Entry0087) (h019 : Ineq.Entry0019) (h057 : Ineq.Entry0057)
    (h100 : Ineq.Entry0100) (h132 : Ineq.Entry0132) (h065 : Ineq.Entry0065) (h092 : Ineq.Entry0092)
    (hT1 : P5T1) (hM6 : Q4M6b) (hM7 : Q4M7) (hM8 : Q4M8) (hstr : P5str) (he : P5e) : P5M2 := by
  intro x hL h01 hE hD
  have hh : h0 = 1.26 := rfl
  have hlo : ∀ n, loP (n + 5) = loP n := fun n => rfl
  have hlo2 : ∀ n, 2 ≤ loP n := fun n => le_refl (2 : ℝ)
  have hhi4 : ∀ n, hiP5 n < 4 := fun n => by unfold hiP5; split_ifs <;> norm_num [hh]
  have hhi301 : ∀ n, hiP5 n ≤ 3.01 := fun n => by unfold hiP5; split_ifs <;> norm_num [hh]
  -- `x` is a configuration of `5M2`
  have hx : x ∈ PG 5 loP hiP5 3.01 := by
    refine pg_mem_lfan (by norm_num) hlo hiP5_per hL (fun n hn => ⟨lfan_edge hL (by norm_num) n, ?_⟩) hD
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [hiP5_0]
      exact h01
    · rw [hiP5_ne (by omega)]
      exact hE n h hn
  obtain ⟨v, hv, hmin⟩ := pg_exists_min hlo2 hhi4 ⟨x, hx⟩
  have hvx : tauD v 5 ≤ tauP x 5 := by rw [← tauD_eq_tauP hL.conv]; exact hmin x hx
  have := p5_min h087 h019 h057 h100 h132 h065 h092 hT1 hM6 hM7 hM8 hstr he hv hmin
  linarith

/-- **`5M2` on the closed set**: every configuration of `PG 5 loP hiP5 3.01` has `τ ≥ 0.616`. -/
theorem p5M2c (h087 : Ineq.Entry0087) (h019 : Ineq.Entry0019) (h057 : Ineq.Entry0057)
    (h100 : Ineq.Entry0100) (h132 : Ineq.Entry0132) (h065 : Ineq.Entry0065) (h092 : Ineq.Entry0092)
    (hT1 : P5T1) (hM6 : Q4M6b) (hM7 : Q4M7) (hM8 : Q4M8) (hstr : P5str) (he : P5e) :
    ∀ x ∈ PG 5 loP hiP5 3.01, 0.616 ≤ tauD x 5 := by
  intro x hx
  have hh : h0 = 1.26 := rfl
  have hlo2 : ∀ n, 2 ≤ loP n := fun n => le_refl (2 : ℝ)
  have hhi4 : ∀ n, hiP5 n < 4 := fun n => by unfold hiP5; split_ifs <;> norm_num [hh]
  obtain ⟨v, hv, hmin⟩ := pg_exists_min hlo2 hhi4 ⟨x, hx⟩
  have h1 := p5_min h087 h019 h057 h100 h132 h065 h092 hT1 hM6 hM7 hM8 hstr he hv hmin
  have h2 := hmin x hx
  linarith

end Kepler

#print axioms Kepler.p5M2_of
#print axioms Kepler.p5_min
#print axioms Kepler.p5M2c
