import Kepler.Analytic.Local.M7Str
import Kepler.Analytic.Local.P5eProof

/-!
# The system `4M7` (Section 7): `Q4M7`

**`m7_q4M7 : Q4M7`** (from the entries): a convex quadrilateral with two adjacent edges `v 3 v 0`,
`v 0 v 1 ∈ [2h₀, 3.01]`, the other edges standard and both diagonals `≥ 3.01` has `τ ≥ 0.513`. Let `v` be a minimizer
of `τ` on the closed set `QG lo7 hi7 3.01` (`τ(v) < 0.513` assumed).

* A straight vertex: `m7_str` (`Local/M7Str.lean`); it uses `4M6` on the closed set (`m7_q4M6c`).
* Otherwise `v` is strictly convex. A diagonal `3.01` gives `3T1 + 3T3` or two triangles `3T4`. The standard edges
  are `2` (lateral motions, `qg_lat1`), the long edges `2h₀` or `3.01` (`qg_ext`, entry `1834976363`; the edge
  `v 3 v 0` through the reflection `R`). An edge `2h₀` transfers the configuration to `4M6`. Both long edges `3.01`:
  the diagonal `v 1 v 3` is `< 3.915` (entry `6459846571`), and the motion of `v 0` about `ℝ v 3` that shortens
  `v 0 v 1` decreases `τ` ("684", entry `6843920790`, `m7_lat684`), contradicting minimality.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 4000000 in
/-- **A minimizer of `τ` on `4M7` has `τ ≥ 0.513`** (from `4M6` on the closed set). -/
theorem m7_min7 (h057 : Ineq.Entry0057) (h065 : Ineq.Entry0065) (h087 : Ineq.Entry0087)
    (h019 : Ineq.Entry0019) (h132 : Ineq.Entry0132) (h134 : Ineq.Entry0134) (h125 : Ineq.Entry0125)
    (hM6c : ∀ w ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD w 4) {v : ℕ → R3} (hv : v ∈ QG lo7 hi7 3.01)
    (hmin : ∀ w ∈ QG lo7 hi7 3.01, tauD v 4 ≤ tauD w 4) : 0.513 ≤ tauD v 4 := by
  by_contra hlt
  push Not at hlt
  have hh : h0 = 1.26 := rfl
  -- it is strictly convex
  have hpos : ∀ n, 0 < det3 (v n) (v (n + 1)) (v (n + 2)) := by
    intro n
    refine lt_of_le_of_ne (hv.2.2.2.2 n) (Ne.symm fun h0' => ?_)
    have := m7_str h057 h065 h087 h019 h132 h134 hM6c hv hmin ⟨n, h0'⟩
    linarith
  have hc := q4_conv_of_pos hv.1 hpos
  have hτv : tauP v 4 < 0.513 := by rw [← tauD_eq_tauP hc]; linarith
  have hminP : ∀ w ∈ QG lo7 hi7 3.01, ConvPoly w 4 → tauP v 4 ≤ tauP w 4 := fun w hw hwc => by
    rw [← tauD_eq_tauP hc, ← tauD_eq_tauP hwc]
    exact hmin w hw
  have hp := hv.1
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
  have v6 : v 6 = v 2 := hp 2
  obtain ⟨hn, e01, e12, e23, e30, hd02, hd13⟩ := m7_data hv
  -- the two slices
  have hs13 : tauP v 4 = tauTri (sx (v 2) (v 1) (v 3)) + tauTri (sx (v 0) (v 1) (v 3)) := by
    have hs := q4_split (hc.shift 1)
    rw [tauP_shift hc 1] at hs
    have y0 : v (0 + 1) = v 1 := rfl
    have y1 : v (1 + 1) = v 2 := rfl
    have y2 : v (2 + 1) = v 3 := rfl
    have y3 : v (3 + 1) = v 0 := hc.x_k
    simp only [y0, y1, y2, y3] at hs
    exact hs
  have hs02 := q4_split hc
  -- a diagonal `3.01`
  have d13 : 3.01 < dist (v 1) (v 3) := by
    rcases eq_or_lt_of_le hd13 with h | h
    · have := m7_T13 h057 h065 hv h.symm
      linarith
    · exact h
  have d02 : 3.01 < dist (v 0) (v 2) := by
    rcases eq_or_lt_of_le hd02 with h | h
    · have := m7_T02 h132 hv h.symm
      linarith
    · exact h
  -- minimality in the shifted systems
  have unsh : ∀ m, m ≤ 4 → ∀ w' ∈ QG (fun n => lo7 (n + m)) (fun n => hi7 (n + m)) 3.01, ConvPoly w' 4 →
      tauP w' 4 < tauP v 4 → False := by
    intro m hm w' hw' hwc' hlt'
    have hw := qg_unshift lo7_per hi7_per hm hw'
    have hwc := hwc'.shift (4 - m)
    have h := hminP _ hw hwc
    rw [tauP_shift hwc' (4 - m)] at h
    linarith
  -- the standard edges are `2` (lateral motions of `v 1` and `v 2`)
  have s12 : dist (v 1) (v 2) = 2 := by
    by_contra hne
    have h12' : lo7 1 < dist (v 1) (v 2) := by rw [lo7_1]; exact lt_of_le_of_ne e12.1 (Ne.symm hne)
    obtain ⟨w, hw, hwc, hlt'⟩ := qg_lat1 h087 lo7_per hi7_per hv hc (by norm_num) d13 (lo7_ge 0)
      (by rw [hi7_0]) (lo7_ge 1) (by rw [hi7_1]) h12'
    linarith [hminP w hw hwc]
  have s23 : dist (v 2) (v 3) = 2 := by
    by_contra hne
    have h13' : (3.01 : ℝ) < dist ((fun n => v (n + 1)) 1) ((fun n => v (n + 1)) 3) := by
      show 3.01 < dist (v 2) (v 4)
      rw [v4, dist_comm]
      exact d02
    have h12' : (fun n => lo7 (n + 1)) 1 < dist ((fun n => v (n + 1)) 1) ((fun n => v (n + 1)) 2) := by
      show lo7 2 < dist (v 2) (v 3)
      rw [lo7_2]
      exact lt_of_le_of_ne e23.1 (Ne.symm hne)
    obtain ⟨w', hw', hwc', hlt'⟩ := qg_lat1 h087 m7_per1 m7_hper1 (qg_shift hv 1) (hc.shift 1) (by norm_num) h13'
      (by show 2 ≤ lo7 1; exact lo7_ge 1) (by show hi7 1 ≤ 3.01; rw [hi7_1]; norm_num [hh])
      (by show 2 ≤ lo7 2; exact lo7_ge 2) (by show hi7 2 ≤ 2 * h0; rw [hi7_2]) h12'
    rw [tauP_shift hc 1] at hlt'
    exact unsh 1 (by norm_num) w' hw' hwc' hlt'
  -- the long edges are `2h₀` or `3.01` (entry `1834976363`; `v 3 v 0` through the reflection `R`)
  have x01 : dist (v 0) (v 1) = 2 * h0 ∨ dist (v 0) (v 1) = 3.01 := by
    rcases eq_or_lt_of_le e01.1 with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le e01.2 with h' | h'
    · exact Or.inr h'
    exact (qg_ext h019 lo7_per hi7_per hv hc hminP (by norm_num) d13 (lo7_ge 0) (by rw [hi7_0]; norm_num)
      (lo7_ge 1) (by rw [hi7_1]) (by rw [lo7_0]; exact h) (by rw [hi7_0]; exact h')).elim
  have x30 : dist (v 3) (v 0) = 2 * h0 ∨ dist (v 3) (v 0) = 3.01 := by
    rcases eq_or_lt_of_le e30.1 with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le e30.2 with h' | h'
    · exact Or.inr h'
    have hRQ := m7_refl hv
    have hRc := m7_refl_conv hp hpos
    have hRτ := m7_refl_tau hp
    have hRmin : ∀ w ∈ QG lo7 hi7 3.01, ConvPoly w 4 → tauP (fun n => qr v (n + 1)) 4 ≤ tauP w 4 := by
      intro w hw hwc
      rw [← tauD_eq_tauP hRc, ← tauD_eq_tauP hwc, hRτ]
      exact hmin w hw
    have hR13 : (3.01 : ℝ) < dist ((fun n => qr v (n + 1)) 1) ((fun n => qr v (n + 1)) 3) := by
      show 3.01 < dist (qr v 2) (qr v 4)
      rw [qr_2, qr_4, dist_neg_neg, v5, dist_comm]
      exact d13
    have hR01 : dist ((fun n => qr v (n + 1)) 0) ((fun n => qr v (n + 1)) 1) = dist (v 3) (v 0) := by
      show dist (qr v 1) (qr v 2) = dist (v 3) (v 0)
      rw [qr_1, qr_2, dist_neg_neg, v4, dist_comm]
    exact (qg_ext h019 lo7_per hi7_per hRQ hRc hRmin (by norm_num) hR13 (lo7_ge 0) (by rw [hi7_0]; norm_num)
      (lo7_ge 1) (by rw [hi7_1]) (lt_of_lt_of_eq (by rw [lo7_0]; exact h) hR01.symm)
      (lt_of_eq_of_lt hR01 (by rw [hi7_0]; exact h'))).elim
  -- an edge `2h₀`: `4M6`
  rcases x30 with h | h
  · have := hM6c v (m7_to6 hv h.le)
    linarith
  rcases x01 with h' | h'
  · have := hM6c _ (m7_to6' hv h'.le)
    rw [m78_tauD_shift hp 3] at this
    linarith
  -- both long edges `3.01`: "684" for the motion of `v 0` about `ℝ v 3`
  have hd13' : dist (v 1) (v 3) < 3.915 := p5e_diag_lt h125 (p := v 2) (u := v 1) (w := v 3) (hn 2) (hn 1)
    (hn 3) (by rw [dist_comm]; exact s12) s23 (by linarith)
  have hpr : latPr (‖v 3‖ ^ 2) (‖v 1‖ ^ 2) (‖v 1 - v 3‖ ^ 2) ≤ 15.53 := by
    have h1 := (norm_sq_box (hn 3).1 (hn 3).2).1
    have h2 := (norm_sq_box (hn 1).1 (hn 1).2).1
    refine le_trans (q4_latPr_le h1 h2 (sq_nonneg _)) ?_
    have : ‖v 1 - v 3‖ < 3.915 := by rw [← dist_eq_norm]; exact hd13'
    nlinarith [norm_nonneg (v 1 - v 3)]
  obtain ⟨w', hw', hwc', hlt'⟩ := m7_lat684 h134 m7_per3 m7_hper3 (qg_shift hv 3) (hc.shift 3) (by norm_num)
    (show (3.01 : ℝ) < dist ((fun n => v (n + 3)) 1) ((fun n => v (n + 3)) 3) by
      show 3.01 < dist (v 4) (v 6); rw [v4, v6]; exact d02)
    (by show 2 ≤ lo7 4; rw [m7_lo4]; norm_num [hh]) (by show hi7 4 ≤ 3.01; rw [m7_hi4])
    (by show 3 ≤ dist (v 3) (v 4); rw [v4, h]; norm_num) (by show dist (v 3) (v 4) ≤ 3.01; rw [v4, h])
    (by show latPr (‖v 3‖ ^ 2) (‖v 5‖ ^ 2) (‖v 5 - v 3‖ ^ 2) ≤ 15.53; rw [v5]; exact hpr)
    (by show lo7 4 < dist (v 4) (v 5); rw [m7_lo4, v4, v5, h']; norm_num [hh])
  rw [tauP_shift hc 3] at hlt'
  exact unsh 3 (by norm_num) w' hw' hwc' hlt'

set_option maxHeartbeats 4000000 in
/-- **`4M7` from `4M6` on the closed set.** -/
theorem m7_q4M7_of (h057 : Ineq.Entry0057) (h065 : Ineq.Entry0065) (h087 : Ineq.Entry0087)
    (h019 : Ineq.Entry0019) (h132 : Ineq.Entry0132) (h134 : Ineq.Entry0134) (h125 : Ineq.Entry0125)
    (hM6c : ∀ w ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD w 4) : Q4M7 := by
  intro x hL h01 h30 h12 h23 hD
  have hh : h0 = 1.26 := rfl
  -- `x` is a configuration of `4M7`
  have hx : x ∈ QG lo7 hi7 3.01 := by
    have hnn : ∀ m, 2 ≤ ‖x m‖ ∧ ‖x m‖ ≤ 2 * h0 := fun m => ⟨hL.norm_ge m, hL.norm_le m⟩
    have hdet : ∀ m, 0 ≤ det3 (x m) (x (m + 1)) (x (m + 2)) :=
      fun m => (hL.conv.convex m 2 le_rfl (by norm_num)).le
    have hdg : ∀ m, 3.01 ≤ dist (x m) (x (m + 2)) := fun m => lfan_diag2 hL hD m
    have x4 : x 4 = x 0 := hL.conv.x_k
    refine qg_mem_of lo7_per hi7_per hL.conv.per fun n hn => ?_
    interval_cases n
    · exact ⟨hnn 0, by rw [lo7_0, hi7_0]; exact h01, hdg 0, hdet 0⟩
    · exact ⟨hnn 1, by rw [lo7_1, hi7_1]; exact ⟨lfan_sep_mod hL (by norm_num), h12⟩, hdg 1, hdet 1⟩
    · exact ⟨hnn 2, by rw [lo7_2, hi7_2]; exact ⟨lfan_sep_mod hL (by norm_num), h23⟩, hdg 2, hdet 2⟩
    · refine ⟨hnn 3, ?_, hdg 3, hdet 3⟩
      rw [lo7_3, hi7_3]
      show 2 * h0 ≤ dist (x 3) (x 4) ∧ dist (x 3) (x 4) ≤ 3.01
      rw [x4]
      exact h30
  obtain ⟨v, hv, hmin⟩ := qg_exists_min lo7_ge hi7_lt ⟨x, hx⟩
  have hvx : tauD v 4 ≤ tauP x 4 := by rw [← tauD_eq_tauP hL.conv]; exact hmin x hx
  have := m7_min7 h057 h065 h087 h019 h132 h134 h125 hM6c hv hmin
  linarith

/-- **`4M7` on the closed set** (from `4M6` on the closed set): every configuration of `QG lo7 hi7 3.01` has `τ ≥ 0.513`. -/
theorem m7_q4M7c_of (h057 : Ineq.Entry0057) (h065 : Ineq.Entry0065) (h087 : Ineq.Entry0087)
    (h019 : Ineq.Entry0019) (h132 : Ineq.Entry0132) (h134 : Ineq.Entry0134) (h125 : Ineq.Entry0125)
    (hM6c : ∀ w ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD w 4) :
    ∀ x ∈ QG lo7 hi7 3.01, 0.513 ≤ tauD x 4 := by
  intro x hx
  obtain ⟨v, hv, hmin⟩ := qg_exists_min lo7_ge hi7_lt ⟨x, hx⟩
  have h1 := m7_min7 h057 h065 h087 h019 h132 h134 h125 hM6c hv hmin
  have h2 := hmin x hx
  linarith

/-- **`4M7`** (Section 7, Proposition `completeness`, quadrilaterals): two adjacent edges `x 3 x 0`,
`x 0 x 1 ∈ [2h₀, 3.01]`, the others standard, both diagonals `≥ 3.01`: `τ ≥ 0.513`. -/
theorem m7_q4M7 (h057 : Ineq.Entry0057) (h065 : Ineq.Entry0065) (h087 : Ineq.Entry0087)
    (h019 : Ineq.Entry0019) (h132 : Ineq.Entry0132) (h134 : Ineq.Entry0134) (h125 : Ineq.Entry0125)
    (h212 : Ineq.Entry0212) (h034 : Ineq.Entry0034) (h203 : Ineq.Entry0203) (h036 : Ineq.Entry0036)
    (h037 : Ineq.Entry0037) (h083 : Ineq.Entry0083) (h080 : Ineq.Entry0080) (h081 : Ineq.Entry0081)
    (h078 : Ineq.Entry0078) (h079 : Ineq.Entry0079) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185)
    (h820 : Ineq.Entry0820) (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) : Q4M7 :=
  m7_q4M7_of h057 h065 h087 h019 h132 h134 h125
    (m7_q4M6c h087 h019 h212 h034 h203 h036 h037 h083 h080 h081 h078 h079 h030 h185 h820 h821 h822)

/-- **`4M7` on the closed set**, from the entries: every configuration of `QG lo7 hi7 3.01` has `τ ≥ 0.513`. -/
theorem m7_q4M7c (h057 : Ineq.Entry0057) (h065 : Ineq.Entry0065) (h087 : Ineq.Entry0087)
    (h019 : Ineq.Entry0019) (h132 : Ineq.Entry0132) (h134 : Ineq.Entry0134) (h125 : Ineq.Entry0125)
    (h212 : Ineq.Entry0212) (h034 : Ineq.Entry0034) (h203 : Ineq.Entry0203) (h036 : Ineq.Entry0036)
    (h037 : Ineq.Entry0037) (h083 : Ineq.Entry0083) (h080 : Ineq.Entry0080) (h081 : Ineq.Entry0081)
    (h078 : Ineq.Entry0078) (h079 : Ineq.Entry0079) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185)
    (h820 : Ineq.Entry0820) (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) :
    ∀ x ∈ QG lo7 hi7 3.01, 0.513 ≤ tauD x 4 :=
  m7_q4M7c_of h057 h065 h087 h019 h132 h134 h125
    (m7_q4M6c h087 h019 h212 h034 h203 h036 h037 h083 h080 h081 h078 h079 h030 h185 h820 h821 h822)

end Kepler

#print axioms Kepler.m7_q4M7_of
#print axioms Kepler.m7_q4M7
#print axioms Kepler.m7_min7
#print axioms Kepler.m7_q4M7c_of
#print axioms Kepler.m7_q4M7c
