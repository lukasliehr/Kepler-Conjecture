import Kepler.Analytic.Local.QuadM6b

/-!
# `4M6` on the closed set of configurations (Section 7)

**`m7_q4M6c`**: every configuration of `4M6` (the closed set `QG lo6 hi6 3.01`, possibly with straight vertices) has
`τ ≥ 0.513`. The proof of `q4M6b` (`Local/QuadM6b.lean`) from its minimizer on: a minimizer of `τ` on `QG lo6 hi6 3.01`
has no straight vertex below `0.513` (`q4M6str_b`), is then strictly convex, and the terminal systems `4T3`, `4T5` and
the exclusions of the other cases give `τ ≥ 0.513`. This is used for `4M7`, where an edge `2h₀` of a minimizer with a
straight vertex transfers the configuration to `4M6`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 1000000 in
/-- **`4M6` on the closed set**: every `w ∈ QG lo6 hi6 3.01` has `τ ≥ 0.513`. -/
theorem m7_q4M6c (h087 : Ineq.Entry0087) (h019 : Ineq.Entry0019) (h212 : Ineq.Entry0212) (h034 : Ineq.Entry0034)
    (h203 : Ineq.Entry0203) (h036 : Ineq.Entry0036) (h037 : Ineq.Entry0037)
    (h083 : Ineq.Entry0083) (h080 : Ineq.Entry0080) (h081 : Ineq.Entry0081) (h078 : Ineq.Entry0078)
    (h079 : Ineq.Entry0079) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185) (h820 : Ineq.Entry0820)
    (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4 := by
  intro x hx
  by_contra hlt
  push Not at hlt
  have hh : h0 = 1.26 := rfl
  -- a minimizer
  have hlo2 : ∀ n, 2 ≤ lo6 n := fun n => by unfold lo6; split_ifs <;> norm_num [hh]
  have hhi4 : ∀ n, hi6 n < 4 := fun n => by unfold hi6; split_ifs <;> norm_num [hh]
  obtain ⟨v, hv, hmin⟩ := qg_exists_min hlo2 hhi4 ⟨x, hx⟩
  have hvx : tauD v 4 ≤ tauD x 4 := hmin x hx
  -- it is strictly convex
  have hpos : ∀ n, 0 < det3 (v n) (v (n + 1)) (v (n + 2)) := by
    intro n
    refine lt_of_le_of_ne (hv.2.2.2.2 n) (Ne.symm fun h0 => ?_)
    have := q4M6str_b h036 h037 h087 h212 h034 v hv hmin ⟨n, h0⟩
    linarith
  have hc := q4_conv_of_pos hv.1 hpos
  have hτv : tauP v 4 < 0.513 := by rw [← tauD_eq_tauP hc]; linarith
  have hminP : ∀ w ∈ QG lo6 hi6 3.01, ConvPoly w 4 → tauP v 4 ≤ tauP w 4 := fun w hw hwc => by
    rw [← tauD_eq_tauP hc, ← tauD_eq_tauP hwc]
    exact hmin w hw
  -- the data of `v`
  have hp := hv.1
  have hn := hv.2.1
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
  have e01 : 2 * h0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 3.01 := by
    have h := hv.2.2.1 0
    rwa [lo6_0, hi6_0] at h
  have e12 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0 := by
    have h := hv.2.2.1 1
    rwa [lo6_1, hi6_1] at h
  have e23 : 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 2 * h0 := by
    have h := hv.2.2.1 2
    rwa [lo6_2, hi6_2] at h
  have e30 : 2 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ 2 * h0 := by
    have h : lo6 3 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ hi6 3 := hv.2.2.1 3
    rwa [lo6_3, hi6_3, v4] at h
  have hd02 : 3.01 ≤ dist (v 0) (v 2) := hv.2.2.2.1 0
  have hd13 : 3.01 ≤ dist (v 1) (v 3) := hv.2.2.2.1 1
  -- a diagonal equal to `3.01` gives `4T5`
  have d13 : 3.01 < dist (v 1) (v 3) := by
    rcases eq_or_lt_of_le hd13 with h | h
    · have := q4_T5 h212 h034 hc hn e01 e12 e23 e30 h.symm
      linarith
    · exact h
  have d02 : 3.01 < dist (v 0) (v 2) := by
    rcases eq_or_lt_of_le hd02 with h | h
    · have := q4_T5' h212 h034 hc hn e01 e12 e23 e30 h.symm
      linarith
    · exact h
  -- the standard edges have length `2` (lateral motions of `v 1`, `v 2`, `v 3`)
  have shiftlat : ∀ m, m ≤ 4 → ∀ w' ∈ QG (fun n => lo6 (n + m)) (fun n => hi6 (n + m)) 3.01, ConvPoly w' 4 →
      tauP w' 4 < tauP v 4 → False := by
    intro m hm w' hw' hwc' hlt'
    have hw := qg_unshift lo6_per hi6_per hm hw'
    have hwc := hwc'.shift (4 - m)
    have h := hminP _ hw hwc
    rw [tauP_shift hwc' (4 - m)] at h
    linarith
  have plo : ∀ m n, (fun n => lo6 (n + m)) (n + 4) = (fun n => lo6 (n + m)) n := fun m n => by
    show lo6 (n + 4 + m) = lo6 (n + m)
    rw [show n + 4 + m = (n + m) + 4 by ring, lo6_per]
  have phi : ∀ m n, (fun n => hi6 (n + m)) (n + 4) = (fun n => hi6 (n + m)) n := fun m n => by
    show hi6 (n + 4 + m) = hi6 (n + m)
    rw [show n + 4 + m = (n + m) + 4 by ring, hi6_per]
  have s12 : dist (v 1) (v 2) = 2 := by
    by_contra hne
    have h12 : lo6 1 < dist (v 1) (v 2) := by rw [lo6_1]; exact lt_of_le_of_ne e12.1 (Ne.symm hne)
    obtain ⟨w, hw, hwc, hlt⟩ := qg_lat1 h087 lo6_per hi6_per hv hc (by norm_num) d13
      (by rw [lo6_0]; norm_num [hh]) (by rw [hi6_0]) (by rw [lo6_1]) (by rw [hi6_1]) h12
    linarith [hminP w hw hwc]
  have s23 : dist (v 2) (v 3) = 2 := by
    by_contra hne
    have h13' : (3.01 : ℝ) < dist (v (1 + 1)) (v (3 + 1)) := by
      show 3.01 < dist (v 2) (v 4)
      rw [v4, dist_comm]
      exact d02
    have h12' : lo6 (1 + 1) < dist (v (1 + 1)) (v (2 + 1)) := by
      show lo6 2 < dist (v 2) (v 3)
      rw [lo6_2]
      exact lt_of_le_of_ne e23.1 (Ne.symm hne)
    obtain ⟨w', hw', hwc', hlt'⟩ := qg_lat1 h087 (plo 1) (phi 1) (qg_shift hv 1) (hc.shift 1) (by norm_num) h13'
      (le_of_eq lo6_1.symm) (by show hi6 1 ≤ 3.01; rw [hi6_1]; norm_num [hh])
      (le_of_eq lo6_2.symm) (le_of_eq hi6_2) h12'
    rw [tauP_shift hc 1] at hlt'
    exact shiftlat 1 (by norm_num) w' hw' hwc' hlt'
  have s30 : dist (v 3) (v 0) = 2 := by
    by_contra hne
    have h13' : (3.01 : ℝ) < dist (v (1 + 2)) (v (3 + 2)) := by
      show 3.01 < dist (v 3) (v 5)
      rw [v5, dist_comm]
      exact d13
    have h12' : lo6 (1 + 2) < dist (v (1 + 2)) (v (2 + 2)) := by
      show lo6 3 < dist (v 3) (v 4)
      rw [lo6_3, v4]
      exact lt_of_le_of_ne e30.1 (Ne.symm hne)
    obtain ⟨w', hw', hwc', hlt'⟩ := qg_lat1 h087 (plo 2) (phi 2) (qg_shift hv 2) (hc.shift 2) (by norm_num) h13'
      (le_of_eq lo6_2.symm) (by show hi6 2 ≤ 3.01; rw [hi6_2]; norm_num [hh])
      (le_of_eq lo6_3.symm) (le_of_eq hi6_3) h12'
    rw [tauP_shift hc 2] at hlt'
    exact shiftlat 2 (by norm_num) w' hw' hwc' hlt'
  -- the distinguished edge is `2h₀` or `3.01`
  rcases eq_or_lt_of_le e01.1 with h | h
  · exact q4_T2h0 h203 h.symm s12 s23 s30 hd02 hd13
  rcases eq_or_lt_of_le e01.2 with h' | h'
  · have := q4_T3' h083 h080 h081 h078 h079 h030 h185 h820 h821 h822 hc hn h' s12 s23 s30 d02 d13
    linarith
  · exact qg_ext h019 lo6_per hi6_per hv hc hminP (by norm_num) d13 (hlo2 0) (by rw [hi6_0]; norm_num)
      (hlo2 1) (by rw [hi6_1]) (by rw [lo6_0]; exact h) (by rw [hi6_0]; exact h')

end Kepler

#print axioms Kepler.m7_q4M6c
