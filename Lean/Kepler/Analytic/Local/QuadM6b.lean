import Kepler.Analytic.Local.QuadGProof

/-!
# The system `4M6` with the constant `0.513` of the text (Section 7)

The proof of `Q4M6` (`q4M6_of`, `Local/QuadM6.lean`) and of the absence of straight vertices (`qs_core`,
`q4M6str_of_G`, `Local/QuadStr.lean`) gives `τ > 0.513` in all terminal cases (`4T3`: `q4_T3'`, `4T5`: `q4_T5`,
`q4_T5'`, `q4_T5s`; the other cases are contradictions). **`q4M6b : Q4M6b`** records this: a convex quadrilateral with
the edge `x 0 x 1 ∈ [2h₀, 3.01]`, the other edges standard and both diagonals `≥ 3.01` has `τ ≥ 0.513`. It is needed
for `4M3` (pentagons with diagonals `≥ √8`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- **`4M6`** with the constant `0.513` of the text. -/
def Q4M6b : Prop :=
  ∀ x : ℕ → R3, LFan x 4 → (2 * h0 ≤ dist (x 0) (x 1) ∧ dist (x 0) (x 1) ≤ 3.01) →
    (∀ i, 1 ≤ i → i < 4 → dist (x i) (x (i + 1)) ≤ 2 * h0) → DiagGe x 4 3.01 → 0.513 ≤ tauP x 4

/-- `qs_core` with the constant `0.513`. -/
theorem qs_core_b (h036 : Ineq.Entry0036) (h037 : Ineq.Entry0037) (h087 : Ineq.Entry0087) (h212 : Ineq.Entry0212)
    (h034 : Ineq.Entry0034) (hG' : Q4G') {v : ℕ → R3} (hv : v ∈ QG lo6 hi6 3.01)
    (hmin : ∀ w ∈ QG lo6 hi6 3.01, tauD v 4 ≤ tauD w 4) (h : det3 (v 2) (v 3) (v 0) = 0) :
    0.513 ≤ tauD v 4 := by
  have hh : h0 = 1.26 := rfl
  have hp := hv.1
  obtain ⟨hn, e01, e12, e23, e30, d02, d13⟩ := qs_data hv
  have hd : 0 < det3 (v 0) (v 1) (v 2) := lt_of_le_of_ne (hv.2.2.2.2 0) (Ne.symm (qs_no_str1 h036 h037 hv))
  have i02 : Indep2 (v 0) (v 2) := indep_of_det13 hd.ne'
  have h0' : v 0 ≠ 0 := i02.ne_zero
  have h2' : v 2 ≠ 0 := i02.symm.ne_zero
  -- `v 3 = α v 2 + β v 0` with `α, β > 0`
  obtain ⟨α, β, hαβ⟩ := qs_span h i02.symm
  have hβ : 0 < β :=
    qs_sign_pos hαβ h2' (perpTo_ne_zero i02.symm)
      (qs_dihV_lt h2' (q4_acute h036 (hn 2) (hn 3) (hn 0) e23 e30 (by rw [dist_comm]; linarith)))
  have hα : 0 < α := by
    have hβα : v 3 = β • v 0 + α • v 2 := by rw [hαβ, add_comm]
    exact qs_sign_pos hβα h0' (perpTo_ne_zero i02)
      (qs_dihV_lt h0' (q4_acute h036 (hn 0) (hn 3) (hn 2) (qs_swap e30) (qs_swap e23) (by linarith)))
  have hi30 : Indep2 (v 3) (v 0) :=
    SCS.indep_of_dist (hn 3).1 (hn 3).2 (hn 0).1 (hn 0).2 e30.1 (by rw [hh] at e30; linarith [e30.2])
  -- a diagonal `3.01`: `4T5`
  rcases eq_or_lt_of_le d13 with h13 | h13
  · have hi13 : Indep2 (v 1) (v 3) :=
      SCS.indep_of_dist (hn 1).1 (hn 1).2 (hn 3).1 (hn 3).2 (by linarith) (by linarith)
    have hs := qs_split hp hα hβ hαβ hd.ne' hi13 hi30
    have := q4_T5s h212 h034 hn e01 e12 e23 e30 h13.symm hs
    linarith
  -- an edge `2` next to the distinguished edge: Lemma `G`
  rcases eq_or_lt_of_le e12.1 with h12 | h12
  · exact (hG' v hv α β hα hβ hαβ hd h12.symm).elim
  -- otherwise the lateral motion of `v 1` decreases `τ`
  obtain ⟨w, hw, hlt⟩ := qs_lat h087 hv hα hβ hαβ hd h13 h12
  linarith [hmin w hw]

/-- **A minimizer of `τ` on `4M6` with a straight vertex has `τ ≥ 0.513`.** -/
theorem q4M6str_b (h036 : Ineq.Entry0036) (h037 : Ineq.Entry0037) (h087 : Ineq.Entry0087)
    (h212 : Ineq.Entry0212) (h034 : Ineq.Entry0034) :
    ∀ v ∈ QG lo6 hi6 3.01, (∀ w ∈ QG lo6 hi6 3.01, tauD v 4 ≤ tauD w 4) →
      (∃ n, det3 (v n) (v (n + 1)) (v (n + 2)) = 0) → 0.513 ≤ tauD v 4 := by
  have hG' := q4G'_of_G q4G
  rintro v hv hmin ⟨n, hn⟩
  have hp := hv.1
  have hq : ∀ m q, v (m + 4 * q) = v m := by
    intro m q
    induction q with
    | zero => simp
    | succ q ih => rw [show m + 4 * (q + 1) = (m + 4 * q) + 4 by ring, hp, ih]
  have hm : ∀ j, v (n + j) = v (n % 4 + j) := by
    intro j
    rw [← hq (n % 4 + j) (n / 4)]
    congr 1
    omega
  have hm0 : v n = v (n % 4) := by simpa using hm 0
  rw [hm0, hm 1, hm 2] at hn
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
  have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 4
  · exact absurd hn (qs_no_str1 h036 h037 hv)
  · -- `v 2` is straight: the reflection has `v 3` straight
    have e : det3 (qr v 2) (qr v 3) (qr v 0) = 0 := by
      rw [qr_2, qr_3, qr_0, v5, qr_det]
      exact hn
    have := qs_core_b h036 h037 h087 h212 h034 hG' (qr_mem hv) (qr_min hv hmin) e
    rwa [qr_tauD hp] at this
  · have e : det3 (v 2) (v 3) (v 0) = 0 := by
      have h' : det3 (v 2) (v 3) (v 4) = 0 := hn
      rwa [v4] at h'
    exact qs_core_b h036 h037 h087 h212 h034 hG' hv hmin e
  · have e : det3 (v 3) (v 0) (v 1) = 0 := by
      have h' : det3 (v 3) (v 4) (v 5) = 0 := hn
      rwa [v4, v5] at h'
    exact absurd e (qs_no_str0 h036 h037 hv)

set_option maxHeartbeats 1000000 in
/-- **`4M6` with the constant `0.513`** (`4M6 ⇒ {4T3, 4T5}`; the straight vertices by `q4M6str_b`). -/
theorem q4M6b (h087 : Ineq.Entry0087) (h019 : Ineq.Entry0019) (h212 : Ineq.Entry0212) (h034 : Ineq.Entry0034)
    (h203 : Ineq.Entry0203) (h036 : Ineq.Entry0036) (h037 : Ineq.Entry0037)
    (h083 : Ineq.Entry0083) (h080 : Ineq.Entry0080) (h081 : Ineq.Entry0081) (h078 : Ineq.Entry0078)
    (h079 : Ineq.Entry0079) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185) (h820 : Ineq.Entry0820)
    (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) : Q4M6b := by
  intro x hL h01 hE hD
  by_contra hlt
  push Not at hlt
  have hh : h0 = 1.26 := rfl
  -- `x` is a configuration of `4M6`
  have hx : x ∈ QG lo6 hi6 3.01 := by
    have hnn : ∀ m, 2 ≤ ‖x m‖ ∧ ‖x m‖ ≤ 2 * h0 := fun m => ⟨hL.norm_ge m, hL.norm_le m⟩
    have hdet : ∀ m, 0 ≤ det3 (x m) (x (m + 1)) (x (m + 2)) :=
      fun m => (hL.conv.convex m 2 le_rfl (by norm_num)).le
    have hdg : ∀ m, 3.01 ≤ dist (x m) (x (m + 2)) := fun m => lfan_diag2 hL hD m
    have x4 : x 4 = x 0 := hL.conv.x_k
    refine qg_mem_of lo6_per hi6_per hL.conv.per fun n hn => ?_
    interval_cases n
    · exact ⟨hnn 0, by rw [lo6_0, hi6_0]; exact h01, hdg 0, hdet 0⟩
    · exact ⟨hnn 1, by rw [lo6_1, hi6_1]; exact ⟨lfan_sep_mod hL (by norm_num), hE 1 le_rfl (by norm_num)⟩,
        hdg 1, hdet 1⟩
    · exact ⟨hnn 2, by rw [lo6_2, hi6_2]; exact ⟨lfan_sep_mod hL (by norm_num), hE 2 (by norm_num) (by norm_num)⟩,
        hdg 2, hdet 2⟩
    · exact ⟨hnn 3, by rw [lo6_3, hi6_3]; exact ⟨lfan_sep_mod hL (by norm_num), hE 3 (by norm_num) (by norm_num)⟩,
        hdg 3, hdet 3⟩
  -- a minimizer
  have hlo2 : ∀ n, 2 ≤ lo6 n := fun n => by unfold lo6; split_ifs <;> norm_num [hh]
  have hhi4 : ∀ n, hi6 n < 4 := fun n => by unfold hi6; split_ifs <;> norm_num [hh]
  obtain ⟨v, hv, hmin⟩ := qg_exists_min hlo2 hhi4 ⟨x, hx⟩
  have hvx : tauD v 4 ≤ tauP x 4 := by rw [← tauD_eq_tauP hL.conv]; exact hmin x hx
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


/-- `Q4M6b` implies `Q4M6`. -/
theorem q4M6_of_b (h : Q4M6b) : Q4M6 := fun x hL h01 hE hD => le_trans (by norm_num) (h x hL h01 hE hD)

end Kepler

#print axioms Kepler.q4M6str_b
#print axioms Kepler.q4M6b
