import Kepler.Analytic.Local.M7LatS
import Kepler.Analytic.Local.M7M6c

/-!
# Straight vertices at a minimizer of `4M7` (Section 7)

Let `v` minimize `τ` on `4M7` (`QG lo7 hi7 3.01`) with a straight vertex.

* `v 3` straight (`m7_str3`): `v 1` is not straight (`m78_no_opp`), and `m78_str3` applies (the slice along
  `v 1 v 3 = 3.01` is `3T1 + 3T3`, `m7_T13`). `v 1` straight: the reflection `R` (`m7_refl`) has `v 3` straight.
* `v 0` straight (`m7_str0`): `v 2` is not straight (`m7_no_opp`), and `m78_str3` applies to the shift by `1` (the
  slice along `v 0 v 2 = 3.01` is two triangles `3T4`, `m7_T02`).
* **`v 2` straight** (`m7_str2`): `v 2 = a v 1 + b v 3` (`a, b > 0`, `m7_cone2`), `v 0` is not straight. If
  `|v 0 - v 2| = 3.01`, the slice (`qs_split`) gives two triangles `3T4`. Otherwise the lateral motions of `v 0` about
  `ℝ v 3` and (by the reflection `qr`) about `ℝ v 1`, which keep `v 2` straight, make both long edges `2h₀` or `3.01`
  and not both `3.01` (`m7_wext`: entries `1834976363`, `6843920790`); an edge `2h₀` transfers the configuration to
  `4M6`, which has `τ ≥ 0.513` on the closed set (`hM6c`, `m7_q4M6c`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- **A straight `v 3` at a minimizer of `4M7`**: `τ ≥ 0.513`. -/
theorem m7_str3 (h057 : Ineq.Entry0057) (h065 : Ineq.Entry0065) (h087 : Ineq.Entry0087) {v : ℕ → R3}
    (hv : v ∈ QG lo7 hi7 3.01) (hmin : ∀ w ∈ QG lo7 hi7 3.01, tauD v 4 ≤ tauD w 4)
    (h3 : det3 (v 2) (v 3) (v 0) = 0) : 0.513 ≤ tauD v 4 := by
  have hh : h0 = 1.26 := rfl
  obtain ⟨hn, e01, e12, e23, e30, d02, d13⟩ := m7_data hv
  have e01' : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 3.01 := ⟨by rw [hh] at e01; linarith [e01.1], e01.2⟩
  have e23' : 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 3.01 := ⟨e23.1, by rw [hh] at e23; linarith [e23.2]⟩
  have e30' : 2 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ 3.01 := ⟨by rw [hh] at e30; linarith [e30.1], e30.2⟩
  have hcop : det3 (v 0) (v 1) (v 2) ≠ 0 := fun h1 =>
    m78_no_opp (hn 0) (hn 1) (hn 2) (hn 3) e01' e12 e23' e30' (Or.inr e23.2) d02 d13 h1 h3
  exact m78_str3 h087 lo7_per hi7_per (lo7_ge 0) (by rw [hi7_0]) lo7_1 (by rw [hi7_1]) (lo7_ge 2)
    (by rw [hi7_2]; norm_num [hh]) (lo7_ge 3) (by rw [hi7_3]) hv hmin h3 hcop (m7_T13 h057 h065 hv)

/-- **A straight `v 0` at a minimizer of `4M7`**: `τ ≥ 0.513`. -/
theorem m7_str0 (h087 : Ineq.Entry0087) (h132 : Ineq.Entry0132) {v : ℕ → R3} (hv : v ∈ QG lo7 hi7 3.01)
    (hmin : ∀ w ∈ QG lo7 hi7 3.01, tauD v 4 ≤ tauD w 4) (hs0 : det3 (v 3) (v 0) (v 1) = 0) :
    0.513 ≤ tauD v 4 := by
  have hh : h0 = 1.26 := rfl
  have hp := hv.1
  have v4 : v 4 = v 0 := hp 0
  obtain ⟨hn, e01, e12, e23, e30, d02, d13⟩ := m7_data hv
  have e01' : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 3.01 := ⟨by rw [hh] at e01; linarith [e01.1], e01.2⟩
  have e30' : 2 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ 3.01 := ⟨by rw [hh] at e30; linarith [e30.1], e30.2⟩
  have hcop : det3 (v 1) (v 2) (v 3) ≠ 0 := fun h2 =>
    m7_no_opp (hn 0) (hn 1) (hn 2) (hn 3) e01' e12 e23 e30' d02 d13 hs0 h2
  have hu := qg_shift hv 1
  have huτ : tauD (fun n => v (n + 1)) 4 = tauD v 4 := m78_tauD_shift hp 1
  have hmin1 := m7_min1 hmin
  have h3 : det3 ((fun n => v (n + 1)) 2) ((fun n => v (n + 1)) 3) ((fun n => v (n + 1)) 0) = 0 := by
    show det3 (v 3) (v 4) (v 1) = 0
    rw [v4]
    exact hs0
  have hT : dist ((fun n => v (n + 1)) 1) ((fun n => v (n + 1)) 3) = 3.01 →
      0.513 < tauTri (sx ((fun n => v (n + 1)) 2) ((fun n => v (n + 1)) 1) ((fun n => v (n + 1)) 3)) +
        tauTri (sx ((fun n => v (n + 1)) 0) ((fun n => v (n + 1)) 1) ((fun n => v (n + 1)) 3)) := by
    intro h
    have h' : dist (v 2) (v 4) = 3.01 := h
    rw [v4, dist_comm] at h'
    have t := m7_T02 h132 hv h'
    show 0.513 < tauTri (sx (v 3) (v 2) (v 4)) + tauTri (sx (v 1) (v 2) (v 4))
    rw [v4, tauTri_swap (v 3) (v 0) (v 2), tauTri_swap (v 1) (v 0) (v 2)]
    linarith
  rw [← huτ]
  exact m78_str3 h087 m7_per1 m7_hper1 (by show 2 ≤ lo7 1; exact lo7_ge 1)
    (by show hi7 1 ≤ 3.01; rw [hi7_1]; norm_num [hh]) (by show lo7 2 = 2; exact lo7_2)
    (by show hi7 2 ≤ 2 * h0; rw [hi7_2]) (by show 2 ≤ lo7 3; exact lo7_ge 3) (by show hi7 3 ≤ 3.01; rw [hi7_3])
    (by show 2 ≤ lo7 4; exact lo7_ge 4) (by show hi7 4 ≤ 3.01; rw [m7_hi4]) hu
    (fun w hw => by rw [huτ]; exact hmin1 w hw) h3 hcop hT

set_option maxHeartbeats 2000000 in
/-- **A straight `v 2` at a minimizer of `4M7`**: `τ ≥ 0.513` (given `4M6` on the closed set). -/
theorem m7_str2 (h019 : Ineq.Entry0019) (h132 : Ineq.Entry0132) (h134 : Ineq.Entry0134)
    (hM6c : ∀ w ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD w 4) {v : ℕ → R3} (hv : v ∈ QG lo7 hi7 3.01)
    (hmin : ∀ w ∈ QG lo7 hi7 3.01, tauD v 4 ≤ tauD w 4) (h2 : det3 (v 1) (v 2) (v 3) = 0) :
    0.513 ≤ tauD v 4 := by
  by_contra hlt
  push Not at hlt
  have hh : h0 = 1.26 := rfl
  have hp := hv.1
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
  have v6 : v 6 = v 2 := hp 2
  obtain ⟨hn, e01, e12, e23, e30, d02, d13⟩ := m7_data hv
  have e01' : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 3.01 := ⟨by rw [hh] at e01; linarith [e01.1], e01.2⟩
  have e30' : 2 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ 3.01 := ⟨by rw [hh] at e30; linarith [e30.1], e30.2⟩
  obtain ⟨a, b, ha, hb, hv2⟩ := m7_cone2 (hn 1) (hn 2) (hn 3) e12 e23 d13 h2
  have hcop0 : det3 (v 3) (v 0) (v 1) ≠ 0 := fun h0' =>
    m7_no_opp (hn 0) (hn 1) (hn 2) (hn 3) e01' e12 e23 e30' d02 d13 h0' h2
  have hd0 : 0 < det3 (v 3) (v 0) (v 1) := by
    have t0 : 0 ≤ det3 (v 0) (v 1) (v 2) := hv.2.2.2.2 0
    have e : det3 (v 0) (v 1) (v 2) = b * det3 (v 3) (v 0) (v 1) := by
      rw [hv2]
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rcases lt_or_gt_of_ne hcop0 with h | h
    · have := mul_neg_of_pos_of_neg hb h
      linarith
    · exact h
  -- the frame `w = (v 3, v 0, v 1, v 2)`
  have hw := qg_shift hv 3
  have hwτ : tauD (fun n => v (n + 3)) 4 = tauD v 4 := m78_tauD_shift hp 3
  have h3w : (fun n => v (n + 3)) 3 = a • (fun n => v (n + 3)) 2 + b • (fun n => v (n + 3)) 0 := by
    show v 6 = a • v 5 + b • v 3
    rw [v6, v5]
    exact hv2
  have hdw : 0 < det3 ((fun n => v (n + 3)) 0) ((fun n => v (n + 3)) 1) ((fun n => v (n + 3)) 2) := by
    show 0 < det3 (v 3) (v 4) (v 5)
    rw [v4, v5]
    exact hd0
  have hi23 : Indep2 (v 2) (v 3) :=
    SCS.indep_of_dist (hn 2).1 (hn 2).2 (hn 3).1 (hn 3).2 e23.1 (by rw [hh] at e23; linarith [e23.2])
  -- the diagonal `v 0 v 2 = 3.01`: the slice, two triangles `3T4`
  rcases eq_or_lt_of_le d02 with h02 | h02
  · have hi02 : Indep2 (v 0) (v 2) :=
      SCS.indep_of_dist (hn 0).1 (hn 0).2 (hn 2).1 (hn 2).2 (by linarith) (by linarith)
    have hi13w : Indep2 ((fun n => v (n + 3)) 1) ((fun n => v (n + 3)) 3) := by
      show Indep2 (v 4) (v 6)
      rw [v4, v6]
      exact hi02
    have hi30w : Indep2 ((fun n => v (n + 3)) 3) ((fun n => v (n + 3)) 0) := by
      show Indep2 (v 6) (v 3)
      rw [v6]
      exact hi23
    have hs := qs_split (w := fun n => v (n + 3)) hw.1 ha hb h3w hdw.ne' hi13w hi30w
    have hs' : tauD v 4 = tauTri (sx (v 1) (v 0) (v 2)) + tauTri (sx (v 3) (v 0) (v 2)) := by
      rw [← hwτ, hs]
      show tauTri (sx (v 5) (v 4) (v 6)) + tauTri (sx (v 3) (v 4) (v 6)) = _
      rw [v4, v5, v6]
    have := m7_T02 h132 hv h02.symm
    linarith
  -- otherwise the long edges, by the lateral motions of `v 0` in the frames `w` and `qr v`
  have hmin3 := m7_min3 hmin
  have W1 := m7_wext h019 h134 hw (fun u hu => by rw [hwτ]; exact hmin3 u hu) ha hb h3w hdw
    (by show 3.01 < dist (v 4) (v 6); rw [v4, v6]; exact h02)
  have hqτ : tauD (qr v) 4 = tauD v 4 := qr_tauD hp
  have h3q : qr v 3 = b • qr v 2 + a • qr v 0 := by
    rw [qr_3, qr_2, qr_0, v5, hv2]
    module
  have hdq : 0 < det3 (qr v 0) (qr v 1) (qr v 2) := by
    rw [qr_0, qr_1, qr_2, qr_det, v4, v5]
    exact hd0
  have W2 := m7_wext h019 h134 (m7_qr hv) (fun u hu => by rw [hqτ]; exact hmin3 u hu) hb ha h3q hdq
    (by rw [qr_1, qr_3, dist_neg_neg, v4]; exact h02)
  obtain ⟨W1a, W1b⟩ := W1
  obtain ⟨W2a, -⟩ := W2
  have x01 : dist (v 0) (v 1) = 2 * h0 ∨ dist (v 0) (v 1) = 3.01 := by
    have h : dist (v 4) (v 5) = 2 * h0 ∨ dist (v 4) (v 5) = 3.01 := W1a
    rwa [v4, v5] at h
  have x30 : dist (v 3) (v 0) = 3.01 → dist (v 0) (v 1) = 2 * h0 := by
    intro h
    have h' : dist (v 3) (v 4) = 3.01 → dist (v 4) (v 5) = 2 * h0 := W1b
    rw [v4, v5] at h'
    exact h' h
  have x03 : dist (v 3) (v 0) = 2 * h0 ∨ dist (v 3) (v 0) = 3.01 := by
    have h : dist (qr v 1) (qr v 2) = 2 * h0 ∨ dist (qr v 1) (qr v 2) = 3.01 := W2a
    rw [qr_1, qr_2, dist_neg_neg, v4, dist_comm] at h
    exact h
  -- an edge `2h₀`: `4M6`
  rcases x03 with h | h
  · have := hM6c v (m7_to6 hv h.le)
    linarith
  rcases x01 with h' | h'
  · have := hM6c _ (m7_to6' hv h'.le)
    rw [hwτ] at this
    linarith
  · have := x30 h
    rw [h'] at this
    norm_num [hh] at this

set_option maxHeartbeats 1000000 in
/-- **Straight vertices at a minimizer of `4M7`**: `τ ≥ 0.513`. -/
theorem m7_str (h057 : Ineq.Entry0057) (h065 : Ineq.Entry0065) (h087 : Ineq.Entry0087) (h019 : Ineq.Entry0019)
    (h132 : Ineq.Entry0132) (h134 : Ineq.Entry0134) (hM6c : ∀ w ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD w 4)
    {v : ℕ → R3} (hv : v ∈ QG lo7 hi7 3.01) (hmin : ∀ w ∈ QG lo7 hi7 3.01, tauD v 4 ≤ tauD w 4)
    (hs : ∃ n, det3 (v n) (v (n + 1)) (v (n + 2)) = 0) : 0.513 ≤ tauD v 4 := by
  obtain ⟨n, hn0⟩ := hs
  have hp := hv.1
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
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
  have e0 : v n = v (n % 4) := by simpa using hm 0
  rw [e0, hm 1, hm 2] at hn0
  have hmod : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 4
  · -- `v 1` straight: the reflection `R` has `v 3` straight
    simp only [Nat.reduceAdd] at hn0
    have hRQ := m7_refl hv
    have hRτ := m7_refl_tau hp
    have h3 : det3 ((fun n => qr v (n + 1)) 2) ((fun n => qr v (n + 1)) 3) ((fun n => qr v (n + 1)) 0) = 0 := by
      show det3 (qr v 3) (qr v 4) (qr v 1) = 0
      rw [qr_3, qr_4, qr_1, qr_det, v4, v5]
      exact hn0
    rw [← hRτ]
    exact m7_str3 h057 h065 h087 hRQ (fun w hw => by rw [hRτ]; exact hmin w hw) h3
  · -- `v 2` straight
    simp only [Nat.reduceAdd] at hn0
    exact m7_str2 h019 h132 h134 hM6c hv hmin hn0
  · -- `v 3` straight
    simp only [Nat.reduceAdd] at hn0
    rw [v4] at hn0
    exact m7_str3 h057 h065 h087 hv hmin hn0
  · -- `v 0` straight
    simp only [Nat.reduceAdd] at hn0
    rw [v4, v5] at hn0
    exact m7_str0 h087 h132 hv hmin hn0

end Kepler

#print axioms Kepler.m7_str3
#print axioms Kepler.m7_str0
#print axioms Kepler.m7_str2
#print axioms Kepler.m7_str
