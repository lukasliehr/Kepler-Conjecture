import Kepler.Analytic.Local.M78Str

/-!
# The system `4M7` (Section 7): data, symmetries, slices

`4M7` is the closed set `QG lo7 hi7 3.01` (`Local/M78Base.lean`): the edges `v 0 v 1`, `v 3 v 0 ∈ [2h₀, 3.01]`, the
edges `v 1 v 2`, `v 2 v 3` standard, both diagonals `≥ 3.01`.

* `m7_data`: the data of a configuration.
* The frames used below: the shifts by `1` and `3` (systems `QG (lo7 (· + m)) (hi7 (· + m)) 3.01`) and the
  reflection `qr v = (-v 1, -v 0, -v 3, -v 2)`, which lies in the system of the shift by `3` (`m7_qr`); the reflection
  followed by the shift by `1`, `R v = (-v 0, -v 3, -v 2, -v 1)`, preserves `4M7` (`m7_refl`) and swaps the two long
  edges. Minimizers stay minimizers (`m7_min1`, `m7_min3`).
* `m7_to6`, `m7_to6'`: a long edge `≤ 2h₀` makes the configuration (or its shift by `3`) one of `4M6`.
* The slices: `v 1 v 3 = 3.01` gives `3T1 + 3T3` (`m7_T13`), `v 0 v 2 = 3.01` two triangles `3T4` (`m7_T02`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

theorem m7_lo4 : lo7 4 = 2 * h0 := by norm_num [lo7]
theorem m7_lo5 : lo7 5 = 2 := by norm_num [lo7]
theorem m7_lo6 : lo7 6 = 2 := by norm_num [lo7]
theorem m7_hi4 : hi7 4 = 3.01 := by norm_num [hi7]
theorem m7_hi5 : hi7 5 = 2 * h0 := by norm_num [hi7]
theorem m7_hi6 : hi7 6 = 2 * h0 := by norm_num [hi7]

theorem m7_per1 (n : ℕ) : (fun n => lo7 (n + 1)) (n + 4) = (fun n => lo7 (n + 1)) n := by
  show lo7 (n + 4 + 1) = lo7 (n + 1)
  rw [show n + 4 + 1 = n + 1 + 4 by ring, lo7_per]

theorem m7_hper1 (n : ℕ) : (fun n => hi7 (n + 1)) (n + 4) = (fun n => hi7 (n + 1)) n := by
  show hi7 (n + 4 + 1) = hi7 (n + 1)
  rw [show n + 4 + 1 = n + 1 + 4 by ring, hi7_per]

theorem m7_per3 (n : ℕ) : (fun n => lo7 (n + 3)) (n + 4) = (fun n => lo7 (n + 3)) n := by
  show lo7 (n + 4 + 3) = lo7 (n + 3)
  rw [show n + 4 + 3 = n + 3 + 4 by ring, lo7_per]

theorem m7_hper3 (n : ℕ) : (fun n => hi7 (n + 3)) (n + 4) = (fun n => hi7 (n + 3)) n := by
  show hi7 (n + 4 + 3) = hi7 (n + 3)
  rw [show n + 4 + 3 = n + 3 + 4 by ring, hi7_per]

/-- The data of a configuration of `4M7`. -/
theorem m7_data {v : ℕ → R3} (hv : v ∈ QG lo7 hi7 3.01) :
    (∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0) ∧ (2 * h0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 3.01) ∧
      (2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0) ∧ (2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 2 * h0) ∧
      (2 * h0 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ 3.01) ∧ 3.01 ≤ dist (v 0) (v 2) ∧
      3.01 ≤ dist (v 1) (v 3) := by
  obtain ⟨hp, hn, he, hd, -⟩ := hv
  have v4 : v 4 = v 0 := hp 0
  refine ⟨hn, ?_, ?_, ?_, ?_, hd 0, hd 1⟩
  · have h := he 0
    rwa [lo7_0, hi7_0] at h
  · have h := he 1
    rwa [lo7_1, hi7_1] at h
  · have h := he 2
    rwa [lo7_2, hi7_2] at h
  · have h : lo7 3 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ hi7 3 := he 3
    rwa [lo7_3, hi7_3, v4] at h

/-! ## Frames -/

/-- The reflection `qr v = (-v 1, -v 0, -v 3, -v 2)` lies in the system of the shift by `3`. -/
theorem m7_qr {v : ℕ → R3} (hv : v ∈ QG lo7 hi7 3.01) :
    qr v ∈ QG (fun n => lo7 (n + 3)) (fun n => hi7 (n + 3)) 3.01 :=
  m78_qr_mem m7_per3 m7_hper3 (by show lo7 3 = lo7 0; rw [lo7_3, lo7_0])
    (by show lo7 4 = lo7 3; rw [m7_lo4, lo7_3]) (by show lo7 5 = lo7 2; rw [m7_lo5, lo7_2])
    (by show lo7 6 = lo7 1; rw [m7_lo6, lo7_1]) (by show hi7 3 = hi7 0; rw [hi7_3, hi7_0])
    (by show hi7 4 = hi7 3; rw [m7_hi4, hi7_3]) (by show hi7 5 = hi7 2; rw [m7_hi5, hi7_2])
    (by show hi7 6 = hi7 1; rw [m7_hi6, hi7_1]) hv

/-- **The reflection `R v = (-v 0, -v 3, -v 2, -v 1)` preserves `4M7`** (it swaps the long edges). -/
theorem m7_refl {v : ℕ → R3} (hv : v ∈ QG lo7 hi7 3.01) : (fun n => qr v (n + 1)) ∈ QG lo7 hi7 3.01 := by
  have h : (fun n => qr v (n + 1)) ∈ QG (fun n => lo7 (n + 1 + 3)) (fun n => hi7 (n + 1 + 3)) 3.01 :=
    qg_shift (m7_qr hv) 1
  have el : (fun n => lo7 (n + 1 + 3)) = lo7 := funext fun n => by rw [show n + 1 + 3 = n + 4 by ring, lo7_per]
  have eh : (fun n => hi7 (n + 1 + 3)) = hi7 := funext fun n => by rw [show n + 1 + 3 = n + 4 by ring, hi7_per]
  rwa [el, eh] at h

theorem m7_refl_tau {v : ℕ → R3} (hp : ∀ n, v (n + 4) = v n) : tauD (fun n => qr v (n + 1)) 4 = tauD v 4 := by
  rw [m78_tauD_shift (qr_per v) 1, qr_tauD hp]

theorem m7_qr6 (v : ℕ → R3) : qr v 6 = -v 3 := rfl

/-- The reflection of a strictly convex quadrilateral is strictly convex. -/
theorem m7_refl_conv {v : ℕ → R3} (hp : ∀ n, v (n + 4) = v n)
    (hpos : ∀ n, 0 < det3 (v n) (v (n + 1)) (v (n + 2))) : ConvPoly (fun n => qr v (n + 1)) 4 := by
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
  have hRp : ∀ n, (fun n => qr v (n + 1)) (n + 4) = (fun n => qr v (n + 1)) n := fun n => by
    show qr v (n + 4 + 1) = qr v (n + 1)
    rw [show n + 4 + 1 = n + 1 + 4 by ring, qr_per]
  refine q4_conv_of_pos4 hRp ?_ ?_ ?_ ?_
  · show 0 < det3 (qr v 1) (qr v 2) (qr v 3)
    rw [qr_1, qr_2, qr_3, qr_det]
    exact hpos 2
  · show 0 < det3 (qr v 2) (qr v 3) (qr v 4)
    rw [qr_2, qr_3, qr_4, qr_det, v5]
    exact hpos 1
  · show 0 < det3 (qr v 3) (qr v 4) (qr v 5)
    rw [qr_3, qr_4, qr_5, qr_det, v4, v5]
    exact hpos 0
  · show 0 < det3 (qr v 4) (qr v 5) (qr v 6)
    rw [qr_4, qr_5, m7_qr6, qr_det]
    exact hpos 3

/-- A minimizer of `4M7` minimizes `τ` on the system of the shift by `1`. -/
theorem m7_min1 {v : ℕ → R3} (hmin : ∀ w ∈ QG lo7 hi7 3.01, tauD v 4 ≤ tauD w 4) :
    ∀ u ∈ QG (fun n => lo7 (n + 1)) (fun n => hi7 (n + 1)) 3.01, tauD v 4 ≤ tauD u 4 := by
  intro u hu
  have h := hmin _ (qg_unshift lo7_per hi7_per (m := 1) (by norm_num) hu)
  rwa [m78_tauD_shift hu.1] at h

/-- A minimizer of `4M7` minimizes `τ` on the system of the shift by `3`. -/
theorem m7_min3 {v : ℕ → R3} (hmin : ∀ w ∈ QG lo7 hi7 3.01, tauD v 4 ≤ tauD w 4) :
    ∀ u ∈ QG (fun n => lo7 (n + 3)) (fun n => hi7 (n + 3)) 3.01, tauD v 4 ≤ tauD u 4 := by
  intro u hu
  have h := hmin _ (qg_unshift lo7_per hi7_per (m := 3) (by norm_num) hu)
  rwa [m78_tauD_shift hu.1] at h

/-- The edge `v 3 v 0 ≤ 2h₀`: a configuration of `4M6`. -/
theorem m7_to6 {v : ℕ → R3} (hv : v ∈ QG lo7 hi7 3.01) (h30 : dist (v 3) (v 0) ≤ 2 * h0) :
    v ∈ QG lo6 hi6 3.01 := by
  have hh : h0 = 1.26 := rfl
  obtain ⟨hn, e01, e12, e23, e30, -, -⟩ := m7_data hv
  have v4 : v 4 = v 0 := hv.1 0
  refine qg_mem_of lo6_per hi6_per hv.1 fun n hn4 => ?_
  interval_cases n
  · exact ⟨hn 0, by rw [lo6_0, hi6_0]; exact e01, hv.2.2.2.1 0, hv.2.2.2.2 0⟩
  · exact ⟨hn 1, by rw [lo6_1, hi6_1]; exact e12, hv.2.2.2.1 1, hv.2.2.2.2 1⟩
  · exact ⟨hn 2, by rw [lo6_2, hi6_2]; exact e23, hv.2.2.2.1 2, hv.2.2.2.2 2⟩
  · refine ⟨hn 3, ?_, hv.2.2.2.1 3, hv.2.2.2.2 3⟩
    rw [lo6_3, hi6_3]
    show 2 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ 2 * h0
    rw [v4]
    exact ⟨by rw [hh] at e30; linarith [e30.1], h30⟩

/-- The edge `v 0 v 1 ≤ 2h₀`: the shift by `3` is a configuration of `4M6`. -/
theorem m7_to6' {v : ℕ → R3} (hv : v ∈ QG lo7 hi7 3.01) (h01 : dist (v 0) (v 1) ≤ 2 * h0) :
    (fun n => v (n + 3)) ∈ QG lo6 hi6 3.01 := by
  have hh : h0 = 1.26 := rfl
  have hw := qg_shift hv 3
  obtain ⟨hn, e01, -, -, -, -, -⟩ := m7_data hv
  have v4 : v 4 = v 0 := hv.1 0
  have v5 : v 5 = v 1 := hv.1 1
  refine qg_mem_of lo6_per hi6_per hw.1 fun n hn4 => ?_
  interval_cases n
  · refine ⟨hw.2.1 0, ?_, hw.2.2.2.1 0, hw.2.2.2.2 0⟩
    have h : lo7 3 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ hi7 3 := hw.2.2.1 0
    rw [lo6_0, hi6_0]
    rw [lo7_3, hi7_3] at h
    exact h
  · refine ⟨hw.2.1 1, ?_, hw.2.2.2.1 1, hw.2.2.2.2 1⟩
    rw [lo6_1, hi6_1]
    show 2 ≤ dist (v 4) (v 5) ∧ dist (v 4) (v 5) ≤ 2 * h0
    rw [v4, v5]
    exact ⟨by rw [hh] at e01; linarith [e01.1], h01⟩
  · refine ⟨hw.2.1 2, ?_, hw.2.2.2.1 2, hw.2.2.2.2 2⟩
    have h : lo7 5 ≤ dist (v 5) (v 6) ∧ dist (v 5) (v 6) ≤ hi7 5 := hw.2.2.1 2
    rw [lo6_2, hi6_2]
    rw [m7_lo5, m7_hi5] at h
    exact h
  · refine ⟨hw.2.1 3, ?_, hw.2.2.2.1 3, hw.2.2.2.2 3⟩
    have h : lo7 6 ≤ dist (v 6) (v 7) ∧ dist (v 6) (v 7) ≤ hi7 6 := hw.2.2.1 3
    rw [lo6_3, hi6_3]
    rw [m7_lo6, m7_hi6] at h
    exact h

/-! ## Slices -/

/-- **The slice of `4M7` along `v 1 v 3 = 3.01`**: `3T1` (entry `3603097872`) and `3T3` (entry `4010906068`). -/
theorem m7_T13 (h057 : Ineq.Entry0057) (h065 : Ineq.Entry0065) {v : ℕ → R3} (hv : v ∈ QG lo7 hi7 3.01)
    (h13 : dist (v 1) (v 3) = 3.01) :
    0.513 < tauTri (sx (v 2) (v 1) (v 3)) + tauTri (sx (v 0) (v 1) (v 3)) := by
  have hh : h0 = 1.26 := rfl
  obtain ⟨hn, e01, e12, e23, e30, -, -⟩ := m7_data hv
  have t1 := m78_3T1 h057 (a := v 2) (b := v 1) (c := v 3) (hn 2) (hn 1) (hn 3)
    ⟨by rw [dist_comm]; exact e12.1, by rw [dist_comm]; exact e12.2⟩ e23 h13
  have t2 := tri_3T3 h065 (p := v 0) (a := v 1) (c := v 3) (hn 0) (hn 1) (hn 3)
    ⟨by rw [h13]; norm_num [hh], h13.le⟩ e01 ⟨by rw [dist_comm]; exact e30.1, by rw [dist_comm]; exact e30.2⟩
  linarith

/-- **The slice of `4M7` along `v 0 v 2 = 3.01`**: two triangles `3T4` (entry `6833979866`). -/
theorem m7_T02 (h132 : Ineq.Entry0132) {v : ℕ → R3} (hv : v ∈ QG lo7 hi7 3.01) (h02 : dist (v 0) (v 2) = 3.01) :
    0.513 < tauTri (sx (v 1) (v 0) (v 2)) + tauTri (sx (v 3) (v 0) (v 2)) := by
  have hh : h0 = 1.26 := rfl
  obtain ⟨hn, e01, e12, e23, e30, -, -⟩ := m7_data hv
  have p02 : 2 * h0 ≤ dist (v 0) (v 2) ∧ dist (v 0) (v 2) ≤ 3.01 := ⟨by rw [h02]; norm_num [hh], h02.le⟩
  have t1 := tri_3T4 h132 (p := v 0) (a := v 1) (c := v 2) (hn 0) (hn 1) (hn 2) e12 e01 p02
  have t2 := tri_3T4 h132 (p := v 0) (a := v 3) (c := v 2) (hn 0) (hn 3) (hn 2)
    ⟨by rw [dist_comm]; exact e23.1, by rw [dist_comm]; exact e23.2⟩
    ⟨by rw [dist_comm]; exact e30.1, by rw [dist_comm]; exact e30.2⟩ p02
  rw [q4_tauTri_cyc (v 1) (v 0) (v 2), tauTri_swap (v 0) (v 1) (v 2), q4_tauTri_cyc (v 3) (v 0) (v 2),
    tauTri_swap (v 0) (v 3) (v 2)]
  linarith

end Kepler

#print axioms Kepler.m7_refl
#print axioms Kepler.m7_refl_conv
#print axioms Kepler.m7_to6
#print axioms Kepler.m7_to6'
#print axioms Kepler.m7_T13
#print axioms Kepler.m7_T02
