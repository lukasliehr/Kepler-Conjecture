import Kepler.Analytic.Local.M78Str

/-!
# The system `4M8` (Section 7): `Q4M8`

**`m78_q4M8 : Q4M8`** (from the entries and `Q4M6b`): a convex quadrilateral with two opposite edges `v 0 v 1`,
`v 2 v 3 ∈ [2h₀, 3.01]`, the other edges standard and both diagonals `≥ 3.01` has `τ ≥ 0.513`. Let `v` be a minimizer
of `τ` on the closed set `QG lo8 hi8 3.01` (`τ(v) < 0.513` assumed).

* A straight vertex (`m78_str8`): by the shift by `2` and the reflection `qr` (both preserve the system) it is `v 3`;
  `v 1` is not straight as well (`m78_no_opp`), and `m78_str3` applies, the slice along `v 1 v 3 = 3.01` giving two
  triangles `3T4` (`m78_T44`).
* Otherwise `v` is strictly convex. A diagonal `3.01` gives two triangles `3T4`. The standard edges are `2` (lateral
  motions, `qg_lat1`), the others `2h₀` or `3.01` (`qg_ext`, entry `1834976363`). An edge `2h₀` is `4M6`
  (`Q4M6b`); two edges `3.01` give a diagonal `< 3.62` (entry `2171548893`) and two triangles `3T7`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- The data of a configuration of `4M8`. -/
theorem m78_data8 {v : ℕ → R3} (hv : v ∈ QG lo8 hi8 3.01) :
    (∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0) ∧ (2 * h0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 3.01) ∧
      (2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0) ∧ (2 * h0 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 3.01) ∧
      (2 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ 2 * h0) ∧ 3.01 ≤ dist (v 0) (v 2) ∧ 3.01 ≤ dist (v 1) (v 3) := by
  obtain ⟨hp, hn, he, hd, -⟩ := hv
  have v4 : v 4 = v 0 := hp 0
  refine ⟨hn, ?_, ?_, ?_, ?_, hd 0, hd 1⟩
  · have h := he 0
    rwa [lo8_0, hi8_0] at h
  · have h := he 1
    rwa [lo8_1, hi8_1] at h
  · have h := he 2
    rwa [lo8_2, hi8_2] at h
  · have h : lo8 3 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ hi8 3 := he 3
    rwa [lo8_3, hi8_3, v4] at h

/-- The shift by `2` preserves `4M8`. -/
theorem m78_shift8 {v : ℕ → R3} (hv : v ∈ QG lo8 hi8 3.01) : (fun k => v (k + 2)) ∈ QG lo8 hi8 3.01 := by
  have h := qg_shift hv 2
  have el : (fun k => lo8 (k + 2)) = lo8 := funext lo8_per2
  have eh : (fun k => hi8 (k + 2)) = hi8 := funext hi8_per2
  rwa [el, eh] at h

/-- The reflection preserves `4M8`. -/
theorem m78_refl8 {v : ℕ → R3} (hv : v ∈ QG lo8 hi8 3.01) : qr v ∈ QG lo8 hi8 3.01 :=
  m78_qr_mem lo8_per hi8_per rfl (by rw [lo8_1, lo8_3]) rfl (by rw [lo8_3, lo8_1]) rfl (by rw [hi8_1, hi8_3]) rfl
    (by rw [hi8_3, hi8_1]) hv

/-- **The slice of `4M8` along `v 1 v 3 = 3.01`**: two triangles `3T4` (entry `6833979866`). -/
theorem m78_T44 (h132 : Ineq.Entry0132) {v : ℕ → R3} (hv : v ∈ QG lo8 hi8 3.01) (h13 : dist (v 1) (v 3) = 3.01) :
    0.513 < tauTri (sx (v 2) (v 1) (v 3)) + tauTri (sx (v 0) (v 1) (v 3)) := by
  have hh : h0 = 1.26 := rfl
  obtain ⟨hn, e01, e12, e23, e30, -, -⟩ := m78_data8 hv
  have t1 := tri_3T4 h132 (p := v 3) (a := v 2) (c := v 1) (hn 3) (hn 2) (hn 1) (by rw [dist_comm]; exact e12)
    (by rw [dist_comm]; exact e23) ⟨by rw [dist_comm, h13]; norm_num [hh], by rw [dist_comm, h13]⟩
  have t2 := tri_3T4 h132 (p := v 1) (a := v 3) (c := v 0) (hn 1) (hn 3) (hn 0) e30
    ⟨by rw [h13]; norm_num [hh], by rw [h13]⟩ (by rw [dist_comm]; exact e01)
  rw [q4_tauTri_cyc (v 2) (v 1) (v 3), q4_tauTri_cyc (v 1) (v 3) (v 2), q4_tauTri_cyc (v 0) (v 1) (v 3)]
  linarith

/-- A straight `v 3` at a minimizer of `4M8`. -/
theorem m78_str8_3 (h087 : Ineq.Entry0087) (h132 : Ineq.Entry0132) {v : ℕ → R3} (hv : v ∈ QG lo8 hi8 3.01)
    (hmin : ∀ w ∈ QG lo8 hi8 3.01, tauD v 4 ≤ tauD w 4) (h3 : det3 (v 2) (v 3) (v 0) = 0) :
    0.513 ≤ tauD v 4 := by
  have hh : h0 = 1.26 := rfl
  obtain ⟨hn, e01, e12, e23, e30, d02, d13⟩ := m78_data8 hv
  have e01' : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 3.01 := ⟨by rw [hh] at e01; linarith [e01.1], e01.2⟩
  have e23' : 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 3.01 := ⟨by rw [hh] at e23; linarith [e23.1], e23.2⟩
  have e30' : 2 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ 3.01 := ⟨e30.1, by rw [hh] at e30; linarith [e30.2]⟩
  have hcop : det3 (v 0) (v 1) (v 2) ≠ 0 := fun h1 =>
    m78_no_opp (hn 0) (hn 1) (hn 2) (hn 3) e01' e12 e23' e30' (Or.inl e30.2) d02 d13 h1 h3
  exact m78_str3 h087 lo8_per hi8_per (lo8_ge 0) (by rw [hi8_0]) lo8_1 (by rw [hi8_1]) (lo8_ge 2) (by rw [hi8_2])
    (lo8_ge 3) (by rw [hi8_3]; norm_num [hh]) hv hmin h3 hcop (m78_T44 h132 hv)

/-- **Straight vertices at a minimizer of `4M8`**: `τ ≥ 0.513`. -/
theorem m78_str8 (h087 : Ineq.Entry0087) (h132 : Ineq.Entry0132) {v : ℕ → R3} (hv : v ∈ QG lo8 hi8 3.01)
    (hmin : ∀ w ∈ QG lo8 hi8 3.01, tauD v 4 ≤ tauD w 4) (hs : ∃ n, det3 (v n) (v (n + 1)) (v (n + 2)) = 0) :
    0.513 ≤ tauD v 4 := by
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
  have hT : ∀ u ∈ QG lo8 hi8 3.01, tauD u 4 = tauD v 4 → ∀ w ∈ QG lo8 hi8 3.01, tauD u 4 ≤ tauD w 4 :=
    fun u _ hu w hw => by rw [hu]; exact hmin w hw
  have hmod : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 4
  · -- `v 1` straight: the shift by `2`
    simp only [Nat.reduceAdd] at hn0
    have hwQ := m78_shift8 hv
    have hwτ : tauD (fun k => v (k + 2)) 4 = tauD v 4 := m78_tauD_shift hp 2
    have h3 : det3 ((fun k => v (k + 2)) 2) ((fun k => v (k + 2)) 3) ((fun k => v (k + 2)) 0) = 0 := by
      show det3 (v 4) (v 5) (v 2) = 0
      rw [v4, v5]
      exact hn0
    rw [← hwτ]
    exact m78_str8_3 h087 h132 hwQ (hT _ hwQ hwτ) h3
  · -- `v 2` straight: the reflection
    simp only [Nat.reduceAdd] at hn0
    have hwQ := m78_refl8 hv
    have hwτ : tauD (qr v) 4 = tauD v 4 := qr_tauD hp
    have h3 : det3 (qr v 2) (qr v 3) (qr v 0) = 0 := by
      rw [qr_2, qr_3, qr_0, v5, qr_det]
      exact hn0
    rw [← hwτ]
    exact m78_str8_3 h087 h132 hwQ (hT _ hwQ hwτ) h3
  · -- `v 3` straight
    simp only [Nat.reduceAdd] at hn0
    rw [v4] at hn0
    exact m78_str8_3 h087 h132 hv hmin hn0
  · -- `v 0` straight: the reflection, then the shift by `2`
    simp only [Nat.reduceAdd] at hn0
    rw [v4, v5] at hn0
    have hwQ := m78_shift8 (m78_refl8 hv)
    have hwτ : tauD (fun k => qr v (k + 2)) 4 = tauD v 4 := by
      rw [m78_tauD_shift (qr_per v) 2, qr_tauD hp]
    have h3 : det3 ((fun k => qr v (k + 2)) 2) ((fun k => qr v (k + 2)) 3) ((fun k => qr v (k + 2)) 0) = 0 := by
      show det3 (qr v 4) (qr v 5) (qr v 2) = 0
      rw [qr_4, qr_5, qr_2, v5, v4, qr_det]
      exact hn0
    rw [← hwτ]
    exact m78_str8_3 h087 h132 hwQ (hT _ hwQ hwτ) h3

set_option maxHeartbeats 2000000 in
/-- **A minimizer of `τ` on `4M8` has `τ ≥ 0.513`.** -/
theorem m78_min8 (h087 : Ineq.Entry0087) (h019 : Ineq.Entry0019) (h132 : Ineq.Entry0132) (h029 : Ineq.Entry0029)
    (h035 : Ineq.Entry0035) (hM6 : Q4M6b) {v : ℕ → R3} (hv : v ∈ QG lo8 hi8 3.01)
    (hmin : ∀ w ∈ QG lo8 hi8 3.01, tauD v 4 ≤ tauD w 4) : 0.513 ≤ tauD v 4 := by
  by_contra hlt
  push Not at hlt
  have hh : h0 = 1.26 := rfl
  -- it is strictly convex
  have hpos : ∀ n, 0 < det3 (v n) (v (n + 1)) (v (n + 2)) := by
    intro n
    refine lt_of_le_of_ne (hv.2.2.2.2 n) (Ne.symm fun h0' => ?_)
    have := m78_str8 h087 h132 hv hmin ⟨n, h0'⟩
    linarith
  have hc := q4_conv_of_pos hv.1 hpos
  have hτv : tauP v 4 < 0.513 := by rw [← tauD_eq_tauP hc]; linarith
  have hminP : ∀ w ∈ QG lo8 hi8 3.01, ConvPoly w 4 → tauP v 4 ≤ tauP w 4 := fun w hw hwc => by
    rw [← tauD_eq_tauP hc, ← tauD_eq_tauP hwc]
    exact hmin w hw
  have hp := hv.1
  have v4 : v 4 = v 0 := hp 0
  have v5 : v 5 = v 1 := hp 1
  have v6 : v 6 = v 2 := hp 2
  obtain ⟨hn, e01, e12, e23, e30, hd02, hd13⟩ := m78_data8 hv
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
  -- a diagonal `3.01`: two triangles `3T4`
  have d13 : 3.01 < dist (v 1) (v 3) := by
    rcases eq_or_lt_of_le hd13 with h | h
    · have := m78_T44 h132 hv h.symm
      linarith
    · exact h
  have d02 : 3.01 < dist (v 0) (v 2) := by
    rcases eq_or_lt_of_le hd02 with h | h
    · have t1 := tri_3T4 h132 (p := v 0) (a := v 1) (c := v 2) (hn 0) (hn 1) (hn 2) e12 e01
        ⟨by rw [← h]; norm_num [hh], h.symm.le⟩
      have t2 := tri_3T4 h132 (p := v 2) (a := v 3) (c := v 0) (hn 2) (hn 3) (hn 0) e30 e23
        ⟨by rw [dist_comm, ← h]; norm_num [hh], by rw [dist_comm, ← h]⟩
      rw [q4_tauTri_cyc (v 1) (v 0) (v 2), tauTri_swap (v 0) (v 1) (v 2), q4_tauTri_cyc (v 3) (v 0) (v 2),
        q4_tauTri_cyc (v 0) (v 2) (v 3)] at hs02
      linarith
    · exact h
  -- the configuration shifted by `2`
  have hwQ := m78_shift8 hv
  have hwc := hc.shift 2
  have hwτ : tauP (fun k => v (k + 2)) 4 = tauP v 4 := tauP_shift hc 2
  -- the standard edges are `2` (lateral motions of `v 1` and `v 3`)
  have s12 : dist (v 1) (v 2) = 2 := by
    by_contra hne
    have h12' : lo8 1 < dist (v 1) (v 2) := by rw [lo8_1]; exact lt_of_le_of_ne e12.1 (Ne.symm hne)
    obtain ⟨w, hw, hwc', hlt'⟩ := qg_lat1 h087 lo8_per hi8_per hv hc (by norm_num) d13
      (lo8_ge 0) (by rw [hi8_0]) (lo8_ge 1) (by rw [hi8_1]) h12'
    linarith [hminP w hw hwc']
  have s30 : dist (v 3) (v 0) = 2 := by
    by_contra hne
    have h13' : (3.01 : ℝ) < dist ((fun k => v (k + 2)) 1) ((fun k => v (k + 2)) 3) := by
      show 3.01 < dist (v 3) (v 5)
      rw [v5, dist_comm]
      exact d13
    have h12' : lo8 1 < dist ((fun k => v (k + 2)) 1) ((fun k => v (k + 2)) 2) := by
      show lo8 1 < dist (v 3) (v 4)
      rw [lo8_1, v4]
      exact lt_of_le_of_ne e30.1 (Ne.symm hne)
    obtain ⟨w, hw, hwc', hlt'⟩ := qg_lat1 h087 lo8_per hi8_per hwQ hwc (by norm_num) h13'
      (lo8_ge 0) (by rw [hi8_0]) (lo8_ge 1) (by rw [hi8_1]) h12'
    rw [hwτ] at hlt'
    linarith [hminP w hw hwc']
  -- the edges `v 0 v 1` and `v 2 v 3` are `2h₀` or `3.01` (entry `1834976363`)
  have x01 : dist (v 0) (v 1) = 2 * h0 ∨ dist (v 0) (v 1) = 3.01 := by
    rcases eq_or_lt_of_le e01.1 with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le e01.2 with h' | h'
    · exact Or.inr h'
    exact (qg_ext h019 lo8_per hi8_per hv hc hminP (by norm_num) d13 (lo8_ge 0) (by rw [hi8_0]; norm_num)
      (lo8_ge 1) (by rw [hi8_1]) (by rw [lo8_0]; exact h) (by rw [hi8_0]; exact h')).elim
  have x23 : dist (v 2) (v 3) = 2 * h0 ∨ dist (v 2) (v 3) = 3.01 := by
    rcases eq_or_lt_of_le e23.1 with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le e23.2 with h' | h'
    · exact Or.inr h'
    have hwmin : ∀ u ∈ QG lo8 hi8 3.01, ConvPoly u 4 → tauP (fun k => v (k + 2)) 4 ≤ tauP u 4 := by
      intro u hu huc
      rw [hwτ]
      exact hminP u hu huc
    have h13w : (3.01 : ℝ) < dist ((fun k => v (k + 2)) 1) ((fun k => v (k + 2)) 3) := by
      show 3.01 < dist (v 3) (v 5)
      rw [v5, dist_comm]
      exact d13
    exact (qg_ext h019 lo8_per hi8_per hwQ hwc hwmin (by norm_num) h13w (lo8_ge 0) (by rw [hi8_0]; norm_num)
      (lo8_ge 1) (by rw [hi8_1]) (by rw [lo8_0]; exact h) (by rw [hi8_0]; exact h')).elim
  -- an edge `2h₀`: `4M6`
  have hLv : LFan v 4 := m78_lfan hv hc lo8_ge (by norm_num)
  have hDv : DiagGe v 4 3.01 := q4_diag_of hd02 hd13
  rcases x23 with h23' | h23'
  · have := hM6 v hLv e01 (fun i h1 h2 => by
      interval_cases i
      · exact e12.2
      · exact h23'.le
      · show dist (v 3) (v 4) ≤ 2 * h0
        rw [v4]
        exact e30.2) hDv
    linarith
  rcases x01 with h01' | h01'
  · have hwL : LFan (fun k => v (k + 2)) 4 := m78_lfan hwQ hwc lo8_ge (by norm_num)
    have hwD : DiagGe (fun k => v (k + 2)) 4 3.01 := by
      refine q4_diag_of ?_ ?_
      · show 3.01 ≤ dist (v 2) (v 4)
        rw [v4, dist_comm]
        exact hd02
      · show 3.01 ≤ dist (v 3) (v 5)
        rw [v5, dist_comm]
        exact hd13
    have := hM6 (fun k => v (k + 2)) hwL e23 (fun i h1 h2 => by
      interval_cases i
      · show dist (v 3) (v 4) ≤ 2 * h0
        rw [v4]
        exact e30.2
      · show dist (v 4) (v 5) ≤ 2 * h0
        rw [v4, v5]
        exact h01'.le
      · show dist (v 5) (v 6) ≤ 2 * h0
        rw [v5, v6]
        exact e12.2) hwD
    rw [hwτ] at this
    linarith
  -- both edges `3.01`: a diagonal `< 3.62` (entry `2171548893`) and two triangles `3T7`
  rcases m78_short_diag h029 (hn 0).2 (hn 1).2 (hn 2).2 (hn 3).2 h01' s12 h23' s30 with h | h
  · have t1 := m78_3T7 h035 (a := v 1) (b := v 2) (c := v 0) (hn 1) (hn 2) (hn 0) s12
      (by rw [dist_comm]; exact h01') ⟨by rw [dist_comm]; exact d02.le, by rw [dist_comm]; exact h.le⟩
    have t2 := m78_3T7 h035 (a := v 3) (b := v 0) (c := v 2) (hn 3) (hn 0) (hn 2) s30
      (by rw [dist_comm]; exact h23') ⟨d02.le, h.le⟩
    rw [tauTri_swap (v 1) (v 2) (v 0)] at hs02
    linarith
  · have t1 := m78_3T7 h035 (a := v 2) (b := v 1) (c := v 3) (hn 2) (hn 1) (hn 3)
      (by rw [dist_comm]; exact s12) h23' ⟨d13.le, h.le⟩
    have t2 := m78_3T7 h035 (a := v 0) (b := v 3) (c := v 1) (hn 0) (hn 3) (hn 1)
      (by rw [dist_comm]; exact s30) h01' ⟨by rw [dist_comm]; exact d13.le, by rw [dist_comm]; exact h.le⟩
    rw [tauTri_swap (v 0) (v 3) (v 1)] at hs13
    linarith

set_option maxHeartbeats 2000000 in
/-- **`4M8`**: two opposite edges in `[2h₀, 3.01]`, the others standard, both diagonals `≥ 3.01`: `τ ≥ 0.513`. -/
theorem m78_q4M8 (h087 : Ineq.Entry0087) (h019 : Ineq.Entry0019) (h132 : Ineq.Entry0132) (h029 : Ineq.Entry0029)
    (h035 : Ineq.Entry0035) (hM6 : Q4M6b) : Q4M8 := by
  intro x hL h01 h23 h12 h30 hD
  have hh : h0 = 1.26 := rfl
  -- `x` is a configuration of `4M8`
  have hx : x ∈ QG lo8 hi8 3.01 := by
    have hnn : ∀ m, 2 ≤ ‖x m‖ ∧ ‖x m‖ ≤ 2 * h0 := fun m => ⟨hL.norm_ge m, hL.norm_le m⟩
    have hdet : ∀ m, 0 ≤ det3 (x m) (x (m + 1)) (x (m + 2)) :=
      fun m => (hL.conv.convex m 2 le_rfl (by norm_num)).le
    have hdg : ∀ m, 3.01 ≤ dist (x m) (x (m + 2)) := fun m => lfan_diag2 hL hD m
    have x4 : x 4 = x 0 := hL.conv.x_k
    refine qg_mem_of lo8_per hi8_per hL.conv.per fun n hn => ?_
    interval_cases n
    · exact ⟨hnn 0, by rw [lo8_0, hi8_0]; exact h01, hdg 0, hdet 0⟩
    · exact ⟨hnn 1, by rw [lo8_1, hi8_1]; exact ⟨lfan_sep_mod hL (by norm_num), h12⟩, hdg 1, hdet 1⟩
    · exact ⟨hnn 2, by rw [lo8_2, hi8_2]; exact h23, hdg 2, hdet 2⟩
    · refine ⟨hnn 3, ?_, hdg 3, hdet 3⟩
      rw [lo8_3, hi8_3]
      refine ⟨lfan_sep_mod hL (by norm_num), ?_⟩
      show dist (x 3) (x 4) ≤ 2 * h0
      rw [x4]
      exact h30
  obtain ⟨v, hv, hmin⟩ := qg_exists_min lo8_ge hi8_lt ⟨x, hx⟩
  have hvx : tauD v 4 ≤ tauP x 4 := by rw [← tauD_eq_tauP hL.conv]; exact hmin x hx
  have := m78_min8 h087 h019 h132 h029 h035 hM6 hv hmin
  linarith

/-- **`4M8` on the closed set**: every configuration of `QG lo8 hi8 3.01` has `τ ≥ 0.513`. -/
theorem m78_q4M8c (h087 : Ineq.Entry0087) (h019 : Ineq.Entry0019) (h132 : Ineq.Entry0132) (h029 : Ineq.Entry0029)
    (h035 : Ineq.Entry0035) (hM6 : Q4M6b) :
    ∀ x ∈ QG lo8 hi8 3.01, 0.513 ≤ tauD x 4 := by
  intro x hx
  obtain ⟨v, hv, hmin⟩ := qg_exists_min lo8_ge hi8_lt ⟨x, hx⟩
  have h1 := m78_min8 h087 h019 h132 h029 h035 hM6 hv hmin
  have h2 := hmin x hx
  linarith

end Kepler

#print axioms Kepler.m78_str8
#print axioms Kepler.m78_q4M8
#print axioms Kepler.m78_min8
#print axioms Kepler.m78_q4M8c
