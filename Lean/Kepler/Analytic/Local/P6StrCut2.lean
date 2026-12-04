import Kepler.Analytic.Local.P6StrCut

/-!
# Straight vertices of hexagons (Section 7): a diagonal `3.01` (Case I of `P6str`)

For a configuration `v` of the closed hexagon system `PG 6 loP hiP6 3.01` (straight vertices allowed):

* `p6s_pent_mem`, **`p6s_cut2`**: a short diagonal `|v 0 - v 2| = 3.01` gives `τ ≥ 0.11 + 0.616 > 0.712` (`3T1`
  and the bound of `5M2` on the closed set, `G5`);
* `p6sQ1 v = (v 3, v 0, v 1, v 2)`, `p6sQ2 v = (v 0, v 3, v 4, v 5)`, `p6s_split_cut3`, **`p6s_cut3`**: a long
  diagonal `|v 0 - v 3| = 3.01` gives two configurations of `4M6` and `τ ≥ 2 · 0.513` (the bound of `4M6` on the
  closed set, `G4`, e.g. `m7_q4M6c`);
* **`p6s_caseI`**: any diagonal `3.01` gives `τ ≥ 0.712` (cyclic shifts).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 1000000 in
/-- The pentagon cut off along a short diagonal `3.01` is a configuration of `5M2`. -/
theorem p6s_pent_mem {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (h02 : dist (v 0) (v 2) = 3.01) :
    p6sPent v ∈ PG 5 loP hiP5 3.01 := by
  have hp := hv.1
  have hn := hv.2.1
  have hd := hv.2.2.2.1
  have hdet := hv.2.2.2.2
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v8 : v 8 = v 2 := by simpa using hp 2
  have v9 : v 9 = v 3 := by simpa using hp 3
  have E := p6s_edge hv
  have E5 : 2 ≤ dist (v 5) (v 0) ∧ dist (v 5) (v 0) ≤ 2 * h0 := by
    have h := E 5
    rwa [show 5 + 1 = 6 from rfl, v6] at h
  have hh : 2 * h0 ≤ 3.01 := p6s_hi301 0
  -- the diagonals
  have g03 : 3.01 ≤ dist (v 0) (v 3) := hd 0 3 (by norm_num) (by norm_num)
  have g04 : 3.01 ≤ dist (v 0) (v 4) := by
    have h := hd 4 2 le_rfl (by norm_num)
    rwa [show 4 + 2 = 6 from rfl, v6, dist_comm] at h
  have g24 : 3.01 ≤ dist (v 2) (v 4) := hd 2 2 le_rfl (by norm_num)
  have g25 : 3.01 ≤ dist (v 2) (v 5) := hd 2 3 (by norm_num) (by norm_num)
  have g35 : 3.01 ≤ dist (v 3) (v 5) := hd 3 2 le_rfl (by norm_num)
  -- the determinants
  have c023 : 0 ≤ det3 (v 0) (v 2) (v 3) := by
    have h := hdet 2 4 (by norm_num) (by norm_num)
    rw [show 2 + 1 = 3 from rfl, show 2 + 4 = 6 from rfl, v6] at h
    rwa [← det3_cyc]
  have c024 : 0 ≤ det3 (v 0) (v 2) (v 4) := le_of_not_gt fun h => p6s_chord_neg hv h
  have c025 : 0 ≤ det3 (v 0) (v 2) (v 5) := by
    have h := hdet 5 3 (by norm_num) (by norm_num)
    rw [show 5 + 1 = 6 from rfl, show 5 + 3 = 8 from rfl, v6, v8] at h
    rwa [det3_cyc]
  have c234 : 0 ≤ det3 (v 2) (v 3) (v 4) := hdet 2 2 le_rfl (by norm_num)
  have c235 : 0 ≤ det3 (v 2) (v 3) (v 5) := hdet 2 3 (by norm_num) (by norm_num)
  have c230 : 0 ≤ det3 (v 2) (v 3) (v 0) := by
    have h := hdet 2 4 (by norm_num) (by norm_num)
    rwa [show 2 + 1 = 3 from rfl, show 2 + 4 = 6 from rfl, v6] at h
  have c345 : 0 ≤ det3 (v 3) (v 4) (v 5) := hdet 3 2 le_rfl (by norm_num)
  have c340 : 0 ≤ det3 (v 3) (v 4) (v 0) := by
    have h := hdet 3 3 (by norm_num) (by norm_num)
    rwa [show 3 + 1 = 4 from rfl, show 3 + 3 = 6 from rfl, v6] at h
  have c342 : 0 ≤ det3 (v 3) (v 4) (v 2) := by rw [det3_cyc]; exact c234
  have c450 : 0 ≤ det3 (v 4) (v 5) (v 0) := by
    have h := hdet 4 2 le_rfl (by norm_num)
    rwa [show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, v6] at h
  have c452 : 0 ≤ det3 (v 4) (v 5) (v 2) := by
    have h := hdet 4 4 (by norm_num) (by norm_num)
    rwa [show 4 + 1 = 5 from rfl, show 4 + 4 = 8 from rfl, v8] at h
  have c453 : 0 ≤ det3 (v 4) (v 5) (v 3) := by rw [det3_cyc]; exact c345
  have c502 : 0 ≤ det3 (v 5) (v 0) (v 2) := by
    have h := hdet 5 3 (by norm_num) (by norm_num)
    rwa [show 5 + 1 = 6 from rfl, show 5 + 3 = 8 from rfl, v6, v8] at h
  have c503 : 0 ≤ det3 (v 5) (v 0) (v 3) := by
    have h := hdet 5 4 (by norm_num) (by norm_num)
    rwa [show 5 + 1 = 6 from rfl, show 5 + 4 = 9 from rfl, v6, v9] at h
  have c504 : 0 ≤ det3 (v 5) (v 0) (v 4) := by rw [det3_cyc]; exact c450
  refine pg_mem_of (by norm_num) (fun n => rfl) hiP5_per (p6sPent_per v) fun n hn5 => ?_
  interval_cases n
  · refine ⟨hn 0, ⟨show (2 : ℝ) ≤ dist (v 0) (v 2) by linarith, show dist (v 0) (v 2) ≤ 3.01 by linarith⟩,
      fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
      · exact g03
      · exact g04
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact c023
      · exact c024
      · exact c025
  · refine ⟨hn 2, E 2, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
      · exact g24
      · exact g25
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact c234
      · exact c235
      · exact c230
  · refine ⟨hn 3, E 3, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
      · exact g35
      · show 3.01 ≤ dist (v 3) (v 0)
        rw [dist_comm]; exact g03
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact c345
      · exact c340
      · exact c342
  · refine ⟨hn 4, E 4, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
      · show 3.01 ≤ dist (v 4) (v 0)
        rw [dist_comm]; exact g04
      · show 3.01 ≤ dist (v 4) (v 2)
        rw [dist_comm]; exact g24
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact c450
      · exact c452
      · exact c453
  · refine ⟨hn 5, E5, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
      · show 3.01 ≤ dist (v 5) (v 2)
        rw [dist_comm]; exact g25
      · show 3.01 ≤ dist (v 5) (v 3)
        rw [dist_comm]; exact g35
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact c502
      · exact c503
      · exact c504

/-- **A short diagonal `3.01`**: `τ ≥ 0.712` (`3T1` and `5M2`). -/
theorem p6s_cut2 (G5 : ∀ x ∈ PG 5 loP hiP5 3.01, 0.616 ≤ tauD x 5) (h057 : Ineq.Entry0057) {v : ℕ → R3}
    (hv : v ∈ PG 6 loP hiP6 3.01) (h02 : dist (v 0) (v 2) = 3.01) : 0.712 ≤ tauD v 6 := by
  have hn := hv.2.1
  have hdet := hv.2.2.2.2
  have E0 := p6s_edge hv 0
  have E1 := p6s_edge hv 1
  have E10 : 2 ≤ dist (v 1) (v 0) ∧ dist (v 1) (v 0) ≤ 2 * h0 := by rw [dist_comm]; exact E0
  -- `v 1` is not straight (`p6s_span`)
  have d012 : 0 < det3 (v 0) (v 1) (v 2) := by
    refine lt_of_le_of_ne (hdet 0 2 le_rfl (by norm_num)) (Ne.symm fun h => ?_)
    obtain ⟨α, β, hα, hβ, hab⟩ := ps_cone (by norm_num) (fun _ => le_refl (2 : ℝ)) p6s_hi301
      (fun _ => Or.inl le_rfl) (le_refl (3.01 : ℝ)) hv (s := 0) h
    have hab' : v 1 = α • v 0 + β • v 2 := hab
    have := p6s_span hα.le hβ.le hab' (hn 0) (hn 2) (hn 1) E10.1 E1.1
    linarith
  have hd' : det3 (v 1) (v 0) (v 2) ≠ 0 := by
    have e : det3 (v 1) (v 0) (v 2) = -det3 (v 0) (v 1) (v 2) := by simp only [det3]; ring
    rw [e]
    linarith
  have hT : 0.11 < w6G (v 1) (v 0) (v 2) := by
    rw [← w6G_eq hd']
    exact m78_3T1 h057 (hn 1) (hn 0) (hn 2) E10 E1 h02
  have hP := G5 _ (p6s_pent_mem hv h02)
  rw [p6s_split_cut2 hv]
  linarith

/-- The quadrilateral `v 3, v 0, v 1, v 2`. -/
def p6sQ1 (v : ℕ → R3) : ℕ → R3 := fun n => v ((n + 3) % 4)

/-- The quadrilateral `v 0, v 3, v 4, v 5`. -/
def p6sQ2 (v : ℕ → R3) : ℕ → R3 := fun n => v (if n % 4 = 0 then 0 else n % 4 + 2)

theorem p6sQ1_per (v : ℕ → R3) (n : ℕ) : p6sQ1 v (n + 4) = p6sQ1 v n := by
  simp only [p6sQ1]
  congr 1
  omega

theorem p6sQ2_per (v : ℕ → R3) (n : ℕ) : p6sQ2 v (n + 4) = p6sQ2 v n := by
  simp only [p6sQ2, Nat.add_mod_right]

/-- **Slicing along `v 0 v 3`** (if `|v 0 - v 3| = 3.01`). -/
theorem p6s_split_cut3 {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (h03 : dist (v 0) (v 3) = 3.01) :
    tauD v 6 = tauD (p6sQ1 v) 4 + tauD (p6sQ2 v) 4 := by
  have hp := hv.1
  have hn := hv.2.1
  have hdet := hv.2.2.2.2
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v7 : v 7 = v 1 := by simpa using hp 1
  have v9 : v 9 = v 3 := by simpa using hp 3
  have hh : h0 = 1.26 := rfl
  have i01 : Indep2 (v 0) (v 1) := p6s_indep_edge hv 0
  have i03 : Indep2 (v 0) (v 3) :=
    SCS.indep_of_dist (hn 0).1 (hn 0).2 (hn 3).1 (hn 3).2 (by linarith) (by linarith)
  have i05 : Indep2 (v 0) (v 5) := by
    have h := (p6s_indep_edge hv 5).symm
    rwa [show 5 + 1 = 6 from rfl, v6] at h
  have i34 : Indep2 (v 3) (v 4) := p6s_indep_edge hv 3
  have i32 : Indep2 (v 3) (v 2) := (p6s_indep_edge hv 2).symm
  have d013 : 0 ≤ det3 (v 0) (v 1) (v 3) := hdet 0 3 (by norm_num) (by norm_num)
  have d035 : 0 ≤ det3 (v 0) (v 3) (v 5) := by
    have h := hdet 5 4 (by norm_num) (by norm_num)
    rw [show 5 + 1 = 6 from rfl, show 5 + 4 = 9 from rfl, v6, v9] at h
    rwa [det3_cyc]
  have d015 : 0 ≤ det3 (v 0) (v 1) (v 5) := by
    have h := hdet 5 2 le_rfl (by norm_num)
    rw [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h
    rwa [det3_cyc]
  have d340 : 0 ≤ det3 (v 3) (v 4) (v 0) := by
    have h := hdet 3 3 (by norm_num) (by norm_num)
    rwa [show 3 + 1 = 4 from rfl, show 3 + 3 = 6 from rfl, v6] at h
  have d302 : 0 ≤ det3 (v 3) (v 0) (v 2) := by
    have h := hdet 2 4 (by norm_num) (by norm_num)
    rw [show 2 + 1 = 3 from rfl, show 2 + 4 = 6 from rfl, v6] at h
    rwa [det3_cyc]
  have d342 : 0 ≤ det3 (v 3) (v 4) (v 2) := by
    have h : 0 ≤ det3 (v 2) (v 3) (v 4) := hdet 2 2 le_rfl (by norm_num)
    rwa [← det3_cyc] at h
  have a0 : 0 < dihV (v 0) (v 1) (v 5) := by
    have h := p6s_angle_pos hv 5
    rwa [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h
  have a3 : 0 < dihV (v 3) (v 4) (v 2) := p6s_angle_pos hv 2
  have s0 := p6s_dih_add i01.ne_zero i01 i03 i05 d013 d035 d015 a0
  have s3 := p6s_dih_add i34.ne_zero i34 i03.symm i32 d340 d302 d342 a3
  rw [p6s_tauD6, qs_tauD4, qs_tauD4]
  have q1 : p6sQ1 v 0 = v 3 := rfl
  have q2 : p6sQ1 v 1 = v 0 := rfl
  have q3 : p6sQ1 v 2 = v 1 := rfl
  have q4 : p6sQ1 v 3 = v 2 := rfl
  have q5 : p6sQ1 v 4 = v 3 := rfl
  have q6 : p6sQ1 v 5 = v 0 := rfl
  have r1 : p6sQ2 v 0 = v 0 := rfl
  have r2 : p6sQ2 v 1 = v 3 := rfl
  have r3 : p6sQ2 v 2 = v 4 := rfl
  have r4 : p6sQ2 v 3 = v 5 := rfl
  have r5 : p6sQ2 v 4 = v 0 := rfl
  have r6 : p6sQ2 v 5 = v 3 := rfl
  rw [q1, q2, q3, q4, q5, q6, r1, r2, r3, r4, r5, r6, v6, v7, s0, s3]
  ring

set_option maxHeartbeats 1000000 in
/-- The two quadrilaterals of a long diagonal `3.01` are configurations of `4M6`. -/
theorem p6s_Q_mem {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (h03 : dist (v 0) (v 3) = 3.01) :
    p6sQ1 v ∈ QG lo6 hi6 3.01 ∧ p6sQ2 v ∈ QG lo6 hi6 3.01 := by
  have hp := hv.1
  have hn := hv.2.1
  have hd := hv.2.2.2.1
  have hdet := hv.2.2.2.2
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v9 : v 9 = v 3 := by simpa using hp 3
  have E := p6s_edge hv
  have hh : (2 : ℝ) * h0 ≤ 3.01 := p6s_hi301 0
  have e30 : dist (v 3) (v 0) = 3.01 := by rw [dist_comm]; exact h03
  have E5 : 2 ≤ dist (v 5) (v 0) ∧ dist (v 5) (v 0) ≤ 2 * h0 := by
    have h := E 5
    rwa [show 5 + 1 = 6 from rfl, v6] at h
  have g13 : 3.01 ≤ dist (v 1) (v 3) := hd 1 2 le_rfl (by norm_num)
  have g02 : 3.01 ≤ dist (v 0) (v 2) := hd 0 2 le_rfl (by norm_num)
  have g35 : 3.01 ≤ dist (v 3) (v 5) := hd 3 2 le_rfl (by norm_num)
  have g40 : 3.01 ≤ dist (v 4) (v 0) := by
    have h := hd 4 2 le_rfl (by norm_num)
    rwa [show 4 + 2 = 6 from rfl, v6] at h
  have c301 : 0 ≤ det3 (v 3) (v 0) (v 1) := by
    have h : 0 ≤ det3 (v 0) (v 1) (v 3) := hdet 0 3 (by norm_num) (by norm_num)
    rwa [det3_cyc] at h
  have c012 : 0 ≤ det3 (v 0) (v 1) (v 2) := hdet 0 2 le_rfl (by norm_num)
  have c123 : 0 ≤ det3 (v 1) (v 2) (v 3) := hdet 1 2 le_rfl (by norm_num)
  have c230 : 0 ≤ det3 (v 2) (v 3) (v 0) := by
    have h := hdet 2 4 (by norm_num) (by norm_num)
    rwa [show 2 + 1 = 3 from rfl, show 2 + 4 = 6 from rfl, v6] at h
  have c034 : 0 ≤ det3 (v 0) (v 3) (v 4) := by
    have h := hdet 3 3 (by norm_num) (by norm_num)
    rw [show 3 + 1 = 4 from rfl, show 3 + 3 = 6 from rfl, v6] at h
    rwa [← det3_cyc]
  have c345 : 0 ≤ det3 (v 3) (v 4) (v 5) := hdet 3 2 le_rfl (by norm_num)
  have c450 : 0 ≤ det3 (v 4) (v 5) (v 0) := by
    have h := hdet 4 2 le_rfl (by norm_num)
    rwa [show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, v6] at h
  have c503 : 0 ≤ det3 (v 5) (v 0) (v 3) := by
    have h := hdet 5 4 (by norm_num) (by norm_num)
    rwa [show 5 + 1 = 6 from rfl, show 5 + 4 = 9 from rfl, v6, v9] at h
  constructor
  · refine qg_mem_of lo6_per hi6_per (p6sQ1_per v) fun n hn4 => ?_
    interval_cases n
    · refine ⟨hn 3, ⟨?_, ?_⟩, ?_, c301⟩
      · show lo6 0 ≤ dist (v 3) (v 0)
        rw [lo6_0, e30]; exact hh
      · show dist (v 3) (v 0) ≤ hi6 0
        rw [hi6_0, e30]
      · show 3.01 ≤ dist (v 3) (v 1)
        rw [dist_comm]; exact g13
    · refine ⟨hn 0, ⟨?_, ?_⟩, g02, c012⟩
      · show lo6 1 ≤ dist (v 0) (v 1)
        rw [lo6_1]; exact (E 0).1
      · show dist (v 0) (v 1) ≤ hi6 1
        rw [hi6_1]; exact (E 0).2
    · refine ⟨hn 1, ⟨?_, ?_⟩, g13, c123⟩
      · show lo6 2 ≤ dist (v 1) (v 2)
        rw [lo6_2]; exact (E 1).1
      · show dist (v 1) (v 2) ≤ hi6 2
        rw [hi6_2]; exact (E 1).2
    · refine ⟨hn 2, ⟨?_, ?_⟩, ?_, c230⟩
      · show lo6 3 ≤ dist (v 2) (v 3)
        rw [lo6_3]; exact (E 2).1
      · show dist (v 2) (v 3) ≤ hi6 3
        rw [hi6_3]; exact (E 2).2
      · show 3.01 ≤ dist (v 2) (v 0)
        rw [dist_comm]; exact g02
  · refine qg_mem_of lo6_per hi6_per (p6sQ2_per v) fun n hn4 => ?_
    interval_cases n
    · refine ⟨hn 0, ⟨?_, ?_⟩, ?_, c034⟩
      · show lo6 0 ≤ dist (v 0) (v 3)
        rw [lo6_0, h03]; exact hh
      · show dist (v 0) (v 3) ≤ hi6 0
        rw [hi6_0, h03]
      · show 3.01 ≤ dist (v 0) (v 4)
        rw [dist_comm]; exact g40
    · refine ⟨hn 3, ⟨?_, ?_⟩, g35, c345⟩
      · show lo6 1 ≤ dist (v 3) (v 4)
        rw [lo6_1]; exact (E 3).1
      · show dist (v 3) (v 4) ≤ hi6 1
        rw [hi6_1]; exact (E 3).2
    · refine ⟨hn 4, ⟨?_, ?_⟩, g40, c450⟩
      · show lo6 2 ≤ dist (v 4) (v 5)
        rw [lo6_2]; exact (E 4).1
      · show dist (v 4) (v 5) ≤ hi6 2
        rw [hi6_2]; exact (E 4).2
    · refine ⟨hn 5, ⟨?_, ?_⟩, ?_, c503⟩
      · show lo6 3 ≤ dist (v 5) (v 0)
        rw [lo6_3]; exact E5.1
      · show dist (v 5) (v 0) ≤ hi6 3
        rw [hi6_3]; exact E5.2
      · show 3.01 ≤ dist (v 5) (v 3)
        rw [dist_comm]; exact g35

/-- **A long diagonal `3.01`**: `τ ≥ 2 · 0.513` (`4M6` on the closed set). -/
theorem p6s_cut3 (G4 : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (h03 : dist (v 0) (v 3) = 3.01) : 0.712 ≤ tauD v 6 := by
  obtain ⟨m1, m2⟩ := p6s_Q_mem hv h03
  have t1 := G4 _ m1
  have t2 := G4 _ m2
  rw [p6s_split_cut3 hv h03]
  linarith

/-- **Case I of `P6str`**: a configuration of the closed hexagon system with a diagonal `3.01` has `τ ≥ 0.712`. -/
theorem p6s_caseI (G5 : ∀ x ∈ PG 5 loP hiP5 3.01, 0.616 ≤ tauD x 5)
    (G4 : ∀ x ∈ QG lo6 hi6 3.01, 0.513 ≤ tauD x 4) (h057 : Ineq.Entry0057) {v : ℕ → R3}
    (hv : v ∈ PG 6 loP hiP6 3.01) (h : ∃ n l, 2 ≤ l ∧ l + 2 ≤ 6 ∧ dist (v n) (v (n + l)) = 3.01) :
    0.712 ≤ tauD v 6 := by
  obtain ⟨n, l, hl1, hl2, hd⟩ := h
  have hp := hv.1
  have hl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
  rcases hl with rfl | rfl | rfl
  · have h := p6s_cut2 G5 h057 (p6s_shift hv n)
      (show dist (v (0 + n)) (v (2 + n)) = 3.01 by rw [zero_add, add_comm]; exact hd)
    rwa [ps_tauD_shift hp n] at h
  · have h := p6s_cut3 G4 (p6s_shift hv n)
      (show dist (v (0 + n)) (v (3 + n)) = 3.01 by rw [zero_add, add_comm]; exact hd)
    rwa [ps_tauD_shift hp n] at h
  · have e : v (2 + (n + 4)) = v n := by rw [show 2 + (n + 4) = n + 6 by ring]; exact hp n
    have h := p6s_cut2 G5 h057 (p6s_shift hv (n + 4))
      (show dist (v (0 + (n + 4))) (v (2 + (n + 4))) = 3.01 by rw [e, zero_add, dist_comm]; exact hd)
    rwa [ps_tauD_shift hp (n + 4)] at h

end Kepler

#print axioms Kepler.p6s_cut2
#print axioms Kepler.p6s_cut3
#print axioms Kepler.p6s_caseI
