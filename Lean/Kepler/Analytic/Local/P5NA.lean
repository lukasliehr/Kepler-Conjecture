import Kepler.Analytic.Local.P5NGeo
import Kepler.Analytic.Local.P6StrMove
import Kepler.Analytic.Local.P6StrAdd
import Kepler.Analytic.Local.P6StrRot

/-!
# `P5TwoR2`: weakly convex pentagons, replacing the vertex `v 1` (Section 7)

For a configuration `v` of `PG 5 loP (hiS m) 3.01` (straight vertices allowed):

* `p5n_edge`, `p5n_indep_edge`, `p5n_indep_diag`, `p5n_angle_pos`: the edges lie in `[2, 3.01]`, neighbours and the
  two neighbours of a vertex are independent, the interior angles are positive (`π` at a straight vertex);
* **`p5n_split1`**: `τ(v) = w6G(v 1, v 0, v 2) + p5nR v`, where `p5nR v` does not involve `v 1` (the slice along
  `v 0 v 2`, by the additivity of the dihedral angles at `v 0` and `v 2`, `p6s_dih_add`);
* **`p5n_prep_mem`**: `prep 5 v y` (the vertex `v 1` replaced by `y`) is a configuration if `y` satisfies the bounds
  of `v 1` and the six determinants containing `y` are `≥ 0`;
* **`p5n_tau_prep`**: then `τ` changes by the change of `w6G` of the triangle `v 1, v 0, v 2`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

section
variable {m : ℕ} {v : ℕ → R3}

theorem p5n_edge (hv : v ∈ PG 5 loP (hiS m) 3.01) (n : ℕ) :
    2 ≤ dist (v n) (v (n + 1)) ∧ dist (v n) (v (n + 1)) ≤ 3.01 :=
  ⟨(hv.2.2.1 n).1, le_trans (hv.2.2.1 n).2 (hiS_le m n)⟩

theorem p5n_indep_edge (hv : v ∈ PG 5 loP (hiS m) 3.01) (n : ℕ) : Indep2 (v n) (v (n + 1)) := by
  have hn := hv.2.1
  have e := p5n_edge hv n
  exact SCS.indep_of_dist (hn n).1 (hn n).2 (hn (n + 1)).1 (hn (n + 1)).2 e.1 (by linarith [e.2])

/-- The two neighbours of a vertex are independent (`ps_indep`; one of the two edges is standard). -/
theorem p5n_indep_diag (hv : v ∈ PG 5 loP (hiS m) 3.01) (n : ℕ) : Indep2 (v n) (v (n + 2)) := by
  have hn := hv.2.1
  have e0 := p5n_edge hv n
  have e1 := p5n_edge hv (n + 1)
  have d := hv.2.2.2.1 n 2 le_rfl (by norm_num)
  rcases hiS_std m n with hs | hs
  · have h := ps_indep (hn (n + 2)) (hn (n + 1)) (hn n) (by rw [dist_comm]; exact e1.2)
      (by rw [dist_comm]; exact le_trans (hv.2.2.1 n).2 hs) (by rw [dist_comm]; exact d)
    exact h.symm
  · exact ps_indep (hn n) (hn (n + 1)) (hn (n + 2)) e0.2 (le_trans (hv.2.2.1 (n + 1)).2 hs) d

/-- **The interior angles are positive** (`π` at a straight vertex). -/
theorem p5n_angle_pos (hv : v ∈ PG 5 loP (hiS m) 3.01) (n : ℕ) :
    0 < dihV (v (n + 1)) (v (n + 2)) (v n) := by
  have i12 := p5n_indep_edge hv (n + 1)
  rcases (hv.2.2.2.2 n 2 le_rfl (by norm_num)).lt_or_eq with h | h
  · have h' : 0 < det3 (v (n + 1)) (v (n + 2)) (v n) := by rw [det3_cyc]; exact h
    rw [← azim_eq_dihV i12 h']
    exact ((azim_pos_lt_pi_iff i12 _).2 h').1
  · obtain ⟨α, β, hα, hβ, hab⟩ := ps_cone (by norm_num) loP_two (hiS_le m) (hiS_std m) (le_refl _) hv h.symm
    rw [qs_dihV_comm, qs_dihV_pi hα hβ hab i12.ne_zero (perpTo_ne_zero i12)]
    exact Real.pi_pos

end

/-- The part of `τ` of a pentagon that does not involve `v 1` (the slice along `v 0 v 2`). -/
noncomputable def p5nR (v : ℕ → R3) : ℝ :=
  rho ‖v 0‖ * dihV (v 0) (v 2) (v 4) + rho ‖v 2‖ * dihV (v 2) (v 3) (v 0) + rho ‖v 3‖ * dihV (v 3) (v 4) (v 2) +
    rho ‖v 4‖ * dihV (v 4) (v 0) (v 3) - 2 * (π + Ineq.sol0)

section
variable {m : ℕ} {v : ℕ → R3}

set_option maxHeartbeats 1000000 in
/-- **The slice along `v 0 v 2`** of a weakly convex pentagon. -/
theorem p5n_split1 (hv : v ∈ PG 5 loP (hiS m) 3.01) : tauD v 5 = w6G (v 1) (v 0) (v 2) + p5nR v := by
  have hp := hv.1
  have hdet := hv.2.2.2.2
  have v5 : v 5 = v 0 := by simpa using hp 0
  have v6 : v 6 = v 1 := by simpa using hp 1
  have v7 : v 7 = v 2 := by simpa using hp 2
  have i01 : Indep2 (v 0) (v 1) := p5n_indep_edge hv 0
  have i02 : Indep2 (v 0) (v 2) := p5n_indep_diag hv 0
  have i04 : Indep2 (v 0) (v 4) := by
    have h := (p5n_indep_edge hv 4).symm
    rwa [show 4 + 1 = 5 from rfl, v5] at h
  have i23 : Indep2 (v 2) (v 3) := p5n_indep_edge hv 2
  have i21 : Indep2 (v 2) (v 1) := (p5n_indep_edge hv 1).symm
  have d012 : 0 ≤ det3 (v 0) (v 1) (v 2) := hdet 0 2 le_rfl (by norm_num)
  have d024 : 0 ≤ det3 (v 0) (v 2) (v 4) := by
    have h := hdet 4 3 (by norm_num) (by norm_num)
    rw [show 4 + 1 = 5 from rfl, show 4 + 3 = 7 from rfl, v5, v7] at h
    rwa [det3_cyc]
  have d014 : 0 ≤ det3 (v 0) (v 1) (v 4) := hdet 0 4 (by norm_num) (by norm_num)
  have d230 : 0 ≤ det3 (v 2) (v 3) (v 0) := by
    have h := hdet 2 3 (by norm_num) (by norm_num)
    rwa [show 2 + 1 = 3 from rfl, show 2 + 3 = 5 from rfl, v5] at h
  have d201 : 0 ≤ det3 (v 2) (v 0) (v 1) := by rw [← det3_cyc]; exact d012
  have d231 : 0 ≤ det3 (v 2) (v 3) (v 1) := by
    have h := hdet 2 4 (by norm_num) (by norm_num)
    rwa [show 2 + 1 = 3 from rfl, show 2 + 4 = 6 from rfl, v6] at h
  have a0 : 0 < dihV (v 0) (v 1) (v 4) := by
    have h := p5n_angle_pos hv 4
    rwa [show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, v5, v6] at h
  have a2 : 0 < dihV (v 2) (v 3) (v 1) := p5n_angle_pos hv 1
  have s0 := p6s_dih_add i01.ne_zero i01 i02 i04 d012 d024 d014 a0
  have s2 := p6s_dih_add i23.ne_zero i23 i02.symm i21 d230 d201 d231 a2
  rw [p5t_tauD5 hp]
  unfold w6G p5nR
  rw [s0, s2, qs_dihV_comm (v 1) (v 2) (v 0), qs_dihV_comm (v 0) (v 2) (v 1), qs_dihV_comm (v 2) (v 1) (v 0)]
  ring

set_option maxHeartbeats 1000000 in
/-- **Replacing `v 1`**: the conditions on the new vertex. -/
theorem p5n_prep_mem (hv : v ∈ PG 5 loP (hiS m) 3.01) {y : R3}
    (ny : 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * h0) (e0 : 2 ≤ dist (v 0) y ∧ dist (v 0) y ≤ hiS m 0)
    (e1 : 2 ≤ dist y (v 2) ∧ dist y (v 2) ≤ hiS m 1) (g3 : 3.01 ≤ dist y (v 3)) (g4 : 3.01 ≤ dist y (v 4))
    (D02 : 0 ≤ det3 (v 0) y (v 2)) (D03 : 0 ≤ det3 (v 0) y (v 3)) (D04 : 0 ≤ det3 (v 0) y (v 4))
    (D23 : 0 ≤ det3 y (v 2) (v 3)) (D24 : 0 ≤ det3 y (v 2) (v 4)) (D34 : 0 ≤ det3 (v 3) (v 4) y) :
    prep 5 v y ∈ PG 5 loP (hiS m) 3.01 := by
  have hp := hv.1
  have hn := hv.2.1
  have he := hv.2.2.1
  have hd := hv.2.2.2.1
  have hdet := hv.2.2.2.2
  have v5 : v 5 = v 0 := by simpa using hp 0
  refine pg_mem_of (by norm_num) (fun n => rfl) (fun n => hiS_per m n) (prep_per hp y) fun n hn5 => ?_
  interval_cases n
  · refine ⟨hn 0, e0, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
      · exact hd 0 2 le_rfl (by norm_num)
      · exact hd 0 3 (by norm_num) (by norm_num)
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact D02
      · exact D03
      · exact D04
  · refine ⟨ny, e1, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
      · exact g3
      · exact g4
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact D23
      · exact D24
      · show 0 ≤ det3 y (v 2) (v 5)
        rw [v5, det3_cyc]
        exact D02
  · refine ⟨hn 2, he 2, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
      · exact hd 2 2 le_rfl (by norm_num)
      · exact hd 2 3 (by norm_num) (by norm_num)
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact hdet 2 2 le_rfl (by norm_num)
      · exact hdet 2 3 (by norm_num) (by norm_num)
      · show 0 ≤ det3 (v 2) (v 3) y
        rw [det3_cyc]
        exact D23
  · refine ⟨hn 3, he 3, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
      · exact hd 3 2 le_rfl (by norm_num)
      · show 3.01 ≤ dist (v 3) y
        rw [dist_comm]
        exact g3
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · exact hdet 3 2 le_rfl (by norm_num)
      · exact D34
      · exact hdet 3 4 (by norm_num) (by norm_num)
  · refine ⟨hn 4, he 4, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_⟩
    · obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
      · show 3.01 ≤ dist (v 4) y
        rw [dist_comm]
        exact g4
      · exact hd 4 3 (by norm_num) (by norm_num)
    · obtain rfl | rfl | rfl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      · show 0 ≤ det3 (v 4) (v 5) y
        rw [v5, ← det3_cyc]
        exact D04
      · exact hdet 4 3 (by norm_num) (by norm_num)
      · exact hdet 4 4 (by norm_num) (by norm_num)

/-- **`τ` after replacing `v 1`**: the change of `w6G` of the triangle `v 1, v 0, v 2`. -/
theorem p5n_tau_prep (hv : v ∈ PG 5 loP (hiS m) 3.01) {y : R3} (hw : prep 5 v y ∈ PG 5 loP (hiS m) 3.01) :
    tauD (prep 5 v y) 5 = tauD v 5 + (w6G y (v 0) (v 2) - w6G (v 1) (v 0) (v 2)) := by
  have w0 : prep 5 v y 0 = v 0 := prep_ne (by norm_num)
  have w1 : prep 5 v y 1 = y := prep_one (by norm_num) v y
  have w2 : prep 5 v y 2 = v 2 := prep_ne (by norm_num)
  have w3 : prep 5 v y 3 = v 3 := prep_ne (by norm_num)
  have w4 : prep 5 v y 4 = v 4 := prep_ne (by norm_num)
  have e : p5nR (prep 5 v y) = p5nR v := by simp only [p5nR, w0, w2, w3, w4]
  rw [p5n_split1 hw, p5n_split1 hv, e, w0, w1, w2]
  ring

end

end Kepler

#print axioms Kepler.p5n_split1
#print axioms Kepler.p5n_prep_mem
#print axioms Kepler.p5n_tau_prep
