import Kepler.Analytic.Local.QuadRefl

/-!
# No straight vertex at the distinguished edge of `4M6` (Section 7)

In `4M6` (`QG lo6 hi6 3.01`) the vertices `v 0`, `v 1` of the distinguished edge are never straight:
`det(v 0, v 1, v 2) ≠ 0` (`qs_no_str1`) and `det(v 3, v 0, v 1) ≠ 0` (`qs_no_str0`).

If, say, `det(v 0, v 1, v 2) = 0`, then `v 2 = a v 0 + b v 1` (`qs_span`). The dihedral angle at `v 0` towards
`v 1, v 2` is acute (entry `2485876245b`), so `b ≥ 0`; at `v 1` the angle towards `v 2, v 0` is at most the sum of the
acute angles towards `v 2, v 3` (entry `2485876245a`) and `v 3, v 0` (entry `2485876245b`), so it is `< π` and
`a ≥ 0`. Then `v 2` lies in the cone of `v 0`, `v 1`, which the arc lengths forbid (`qs_cone`): with the unit vectors,
`cos ∠(v 1, v 2) ≤ 0.69` (standard edge), `cos ∠(v 2, v 0) ≤ 0.29` (diagonal `≥ 3.01`) and `cos ∠(v 1, v 0) ≥ -0.14`
(edge `≤ 3.01`) are incompatible with `v̂ 2 = α v̂ 1 + β v̂ 0`, `α, β ≥ 0`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- **A vertex in the cone of two others** (`y = a x + b z`, `a, b ≥ 0`) is impossible when `x y` is an edge `≥ 2`,
`y z` a diagonal `≥ 3.01` and `x z ≤ 3.01` (norms in `[2, 2h₀]`). -/
theorem qs_cone {x y z : R3} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : y = a • x + b • z)
    (nx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * h0) (ny : 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * h0) (nz : 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * h0)
    (hxy : 2 ≤ dist x y) (hyz : 3.01 ≤ dist y z) (hxz : dist x z ≤ 3.01) : False := by
  have hh : h0 = 1.26 := rfl
  rw [hh] at nx ny nz
  have dxy : dist x y ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dyz : dist y z ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, z⟫ + ‖z‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dxz : dist x z ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, z⟫ + ‖z‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have sxy : 4 ≤ dist x y ^ 2 := by nlinarith
  have syz : 3.01 * 3.01 ≤ dist y z ^ 2 := by nlinarith
  have sxz : dist x z ^ 2 ≤ 3.01 * 3.01 := by nlinarith [dist_nonneg (x := x) (y := z)]
  -- the cosines
  have I1 : ⟪x, y⟫ ≤ 0.69 * (‖x‖ * ‖y‖) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr nx.1) (sub_nonneg.mpr ny.1),
      mul_nonneg (sub_nonneg.mpr nx.2) (sub_nonneg.mpr ny.2), mul_nonneg (sub_nonneg.mpr nx.1) (sub_nonneg.mpr ny.2),
      mul_nonneg (sub_nonneg.mpr nx.2) (sub_nonneg.mpr ny.1), mul_nonneg (sub_nonneg.mpr nx.1) (sub_nonneg.mpr nx.2),
      mul_nonneg (sub_nonneg.mpr ny.1) (sub_nonneg.mpr ny.2)]
  have I2 : ⟪y, z⟫ ≤ 0.29 * (‖y‖ * ‖z‖) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ny.1) (sub_nonneg.mpr nz.1),
      mul_nonneg (sub_nonneg.mpr ny.2) (sub_nonneg.mpr nz.2), mul_nonneg (sub_nonneg.mpr ny.1) (sub_nonneg.mpr nz.2),
      mul_nonneg (sub_nonneg.mpr ny.2) (sub_nonneg.mpr nz.1), mul_nonneg (sub_nonneg.mpr ny.1) (sub_nonneg.mpr ny.2),
      mul_nonneg (sub_nonneg.mpr nz.1) (sub_nonneg.mpr nz.2)]
  have I3 : -0.14 * (‖x‖ * ‖z‖) ≤ ⟪x, z⟫ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr nx.1) (sub_nonneg.mpr nz.1), mul_nonneg (sub_nonneg.mpr nx.1)
      (sub_nonneg.mpr nx.1), mul_nonneg (sub_nonneg.mpr nz.1) (sub_nonneg.mpr nz.1)]
  -- the combination
  have E1 : ⟪x, y⟫ = a * ‖x‖ ^ 2 + b * ⟪x, z⟫ := by
    rw [hy, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have E2 : ⟪y, z⟫ = a * ⟪x, z⟫ + b * ‖z‖ ^ 2 := by
    rw [hy, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have E3 : ‖y‖ ^ 2 = a * ⟪x, y⟫ + b * ⟪y, z⟫ := by
    have e : ⟪y, y⟫ = ⟪a • x + b • z, y⟫ := by rw [← hy]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm y z,
      real_inner_self_eq_norm_sq] at e
    exact e
  have hx0 : 0 < ‖x‖ := by linarith [nx.1]
  have hy0 : 0 < ‖y‖ := by linarith [ny.1]
  have hz0 : 0 < ‖z‖ := by linarith [nz.1]
  have t1 : b * (-0.14 * (‖x‖ * ‖z‖)) ≤ b * ⟪x, z⟫ := mul_le_mul_of_nonneg_left I3 hb
  have t2 : a * (-0.14 * (‖x‖ * ‖z‖)) ≤ a * ⟪x, z⟫ := mul_le_mul_of_nonneg_left I3 ha
  have t3 : a * ⟪x, y⟫ ≤ a * (0.69 * (‖x‖ * ‖y‖)) := mul_le_mul_of_nonneg_left I1 ha
  have t4 : b * ⟪y, z⟫ ≤ b * (0.29 * (‖y‖ * ‖z‖)) := mul_le_mul_of_nonneg_left I2 hb
  have A1 : a * ‖x‖ ≤ 0.69 * ‖y‖ + 0.14 * (b * ‖z‖) := by
    have h : ‖x‖ * (a * ‖x‖) ≤ ‖x‖ * (0.69 * ‖y‖ + 0.14 * (b * ‖z‖)) := by linarith
    exact le_of_mul_le_mul_left h hx0
  have A2 : b * ‖z‖ ≤ 0.29 * ‖y‖ + 0.14 * (a * ‖x‖) := by
    have h : ‖z‖ * (b * ‖z‖) ≤ ‖z‖ * (0.29 * ‖y‖ + 0.14 * (a * ‖x‖)) := by linarith
    exact le_of_mul_le_mul_left h hz0
  have A3 : ‖y‖ ≤ 0.69 * (a * ‖x‖) + 0.29 * (b * ‖z‖) := by
    have h : ‖y‖ * ‖y‖ ≤ ‖y‖ * (0.69 * (a * ‖x‖) + 0.29 * (b * ‖z‖)) := by linarith
    exact le_of_mul_le_mul_left h hy0
  linarith

/-- The data of a configuration of `4M6`. -/
theorem qs_data {v : ℕ → R3} (hv : v ∈ QG lo6 hi6 3.01) :
    (∀ n, 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0) ∧ (2 * h0 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 3.01) ∧
      (2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0) ∧ (2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 2 * h0) ∧
      (2 ≤ dist (v 3) (v 0) ∧ dist (v 3) (v 0) ≤ 2 * h0) ∧ 3.01 ≤ dist (v 0) (v 2) ∧ 3.01 ≤ dist (v 1) (v 3) := by
  obtain ⟨hp, hn, he, hd, -⟩ := hv
  have v4 : v 4 = v 0 := hp 0
  refine ⟨hn, ?_, ?_, ?_, ?_, hd 0, hd 1⟩
  · have h := he 0
    rwa [lo6_0, hi6_0] at h
  · have h := he 1
    rwa [lo6_1, hi6_1] at h
  · have h := he 2
    rwa [lo6_2, hi6_2] at h
  · have h : lo6 3 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ hi6 3 := he 3
    rwa [lo6_3, hi6_3, v4] at h

theorem qs_swap {a b : R3} {l u : ℝ} (h : l ≤ dist a b ∧ dist a b ≤ u) : l ≤ dist b a ∧ dist b a ≤ u := by
  rw [dist_comm]
  exact h

/-- **`v 1` is not straight** in `4M6`. -/
theorem qs_no_str1 (h036 : Ineq.Entry0036) (h037 : Ineq.Entry0037) {v : ℕ → R3} (hv : v ∈ QG lo6 hi6 3.01) :
    det3 (v 0) (v 1) (v 2) ≠ 0 := by
  intro hD
  have hh : h0 = 1.26 := rfl
  obtain ⟨hn, e01, e12, e23, e30, d02, d13⟩ := qs_data hv
  have e01' : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 3.01 := ⟨by rw [hh] at e01; linarith [e01.1], e01.2⟩
  have i01 : Indep2 (v 0) (v 1) :=
    SCS.indep_of_dist (hn 0).1 (hn 0).2 (hn 1).1 (hn 1).2 e01'.1 (by linarith [e01.2])
  have h0' : v 0 ≠ 0 := i01.ne_zero
  have h1' : v 1 ≠ 0 := i01.symm.ne_zero
  -- `v 2 = a v 0 + b v 1`
  obtain ⟨a, b, hab⟩ := qs_span (a := v 0) (b := v 2) (c := v 1) (by rw [det3_swap23, hD, neg_zero]) i01
  -- acute angles (entries `2485876245a,b`)
  have A1 : dihV (v 0) (v 1) (v 2) < π / 2 := qs_dihV_lt h0' (qs_acute37 h037 (hn 0) (hn 1) (hn 2) e01' e12 d02)
  have A2 : dihV (v 1) (v 0) (v 3) < π / 2 :=
    qs_dihV_lt h1' (qs_acute37 h037 (hn 1) (hn 0) (hn 3) (qs_swap e01') (qs_swap e30) d13)
  have A3 : dihV (v 1) (v 2) (v 3) < π / 2 :=
    qs_dihV_lt h1' (q4_acute h036 (hn 1) (hn 2) (hn 3) e12 e23 (by linarith))
  -- the signs of the coefficients
  have hb : 0 ≤ b := by
    refine qs_sign hab h0' (perpTo_ne_zero i01) ?_
    rw [qs_dihV_comm]
    linarith [Real.pi_pos]
  have ha : 0 ≤ a := by
    have hab' : v 2 = b • v 1 + a • v 0 := by rw [hab, add_comm]
    refine qs_sign hab' h1' (perpTo_ne_zero i01.symm) ?_
    have t := angle_le_angle_add_angle (perpTo (v 1) (v 2)) (perpTo (v 1) (v 3)) (perpTo (v 1) (v 0))
    have e2 : dihV (v 1) (v 3) (v 0) = dihV (v 1) (v 0) (v 3) := qs_dihV_comm _ _ _
    simp only [dihV] at A2 A3 e2 ⊢
    linarith
  -- the cone
  exact qs_cone hb ha (by rw [hab, add_comm]) (hn 1) (hn 2) (hn 0) e12.1 (by rw [dist_comm]; exact d02)
    (by rw [dist_comm]; exact e01'.2)

/-- **`v 0` is not straight** in `4M6`. -/
theorem qs_no_str0 (h036 : Ineq.Entry0036) (h037 : Ineq.Entry0037) {v : ℕ → R3} (hv : v ∈ QG lo6 hi6 3.01) :
    det3 (v 3) (v 0) (v 1) ≠ 0 := by
  intro hD
  have hh : h0 = 1.26 := rfl
  obtain ⟨hn, e01, e12, e23, e30, d02, d13⟩ := qs_data hv
  have e01' : 2 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 3.01 := ⟨by rw [hh] at e01; linarith [e01.1], e01.2⟩
  have i01 : Indep2 (v 0) (v 1) :=
    SCS.indep_of_dist (hn 0).1 (hn 0).2 (hn 1).1 (hn 1).2 e01'.1 (by linarith [e01.2])
  have h0' : v 0 ≠ 0 := i01.ne_zero
  have h1' : v 1 ≠ 0 := i01.symm.ne_zero
  -- `v 3 = a v 0 + b v 1`
  obtain ⟨a, b, hab⟩ := qs_span (a := v 0) (b := v 3) (c := v 1) (by rw [det3_swap23, det3_cyc, hD, neg_zero]) i01
  -- acute angles (entries `2485876245a,b`)
  have A1 : dihV (v 0) (v 1) (v 2) < π / 2 := qs_dihV_lt h0' (qs_acute37 h037 (hn 0) (hn 1) (hn 2) e01' e12 d02)
  have A2 : dihV (v 1) (v 0) (v 3) < π / 2 :=
    qs_dihV_lt h1' (qs_acute37 h037 (hn 1) (hn 0) (hn 3) (qs_swap e01') (qs_swap e30) d13)
  have A4 : dihV (v 0) (v 3) (v 2) < π / 2 :=
    qs_dihV_lt h0' (q4_acute h036 (hn 0) (hn 3) (hn 2) (qs_swap e30) (qs_swap e23) (by linarith))
  -- the signs of the coefficients
  have hb : 0 ≤ b := by
    refine qs_sign hab h0' (perpTo_ne_zero i01) ?_
    have t := angle_le_angle_add_angle (perpTo (v 0) (v 3)) (perpTo (v 0) (v 2)) (perpTo (v 0) (v 1))
    have e2 : dihV (v 0) (v 2) (v 1) = dihV (v 0) (v 1) (v 2) := qs_dihV_comm _ _ _
    simp only [dihV] at A1 A4 e2 ⊢
    linarith
  have ha : 0 ≤ a := by
    have hab' : v 3 = b • v 1 + a • v 0 := by rw [hab, add_comm]
    refine qs_sign hab' h1' (perpTo_ne_zero i01.symm) ?_
    rw [qs_dihV_comm]
    linarith [Real.pi_pos]
  -- the cone
  exact qs_cone ha hb hab (hn 0) (hn 3) (hn 1) (by rw [dist_comm]; exact e30.1) (by rw [dist_comm]; exact d13)
    e01'.2

end Kepler

#print axioms Kepler.qs_cone
#print axioms Kepler.qs_no_str1
#print axioms Kepler.qs_no_str0
