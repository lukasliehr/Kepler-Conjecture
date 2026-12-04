import Kepler.Analytic.Local.PStr5Q

/-!
# `P5Two`: two straight vertices, the non-adjacent normal form (Section 7)

**`P5TN m v α β γ δ`**: `v ∈ PG 5 loP (hiS m) 3.01` with the two straight vertices `v 0 = α v 4 + β v 1` and
`v 2 = γ v 1 + δ v 3` (all coefficients `> 0`), the vertices `v 1`, `v 3`, `v 4` not straight
(`det(v 0, v 1, v 2)`, `det(v 2, v 3, v 4)`, `det(v 3, v 4, v 0) > 0`).

* `p5t_supp`: at a straight vertex `p = α q + β r` the angles from `x` towards `q` and `r` are supplementary;
* `p5t_add`: the dihedral angle at `p` splits along `y` if `perp_p y` is a nonnegative combination of `perp_p x`,
  `perp_p z`;
* the slices of the normal form along the diagonals at the straight vertices:
  `p5t_split03` (`τ = τ(v 0, v 1, v 2, v 3) + τ_tri(v 4, v 0, v 3)`),
  `p5t_split02` (`τ = τ_tri(v 1, v 0, v 2) + τ(v 0, v 2, v 3, v 4)`),
  `p5t_split24` (`τ = τ_tri(v 3, v 2, v 4) + τ(v 4, v 0, v 1, v 2)`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- At most one edge of `5M2` is distinguished. -/
theorem p5t_two_std (m : ℕ) {i j : ℕ} (hi : i < 5) (hj : j < 5) (hij : i ≠ j) :
    hiS m i ≤ 2 * h0 ∨ hiS m j ≤ 2 * h0 := by
  unfold hiS hiP5
  by_cases h1 : (i + m) % 5 = 0
  · right
    exact (if_neg (show ¬ (j + m) % 5 = 0 by omega)).le
  · left
    exact (if_neg h1).le

/-- At a straight vertex `p = α q + β r` (`α, β > 0`) the angles from `x` towards `q` and `r` are supplementary. -/
theorem p5t_supp {p q r : R3} (x : R3) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : p = α • q + β • r)
    (hp0 : p ≠ 0) : dihV p x q + dihV p x r = π := by
  have hneg : -β / α < 0 := by rw [neg_div]; exact neg_neg_of_pos (div_pos hβ hα)
  unfold dihV
  rw [qs_perp_straight hα.ne' hp hp0, angle_smul_right_of_neg _ _ hneg, angle_neg_right]
  ring

/-- The dihedral angle at `p` splits along `y` if `perp_p y` is a nonnegative combination of `perp_p x` and
`perp_p z`. -/
theorem p5t_add {p x y z : R3} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : perpTo p y = a • perpTo p x + b • perpTo p z) (hy0 : perpTo p y ≠ 0) :
    dihV p x z = dihV p x y + dihV p y z := by
  unfold dihV
  apply angle_eq_angle_add_add_angle_add_of_mem_span hy0
  rw [Submodule.mem_span_pair]
  refine ⟨a.toNNReal, b.toNNReal, ?_⟩
  rw [NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb, hy]

/-- `τ` of a pentagon, written out. -/
theorem p5t_tauD5 {v : ℕ → R3} (hp : ∀ n, v (n + 5) = v n) :
    tauD v 5 = rho ‖v 1‖ * dihV (v 1) (v 2) (v 0) + rho ‖v 2‖ * dihV (v 2) (v 3) (v 1) +
      rho ‖v 3‖ * dihV (v 3) (v 4) (v 2) + rho ‖v 4‖ * dihV (v 4) (v 0) (v 3) +
      rho ‖v 0‖ * dihV (v 0) (v 1) (v 4) - 3 * (π + Ineq.sol0) := by
  have v5 : v 5 = v 0 := by simpa using hp 0
  have v6 : v 6 = v 1 := by simpa using hp 1
  simp only [tauD, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, v5, v6]
  ring

/-- **The non-adjacent normal form** of `P5Two`. -/
structure P5TN (m : ℕ) (v : ℕ → R3) (α β γ δ : ℝ) : Prop where
  mem : v ∈ PG 5 loP (hiS m) 3.01
  hα : 0 < α
  hβ : 0 < β
  hγ : 0 < γ
  hδ : 0 < δ
  s0 : v 0 = α • v 4 + β • v 1
  s2 : v 2 = γ • v 1 + δ • v 3
  p1 : 0 < det3 (v 0) (v 1) (v 2)
  p3 : 0 < det3 (v 2) (v 3) (v 4)
  p4 : 0 < det3 (v 3) (v 4) (v 0)

namespace P5TN

variable {m : ℕ} {v : ℕ → R3} {α β γ δ : ℝ}

theorem per (h : P5TN m v α β γ δ) : ∀ n, v (n + 5) = v n := h.mem.1

theorem v5 (h : P5TN m v α β γ δ) : v 5 = v 0 := by simpa using h.per 0

theorem nrm (h : P5TN m v α β γ δ) (n : ℕ) : 2 ≤ ‖v n‖ ∧ ‖v n‖ ≤ 2 * h0 := h.mem.2.1 n

theorem ne0 (h : P5TN m v α β γ δ) (n : ℕ) : v n ≠ 0 := by
  intro h0
  have := (h.nrm n).1
  rw [h0, norm_zero] at this
  norm_num at this

theorem edge (h : P5TN m v α β γ δ) (n : ℕ) : 2 ≤ dist (v n) (v (n + 1)) ∧ dist (v n) (v (n + 1)) ≤ 3.01 :=
  ⟨(h.mem.2.2.1 n).1, le_trans (h.mem.2.2.1 n).2 (hiS_le m n)⟩

theorem edge_hi (h : P5TN m v α β γ δ) (n : ℕ) : dist (v n) (v (n + 1)) ≤ hiS m n := (h.mem.2.2.1 n).2

theorem diag (h : P5TN m v α β γ δ) (n : ℕ) : 3.01 ≤ dist (v n) (v (n + 2)) :=
  h.mem.2.2.2.1 n 2 le_rfl (by norm_num)

theorem e40 (h : P5TN m v α β γ δ) : 2 ≤ dist (v 4) (v 0) ∧ dist (v 4) (v 0) ≤ 3.01 := by
  rw [← h.v5]; exact h.edge 4

theorem e40_hi (h : P5TN m v α β γ δ) : dist (v 4) (v 0) ≤ hiS m 4 := by
  rw [← h.v5]; exact h.edge_hi 4

theorem d03 (h : P5TN m v α β γ δ) : 3.01 ≤ dist (v 0) (v 3) := by
  have := h.diag 3
  rw [show (3 : ℕ) + 2 = 5 from rfl, h.v5, dist_comm] at this
  exact this

theorem d24 (h : P5TN m v α β γ δ) : 3.01 ≤ dist (v 2) (v 4) := h.diag 2

theorem d02 (h : P5TN m v α β γ δ) : 3.01 ≤ dist (v 0) (v 2) := h.diag 0

theorem d13 (h : P5TN m v α β γ δ) : 3.01 ≤ dist (v 1) (v 3) := h.diag 1

/-- The closed determinant conditions, cyclically arranged. -/
theorem det (h : P5TN m v α β γ δ) (n l : ℕ) (h1 : 2 ≤ l) (h2 : l + 1 ≤ 5) :
    0 ≤ det3 (v n) (v (n + 1)) (v (n + l)) := h.mem.2.2.2.2 n l h1 h2

theorem i04 (h : P5TN m v α β γ δ) : Indep2 (v 0) (v 4) := by
  have e := h.e40
  have hh : h0 = 1.26 := rfl
  exact SCS.indep_of_dist (h.nrm 0).1 (h.nrm 0).2 (h.nrm 4).1 (h.nrm 4).2 (by rw [dist_comm]; exact e.1)
    (by rw [dist_comm]; linarith [e.2])

theorem i21 (h : P5TN m v α β γ δ) : Indep2 (v 2) (v 1) := by
  have e := h.edge 1
  exact SCS.indep_of_dist (h.nrm 2).1 (h.nrm 2).2 (h.nrm 1).1 (h.nrm 1).2 (by rw [dist_comm]; exact e.1)
    (by rw [dist_comm]; linarith [e.2])

theorem i30 (h : P5TN m v α β γ δ) : Indep2 (v 3) (v 0) := by
  apply indep_of_det12 (c := v 4)
  rw [det3_swap23]
  exact neg_ne_zero.mpr h.p4.ne'

theorem i03 (h : P5TN m v α β γ δ) : Indep2 (v 0) (v 3) := h.i30.symm

theorem i42 (h : P5TN m v α β γ δ) : Indep2 (v 4) (v 2) := by
  apply indep_of_det12 (c := v 3)
  rw [ps_det_cyc2]
  exact h.p3.ne'

theorem i02 (h : P5TN m v α β γ δ) : Indep2 (v 0) (v 2) := by
  apply indep_of_det12 (c := v 1)
  rw [det3_swap23]
  exact neg_ne_zero.mpr h.p1.ne'

theorem i20 (h : P5TN m v α β γ δ) : Indep2 (v 2) (v 0) := h.i02.symm

/-- The angle at the straight vertex `v 0` is `π`. -/
theorem pi0 (h : P5TN m v α β γ δ) : dihV (v 0) (v 1) (v 4) = π :=
  qs_dihV_pi h.hβ h.hα (by rw [h.s0, add_comm]) (h.ne0 0) (perpTo_ne_zero h.i04)

/-- The angle at the straight vertex `v 2` is `π`. -/
theorem pi2 (h : P5TN m v α β γ δ) : dihV (v 2) (v 3) (v 1) = π :=
  qs_dihV_pi h.hδ h.hγ (by rw [h.s2, add_comm]) (h.ne0 2) (perpTo_ne_zero h.i21)

end P5TN

set_option maxHeartbeats 1000000 in
/-- **The slice along `v 0 v 3`**: `τ(v) = τ(v 0, v 1, v 2, v 3) + τ_tri(v 4, v 0, v 3)`. -/
theorem p5t_split03 {m : ℕ} {v : ℕ → R3} {α β γ δ : ℝ} (h : P5TN m v α β γ δ) :
    tauD v 5 = tauD (qd (v 0) (v 1) (v 2) (v 3)) 4 + tauTri (sx (v 4) (v 0) (v 3)) := by
  -- the angle at `v 3` splits along `v 3 v 0`
  have e2 : perpTo (v 3) (v 2) = γ • perpTo (v 3) (v 1) := by
    rw [h.s2, qs_perp_lin, qs_perp_self (h.ne0 3), smul_zero, add_zero]
  have e0 : perpTo (v 3) (v 0) = α • perpTo (v 3) (v 4) + (β * γ⁻¹) • perpTo (v 3) (v 2) := by
    rw [h.s0, qs_perp_lin, e2, smul_smul, mul_assoc, inv_mul_cancel₀ h.hγ.ne', mul_one]
  have s3 : dihV (v 3) (v 4) (v 2) = dihV (v 3) (v 4) (v 0) + dihV (v 3) (v 0) (v 2) :=
    p5t_add h.hα.le (mul_nonneg h.hβ.le (inv_nonneg.mpr h.hγ.le)) e0 (perpTo_ne_zero h.i30)
  -- the angle at `v 0` is straight
  have s0 : dihV (v 0) (v 3) (v 4) + dihV (v 0) (v 3) (v 1) = π :=
    p5t_supp (v 3) h.hα h.hβ h.s0 (h.ne0 0)
  have tT : tauTri (sx (v 4) (v 0) (v 3)) = rho ‖v 3‖ * dihV (v 3) (v 4) (v 0) +
      rho ‖v 4‖ * dihV (v 4) (v 0) (v 3) + rho ‖v 0‖ * dihV (v 0) (v 3) (v 4) - (π + Ineq.sol0) := by
    rw [← q4_tauTri_cyc]
    exact qs_tri h.p4.ne'
  rw [p5t_tauD5 h.per, qd_tauD, tT, s3, h.pi0, qs_dihV_comm (v 0) (v 1) (v 3)]
  have e : dihV (v 0) (v 3) (v 1) = π - dihV (v 0) (v 3) (v 4) := by linarith
  rw [e]
  ring

set_option maxHeartbeats 1000000 in
/-- **The slice along `v 0 v 2`**: `τ(v) = τ_tri(v 1, v 0, v 2) + τ(v 0, v 2, v 3, v 4)`. -/
theorem p5t_split02 {m : ℕ} {v : ℕ → R3} {α β γ δ : ℝ} (h : P5TN m v α β γ δ) :
    tauD v 5 = tauTri (sx (v 1) (v 0) (v 2)) + tauD (qd (v 0) (v 2) (v 3) (v 4)) 4 := by
  have s0 : dihV (v 0) (v 2) (v 4) + dihV (v 0) (v 2) (v 1) = π :=
    p5t_supp (v 2) h.hα h.hβ h.s0 (h.ne0 0)
  have s2 : dihV (v 2) (v 0) (v 1) + dihV (v 2) (v 0) (v 3) = π :=
    p5t_supp (v 0) h.hγ h.hδ h.s2 (h.ne0 2)
  have dT : det3 (v 1) (v 0) (v 2) ≠ 0 := by
    rw [det3_swap12]
    exact neg_ne_zero.mpr h.p1.ne'
  have tT := qs_tri dT
  rw [p5t_tauD5 h.per, qd_tauD, tT, h.pi0, h.pi2, qs_dihV_comm (v 1) (v 0) (v 2),
    qs_dihV_comm (v 0) (v 2) (v 1), qs_dihV_comm (v 2) (v 1) (v 0), qs_dihV_comm (v 2) (v 3) (v 0)]
  have e1 : dihV (v 0) (v 1) (v 2) = π - dihV (v 0) (v 2) (v 4) := by
    rw [qs_dihV_comm]; linarith
  have e2 : dihV (v 2) (v 0) (v 1) = π - dihV (v 2) (v 0) (v 3) := by linarith
  rw [e1, e2]
  ring

set_option maxHeartbeats 1000000 in
/-- **The slice along `v 2 v 4`**: `τ(v) = τ_tri(v 3, v 2, v 4) + τ(v 4, v 0, v 1, v 2)`. -/
theorem p5t_split24 {m : ℕ} {v : ℕ → R3} {α β γ δ : ℝ} (h : P5TN m v α β γ δ) :
    tauD v 5 = tauTri (sx (v 3) (v 2) (v 4)) + tauD (qd (v 4) (v 0) (v 1) (v 2)) 4 := by
  -- the angle at `v 4` splits along `v 4 v 2`
  have e0 : perpTo (v 4) (v 0) = β • perpTo (v 4) (v 1) := by
    rw [h.s0, qs_perp_lin, qs_perp_self (h.ne0 4), smul_zero, zero_add]
  have e1 : perpTo (v 4) (v 1) = β⁻¹ • perpTo (v 4) (v 0) := by
    rw [e0, smul_smul, inv_mul_cancel₀ h.hβ.ne', one_smul]
  have e2 : perpTo (v 4) (v 2) = (γ * β⁻¹) • perpTo (v 4) (v 0) + δ • perpTo (v 4) (v 3) := by
    rw [h.s2, qs_perp_lin, e1, smul_smul]
  have s4 : dihV (v 4) (v 0) (v 3) = dihV (v 4) (v 0) (v 2) + dihV (v 4) (v 2) (v 3) :=
    p5t_add (mul_nonneg h.hγ.le (inv_nonneg.mpr h.hβ.le)) h.hδ.le e2 (perpTo_ne_zero h.i42)
  have s2 : dihV (v 2) (v 4) (v 1) + dihV (v 2) (v 4) (v 3) = π :=
    p5t_supp (v 4) h.hγ h.hδ h.s2 (h.ne0 2)
  have dT : det3 (v 3) (v 2) (v 4) ≠ 0 := by
    rw [det3_swap12]
    exact neg_ne_zero.mpr h.p3.ne'
  have tT := qs_tri dT
  rw [p5t_tauD5 h.per, qd_tauD, tT, s4, h.pi2, qs_dihV_comm (v 3) (v 2) (v 4),
    qs_dihV_comm (v 4) (v 3) (v 2)]
  have e : dihV (v 2) (v 4) (v 3) = π - dihV (v 2) (v 4) (v 1) := by linarith
  rw [e]
  ring

end Kepler

#print axioms Kepler.p5t_split03
#print axioms Kepler.p5t_split02
#print axioms Kepler.p5t_split24
