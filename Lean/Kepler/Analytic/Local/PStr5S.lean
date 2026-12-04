import Kepler.Analytic.Local.PStr5G

/-!
# `P5str`: the slice along the diagonal `v 0 v 2` at a straight vertex `v 0` (Section 7)

In the normal form `v 0 = α v 4 + β v 1` (`α, β > 0`), with the quadrilateral `Q = (v 1, v 2, v 3, v 4)` strictly
convex at `v 1`, `v 2`, `v 3` (`det(v 4, v 1, v 2)`, `det(v 1, v 2, v 3)`, `det(v 2, v 3, v 4) > 0`):

  **`ps5_split02`**: `τ(v) = τ_tri(v 1, v 0, v 2) + τ(v 2, v 3, v 4, v 0)`   (`tauD`, `subP v 2 5`).

At `v 0` the straight angle splits into two supplementary angles (`perpTo (v 0) (v 4)` is a negative multiple of
`perpTo (v 0) (v 1)`); at `v 2` the angle splits along `v 2 v 0`, since `perpTo (v 2) (v 0)` is a positive combination
of `perpTo (v 2) (v 3)` and `perpTo (v 2) (v 1)` (Cramer's rule for `v 4` in the basis `v 2, v 3, v 1`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

theorem ps_perp_add (p x y : R3) : perpTo p (x + y) = perpTo p x + perpTo p y := by
  unfold perpTo
  rw [inner_add_right, add_div, add_smul]
  abel

theorem ps_perp_smul (p x : R3) (c : ℝ) : perpTo p (c • x) = c • perpTo p x := by
  unfold perpTo
  rw [real_inner_smul_right, smul_sub, smul_smul, mul_div_assoc]

set_option maxHeartbeats 1000000 in
/-- **The slice along `v 0 v 2`** at a straight vertex `v 0`. -/
theorem ps5_split02 {v : ℕ → R3} (hp : ∀ n, v (n + 5) = v n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h0 : v 0 = α • v 4 + β • v 1) (dABC : 0 < det3 (v 4) (v 1) (v 2)) (dBCD : 0 < det3 (v 1) (v 2) (v 3))
    (dCDA : 0 < det3 (v 2) (v 3) (v 4)) (i04 : Indep2 (v 0) (v 4)) :
    tauD v 5 = tauTri (sx (v 1) (v 0) (v 2)) + tauD (subP v 2 5) 4 := by
  have v5 : v 5 = v 0 := by simpa using hp 0
  have v6 : v 6 = v 1 := by simpa using hp 1
  have h00 : v 0 ≠ 0 := i04.ne_zero
  -- the triangle `v 1, v 0, v 2` is nondegenerate
  have d012 : det3 (v 0) (v 1) (v 2) = α * det3 (v 4) (v 1) (v 2) := by
    rw [h0]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have dT : det3 (v 1) (v 0) (v 2) ≠ 0 := by
    rw [det3_swap12, d012]
    exact neg_ne_zero.mpr (mul_pos hα dABC).ne'
  have i20 : Indep2 (v 2) (v 0) := by
    apply indep_of_det12 (c := v 1)
    have e : det3 (v 2) (v 0) (v 1) = det3 (v 0) (v 1) (v 2) := by simp only [det3]; ring
    rw [e, d012]
    exact (mul_pos hα dABC).ne'
  have h2 : v 2 ≠ 0 := i20.ne_zero
  -- the angles at the straight vertex `v 0`
  have s4 : dihV (v 0) (v 1) (v 4) = π :=
    qs_dihV_pi hβ hα (by rw [h0, add_comm]) h00 (perpTo_ne_zero i04)
  have hneg : -β / α < 0 := by rw [neg_div]; exact neg_neg_of_pos (div_pos hβ hα)
  have s5 : dihV (v 0) (v 1) (v 2) + dihV (v 0) (v 2) (v 4) = π := by
    unfold dihV
    rw [qs_perp_straight hα.ne' h0 h00, angle_smul_right_of_neg _ _ hneg, angle_neg_right,
      angle_comm (perpTo (v 0) (v 2)) (perpTo (v 0) (v 1))]
    ring
  -- at `v 2` the angle splits along `v 2 v 0`
  set Δ := det3 (v 2) (v 3) (v 1) with hΔ
  have hΔ0 : 0 < Δ := by
    have e : det3 (v 2) (v 3) (v 1) = det3 (v 1) (v 2) (v 3) := by simp only [det3]; ring
    rw [hΔ, e]; exact dBCD
  have d1 : 0 < det3 (v 2) (v 4) (v 1) := by
    have e : det3 (v 2) (v 4) (v 1) = det3 (v 4) (v 1) (v 2) := by simp only [det3]; ring
    rw [e]; exact dABC
  have hcr : Δ • perpTo (v 2) (v 4) =
      det3 (v 2) (v 4) (v 1) • perpTo (v 2) (v 3) + det3 (v 2) (v 3) (v 4) • perpTo (v 2) (v 1) := by
    have c := congrArg (perpTo (v 2)) (cramer (v 2) (v 3) (v 1) (v 4))
    rw [ps_perp_smul, ps_perp_add, ps_perp_add, ps_perp_smul, ps_perp_smul, ps_perp_smul, qs_perp_self h2,
      smul_zero, zero_add] at c
    exact c
  have hcomb : perpTo (v 2) (v 0) = (α * det3 (v 2) (v 4) (v 1) / Δ) • perpTo (v 2) (v 3) +
      ((α * det3 (v 2) (v 3) (v 4) + β * Δ) / Δ) • perpTo (v 2) (v 1) := by
    have e1 : perpTo (v 2) (v 0) = α • perpTo (v 2) (v 4) + β • perpTo (v 2) (v 1) := by
      rw [h0, qs_perp_lin]
    have e2 : perpTo (v 2) (v 4) = (det3 (v 2) (v 4) (v 1) / Δ) • perpTo (v 2) (v 3) +
        (det3 (v 2) (v 3) (v 4) / Δ) • perpTo (v 2) (v 1) := by
      have hΔ' : Δ ≠ 0 := hΔ0.ne'
      calc perpTo (v 2) (v 4) = Δ⁻¹ • (Δ • perpTo (v 2) (v 4)) := by rw [smul_smul, inv_mul_cancel₀ hΔ', one_smul]
        _ = _ := by rw [hcr, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
    rw [e1, e2]
    have hΔ' : Δ ≠ 0 := hΔ0.ne'
    simp only [smul_add, smul_smul]
    rw [show (α * det3 (v 2) (v 4) (v 1) / Δ) = α * (det3 (v 2) (v 4) (v 1) / Δ) by ring,
      show (α * det3 (v 2) (v 3) (v 4) + β * Δ) / Δ = α * (det3 (v 2) (v 3) (v 4) / Δ) + β by field_simp,
      add_smul]
    abel
  have c1 : 0 ≤ α * det3 (v 2) (v 4) (v 1) / Δ := by positivity
  have c2 : 0 ≤ (α * det3 (v 2) (v 3) (v 4) + β * Δ) / Δ := by
    have : 0 ≤ det3 (v 2) (v 3) (v 4) := dCDA.le
    positivity
  have s2 : dihV (v 2) (v 3) (v 1) = dihV (v 2) (v 3) (v 0) + dihV (v 2) (v 0) (v 1) := by
    unfold dihV
    apply angle_eq_angle_add_add_angle_add_of_mem_span (perpTo_ne_zero i20)
    rw [Submodule.mem_span_pair]
    refine ⟨(α * det3 (v 2) (v 4) (v 1) / Δ).toNNReal, ((α * det3 (v 2) (v 3) (v 4) + β * Δ) / Δ).toNNReal, ?_⟩
    rw [NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ c1, Real.coe_toNNReal _ c2, hcomb]
  -- the sums
  have tT := qs_tri dT
  have eR : tauD (subP v 2 5) 4 = rho ‖v 3‖ * dihV (v 3) (v 4) (v 2) + rho ‖v 4‖ * dihV (v 4) (v 0) (v 3) +
      rho ‖v 0‖ * dihV (v 0) (v 2) (v 4) + rho ‖v 2‖ * dihV (v 2) (v 3) (v 0) - 2 * (π + Ineq.sol0) := by
    rw [qs_tauD4]
    have r0 : subP v 2 5 0 = v 2 := rfl
    have r1 : subP v 2 5 1 = v 3 := rfl
    have r2 : subP v 2 5 2 = v 4 := rfl
    have r3 : subP v 2 5 3 = v 0 := by show v 5 = v 0; exact v5
    have r4 : subP v 2 5 4 = v 2 := rfl
    have r5 : subP v 2 5 5 = v 3 := rfl
    rw [r0, r1, r2, r3, r4, r5]
  have eP : tauD v 5 = rho ‖v 1‖ * dihV (v 1) (v 2) (v 0) + rho ‖v 2‖ * dihV (v 2) (v 3) (v 1) +
      rho ‖v 3‖ * dihV (v 3) (v 4) (v 2) + rho ‖v 4‖ * dihV (v 4) (v 0) (v 3) +
      rho ‖v 0‖ * dihV (v 0) (v 1) (v 4) - 3 * (π + Ineq.sol0) := by
    simp only [tauD, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, v5, v6]
    ring
  rw [eP, eR, tT, s4, s2, qs_dihV_comm (v 1) (v 2) (v 0), qs_dihV_comm (v 2) (v 1) (v 0)]
  have e0 : rho ‖v 0‖ * π = rho ‖v 0‖ * dihV (v 0) (v 1) (v 2) + rho ‖v 0‖ * dihV (v 0) (v 2) (v 4) := by
    rw [← mul_add, s5]
  rw [qs_dihV_comm (v 0) (v 2) (v 1)] at *
  linarith

end Kepler

#print axioms Kepler.ps5_split02
