import Kepler.Analytic.Local.TriTau
import Kepler.Nonlinear.MatanReal

/-!
# Outer simplices (Section 7): `τ = φ(z) + √Δ · R`

With `matan u = arctan √u / √u` (`u > 0`), a dihedral angle with `Δ₄ > 0` (acute) is
`√Δ · dih_x_div_sqrtdelta_posbranch` and one with `Δ₄ < 0` (obtuse) is `π + √Δ · dih_x_div_sqrtdelta_posbranch`
(`dihatn_pos_branch`, `dihatn_neg_branch`). Hence for a simplex that is obtuse along `0v₁` and acute along `0v₂`,
`0v₃` (an outer simplex with apex `v₁`, `z = |v₁|`):

  `τ_tri = φ(z) + √Δ · tau_residual`,  `φ(z) = σ₀ (z - 2h0)/(2h0 - 2)`   (`outer_tau_eq`),

as in the text (the constant term is `π (ρ(z) - 1) - σ₀ = φ(z)`).
-/

namespace Kepler

open Real Kepler.Nonlinear

theorem delta_perm2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    Ineq.delta_x x2 x3 x1 x5 x6 x4 = Ineq.delta_x x1 x2 x3 x4 x5 x6 := by unfold Ineq.delta_x; ring

theorem delta_perm3 (x1 x2 x3 x4 x5 x6 : ℝ) :
    Ineq.delta_x x3 x1 x2 x6 x4 x5 = Ineq.delta_x x1 x2 x3 x4 x5 x6 := by unfold Ineq.delta_x; ring

/-- An acute dihedral angle. -/
theorem dihatn_pos_branch {x1 x2 x3 x4 x5 x6 : ℝ} (hx1 : 0 < x1) (hΔ : 0 < Ineq.delta_x x1 x2 x3 x4 x5 x6)
    (hD4 : 0 < Ineq.delta_x4 x1 x2 x3 x4 x5 x6) :
    Ineq.dihatn_x x1 x2 x3 x4 x5 x6 =
      √(Ineq.delta_x x1 x2 x3 x4 x5 x6) * Ineq.dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 := by
  set D := Ineq.delta_x x1 x2 x3 x4 x5 x6 with hD
  set D4 := Ineq.delta_x4 x1 x2 x3 x4 x5 x6 with hD4def
  have hq : 0 < √(4 * x1 * D) := Real.sqrt_pos.mpr (by positivity)
  have hu : 0 < 4 * x1 * D / D4 ^ 2 := by positivity
  have hsu : √(4 * x1 * D / D4 ^ 2) = √(4 * x1 * D) / D4 := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hD4.le]
  -- `dih = arctan (√(4 x₁ Δ) / Δ₄)`
  have e : Ineq.dihatn_x x1 x2 x3 x4 x5 x6 = arctan (√(4 * x1 * D) / D4) := by
    unfold Ineq.dihatn_x
    rw [← hD4def, ← hD, neg_div, Real.arctan_neg]
    have := Real.arctan_inv_of_pos (div_pos hD4 hq)
    rw [inv_div] at this
    linarith
  rw [e]
  unfold Ineq.dih_x_div_sqrtdelta_posbranch matan
  rw [← hD, ← hD4def, if_neg hu.ne', if_pos hu, hsu]
  have hsq : √(4 * x1 * D) = √(4 * x1) * √D := Real.sqrt_mul (by positivity) _
  rw [hsq]
  have h1 : 0 < √(4 * x1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < √D := Real.sqrt_pos.mpr hΔ
  field_simp

/-- An obtuse dihedral angle. -/
theorem dihatn_neg_branch {x1 x2 x3 x4 x5 x6 : ℝ} (hx1 : 0 < x1) (hΔ : 0 < Ineq.delta_x x1 x2 x3 x4 x5 x6)
    (hD4 : Ineq.delta_x4 x1 x2 x3 x4 x5 x6 < 0) :
    Ineq.dihatn_x x1 x2 x3 x4 x5 x6 =
      π + √(Ineq.delta_x x1 x2 x3 x4 x5 x6) * Ineq.dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 := by
  set D := Ineq.delta_x x1 x2 x3 x4 x5 x6 with hD
  set D4 := Ineq.delta_x4 x1 x2 x3 x4 x5 x6 with hD4def
  have hq : 0 < √(4 * x1 * D) := Real.sqrt_pos.mpr (by positivity)
  have hD4' : 0 < -D4 := by linarith
  have hu : 0 < 4 * x1 * D / D4 ^ 2 := div_pos (by positivity) (by nlinarith)
  have hsu : √(4 * x1 * D / D4 ^ 2) = √(4 * x1 * D) / -D4 := by
    rw [Real.sqrt_div' _ (by positivity), show D4 ^ 2 = (-D4) ^ 2 by ring, Real.sqrt_sq hD4'.le]
  -- `dih = π - arctan (√(4 x₁ Δ) / -Δ₄)`
  have e : Ineq.dihatn_x x1 x2 x3 x4 x5 x6 = π - arctan (√(4 * x1 * D) / -D4) := by
    unfold Ineq.dihatn_x
    rw [← hD4def, ← hD]
    have := Real.arctan_inv_of_pos (div_pos hD4' hq)
    rw [inv_div] at this
    linarith
  rw [e]
  unfold Ineq.dih_x_div_sqrtdelta_posbranch matan
  rw [← hD, ← hD4def, if_neg hu.ne', if_pos hu, hsu]
  have hsq : √(4 * x1 * D) = √(4 * x1) * √D := Real.sqrt_mul (by positivity) _
  rw [hsq]
  have h1 : 0 < √(4 * x1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < √D := Real.sqrt_pos.mpr hΔ
  set t := √(4 * x1) * √D / -D4 with ht
  have htpos : 0 < t := div_pos (mul_pos h1 h2) hD4'
  have key : √D * (√(4 * x1) / D4 * (arctan t / t)) = -arctan t := by
    rw [ht]
    have hD4ne : D4 ≠ 0 := hD4.ne
    field_simp
  rw [key]
  ring

/-- **`τ` of an outer simplex** (obtuse along `0v₁`, acute along `0v₂`, `0v₃`). -/
theorem outer_tau_eq {x1 x2 x3 x4 x5 x6 : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3)
    (hΔ : 0 < Ineq.delta_x x1 x2 x3 x4 x5 x6) (h1 : Ineq.delta_x4 x1 x2 x3 x4 x5 x6 < 0)
    (h2 : 0 < Ineq.delta_x4 x2 x3 x1 x5 x6 x4) (h3 : 0 < Ineq.delta_x4 x3 x1 x2 x6 x4 x5) :
    Ineq.rhazimatn_x x1 x2 x3 x4 x5 x6 + Ineq.rhazim2atn_x x1 x2 x3 x4 x5 x6 + Ineq.rhazim3atn_x x1 x2 x3 x4 x5 x6 -
        (π + Ineq.const1 * π) =
      Ineq.sol0 * (√x1 - 2.52) / 0.52 + √(Ineq.delta_x x1 x2 x3 x4 x5 x6) * Ineq.tau_residual_x x1 x2 x3 x4 x5 x6 := by
  have hΔ2 : 0 < Ineq.delta_x x2 x3 x1 x5 x6 x4 := by rw [delta_perm2]; exact hΔ
  have hΔ3 : 0 < Ineq.delta_x x3 x1 x2 x6 x4 x5 := by rw [delta_perm3]; exact hΔ
  unfold Ineq.rhazimatn_x Ineq.rhazim2atn_x Ineq.rhazim3atn_x Ineq.tau_residual_x
  rw [dihatn_neg_branch hx1 hΔ h1, dihatn_pos_branch hx2 hΔ2 h2, dihatn_pos_branch hx3 hΔ3 h3,
    delta_perm2 x1 x2 x3 x4 x5 x6, delta_perm3 x1 x2 x3 x4 x5 x6]
  have hc : Ineq.const1 * π = Ineq.sol0 := by unfold Ineq.const1; field_simp
  have hr1 : Ineq.rho_fun (√x1) = 1 + Ineq.sol0 * (√x1 - 2) / (0.52 * π) := by
    unfold Ineq.rho_fun Ineq.const1
    have hπ0 : π ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hr1, hc]
  generalize Ineq.dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 = P1
  generalize Ineq.dih_x_div_sqrtdelta_posbranch x2 x3 x1 x5 x6 x4 = P2
  generalize Ineq.dih_x_div_sqrtdelta_posbranch x3 x1 x2 x6 x4 x5 = P3
  generalize Ineq.rho_fun (√x2) = r2
  generalize Ineq.rho_fun (√x3) = r3
  have hπ0 : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end Kepler

#print axioms Kepler.outer_tau_eq
