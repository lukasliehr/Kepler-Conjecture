import Kepler.Analytic.Tame.Arctan

/-!
# The total weight of a contravening packing (Theorem `tame` (4): `Σ τ < tgt`)

`τ₀ = 4π - 20 σ₀ = 60 arctan (1/√8) - 6π < 1.541` (`tau0_lt`, from the series of the arc tangent), and by Lemma
`target` the weights of the faces of the plane graph of a contravening packing add up to
`τ₀ + 2 σ₀ (12 - 𝓛(W)) < τ₀` (`sum_tau_lt`).
-/

namespace Kepler

open Real Kepler.Nonlinear

theorem tau0_eq : Ineq.tau0 = 60 * arctan (√8)⁻¹ - 6 * π := by
  unfold Ineq.tau0 Ineq.sol0 Ineq.sqrt8
  have := Real.arctan_inv_of_pos (show (0 : ℝ) < √8 by positivity)
  linarith

/-- **`τ₀ < 1.541`.** -/
theorem tau0_lt : Ineq.tau0 < 1.541 := by
  rw [tau0_eq]
  have hs : (√8)⁻¹ ≤ 3535534 / 10000000 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num), Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h1 : arctan (√8)⁻¹ ≤ arctan (3535534 / 10000000) := Real.arctan_strictMono.monotone hs
  have h2 := arctan_le_poly 5 (t := (3535534 / 10000000 : ℝ)) (by norm_num)
  simp only [atanPoly, Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num at h2
  have hπ := Real.pi_gt_d20
  linarith

variable {W : Finset R3}

/-- **The weights of the faces add up to less than `tgt = 1.541`.** -/
theorem sum_tau_lt (hC : Contravening W) :
    ∑ d ∈ (pgraph W).darts, tauF (pgraph W) d / (pgraph W).per d < 1.541 := by
  have hne : W.Nonempty := Finset.card_pos.mp (by have := hC.card13; omega)
  rw [target hC.pack hC.adm hne]
  have hs := (sol0_bounds).1
  have hL := hC.big
  have := tau0_lt
  nlinarith

end Kepler

#print axioms Kepler.tau0_lt
#print axioms Kepler.sum_tau_lt
