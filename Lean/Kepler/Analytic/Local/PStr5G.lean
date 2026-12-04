import Kepler.Analytic.Local.PStr5A

/-!
# `P5str`: geometry of a straight vertex (Section 7)

For a straight vertex `S = α A + β B` (`α, β > 0`) with the norms in `[2, 2h₀]` and `|S - A|, |S - B| ≥ 2`:

* `ps_beyond`: `α + β > 1` (`S` lies beyond the chord `A B`; otherwise `|S|² ≤ 2.35`);
* **`ps_far`**: `|A - B| > 3.01`. With `σ = α + β`: `S - σ A = β (B - A)` and
  `|S - σA|² = (1 - σ)|S|² + σ|S - A|² + σ(σ - 1)|A|² ≥ 4σ² - σ²|S|²/4` (the difference is `|S|² (1 - σ/2)²`), so
  `β |A - B| ≥ 1.553 σ`, likewise `α |A - B| ≥ 1.553 σ`, and `|A - B| ≥ 3.106` (Stewart's theorem for the point
  `S / σ` of the chord).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- **The straight vertex lies beyond the chord**: `α + β > 1`. -/
theorem ps_beyond {A S B : R3} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hS : S = α • A + β • B)
    (nA : ‖A‖ ≤ 2 * h0) (nB : ‖B‖ ≤ 2 * h0) (nS : 2 ≤ ‖S‖) (hSA : 2 ≤ dist S A) (hSB : 2 ≤ dist S B) :
    1 < α + β := by
  have hh : h0 = 1.26 := rfl
  rw [hh] at nA nB
  have e : ‖S‖ ^ 2 = α * ⟪S, A⟫ + β * ⟪S, B⟫ := by
    have h : ⟪S, S⟫ = ⟪S, α • A + β • B⟫ := by rw [← hS]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    exact h
  have dA : dist S A ^ 2 = ‖S‖ ^ 2 - 2 * ⟪S, A⟫ + ‖A‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dB : dist S B ^ 2 = ‖S‖ ^ 2 - 2 * ⟪S, B⟫ + ‖B‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have iA : 2 * ⟪S, A⟫ ≤ ‖S‖ ^ 2 + 2.3504 := by nlinarith [norm_nonneg A, dist_nonneg (x := S) (y := A)]
  have iB : 2 * ⟪S, B⟫ ≤ ‖S‖ ^ 2 + 2.3504 := by nlinarith [norm_nonneg B, dist_nonneg (x := S) (y := B)]
  have hS4 : 4 ≤ ‖S‖ ^ 2 := by nlinarith
  by_contra h
  push Not at h
  have t1 : α * (2 * ⟪S, A⟫) ≤ α * (‖S‖ ^ 2 + 2.3504) := mul_le_mul_of_nonneg_left iA hα.le
  have t2 : β * (2 * ⟪S, B⟫) ≤ β * (‖S‖ ^ 2 + 2.3504) := mul_le_mul_of_nonneg_left iB hβ.le
  have t3 : (α + β) * (‖S‖ ^ 2 + 2.3504) ≤ 1 * (‖S‖ ^ 2 + 2.3504) :=
    mul_le_mul_of_nonneg_right h (by positivity)
  nlinarith

/-- The Stewart bound: `|S - σ A|² ≥ σ² (4 - |S|²/4)` for `σ ≥ 1`, `|S - A| ≥ 2`, `|A| ≥ 2`. -/
theorem ps_stewart {A S : R3} {σ : ℝ} (hσ : 1 ≤ σ) (nA : 2 ≤ ‖A‖) (hSA : 2 ≤ dist S A) :
    σ ^ 2 * (4 - ‖S‖ ^ 2 / 4) ≤ ‖S - σ • A‖ ^ 2 := by
  have e : ‖S - σ • A‖ ^ 2 = (1 - σ) * ‖S‖ ^ 2 + σ * dist S A ^ 2 + σ * (σ - 1) * ‖A‖ ^ 2 := by
    rw [norm_sub_sq_real, dist_eq_norm, norm_sub_sq_real, norm_smul, real_inner_smul_right,
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ σ)]
    ring
  rw [e]
  have h1 : σ * 4 ≤ σ * dist S A ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have h2 : σ * (σ - 1) * 4 ≤ σ * (σ - 1) * ‖A‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (by linarith) (by linarith))
  have h3 : 0 ≤ ‖S‖ ^ 2 * (1 - σ / 2) ^ 2 := by positivity
  nlinarith

/-- **The neighbours of a straight vertex are far apart**: `|A - B| > 3.01`. -/
theorem ps_far {A S B : R3} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hS : S = α • A + β • B)
    (nA : 2 ≤ ‖A‖ ∧ ‖A‖ ≤ 2 * h0) (nB : 2 ≤ ‖B‖ ∧ ‖B‖ ≤ 2 * h0) (nS : 2 ≤ ‖S‖ ∧ ‖S‖ ≤ 2 * h0)
    (hSA : 2 ≤ dist S A) (hSB : 2 ≤ dist S B) : 3.01 < dist A B := by
  have hh : h0 = 1.26 := rfl
  have hσ := ps_beyond hα hβ hS nA.2 nB.2 nS.1 hSA hSB
  set σ := α + β with hσdef
  have hS6 : ‖S‖ ^ 2 ≤ 6.3504 := by rw [hh] at nS; nlinarith [nS.1, nS.2]
  -- `S - σ A = β (B - A)` and `S - σ B = α (A - B)`
  have eA : S - σ • A = β • (B - A) := by rw [hS, hσdef]; module
  have eB : S - σ • B = α • (A - B) := by rw [hS, hσdef]; module
  have kA := ps_stewart hσ.le nA.1 hSA
  have kB := ps_stewart hσ.le nB.1 hSB
  rw [eA, norm_smul, Real.norm_of_nonneg hβ.le, ← dist_eq_norm, dist_comm] at kA
  rw [eB, norm_smul, Real.norm_of_nonneg hα.le, ← dist_eq_norm] at kB
  set L := dist A B with hL
  have hL0 : 0 ≤ L := dist_nonneg
  have hσ0 : 0 < σ := by linarith
  -- `β L ≥ 1.553 σ` and `α L ≥ 1.553 σ`
  have kA' : 2.4124 * σ ^ 2 ≤ (β * L) ^ 2 := by nlinarith
  have kB' : 2.4124 * σ ^ 2 ≤ (α * L) ^ 2 := by nlinarith
  by_contra hle
  push Not at hle
  have hsum : α * L + β * L ≤ 3.01 * σ := by rw [hσdef]; nlinarith
  rcases le_total (α * L) (β * L) with h | h
  · have h1 : α * L ≤ 1.505 * σ := by linarith
    have h2 : (α * L) ^ 2 ≤ (1.505 * σ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  · have h1 : β * L ≤ 1.505 * σ := by linarith
    have h2 : (β * L) ^ 2 ≤ (1.505 * σ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith

end Kepler

#print axioms Kepler.ps_beyond
#print axioms Kepler.ps_far
