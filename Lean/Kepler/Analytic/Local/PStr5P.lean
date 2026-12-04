import Kepler.Analytic.Local.PStr5T
import Kepler.Analytic.Local.Lat134

/-!
# `P5str`: projected lengths across two standard edges (Section 7)

**`ps_cos_tri`**: for `X, Y, Z` with norms in `[2, 2h₀]` and `|X - Y|, |Y - Z| ≤ 2h₀`, the angle between `X` and `Z` is
at most twice the angle of a standard edge, `cos ∠(X, Z) ≥ -0.94125` (`2 · 0.2062² - 1 = -0.915`); the proof uses the
Cauchy–Schwarz inequality for the components orthogonal to `Y`. **`ps_latPr15`**: the projected squared length
`latPr |X|² |Z|² |X - Z|²` is `≤ 15.53` (the domain of entry `6843920790`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

set_option maxHeartbeats 2000000 in
/-- **Two standard edges**: `⟨X, Z⟩ ≥ -0.94125 |X| |Z|`. -/
theorem ps_cos_tri {X Y Z : R3} (nX : 2 ≤ ‖X‖ ∧ ‖X‖ ≤ 2 * h0) (nY : 2 ≤ ‖Y‖ ∧ ‖Y‖ ≤ 2 * h0)
    (nZ : 2 ≤ ‖Z‖ ∧ ‖Z‖ ≤ 2 * h0) (hXY : dist X Y ≤ 2 * h0) (hYZ : dist Y Z ≤ 2 * h0) :
    -0.94125 * (‖X‖ * ‖Z‖) ≤ ⟪X, Z⟫ := by
  have hh : h0 = 1.26 := rfl
  rw [hh] at nX nY nZ hXY hYZ
  set a := ‖X‖ with ha
  set b := ‖Y‖ with hb
  set c := ‖Z‖ with hc
  have hY0 : Y ≠ 0 := fun h => by rw [h, norm_zero] at hb; linarith [nY.1]
  have dXY : dist X Y ^ 2 = a ^ 2 - 2 * ⟪X, Y⟫ + b ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dYZ : dist Y Z ^ 2 = b ^ 2 - 2 * ⟪Y, Z⟫ + c ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have hP : a ^ 2 + b ^ 2 - 6.3504 ≤ 2 * ⟪X, Y⟫ := by nlinarith [dist_nonneg (x := X) (y := Y)]
  have hQ : b ^ 2 + c ^ 2 - 6.3504 ≤ 2 * ⟪Y, Z⟫ := by nlinarith [dist_nonneg (x := Y) (y := Z)]
  -- `⟨X, Y⟩ ≥ 0.206 a b`, `⟨Y, Z⟩ ≥ 0.206 b c`
  have hP' : 0.206 * (a * b) ≤ ⟪X, Y⟫ := by
    nlinarith [mul_nonneg (sub_nonneg.2 nX.1) (sub_nonneg.2 nY.1), sq_nonneg (a - b)]
  have hQ' : 0.206 * (b * c) ≤ ⟪Y, Z⟫ := by
    nlinarith [mul_nonneg (sub_nonneg.2 nY.1) (sub_nonneg.2 nZ.1), sq_nonneg (b - c)]
  have hPu : ⟪X, Y⟫ ≤ a * b := real_inner_le_norm X Y
  have hQu : ⟪Y, Z⟫ ≤ b * c := real_inner_le_norm Y Z
  -- Cauchy–Schwarz for the components orthogonal to `Y`
  have hcs := real_inner_mul_inner_self_le (perpTo Y X) (perpTo Y Z)
  rw [inner_perpTo Y X Z hY0, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_perpTo_sq Y X hY0,
    norm_perpTo_sq Y Z hY0] at hcs
  rw [← hb, ← ha, ← hc] at hcs
  have hb2 : 0 < b ^ 2 := by nlinarith [nY.1]
  have key : (b ^ 2 * ⟪X, Z⟫ - ⟪Y, X⟫ * ⟪Y, Z⟫) ^ 2 ≤ (b ^ 2 * a ^ 2 - ⟪Y, X⟫ ^ 2) * (b ^ 2 * c ^ 2 - ⟪Y, Z⟫ ^ 2) := by
    have e1 : (b ^ 2 * ⟪X, Z⟫ - ⟪Y, X⟫ * ⟪Y, Z⟫) / b ^ 2 * ((b ^ 2 * ⟪X, Z⟫ - ⟪Y, X⟫ * ⟪Y, Z⟫) / b ^ 2) =
        (b ^ 2 * ⟪X, Z⟫ - ⟪Y, X⟫ * ⟪Y, Z⟫) ^ 2 / (b ^ 2) ^ 2 := by ring
    have e2 : (b ^ 2 * a ^ 2 - ⟪Y, X⟫ ^ 2) / b ^ 2 * ((b ^ 2 * c ^ 2 - ⟪Y, Z⟫ ^ 2) / b ^ 2) =
        (b ^ 2 * a ^ 2 - ⟪Y, X⟫ ^ 2) * (b ^ 2 * c ^ 2 - ⟪Y, Z⟫ ^ 2) / (b ^ 2) ^ 2 := by ring
    rw [e1, e2] at hcs
    exact (div_le_div_iff_of_pos_right (by positivity)).mp hcs
  rw [real_inner_comm X Y] at key
  by_contra hlt
  push Not at hlt
  have ha0 : 0 < a := by linarith [nX.1]
  have hc0 : 0 < c := by linarith [nZ.1]
  have hb0 : 0 < b := by linarith [nY.1]
  -- `b² ⟨X, Z⟩ - ⟨X, Y⟩⟨Y, Z⟩ < -0.9836 a b² c`
  have t1 : ⟪X, Y⟫ * ⟪Y, Z⟫ ≥ 0.206 * (a * b) * (0.206 * (b * c)) :=
    mul_le_mul hP' hQ' (by positivity) (by linarith [mul_pos ha0 hb0])
  have t2 : b ^ 2 * ⟪X, Z⟫ < b ^ 2 * (-0.94125 * (a * c)) := mul_lt_mul_of_pos_left hlt hb2
  have hneg : b ^ 2 * ⟪X, Z⟫ - ⟪X, Y⟫ * ⟪Y, Z⟫ < -(0.9836 * (a * b ^ 2 * c)) := by nlinarith
  have hsq : (0.9836 * (a * b ^ 2 * c)) ^ 2 < (b ^ 2 * ⟪X, Z⟫ - ⟪X, Y⟫ * ⟪Y, Z⟫) ^ 2 := by
    have h0 : 0 < 0.9836 * (a * b ^ 2 * c) := by positivity
    nlinarith
  -- `(a²b² - ⟨X,Y⟩²)(b²c² - ⟨Y,Z⟩²) ≤ 0.9576² a²b⁴c²`
  have u1 : b ^ 2 * a ^ 2 - ⟪X, Y⟫ ^ 2 ≤ 0.9576 * (a ^ 2 * b ^ 2) := by
    nlinarith [mul_le_mul hP' hP' (by positivity) (by linarith [mul_pos ha0 hb0])]
  have u2 : b ^ 2 * c ^ 2 - ⟪Y, Z⟫ ^ 2 ≤ 0.9576 * (b ^ 2 * c ^ 2) := by
    nlinarith [mul_le_mul hQ' hQ' (by positivity) (by linarith [mul_pos hb0 hc0])]
  have hPl : 0 ≤ ⟪X, Y⟫ := le_trans (by positivity) hP'
  have hQl : 0 ≤ ⟪Y, Z⟫ := le_trans (by positivity) hQ'
  have m1 : ⟪X, Y⟫ * ⟪X, Y⟫ ≤ (a * b) * (a * b) := mul_le_mul hPu hPu hPl (by positivity)
  have m2 : ⟪Y, Z⟫ * ⟪Y, Z⟫ ≤ (b * c) * (b * c) := mul_le_mul hQu hQu hQl (by positivity)
  have u0 : 0 ≤ b ^ 2 * a ^ 2 - ⟪X, Y⟫ ^ 2 := by nlinarith
  have u0' : 0 ≤ b ^ 2 * c ^ 2 - ⟪Y, Z⟫ ^ 2 := by nlinarith
  have hprod := mul_le_mul u1 u2 u0' (by positivity)
  have hX : 0 < (a * b ^ 2 * c) ^ 2 := by positivity
  nlinarith [hprod, key, hsq]

/-- **The projected squared length across two standard edges** is `≤ 15.53`. -/
theorem ps_latPr15 {X Y Z : R3} (nX : 2 ≤ ‖X‖ ∧ ‖X‖ ≤ 2 * h0) (nY : 2 ≤ ‖Y‖ ∧ ‖Y‖ ≤ 2 * h0)
    (nZ : 2 ≤ ‖Z‖ ∧ ‖Z‖ ≤ 2 * h0) (hXY : dist X Y ≤ 2 * h0) (hYZ : dist Y Z ≤ 2 * h0) :
    latPr (‖X‖ ^ 2) (‖Z‖ ^ 2) (‖X - Z‖ ^ 2) ≤ 15.53 := by
  have hc := ps_cos_tri nX nY nZ hXY hYZ
  have hx0 : 0 < ‖X‖ ^ 2 := by have := nX.1; positivity
  have hz0 : 0 < ‖Z‖ ^ 2 := by have := nZ.1; positivity
  apply latPr_le_1553 hx0 hz0
  rw [sqrt_norm_sq, sqrt_norm_sq, norm_sub_sq_real]
  linarith

end Kepler

#print axioms Kepler.ps_cos_tri
#print axioms Kepler.ps_latPr15
