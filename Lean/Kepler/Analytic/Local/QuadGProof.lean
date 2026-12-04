import Kepler.Analytic.Local.QuadStr

/-!
# Proof of Lemma `G` (Section 7) and Theorem `main-local` (4)

**`qg_core`**: four points `x₀, …, x₃` with norms in `[2, 2h₀]`, `x₂ = a x₁ + b x₃` (`a, b ≥ 0`),
`|x₀ - x₁| ≤ 3.01`, `|x₁ - x₂| ≥ 2` and `|x₃ - x₀| = 2` have `|x₀ - x₂| < 3.01`. No other constraint of `4M6` is
needed (numerically the minimum of `|x₃ - x₀|` under the remaining constraints is about `2.48`).

Proof. With the unit vectors `x̂ᵢ`, `x̂₂ = λ x̂₁ + μ x̂₃` (`λ = a|x₁|/|x₂|`, `μ = b|x₃|/|x₂|`), and with
`γ = ⟨x̂₁, x̂₂⟩ ≤ 0.6852` (from `|x₁ - x₂| ≥ 2`) and `c = ⟨x̂₁, x̂₃⟩`: `μ² (1 - c²) = 1 - γ²`, so `μ ≥ 0.7266`, and
`λ = γ - μ c ≤ 0.6852 + μ`. With `N = |x₀|²` and `Xᵢ = ⟨x₀, x̂ᵢ⟩`: `X₁ ≥ (N - 5.0601)/4` (from `|x₀ - x₁| ≤ 3.01`),
`X₃ ≥ N/4` (from `|x₃ - x₀| = 2`), while `|x₀ - x₂| ≥ 3.01` would give `λ X₁ + μ X₃ = X₂ ≤ (N - 2.7097)/5.04`; these
are incompatible (`qg_num`).

**`q4G : Q4G`**, hence **`main_local_quad4`**: Theorem `main-local` (4) from the entries alone.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- The numerical core of Lemma `G`. -/
theorem qg_num {N X1 X3 l m c g : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hg : g = l + m * c)
    (h1 : l ^ 2 + m ^ 2 + 2 * l * m * c = 1) (hc1 : -1 ≤ c) (hg6 : g ≤ 0.6852)
    (hN1 : 4 ≤ N) (hN2 : N ≤ 6.3504) (hX1 : N - 5.0601 ≤ X1 * 4) (hX3 : N ≤ X3 * 4)
    (hX2 : (l * X1 + m * X3) * 5.04 ≤ N - 2.7097) : False := by
  -- `μ² ≥ 0.528`
  have key : m ^ 2 * (1 - c ^ 2) = 1 - g ^ 2 := by
    rw [hg]
    linear_combination h1
  have hm2 : 0.528 ≤ m ^ 2 := by
    rcases le_or_gt 0 g with hg0 | hg0
    · have t1 : g * g ≤ 0.6852 * 0.6852 := mul_le_mul hg6 hg6 hg0 (by norm_num)
      have t2 : 0 ≤ m ^ 2 * c ^ 2 := mul_nonneg (sq_nonneg m) (sq_nonneg c)
      nlinarith
    · have hmc : m * c < 0 := by rw [hg] at hg0; linarith
      have t3 : 0 ≤ l * (-(2 * (m * c) + l)) := mul_nonneg hl (by rw [hg] at hg0; linarith)
      nlinarith
  have hm7 : 0.7266 ≤ m := by nlinarith
  -- `λ ≤ 0.6852 + μ`
  have hl2 : l ≤ 0.6852 + m := by
    have t : 0 ≤ m * (c + 1) := mul_nonneg hm (by linarith)
    rw [hg] at hg6
    nlinarith
  have hX3' : 0 ≤ X3 := by linarith
  rcases le_or_gt 0 X1 with hx | hx
  · have t1 : 0 ≤ l * X1 := mul_nonneg hl hx
    have t2 : 0.7266 * X3 ≤ m * X3 := mul_le_mul_of_nonneg_right hm7 hX3'
    nlinarith
  · have t1 : 0 ≤ (0.6852 + m - l) * (-X1) := mul_nonneg (by linarith) (by linarith)
    have t2 : 0.7266 * (X1 + X3) ≤ m * (X1 + X3) := mul_le_mul_of_nonneg_right hm7 (by linarith)
    nlinarith

set_option maxHeartbeats 1000000 in
/-- **Lemma `G`, the geometric core**: with the norms in `[2, 2h₀]`, `x₂ = a x₁ + b x₃` (`a, b ≥ 0`),
`|x₀ - x₁| ≤ 3.01`, `|x₁ - x₂| ≥ 2`, `|x₀ - x₂| ≥ 3.01` and `|x₃ - x₀| = 2` are incompatible. -/
theorem qg_core {x0 x1 x2 x3 : R3} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h2 : x2 = a • x1 + b • x3)
    (n0 : 2 ≤ ‖x0‖ ∧ ‖x0‖ ≤ 2 * h0) (n1 : 2 ≤ ‖x1‖ ∧ ‖x1‖ ≤ 2 * h0) (n2 : 2 ≤ ‖x2‖ ∧ ‖x2‖ ≤ 2 * h0)
    (n3 : 2 ≤ ‖x3‖ ∧ ‖x3‖ ≤ 2 * h0) (e01 : dist x0 x1 ≤ 3.01) (e12 : 2 ≤ dist x1 x2) (d02 : 3.01 ≤ dist x0 x2)
    (e30 : dist x3 x0 = 2) : False := by
  have hh : h0 = 1.26 := rfl
  rw [hh] at n0 n1 n2 n3
  have hn0 : 0 < ‖x0‖ := by linarith [n0.1]
  have hn1 : 0 < ‖x1‖ := by linarith [n1.1]
  have hn2 : 0 < ‖x2‖ := by linarith [n2.1]
  have hn3 : 0 < ‖x3‖ := by linarith [n3.1]
  have hN1 : 4 ≤ ‖x0‖ ^ 2 := by nlinarith [n0.1]
  have hN2 : ‖x0‖ ^ 2 ≤ 6.3504 := by nlinarith [n0.1, n0.2]
  have hn1' : ‖x1‖ ≠ 0 := hn1.ne'
  have hn2' : ‖x2‖ ≠ 0 := hn2.ne'
  have hn3' : ‖x3‖ ≠ 0 := hn3.ne'
  -- the distances
  have p01 : dist x0 x1 ^ 2 = ‖x0‖ ^ 2 - 2 * ⟪x0, x1⟫ + ‖x1‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have p02 : dist x0 x2 ^ 2 = ‖x0‖ ^ 2 - 2 * ⟪x0, x2⟫ + ‖x2‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have p12 : dist x1 x2 ^ 2 = ‖x1‖ ^ 2 - 2 * ⟪x1, x2⟫ + ‖x2‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have p30 : dist x3 x0 ^ 2 = ‖x3‖ ^ 2 - 2 * ⟪x3, x0⟫ + ‖x0‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have s01 : dist x0 x1 ^ 2 ≤ 3.01 * 3.01 := by nlinarith [dist_nonneg (x := x0) (y := x1)]
  have s02 : 3.01 * 3.01 ≤ dist x0 x2 ^ 2 := by nlinarith
  have s12 : 4 ≤ dist x1 x2 ^ 2 := by nlinarith
  rw [e30] at p30
  rw [real_inner_comm] at p30
  -- the combination
  have i12 : ⟪x1, x2⟫ = a * ‖x1‖ ^ 2 + b * ⟪x1, x3⟫ := by
    rw [h2, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have i02 : ⟪x0, x2⟫ = a * ⟪x0, x1⟫ + b * ⟪x0, x3⟫ := by
    rw [h2, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have i22 : ‖x2‖ ^ 2 = a ^ 2 * ‖x1‖ ^ 2 + b ^ 2 * ‖x3‖ ^ 2 + 2 * a * b * ⟪x1, x3⟫ := by
    rw [← real_inner_self_eq_norm_sq x2, h2]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq x1, real_inner_self_eq_norm_sq x3]
    rw [real_inner_comm x1 x3]
    ring
  -- the normalized quantities
  have hg : ⟪x1, x2⟫ / (‖x1‖ * ‖x2‖) =
      a * ‖x1‖ / ‖x2‖ + b * ‖x3‖ / ‖x2‖ * (⟪x1, x3⟫ / (‖x1‖ * ‖x3‖)) := by
    rw [i12]
    field_simp
  have h1 : (a * ‖x1‖ / ‖x2‖) ^ 2 + (b * ‖x3‖ / ‖x2‖) ^ 2 +
      2 * (a * ‖x1‖ / ‖x2‖) * (b * ‖x3‖ / ‖x2‖) * (⟪x1, x3⟫ / (‖x1‖ * ‖x3‖)) = 1 := by
    have e : (a * ‖x1‖ / ‖x2‖) ^ 2 + (b * ‖x3‖ / ‖x2‖) ^ 2 +
        2 * (a * ‖x1‖ / ‖x2‖) * (b * ‖x3‖ / ‖x2‖) * (⟪x1, x3⟫ / (‖x1‖ * ‖x3‖)) =
        (a ^ 2 * ‖x1‖ ^ 2 + b ^ 2 * ‖x3‖ ^ 2 + 2 * a * b * ⟪x1, x3⟫) / ‖x2‖ ^ 2 := by
      field_simp
    rw [e, ← i22, div_self (by positivity)]
  have hq := abs_real_inner_le_norm x1 x3
  have hc1 : -1 ≤ ⟪x1, x3⟫ / (‖x1‖ * ‖x3‖) := by
    rw [le_div_iff₀ (mul_pos hn1 hn3)]
    linarith [neg_abs_le ⟪x1, x3⟫]
  have hg6 : ⟪x1, x2⟫ / (‖x1‖ * ‖x2‖) ≤ 0.6852 := by
    rw [div_le_iff₀ (mul_pos hn1 hn2)]
    linarith [mul_nonneg (sub_nonneg.mpr n1.1) (sub_nonneg.mpr n2.1),
      mul_nonneg (sub_nonneg.mpr n1.2) (sub_nonneg.mpr n2.2), mul_nonneg (sub_nonneg.mpr n1.1) (sub_nonneg.mpr n2.2),
      mul_nonneg (sub_nonneg.mpr n1.2) (sub_nonneg.mpr n2.1), mul_nonneg (sub_nonneg.mpr n1.1) (sub_nonneg.mpr n1.2),
      mul_nonneg (sub_nonneg.mpr n2.1) (sub_nonneg.mpr n2.2)]
  have hX1 : ‖x0‖ ^ 2 - 5.0601 ≤ ⟪x0, x1⟫ / ‖x1‖ * 4 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn1]
    have t : 0 ≤ (‖x1‖ - 2) * (2 * ‖x1‖ + 9.0601 - ‖x0‖ ^ 2) :=
      mul_nonneg (by linarith [n1.1]) (by linarith [n1.1])
    linarith
  have hX3 : ‖x0‖ ^ 2 ≤ ⟪x0, x3⟫ / ‖x3‖ * 4 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn3]
    have t : 0 ≤ (‖x3‖ - 2) * (2 * ‖x3‖ + 4 - ‖x0‖ ^ 2) :=
      mul_nonneg (by linarith [n3.1]) (by linarith [n3.1])
    linarith
  have hX2 : (a * ‖x1‖ / ‖x2‖ * (⟪x0, x1⟫ / ‖x1‖) + b * ‖x3‖ / ‖x2‖ * (⟪x0, x3⟫ / ‖x3‖)) * 5.04 ≤
      ‖x0‖ ^ 2 - 2.7097 := by
    have e : a * ‖x1‖ / ‖x2‖ * (⟪x0, x1⟫ / ‖x1‖) + b * ‖x3‖ / ‖x2‖ * (⟪x0, x3⟫ / ‖x3‖) = ⟪x0, x2⟫ / ‖x2‖ := by
      rw [i02]
      field_simp
    rw [e, div_mul_eq_mul_div, div_le_iff₀ hn2]
    have t : 0 ≤ (2 * 1.26 - ‖x2‖) * (2.52 * ‖x2‖ + 9.0601 - ‖x0‖ ^ 2) :=
      mul_nonneg (by linarith [n2.2]) (by linarith [n2.1])
    linarith
  exact qg_num (by positivity) (by positivity) hg h1 hc1 hg6 hN1 hN2 hX1 hX3 hX2

/-- **Lemma `G`**. -/
theorem q4G : Q4G := by
  intro v hv a b ha hb h2 _ he30
  obtain ⟨hn, e01, e12, -, -, d02, -⟩ := qs_data hv
  exact qg_core ha.le hb.le h2 (hn 0) (hn 1) (hn 2) (hn 3) e01.2 e12.1 d02 he30

/-- **Theorem `main-local` (4)**: a quadrilateral with a protracted edge and diagonals `≥ √8` has `τ ≥ 0.477`. -/
theorem main_local_quad4 (h057 : Ineq.Entry0057) (h095 : Ineq.Entry0095) (h087 : Ineq.Entry0087)
    (h019 : Ineq.Entry0019) (h212 : Ineq.Entry0212) (h034 : Ineq.Entry0034) (h203 : Ineq.Entry0203)
    (h036 : Ineq.Entry0036) (h037 : Ineq.Entry0037)
    (h083 : Ineq.Entry0083) (h080 : Ineq.Entry0080) (h081 : Ineq.Entry0081) (h078 : Ineq.Entry0078)
    (h079 : Ineq.Entry0079) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185) (h820 : Ineq.Entry0820)
    (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) :
    ∀ x : ℕ → R3, LFan x 4 → EdgesPro x 4 → DiagGe x 4 √8 → 0.477 ≤ tauP x 4 :=
  main_local_quad4_of_G h057 h095 h087 h019 h212 h034 h203 h036 h037 h083 h080 h081 h078 h079 h030 h185 h820 h821
    h822 q4G

end Kepler

#print axioms Kepler.qg_num
#print axioms Kepler.qg_core
#print axioms Kepler.q4G
#print axioms Kepler.main_local_quad4
