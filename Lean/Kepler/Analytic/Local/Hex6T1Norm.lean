import Kepler.Analytic.Local.Hex6T1Reg

/-!
# Lemma `6T1` (Section 7): the entries `7550003505 a b c` in terms of the regimes

The entries `7550003505 a b c` (`0 ≤ a ≤ b ≤ c ≤ 4`, indices `146` to `180`) are stated in the variables
`(x₁, …, x₆)` of `C = {0, v₀, v₂, v₄}` (`x₁, x₂, x₃` the squared norms of `v₀, v₂, v₄`, `x₄ = |v₂ - v₄|²`,
`x₅ = |v₀ - v₄|²`, `x₆ = |v₀ - v₂|²`), with the three outer simplices on the edges `234` (base `v₂ v₄`, regime `a`),
`126` (base `v₀ v₂`, regime `b`) and `135` (base `v₀ v₄`, regime `c`). Here the functions of the list in these
entries are rewritten in terms of `h6D0`, `h6DH`, `h6mu` and `β₀` of the outer simplices (`h6n_…`), and the entries
are bundled (`H6Ents`).
-/

namespace Kepler

open Real

section Norm

variable (x1 x2 x3 x4 x5 x6 : ℝ)

theorem h6n_f234 : Ineq.flat_term2_234_x 0 4 4 x1 x2 x3 x4 x5 x6 =
    Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x2 x3 x4 4 4) := rfl

theorem h6n_f126 : Ineq.flat_term2_126_x 0 4 4 x1 x2 x3 x4 x5 x6 =
    Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x1 x2 x6 4 4) := rfl

theorem h6n_f135 : Ineq.flat_term2_135_x 0 4 4 x1 x2 x3 x4 x5 x6 =
    Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x1 x3 x5 4 4) := rfl

theorem h6n_c234 : Ineq.delta_234_x 4 4 4 x1 x2 x3 x4 x5 x6 = h6D0 x2 x3 x4 := rfl

theorem h6n_h234 : Ineq.delta_234_x 6.3504 4 4 x1 x2 x3 x4 x5 x6 = h6DH x2 x3 x4 := rfl

theorem h6n_c126 : Ineq.delta_126_x 4 4 4 x1 x2 x3 x4 x5 x6 = h6D0 x1 x2 x6 := by
  unfold Ineq.delta_126_x h6D0 Ineq.delta_x
  ring

theorem h6n_h126 : Ineq.delta_126_x 6.3504 4 4 x1 x2 x3 x4 x5 x6 = h6DH x1 x2 x6 := by
  unfold Ineq.delta_126_x h6DH Ineq.delta_x
  ring

theorem h6n_c135 : Ineq.delta_135_x 4 4 4 x1 x2 x3 x4 x5 x6 = h6D0 x1 x3 x5 := by
  unfold Ineq.delta_135_x h6D0 Ineq.delta_x
  ring

theorem h6n_h135 : Ineq.delta_135_x 6.3504 4 4 x1 x2 x3 x4 x5 x6 = h6DH x1 x3 x5 := by
  unfold Ineq.delta_135_x h6DH Ineq.delta_x
  ring

theorem h6n_two : ((2 : ℝ) * 2) = 4 := by norm_num

theorem h6n_s234 : Ineq.delta_234_x (2 * 2) (2 * 2) (2 * 2) x1 x2 x3 x4 x5 x6 = h6D0 x2 x3 x4 := by
  rw [h6n_two]
  rfl

theorem h6n_s126 : Ineq.delta_126_x (2 * 2) (2 * 2) (2 * 2) x1 x2 x3 x4 x5 x6 = h6D0 x1 x2 x6 := by
  rw [h6n_two]
  exact h6n_c126 x1 x2 x3 x4 x5 x6

theorem h6n_s135 : Ineq.delta_135_x (2 * 2) (2 * 2) (2 * 2) x1 x2 x3 x4 x5 x6 = h6D0 x1 x3 x5 := by
  rw [h6n_two]
  exact h6n_c135 x1 x2 x3 x4 x5 x6

theorem h6n_mu (a b : ℝ) : Ineq.mu6_x (2 * 2) a b 0 0 0 = h6mu a b := by
  unfold Ineq.mu6_x h6mu
  rw [sqrt_four']

theorem h6n_m234 : Ineq.mudLs_234_x 4 10 2 2 2 x1 x2 x3 x4 x5 x6 =
    h6mu x2 x3 * ((h6D0 x2 x3 x4 - 16) / 14 + 4) := by
  unfold Ineq.mudLs_234_x h6mu
  rw [sqrt_four', h6n_two]
  unfold h6D0
  ring

theorem h6n_m126 : Ineq.mudLs_126_x 4 10 2 2 2 x1 x2 x3 x4 x5 x6 =
    h6mu x1 x2 * ((h6D0 x1 x2 x6 - 16) / 14 + 4) := by
  have e : Ineq.delta_x x1 x2 (2 * 2) (2 * 2) (2 * 2) x6 = h6D0 x1 x2 x6 := by
    unfold h6D0 Ineq.delta_x
    ring
  unfold Ineq.mudLs_126_x h6mu
  rw [sqrt_four', e]
  ring

theorem h6n_m135 : Ineq.mudLs_135_x 4 10 2 2 2 x1 x2 x3 x4 x5 x6 =
    h6mu x1 x3 * ((h6D0 x1 x3 x5 - 16) / 14 + 4) := by
  have e : Ineq.delta_x x1 (2 * 2) x3 (2 * 2) x5 (2 * 2) = h6D0 x1 x3 x5 := by
    unfold h6D0 Ineq.delta_x
    ring
  unfold Ineq.mudLs_135_x h6mu
  rw [sqrt_four', e]
  ring

/-- `τ` of `C`. -/
theorem h6_tauTri_eq : tauTri ⟨x1, x2, x3, x4, x5, x6⟩ = Ineq.rhazimatn_x x1 x2 x3 x4 x5 x6 +
    Ineq.rhazim2atn_x x1 x2 x3 x4 x5 x6 + Ineq.rhazim3atn_x x1 x2 x3 x4 x5 x6 - (π + Ineq.const1 * π) := rfl

end Norm

/-- The `35` entries `7550003505 a b c`. -/
structure H6Ents : Prop where
  e000 : Ineq.Entry0146
  e001 : Ineq.Entry0147
  e002 : Ineq.Entry0148
  e003 : Ineq.Entry0149
  e004 : Ineq.Entry0150
  e011 : Ineq.Entry0151
  e012 : Ineq.Entry0152
  e013 : Ineq.Entry0153
  e014 : Ineq.Entry0154
  e022 : Ineq.Entry0155
  e023 : Ineq.Entry0156
  e024 : Ineq.Entry0157
  e033 : Ineq.Entry0158
  e034 : Ineq.Entry0159
  e044 : Ineq.Entry0160
  e111 : Ineq.Entry0161
  e112 : Ineq.Entry0162
  e113 : Ineq.Entry0163
  e114 : Ineq.Entry0164
  e122 : Ineq.Entry0165
  e123 : Ineq.Entry0166
  e124 : Ineq.Entry0167
  e133 : Ineq.Entry0168
  e134 : Ineq.Entry0169
  e144 : Ineq.Entry0170
  e222 : Ineq.Entry0171
  e223 : Ineq.Entry0172
  e224 : Ineq.Entry0173
  e233 : Ineq.Entry0174
  e234 : Ineq.Entry0175
  e244 : Ineq.Entry0176
  e333 : Ineq.Entry0177
  e334 : Ineq.Entry0178
  e344 : Ineq.Entry0179
  e444 : Ineq.Entry0180

end Kepler
