import Kepler.Analytic.Local.Lateral
import Kepler.Analytic.Local.TriTau

/-!
# Theorem `main-local` (1) for triangles: `τ ≥ 0`

The case `3I1` of Proposition `completeness` (Section 7): for a triangle with norms and edges in `[2, 2h₀]`,
`τ_tri ≥ 0`. In the squared lengths (`x₁, x₂, x₃` the squared norms, `x₄, x₅, x₆` the opposite squared edges),
`τ_tri = tauTri ⟨x₁, …, x₆⟩` on the box `[4, 6.3504]⁶`.

* `triLoc_tau_eq`: by scale invariance (`lat_dihatn_scale`), `τ_tri = latG r₁ r₂ r₃ x₅' x₆' x₄' - (π + σ₀)` with
  `rᵢ = ρ(|vᵢ|)` and the projected squared edges `xᵢⱼ' = latPr xᵢ xⱼ xᵢⱼ`; `x₄'` is affine and increasing in `x₄`,
  and `x₅'`, `x₆'` do not depend on `x₄`.
* `triLoc_lat` (lateral motion, Lemma `lateral motions` (2) with Computation `deform`): as a function of `x₄`,
  `τ_tri ≥ min (τ_tri at x₄ = 4) (τ_tri at x₄ = 6.3504)`. The derivative is `num1 / (2 √Δ (16 - x₄') x₄')` times a
  positive factor (`latG_hasDerivAt`), and at a zero of `num1` the entry `1834976363` gives `dnum1 < 0`
  (`lat_ge_min`); `Δ > 0` on the box is the entry `4717061266`.
* The same holds for `x₅`, `x₆` by the cyclic symmetry of `τ_tri` (`triLoc_cyc`), so `τ_tri ≥ 0` follows from the
  eight corners `x₄, x₅, x₆ ∈ {4, 6.3504}` (`triLoc_corners`): the entries `OMKYNLT 3336871894` (all edges `2`,
  `Corner2` and the entries `809`–`811`), and `5541487347` (`τ_tri > 0.103` if an edge is `2h₀`).
* `tau_tri_nonneg`, `main_local_tri`: Theorem `main-local` (1) for `k = 3`.
-/

namespace Kepler

open Set
open scoped Real

/-- **`τ_tri` in terms of the projected simplex** (scale invariance of the dihedral angles). -/
theorem triLoc_tau_eq {x1 x2 x3 : ℝ} (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (x4 x5 x6 : ℝ) :
    tauTri ⟨x1, x2, x3, x4, x5, x6⟩ =
      latG (Ineq.rho_fun √x1) (Ineq.rho_fun √x2) (Ineq.rho_fun √x3) (latPr x1 x3 x5) (latPr x1 x2 x6)
        (latPr x2 x3 x4) - (π + Ineq.const1 * π) := by
  simp only [tauTri, Ineq.rhazimatn_x, Ineq.rhazim2atn_x, Ineq.rhazim3atn_x, latG]
  rw [lat_dihatn_scale h1 h2 h3, lat_dihatn_scale h2 h3 h1, lat_dihatn_scale h3 h1 h2, latPr_comm x3 x1,
    latPr_comm x2 x1, latPr_comm x3 x2]

/-- **Lateral motion of the edge `x₄`**: `τ_tri` is at least its minimum at the two ends `x₄ = 4`, `x₄ = 6.3504`
(the entries `1834976363` and `4717061266`). -/
theorem triLoc_lat (h019 : Ineq.Entry0019) (h084 : Ineq.Entry0084) {x1 x2 x3 x4 x5 x6 : ℝ}
    (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504)
    (b4 : 4 ≤ x4 ∧ x4 ≤ 6.3504) (b5 : 4 ≤ x5 ∧ x5 ≤ 6.3504) (b6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) :
    min (tauTri ⟨x1, x2, x3, 4, x5, x6⟩) (tauTri ⟨x1, x2, x3, 6.3504, x5, x6⟩) ≤
      tauTri ⟨x1, x2, x3, x4, x5, x6⟩ := by
  have h1 : 0 < x1 := by linarith [b1.1]
  have h2 : 0 < x2 := by linarith [b2.1]
  have h3 : 0 < x3 := by linarith [b3.1]
  rw [triLoc_tau_eq h1 h2 h3, triLoc_tau_eq h1 h2 h3, triLoc_tau_eq h1 h2 h3, min_sub_sub_right]
  refine sub_le_sub_right ?_ _
  have hbox : ∀ t : ℝ, 4 ≤ t ∧ t ≤ 6.3504 → 4 ≤ t ∧ t ≤ 2 * 1.26 * 2 * 1.26 := fun t ht =>
    ⟨ht.1, by linarith [ht.2]⟩
  have hy : ∀ {a b c : ℝ}, 4 ≤ a ∧ a ≤ 6.3504 → 4 ≤ b ∧ b ≤ 6.3504 → 4 ≤ c ∧ c ≤ 6.3504 →
      2 / 1.26 * (2 / 1.26) ≤ latPr a b c ∧ latPr a b c ≤ 4 * 4 := fun ha hb hc =>
    ⟨(latPr_bounds ha hb hc).1, by linarith [(latPr_bounds ha hb hc).2]⟩
  have hk : 0 < 4 / (√x2 * √x3) :=
    div_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr h2) (Real.sqrt_pos.mpr h3))
  refine lat_min_ends (a := 4) (b := 6.3504) h019 (lat_rho_box b1) (lat_rho_box b2)
    (lat_rho_box b3) (hy b1 b3 b5) (hy b1 b2 b6) hk (fun s => latPr_hasDerivAt x2 x3 s)
    (fun s hs => ⟨(latPr_bounds b2 b3 hs).1, by linarith [(latPr_bounds b2 b3 hs).2]⟩) (fun s hs => ?_) x4 b4
  have e := lat_delta_scale h1 h2 h3 s x5 x6
  have hD := h084 x1 x2 x3 s x5 x6 (hbox _ b1) (hbox _ b2) (hbox _ b3) (hbox _ hs) (hbox _ b5) (hbox _ b6)
  have hpos : 0 < x1 * x2 * x3 := by positivity
  have h' : 0 < Ineq.delta_x 4 4 4 (latPr x2 x3 s) (latPr x1 x3 x5) (latPr x1 x2 x6) * (x1 * x2 * x3) := by
    rw [e]
    linarith
  exact (pos_iff_pos_of_mul_pos h').mpr hpos

/-- The cyclic symmetry of `τ_tri`. -/
theorem triLoc_cyc (x1 x2 x3 x4 x5 x6 : ℝ) :
    tauTri ⟨x1, x2, x3, x4, x5, x6⟩ = tauTri ⟨x2, x3, x1, x5, x6, x4⟩ := by
  simp only [tauTri, Ineq.rhazimatn_x, Ineq.rhazim2atn_x, Ineq.rhazim3atn_x]
  ring

/-- A corner with the edge `x₆ = 2h₀`: entry `5541487347` (`τ_tri > 0.103`). -/
theorem triLoc_corner_long (h100 : Ineq.Entry0100) {x1 x2 x3 x4 x5 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 4 ≤ x4 ∧ x4 ≤ 6.3504)
    (b5 : 4 ≤ x5 ∧ x5 ≤ 6.3504) : 0 ≤ tauTri ⟨x1, x2, x3, x4, x5, 6.3504⟩ := by
  have h := h100 x1 x2 x3 x4 x5 6.3504 b1 b2 b3 b4 b5 (by norm_num)
  simp only [Ineq.unit6] at h
  simp only [tauTri]
  linarith

/-- The corner with all edges `2`: `OMKYNLT 3336871894` (`Corner2` if all norms are `≤ 2.01`, else one of the
entries `809`, `810`, `811`). -/
theorem triLoc_corner_short (h809 : Ineq.Entry0809) (h810 : Ineq.Entry0810) (h811 : Ineq.Entry0811)
    (hc2 : Ineq.Corner2) {x1 x2 x3 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504)
    (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) : 0 ≤ tauTri ⟨x1, x2, x3, 4, 4, 4⟩ := by
  have e4 : (4 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 4 := ⟨le_rfl, le_rfl⟩
  simp only [tauTri]
  by_cases c1 : 2.01 * 2.01 ≤ x1
  · have h := h809 x1 x2 x3 4 4 4 ⟨c1, b1.2⟩ b2 b3 e4 e4 e4
    simp only [Ineq.unit6] at h
    linarith
  by_cases c2 : 2.01 * 2.01 ≤ x2
  · have h := h810 x1 x2 x3 4 4 4 b1 ⟨c2, b2.2⟩ b3 e4 e4 e4
    simp only [Ineq.unit6] at h
    linarith
  by_cases c3 : 2.01 * 2.01 ≤ x3
  · have h := h811 x1 x2 x3 4 4 4 b1 b2 ⟨c3, b3.2⟩ e4 e4 e4
    simp only [Ineq.unit6] at h
    linarith
  push Not at c1 c2 c3
  have h := hc2 x1 x2 x3 4 4 4 ⟨b1.1, c1.le⟩ ⟨b2.1, c2.le⟩ ⟨b3.1, c3.le⟩ e4 e4 e4
  simp only [Ineq.unit6] at h
  linarith

/-- The eight corners `x₄, x₅, x₆ ∈ {4, 6.3504}`. -/
theorem triLoc_corners (h100 : Ineq.Entry0100) (h809 : Ineq.Entry0809) (h810 : Ineq.Entry0810)
    (h811 : Ineq.Entry0811) (hc2 : Ineq.Corner2) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (c4 : x4 = 4 ∨ x4 = 6.3504)
    (c5 : x5 = 4 ∨ x5 = 6.3504) (c6 : x6 = 4 ∨ x6 = 6.3504) : 0 ≤ tauTri ⟨x1, x2, x3, x4, x5, x6⟩ := by
  have hb : ∀ x : ℝ, x = 4 ∨ x = 6.3504 → 4 ≤ x ∧ x ≤ 6.3504 := by
    rintro x (rfl | rfl) <;> norm_num
  rcases c6 with rfl | rfl
  · rcases c5 with rfl | rfl
    · rcases c4 with rfl | rfl
      · exact triLoc_corner_short h809 h810 h811 hc2 b1 b2 b3
      · rw [triLoc_cyc]
        exact triLoc_corner_long h100 b2 b3 b1 (hb 4 (Or.inl rfl)) (hb 4 (Or.inl rfl))
    · rw [triLoc_cyc, triLoc_cyc]
      exact triLoc_corner_long h100 b3 b1 b2 (hb 4 (Or.inl rfl)) (hb x4 c4)
  · exact triLoc_corner_long h100 b1 b2 b3 (hb x4 c4) (hb x5 c5)

section Steps

variable (h019 : Ineq.Entry0019) (h084 : Ineq.Entry0084) (h100 : Ineq.Entry0100) (h809 : Ineq.Entry0809)
  (h810 : Ineq.Entry0810) (h811 : Ineq.Entry0811) (hc2 : Ineq.Corner2)
include h019 h084 h100 h809 h810 h811 hc2

theorem triLoc_step4 {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504)
    (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 4 ≤ x4 ∧ x4 ≤ 6.3504) (c5 : x5 = 4 ∨ x5 = 6.3504)
    (c6 : x6 = 4 ∨ x6 = 6.3504) : 0 ≤ tauTri ⟨x1, x2, x3, x4, x5, x6⟩ := by
  have hb : ∀ x : ℝ, x = 4 ∨ x = 6.3504 → 4 ≤ x ∧ x ≤ 6.3504 := by
    rintro x (rfl | rfl) <;> norm_num
  have h := triLoc_lat h019 h084 b1 b2 b3 b4 (hb x5 c5) (hb x6 c6)
  have hl : 0 ≤ tauTri ⟨x1, x2, x3, 4, x5, x6⟩ :=
    triLoc_corners h100 h809 h810 h811 hc2 b1 b2 b3 (Or.inl rfl) c5 c6
  have hr : 0 ≤ tauTri ⟨x1, x2, x3, 6.3504, x5, x6⟩ :=
    triLoc_corners h100 h809 h810 h811 hc2 b1 b2 b3 (Or.inr rfl) c5 c6
  exact le_trans (le_min hl hr) h

theorem triLoc_step5 {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504)
    (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 4 ≤ x4 ∧ x4 ≤ 6.3504) (b5 : 4 ≤ x5 ∧ x5 ≤ 6.3504)
    (c6 : x6 = 4 ∨ x6 = 6.3504) : 0 ≤ tauTri ⟨x1, x2, x3, x4, x5, x6⟩ := by
  have hb : ∀ x : ℝ, x = 4 ∨ x = 6.3504 → 4 ≤ x ∧ x ≤ 6.3504 := by
    rintro x (rfl | rfl) <;> norm_num
  rw [triLoc_cyc]
  have h := triLoc_lat h019 h084 b2 b3 b1 b5 (hb x6 c6) b4
  have hl : 0 ≤ tauTri ⟨x2, x3, x1, 4, x6, x4⟩ := by
    rw [triLoc_cyc, triLoc_cyc]
    exact triLoc_step4 h019 h084 h100 h809 h810 h811 hc2 b1 b2 b3 b4 (Or.inl rfl) c6
  have hr : 0 ≤ tauTri ⟨x2, x3, x1, 6.3504, x6, x4⟩ := by
    rw [triLoc_cyc, triLoc_cyc]
    exact triLoc_step4 h019 h084 h100 h809 h810 h811 hc2 b1 b2 b3 b4 (Or.inr rfl) c6
  exact le_trans (le_min hl hr) h

theorem triLoc_step6 {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504)
    (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 4 ≤ x4 ∧ x4 ≤ 6.3504) (b5 : 4 ≤ x5 ∧ x5 ≤ 6.3504)
    (b6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) : 0 ≤ tauTri ⟨x1, x2, x3, x4, x5, x6⟩ := by
  rw [triLoc_cyc, triLoc_cyc]
  have h := triLoc_lat h019 h084 b3 b1 b2 b6 b4 b5
  have hl : 0 ≤ tauTri ⟨x3, x1, x2, 4, x4, x5⟩ := by
    rw [triLoc_cyc]
    exact triLoc_step5 h019 h084 h100 h809 h810 h811 hc2 b1 b2 b3 b4 b5 (Or.inl rfl)
  have hr : 0 ≤ tauTri ⟨x3, x1, x2, 6.3504, x4, x5⟩ := by
    rw [triLoc_cyc]
    exact triLoc_step5 h019 h084 h100 h809 h810 h811 hc2 b1 b2 b3 b4 b5 (Or.inr rfl)
  exact le_trans (le_min hl hr) h

/-- `τ_tri ≥ 0` on the box, for a simplex given by its squared edge lengths. -/
theorem tauTri_nonneg_box (y : SX) (b1 : 4 ≤ y.x1 ∧ y.x1 ≤ 6.3504) (b2 : 4 ≤ y.x2 ∧ y.x2 ≤ 6.3504)
    (b3 : 4 ≤ y.x3 ∧ y.x3 ≤ 6.3504) (b4 : 4 ≤ y.x4 ∧ y.x4 ≤ 6.3504) (b5 : 4 ≤ y.x5 ∧ y.x5 ≤ 6.3504)
    (b6 : 4 ≤ y.x6 ∧ y.x6 ≤ 6.3504) : 0 ≤ tauTri y := by
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := y
  exact triLoc_step6 h019 h084 h100 h809 h810 h811 hc2 b1 b2 b3 b4 b5 b6

end Steps

/-- τ_tri ≥ 0 on the box (Theorem `main-local` (1), k = 3, at the level of the list functions). -/
theorem tau_tri_nonneg (h019 : Ineq.Entry0019) (h084 : Ineq.Entry0084) (h100 : Ineq.Entry0100)
    (h809 : Ineq.Entry0809) (h810 : Ineq.Entry0810) (h811 : Ineq.Entry0811) (hc2 : Ineq.Corner2)
    (x1 x2 x3 x4 x5 x6 : ℝ) (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504)
    (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 4 ≤ x4 ∧ x4 ≤ 6.3504) (b5 : 4 ≤ x5 ∧ x5 ≤ 6.3504)
    (b6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) :
    0 ≤ Ineq.rhazimatn_x x1 x2 x3 x4 x5 x6 + Ineq.rhazim2atn_x x1 x2 x3 x4 x5 x6 +
      Ineq.rhazim3atn_x x1 x2 x3 x4 x5 x6 - (π + Ineq.const1 * π) :=
  triLoc_step6 h019 h084 h100 h809 h810 h811 hc2 b1 b2 b3 b4 b5 b6

/-- **Theorem `main-local` (1) for triangles.** -/
theorem main_local_tri (h019 : Ineq.Entry0019) (h084 : Ineq.Entry0084) (h100 : Ineq.Entry0100)
    (h809 : Ineq.Entry0809) (h810 : Ineq.Entry0810) (h811 : Ineq.Entry0811) (hc2 : Ineq.Corner2) :
    ∀ x : ℕ → R3, LFan x 3 → EdgesStd x → 0 ≤ tauP x 3 := by
  intro x hL hE
  rw [hL.conv.tri_tau_eq 0]
  have hx3 : x 3 = x 0 := hL.conv.per 0
  have n1 := norm_sq_box (hL.norm_ge 1) (hL.norm_le 1)
  have n2 := norm_sq_box (hL.norm_ge 2) (hL.norm_le 2)
  have n0 := norm_sq_box (hL.norm_ge 0) (hL.norm_le 0)
  have e4 := sq_box (hL.sep 2 0 (by norm_num) (by norm_num) (by norm_num))
    (by have h : dist (x 2) (x 3) ≤ 2 * h0 := hE 2; rwa [hx3] at h)
  have e5 := sq_box (hL.sep 1 0 (by norm_num) (by norm_num) (by norm_num))
    (by rw [dist_comm]; exact hE 0)
  have e6 := sq_box (hL.sep 1 2 (by norm_num) (by norm_num) (by norm_num)) (hE 1)
  exact tauTri_nonneg_box h019 h084 h100 h809 h810 h811 hc2 (sx (x 1) (x 2) (x 0)) n1 n2 n0 e4 e5 e6

end Kepler

#print axioms Kepler.tau_tri_nonneg
#print axioms Kepler.main_local_tri
