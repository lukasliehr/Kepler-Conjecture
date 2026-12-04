import Kepler.Analytic.Cells.GenGLF

/-!
# Support for (Q7): `g ≥ γ₄/w - 0.005 m`

For a 4-cell with `y₂ < 2h₋` and the pattern `i_j = [y_j ≥ 2h₋]` (`j = 3, …, 6`) of the entry
`ZTGIJCF4 i₃ i₄ i₅ i₆ 1821661595`: `w = 1 + Σ i_j ≥ k` (every critical edge other than the spine is long), and
`m = 1` exactly for the pattern `0 1 0 0` of the `β`-cells. Then `g = γ₄/k + β ≥ γ₄/w - 0.005 m` (`g4_ge_zt`),
using `γ₄ > 0` for non-quarters (`gamma4_pos_of_nonquarter`).
-/

namespace Kepler

open scoped Real

namespace Cells

/-- `[b]` as a real number. -/
def bI (b : Bool) : ℝ := cond b 1 0

/-- `m = 1` for the pattern `0 1 0 0` (the `β`-cells), `0` otherwise. -/
def mI (c3 c4 c5 c6 : Bool) : ℝ := cond (!c3 && c4 && !c5 && !c6) 1 0

theorem crit_le_bI {y : ℝ} {c : Bool} (h : cond c (2 * hm ≤ y) (y < 2 * hm)) :
    (if CritY y then (1 : ℝ) else 0) ≤ bI c := by
  cases c
  · simp only [cond_false] at h
    rw [if_neg (not_critY_of_lt h)]
    simp [bI]
  · simp only [bI, cond_true]
    split_ifs <;> norm_num

theorem bI_nonneg (c : Bool) : 0 ≤ bI c := by cases c <;> simp [bI]

theorem g4_ge_zt (hG : EntriesGLF) {y1 y2 y3 y4 y5 y6 : ℝ} (hc : Cell4 y1 y2 y3 y4 y5 y6) (q2 : y2 < 2 * hm)
    (c3 c4 c5 c6 : Bool) (h3 : cond c3 (2 * hm ≤ y3) (y3 < 2 * hm)) (h4 : cond c4 (2 * hm ≤ y4) (y4 < 2 * hm))
    (h5 : cond c5 (2 * hm ≤ y5) (y5 < 2 * hm)) (h6 : cond c6 (2 * hm ≤ y6) (y6 < 2 * hm)) :
    gamma4 y1 y2 y3 y4 y5 y6 / (1 + bI c3 + bI c4 + bI c5 + bI c6) - 0.005 * mI c3 c4 c5 c6 ≤
      g4 y1 y2 y3 y4 y5 y6 := by
  set w := 1 + bI c3 + bI c4 + bI c5 + bI c6 with hw
  set k := kcount y1 y2 y3 y4 y5 y6 with hk
  have hkw : k ≤ w := by
    rw [hk, hw]
    unfold kcount
    rw [if_pos hc.crit, if_neg (not_critY_of_lt q2)]
    linarith [crit_le_bI h3, crit_le_bI h4, crit_le_bI h5, crit_le_bI h6]
  have hk1 : 1 ≤ k := by
    rw [hk]
    unfold kcount
    rw [if_pos hc.crit]
    have : ∀ p : Prop, ∀ _ : Decidable p, (0 : ℝ) ≤ if p then 1 else 0 := fun p _ => by
      split_ifs <;> norm_num
    linarith [this (CritY y2) inferInstance, this (CritY y3) inferInstance, this (CritY y4) inferInstance,
      this (CritY y5) inferInstance, this (CritY y6) inferInstance]
  -- `γ₄ / w ≤ γ₄ / k`
  have hdiv : gamma4 y1 y2 y3 y4 y5 y6 / w ≤ gamma4 y1 y2 y3 y4 y5 y6 / k := by
    by_cases hq : Quarter y2 y3 y4 y5 y6
    · obtain ⟨-, a3, a4, a5, a6⟩ := hq
      have e3 : c3 = false := by
        cases c3
        · rfl
        · simp only [cond_true] at h3
          linarith
      have e4 : c4 = false := by
        cases c4
        · rfl
        · simp only [cond_true] at h4
          linarith
      have e5 : c5 = false := by
        cases c5
        · rfl
        · simp only [cond_true] at h5
          linarith
      have e6 : c6 = false := by
        cases c6
        · rfl
        · simp only [cond_true] at h6
          linarith
      have hw1 : w = 1 := by rw [hw, e3, e4, e5, e6]; simp [bI]
      have hk1' : k = 1 := le_antisymm (hw1 ▸ hkw) hk1
      rw [hw1, hk1']
    · have hpos := gamma4_pos_of_nonquarter hG hc hq
      exact div_le_div_of_nonneg_left hpos.le (by linarith) hkw
  -- `β ≥ -0.005 m`
  have hβ : -(0.005 * mI c3 c4 c5 c6) ≤ betaY y1 y2 y3 y4 y5 y6 := by
    by_cases hb : CritY y4 ∧ y2 < 2 * hm ∧ y3 < 2 * hm ∧ y5 < 2 * hm ∧ y6 < 2 * hm
    · obtain ⟨b4, -, b3, b5, b6⟩ := hb
      have e3 : c3 = false := by
        cases c3
        · rfl
        · simp only [cond_true] at h3
          linarith
      have e5 : c5 = false := by
        cases c5
        · rfl
        · simp only [cond_true] at h5
          linarith
      have e6 : c6 = false := by
        cases c6
        · rfl
        · simp only [cond_true] at h6
          linarith
      have e4 : c4 = true := by
        cases c4
        · simp only [cond_false] at h4
          linarith [b4.1]
        · rfl
      have hm1 : mI c3 c4 c5 c6 = 1 := by rw [e3, e4, e5, e6]; rfl
      rw [hm1]
      unfold betaY
      rw [if_pos ⟨b4, q2, b3, b5, b6⟩]
      have bb1 := CellSystem.bump_nonneg (h := y1 / 2) (by linarith [hc.crit.1]) (by linarith [hc.crit.2])
      have bb2 := CellSystem.bump_le (y4 / 2)
      linarith
    · have : betaY y1 y2 y3 y4 y5 y6 = 0 := by
        unfold betaY
        rw [if_neg hb]
      rw [this]
      have : 0 ≤ mI c3 c4 c5 c6 := by
        unfold mI
        cases (!c3 && c4 && !c5 && !c6) <;> norm_num
      linarith
  unfold g4
  rw [← hk]
  linarith

end Cells

end Kepler
