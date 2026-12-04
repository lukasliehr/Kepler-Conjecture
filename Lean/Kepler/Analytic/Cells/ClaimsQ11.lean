import Kepler.Analytic.Cells.ClaimsQ10

/-!
# (Q11) from the entries

A 23-cell with two small leaves of type `η⁻` and `1.946 ≤ α ≤ 2.089` has `g ≥ F(y) > 3ε`, with
`F(y) = γ₃(ℓ) + γ₃(ℓ') + 0.008 (α(y) - d(ℓ) - d(ℓ'))` and `y` the simplex of Lemma `23cell`:
* `TXQTPVC` (642, 643) for `y₄ ≤ √8`;
* `IXPOTPA` (332, 333) for `√8 ≤ y₄ ≤ 4h₋` (`y₄ ≤ y₅ + y₆ < 4h₋`), where the condition on `α` is written through
  Lemma `CM` (3): for `α ∈ [1.946, 2.089]` one has `Δ₄ < 0` and `3.07 ≤ 4 x₁ Δ / Δ₄² ≤ 6.45` (`dih_window`, from
  `arctan 0.3938 < 0.3752` and `arctan 0.5707 > 0.5183`).
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

theorem arctan_lo : Real.arctan 0.3938 < 0.3752 := by
  have h := Kepler.Nonlinear.arctan_sub_atanPoly_le 4 (show (0 : ℝ) ≤ 0.3938 by norm_num)
  have hp : Kepler.Nonlinear.atanPoly 4 0.3938 =
      0.3938 - 0.3938 ^ 3 / 3 + 0.3938 ^ 5 / 5 - 0.3938 ^ 7 / 7 + 0.3938 ^ 9 / 9 := by
    simp [Kepler.Nonlinear.atanPoly, Finset.sum_range_succ]
    ring
  rw [hp] at h
  obtain ⟨-, hu⟩ := abs_le.mp h
  norm_num at hu
  linarith

theorem arctan_hi : 0.5183 < Real.arctan 0.5707 := by
  have h := Kepler.Nonlinear.arctan_sub_atanPoly_le 4 (show (0 : ℝ) ≤ 0.5707 by norm_num)
  have hp : Kepler.Nonlinear.atanPoly 4 0.5707 =
      0.5707 - 0.5707 ^ 3 / 3 + 0.5707 ^ 5 / 5 - 0.5707 ^ 7 / 7 + 0.5707 ^ 9 / 9 := by
    simp [Kepler.Nonlinear.atanPoly, Finset.sum_range_succ]
    ring
  rw [hp] at h
  obtain ⟨hl, -⟩ := abs_le.mp h
  norm_num at hl
  linarith

/-- **Lemma `CM` (3) for the window of (Q11)**: if `Δ > 0`, `x₁ > 0` and `1.946 ≤ dih ≤ 2.089`, then `Δ₄ < 0` and
`3.07 Δ₄² ≤ 4 x₁ Δ ≤ 6.45 Δ₄²`. -/
theorem dih_window {x1 x2 x3 x4 x5 x6 : ℝ} (hx1 : 0 < x1) (hΔ : 0 < delta_x x1 x2 x3 x4 x5 x6)
    (h1 : 1.946 ≤ dihatn_x x1 x2 x3 x4 x5 x6) (h2 : dihatn_x x1 x2 x3 x4 x5 x6 ≤ 2.089) :
    delta_x4 x1 x2 x3 x4 x5 x6 < 0 ∧
      3.07 * delta_x4 x1 x2 x3 x4 x5 x6 ^ 2 ≤ 4 * (x1 * delta_x x1 x2 x3 x4 x5 x6) ∧
      4 * (x1 * delta_x x1 x2 x3 x4 x5 x6) ≤ 6.45 * delta_x4 x1 x2 x3 x4 x5 x6 ^ 2 := by
  set D := delta_x x1 x2 x3 x4 x5 x6
  set D4 := delta_x4 x1 x2 x3 x4 x5 x6
  set s := Real.sqrt (4 * x1 * D) with hs
  have hpos : 0 < 4 * x1 * D := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.mpr hpos
  have hs2 : s ^ 2 = 4 * x1 * D := Real.sq_sqrt hpos.le
  set t := -D4 / s with ht
  have hdih : dihatn_x x1 x2 x3 x4 x5 x6 = π / 2 + Real.arctan t := rfl
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  -- `t > 0.3938`
  have hlo : 0.3938 < t := by
    by_contra h
    push Not at h
    have := Real.arctan_le_arctan_iff.mpr h
    linarith [arctan_lo]
  -- `t < 0.5707`
  have hhi : t < 0.5707 := by
    by_contra h
    push Not at h
    have := Real.arctan_le_arctan_iff.mpr h
    linarith [arctan_hi]
  have hD4 : D4 = -(t * s) := by
    rw [ht]
    field_simp
  have hD4sq : D4 ^ 2 = t ^ 2 * (4 * x1 * D) := by
    rw [hD4, ← hs2]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hD4]
    have : 0 < t * s := mul_pos (by linarith) hs0
    linarith
  · rw [hD4sq]
    have : t ^ 2 ≤ 0.5707 ^ 2 := by nlinarith
    nlinarith
  · rw [hD4sq]
    have : 0.3938 ^ 2 ≤ t ^ 2 := by nlinarith
    nlinarith

theorem bx_lo8 {y : ℝ} (h0 : 0 ≤ y) (h : Ineq.sqrt8 < y) : (8 : ℝ) ≤ y ^ 2 := by
  have := sqrt8_sq
  have := sqrt8_pos
  nlinarith

theorem bx_hi4hm {y : ℝ} (h0 : 0 ≤ y) (h : y < 4 * hm) : y ^ 2 ≤ (4 : ℝ) * hminus * 4 * hminus := by
  have := hm_bounds
  nlinarith

/-- **(Q11)** from `TXQTPVC` and `IXPOTPA`. -/
theorem claimQ11_of (h642 : Entry0642) (h643 : Entry0643) (h332 : Entry0332) (h333 : Entry0333) : ClaimQ11 := by
  intro y1 a b a' b' c α hw hs he hs' he' hα1 hα2
  have hαπ : α < π := by linarith [Real.pi_gt_three]
  obtain ⟨hl, hl', hd, h23⟩ := hw
  obtain ⟨hc2, hΔ, hdih, hR, -, htri⟩ := h23 hαπ
  obtain ⟨n1, na, nb⟩ := leaf_nonneg hl
  obtain ⟨-, na', nb'⟩ := leaf_nonneg hl'
  have nc : 0 ≤ c := by linarith
  have ht : 0.008 < tfun y1 := tfun_gt (critY_bounds hl.1).1 hl.1.2
  have hd1 := dl_nonneg y1 a b
  have hd2 := dl_nonneg y1 a' b'
  have hrest : 0.008 * (α - dl y1 a b - dl y1 a' b') ≤ (α - dl y1 a b - dl y1 a' b') * tfun y1 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ht.le (by linarith)
  rw [show eps = 0.0057 from rfl]
  unfold g23
  rw [g3_eq_gamma3 hl hs, g3_eq_gamma3 hl' hs']
  obtain ⟨w1, w0⟩ := gamma3atn_small hl hs
  obtain ⟨w1', w0'⟩ := gamma3atn_small hl' hs'
  have hdl' := dl_swap y1 a' b'
  have hR' := hR
  unfold rad2 at hR'
  unfold dih1 at hdih
  unfold EtaP eta at he he'
  push Not at he he'
  have hη := eta_sq_lt' (e := eta_x (y1 ^ 2) (a ^ 2) (b ^ 2)) (Real.sqrt_nonneg _) he
  have hη' := eta_sq_lt' (e := eta_x (y1 ^ 2) (a' ^ 2) (b' ^ 2)) (Real.sqrt_nonneg _) he'
  have b2 : (4 : ℝ) ≤ a ^ 2 ∧ a ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hl.2.1, bx_hihm na hs.1⟩
  have b3 : (4 : ℝ) ≤ a' ^ 2 ∧ a' ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hl'.2.1, bx_hihm na' hs'.1⟩
  have b5 : (4 : ℝ) ≤ b' ^ 2 ∧ b' ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hl'.2.2.2.1, bx_hihm nb' hs'.2⟩
  have b6 : (4 : ℝ) ≤ b ^ 2 ∧ b ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hl.2.2.2.1, bx_hihm nb hs.2⟩
  have b1L : y1 ≤ 2 * 1.26 → (2 : ℝ) * hminus * 2 * hminus ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ 2 * 1.26 * 2 * 1.26 :=
    fun h => ⟨bx_lohm hl.1.1, bx_hi252 n1 h⟩
  have b1H : 2 * 1.26 ≤ y1 → (2 : ℝ) * 1.26 * 2 * 1.26 ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ 2 * 1.3254 * 2 * 1.3254 :=
    fun h => ⟨bx_lo252 h, bx_hihp n1 hl.1.2⟩
  by_cases hc : c ≤ Ineq.sqrt8
  · -- `TXQTPVC`
    have b4 : (4 : ℝ) ≤ c ^ 2 ∧ c ^ 2 ≤ 8 := ⟨bx_lo4 hc2, bx_hi8' nc hc⟩
    rcases le_total y1 (2 * 1.26) with L1 | H1
    · rcases h642 _ _ _ _ _ _ (b1L L1) b2 b3 b4 b5 b6 with H | H | H | H | H | H
      · simp only [unit6] at H
        rw [w1 L1, w1' L1, hdl'] at H
        unfold dl at *
        linarith
      all_goals simp only [unit6] at H; linarith
    · rcases h643 _ _ _ _ _ _ (b1H H1) b2 b3 b4 b5 b6 with H | H | H | H | H | H
      · simp only [unit6] at H
        rw [w0 H1, w0' H1, hdl'] at H
        unfold dl at *
        linarith
      all_goals simp only [unit6] at H; linarith
  · -- `IXPOTPA`
    push Not at hc
    have hc4 : c < 4 * hm := by linarith [hs.2, hs'.2]
    have b4 : (8 : ℝ) ≤ c ^ 2 ∧ c ^ 2 ≤ 4 * hminus * 4 * hminus := ⟨bx_lo8 nc hc, bx_hi4hm nc hc4⟩
    have hx1 : 0 < y1 ^ 2 := pow_pos (by have := hl.1.1; have := hm_bounds; linarith) 2
    have hΔ' := hΔ
    unfold delta at hΔ'
    obtain ⟨hw4, hw1, hw2⟩ := dih_window hx1 hΔ' (by rw [hdih]; exact hα1) (by rw [hdih]; exact hα2)
    rcases le_total y1 (2 * 1.26) with L1 | H1
    · rcases h332 _ _ _ _ _ _ (b1L L1) b2 b3 b4 b5 b6 with H | H | H | H | H | H | H
      · linarith
      · linarith
      · simp only [x1_delta_x, delta4_squared_x] at H
        linarith
      · simp only [x1_delta_x, delta4_squared_x] at H
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        rw [w1 L1, w1' L1, hdl'] at H
        unfold dl at *
        linarith
    · rcases h333 _ _ _ _ _ _ (b1H H1) b2 b3 b4 b5 b6 with H | H | H | H | H | H | H
      · linarith
      · linarith
      · simp only [x1_delta_x, delta4_squared_x] at H
        linarith
      · simp only [x1_delta_x, delta4_squared_x] at H
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        rw [w0 H1, w0' H1, hdl'] at H
        unfold dl at *
        linarith

end Cells

end Kepler
