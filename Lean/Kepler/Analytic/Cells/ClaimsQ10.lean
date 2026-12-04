import Kepler.Analytic.Cells.ClaimsQ9

/-!
# (Q4) for 23-cells and (Q10) from the entries

* (Q4), 23-cells: `GCKBQEA` (247), `α > 0.606` on `I₀ × [2, √8]⁵`, applied to the simplex `y` of Lemma `23cell` if
  `y₄ ≤ √8` and to `y'` (with `y₄ = √8` and a smaller dihedral angle) otherwise; for `α ≥ π` there is nothing to
  prove.
* (Q10): `TEWNSCJ` (632, 633) if both leaves are small of type `η⁻`, `PEMKWKU` (568, 569) if the other leaf has type
  `η⁺`; `g ≥ F(y) ≥ F(y')` and `a₅ + b₅ α(y') ≥ a₅ + b₅ α` (`b₅ < 0`). The entries write `γ₃` as `gamma3atn_x`
  with the weight `1` (`y₁ ≤ 2.52`) or `0` (`y₁ ≥ 2.52`) on the spine (`gamma3atn_eq1`, `gamma3atn_eq0`).
  This uses (Q8) (`g₃ ≥ 0.008 d` at the leaf of type `η⁺`) and (Q12).
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-! ## `gamma3atn_x` -/

theorem gamma3atn_eq1 {y1 a b : ℝ} (n1 : 0 ≤ y1) (na : 0 ≤ a) (nb : 0 ≤ b) (h1 : y1 ≤ 2 * 1.26)
    (ha : a ≤ 2 * 1.26) (hb : b ≤ 2 * 1.26) : gamma3atn_x 1 (y1 ^ 2) (a ^ 2) (b ^ 2) = gamma3 y1 a b := by
  unfold gamma3atn_x gamma3
  simp only [dih2atn_x, dih3atn_x, dih4atn_x, dih5atn_x, dih6atn_x, Real.sqrt_sq n1, Real.sqrt_sq na,
    Real.sqrt_sq nb]
  rw [Lfun_of_le (by unfold h0; linarith), Lfun_of_le (by unfold h0; linarith),
    Lfun_of_le (by unfold h0; linarith)]
  unfold lfun h0
  ring

theorem gamma3atn_eq0 {y1 a b : ℝ} (na : 0 ≤ a) (nb : 0 ≤ b) (h1 : 2 * 1.26 ≤ y1)
    (ha : a ≤ 2 * 1.26) (hb : b ≤ 2 * 1.26) : gamma3atn_x 0 (y1 ^ 2) (a ^ 2) (b ^ 2) = gamma3 y1 a b := by
  unfold gamma3atn_x gamma3
  simp only [dih2atn_x, dih3atn_x, dih4atn_x, dih5atn_x, dih6atn_x, Real.sqrt_sq na, Real.sqrt_sq nb]
  rw [Lfun_of_ge (by unfold h0; linarith), Lfun_of_le (by unfold h0; linarith),
    Lfun_of_le (by unfold h0; linarith)]
  unfold lfun h0
  ring

/-- The dihedral angle of the 3-cell at the end leaf, as the entries write it. -/
theorem dl_swap (y1 a b : ℝ) : dihatn_x (y1 ^ 2) 2 (a ^ 2) 2 (b ^ 2) 2 = dl y1 a b := by
  unfold dl
  exact (dihatn_swapA _ _ _ _ _ _).symm

theorem leaf_nonneg {y1 a b : ℝ} (h : Leaf y1 a b) : 0 ≤ y1 ∧ 0 ≤ a ∧ 0 ≤ b := by
  have := hm_bounds
  exact ⟨by linarith [h.1.1], by linarith [h.2.1], by linarith [h.2.2.2.1]⟩

theorem leaf_eta_sq {y1 a b : ℝ} (h : Leaf y1 a b) : eta_x (y1 ^ 2) (a ^ 2) (b ^ 2) ^ 2 < 2 := by
  have he := h.2.2.2.2.2
  unfold eta at he
  have h0 : 0 ≤ eta_x (y1 ^ 2) (a ^ 2) (b ^ 2) := Real.sqrt_nonneg _
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg (2 : ℝ)
  nlinarith

theorem eta_sq_lt' {e : ℝ} (h0 : 0 ≤ e) (h : e ≤ 1.34) : e ^ 2 ≤ 1.34 * 1.34 := by nlinarith

/-- The simplex of Lemma `23cell` with `y₄ ≤ √8`: `y` itself, or `y'`. -/
theorem wedge23_simplex {y1 a b a' b' c α : ℝ} (hw : Wedge23 y1 a b a' b' c α) (hα : α < π) :
    ∃ c' : ℝ, 2 ≤ c' ∧ c' ≤ Ineq.sqrt8 ∧ 2 ≤ rad2 y1 a a' c' b' b ∧ dih1 y1 a a' c' b' b ≤ α := by
  obtain ⟨-, -, -, h23⟩ := hw
  obtain ⟨hc2, -, hdih, hR, hy', -⟩ := h23 hα
  by_cases hc : c ≤ Ineq.sqrt8
  · exact ⟨c, hc2, hc, hR, hdih.le⟩
  · push Not at hc
    obtain ⟨-, hR', hd'⟩ := hy' hc
    exact ⟨Ineq.sqrt8, by linarith [sqrt8_bounds.1], le_rfl, hR', hd'.le⟩

/-- **(Q4) for 23-cells** from `GCKBQEA`. -/
theorem claimQ4b_of (h247 : Entry0247) : ClaimQ4b := by
  intro y1 a b a' b' c α hw
  by_cases hα : α < π
  · obtain ⟨c', hc1, hc2, -, hdih⟩ := wedge23_simplex hw hα
    obtain ⟨hl, hl', -, -⟩ := hw
    obtain ⟨n1, na, nb⟩ := leaf_nonneg hl
    obtain ⟨-, na', nb'⟩ := leaf_nonneg hl'
    have nc : 0 ≤ c' := by linarith
    have H := h247 (y1 ^ 2) (a ^ 2) (a' ^ 2) (c' ^ 2) (b' ^ 2) (b ^ 2) ⟨bx_lohm hl.1.1, bx_hihp n1 hl.1.2⟩
      ⟨bx_lo4 hl.2.1, bx_hi8 na hl.2.2.1⟩ ⟨bx_lo4 hl'.2.1, bx_hi8 na' hl'.2.2.1⟩ ⟨bx_lo4 hc1, bx_hi8' nc hc2⟩
      ⟨bx_lo4 hl'.2.2.2.1, bx_hi8 nb' hl'.2.2.2.2.1⟩ ⟨bx_lo4 hl.2.2.2.1, bx_hi8 nb hl.2.2.2.2.1⟩
    simp only [unit6] at H
    unfold dih1 at hdih
    linarith
  · push Not at hα
    linarith [Real.pi_gt_three]

/-! ## (Q10) -/

theorem g3_eq_gamma3 {y1 a b : ℝ} (hl : Leaf y1 a b) (hs : Small a b) : g3 y1 a b = gamma3 y1 a b :=
  g3_small hl.1 hs.1 hs.2

/-- `γ₃` of a small leaf in the form of the entries, `y₁` below or above `2.52`. -/
theorem gamma3atn_small {y1 a b : ℝ} (hl : Leaf y1 a b) (hs : Small a b) :
    (y1 ≤ 2 * 1.26 → gamma3atn_x 1 (y1 ^ 2) (a ^ 2) (b ^ 2) = gamma3 y1 a b) ∧
      (2 * 1.26 ≤ y1 → gamma3atn_x 0 (y1 ^ 2) (a ^ 2) (b ^ 2) = gamma3 y1 a b) := by
  obtain ⟨n1, na, nb⟩ := leaf_nonneg hl
  exact ⟨fun h => gamma3atn_eq1 n1 na nb h (lt252_of_lthm hs.1) (lt252_of_lthm hs.2),
    fun h => gamma3atn_eq0 na nb h (lt252_of_lthm hs.1) (lt252_of_lthm hs.2)⟩

/-- (Q10) when the end leaf `(y₁, a', b')` is small of type `η⁻`. -/
theorem q10_main (h632 : Entry0632) (h633 : Entry0633) (h568 : Entry0568) (h569 : Entry0569) (hQ12 : ClaimQ12)
    (hQ8 : ClaimQ8) {y1 a b a' b' c α : ℝ} (hw : Wedge23 y1 a b a' b' c α) (hα : α ≤ 1.074)
    (hs' : Small a' b') (he' : ¬ EtaP y1 a' b') : a5 + b5 * α < g23 y1 a b a' b' α := by
  have hαπ : α < π := by linarith [Real.pi_gt_three]
  obtain ⟨c', hc1, hc2, hR', hdih⟩ := wedge23_simplex hw hαπ
  obtain ⟨hl, hl', hd, -⟩ := hw
  obtain ⟨n1, na, nb⟩ := leaf_nonneg hl
  obtain ⟨-, na', nb'⟩ := leaf_nonneg hl'
  have nc : 0 ≤ c' := by linarith
  have ht : 0.008 < tfun y1 := tfun_gt (critY_bounds hl.1).1 hl.1.2
  have hd1 := dl_nonneg y1 a b
  have hd2 := dl_nonneg y1 a' b'
  have hrest : 0.008 * (α - dl y1 a b - dl y1 a' b') ≤ (α - dl y1 a b - dl y1 a' b') * tfun y1 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ht.le (by linarith)
  have hg3' := g3_eq_gamma3 hl' hs'
  obtain ⟨w1', w0'⟩ := gamma3atn_small hl' hs'
  have hdl' := dl_swap y1 a' b'
  have heps : eps = 0.0057 := rfl
  have hR'' := hR'
  unfold rad2 at hR''
  unfold dih1 at hdih
  unfold EtaP eta at he'
  push Not at he'
  have hen' : 0 ≤ eta_x (y1 ^ 2) (a' ^ 2) (b' ^ 2) := Real.sqrt_nonneg _
  have hη' := eta_sq_lt' hen' he'
  rw [show a5 = 0.0560305 from rfl, show b5 = -0.0445813 from rfl]
  unfold g23
  rw [hg3']
  have b1L : y1 ≤ 2 * 1.26 → (2 : ℝ) * hminus * 2 * hminus ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ 2 * 1.26 * 2 * 1.26 :=
    fun h => ⟨bx_lohm hl.1.1, bx_hi252 n1 h⟩
  have b1H : 2 * 1.26 ≤ y1 → (2 : ℝ) * 1.26 * 2 * 1.26 ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ 2 * 1.3254 * 2 * 1.3254 :=
    fun h => ⟨bx_lo252 h, bx_hihp n1 hl.1.2⟩
  have b3 : (4 : ℝ) ≤ a' ^ 2 ∧ a' ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hl'.2.1, bx_hihm na' hs'.1⟩
  have b4 : (4 : ℝ) ≤ c' ^ 2 ∧ c' ^ 2 ≤ 8 := ⟨bx_lo4 hc1, bx_hi8' nc hc2⟩
  have b5 : (4 : ℝ) ≤ b' ^ 2 ∧ b' ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hl'.2.2.2.1, bx_hihm nb' hs'.2⟩
  by_cases he : EtaP y1 a b
  · -- `PEMKWKU`: `F' = γ₃(ℓ') + 0.008 (α - d(ℓ')) > a₅ + b₅ α`
    have g3l : 0.008 * dl y1 a b ≤ g3 y1 a b := hQ8 _ _ _ hl
    unfold EtaP eta at he
    have hen : 0 ≤ eta_x (y1 ^ 2) (a ^ 2) (b ^ 2) := Real.sqrt_nonneg _
    have hη := eta_sq_ge he.le
    have hη2 := leaf_eta_sq hl
    have b2 : (4 : ℝ) ≤ a ^ 2 ∧ a ^ 2 ≤ 8 := ⟨bx_lo4 hl.2.1, bx_hi8 na hl.2.2.1⟩
    have b6 : (4 : ℝ) ≤ b ^ 2 ∧ b ^ 2 ≤ 8 := ⟨bx_lo4 hl.2.2.2.1, bx_hi8 nb hl.2.2.2.2.1⟩
    rcases le_total y1 (2 * 1.26) with L1 | H1
    · rcases h568 _ _ _ _ _ _ (b1L L1) b2 b3 b4 b5 b6 with H | H | H | H | H | H
      · simp only [unit6] at H
        rw [w1' L1, hdl'] at H
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        linarith
    · rcases h569 _ _ _ _ _ _ (b1H H1) b2 b3 b4 b5 b6 with H | H | H | H | H | H
      · simp only [unit6] at H
        rw [w0' H1, hdl'] at H
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        linarith
  · -- both leaves small of type `η⁻`: `TEWNSCJ`
    have hs : Small a b := by
      by_contra h
      exact he (hQ12 _ _ _ hl h)
    have hg3 := g3_eq_gamma3 hl hs
    obtain ⟨w1, w0⟩ := gamma3atn_small hl hs
    rw [hg3]
    unfold EtaP eta at he
    push Not at he
    have hen : 0 ≤ eta_x (y1 ^ 2) (a ^ 2) (b ^ 2) := Real.sqrt_nonneg _
    have hη := eta_sq_lt' hen he
    have b2 : (4 : ℝ) ≤ a ^ 2 ∧ a ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hl.2.1, bx_hihm na hs.1⟩
    have b6 : (4 : ℝ) ≤ b ^ 2 ∧ b ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hl.2.2.2.1, bx_hihm nb hs.2⟩
    rcases le_total y1 (2 * 1.26) with L1 | H1
    · rcases h632 _ _ _ _ _ _ (b1L L1) b2 b3 b4 b5 b6 with H | H | H | H
      · simp only [unit6] at H
        rw [w1 L1, w1' L1, hdl'] at H
        unfold dl at *
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        linarith
    · rcases h633 _ _ _ _ _ _ (b1H H1) b2 b3 b4 b5 b6 with H | H | H | H
      · simp only [unit6] at H
        rw [w0 H1, w0' H1, hdl'] at H
        unfold dl at *
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        linarith

theorem wedge23_swap {y1 a b a' b' c α : ℝ} (hw : Wedge23 y1 a b a' b' c α) : Wedge23 y1 a' b' a b c α := by
  obtain ⟨hl, hl', hd, h23⟩ := hw
  refine ⟨hl', hl, by linarith, fun hα => ?_⟩
  obtain ⟨hc2, hΔ, hdih, hR, hy', htri⟩ := h23 hα
  refine ⟨hc2, by rw [← delta_swap23]; exact hΔ, by rw [← dih1_swap23]; exact hdih,
    by rw [← rad2_swap23]; exact hR, fun hc => ?_, by linarith⟩
  obtain ⟨hΔ', hR', hd'⟩ := hy' hc
  exact ⟨by rw [← delta_swap23]; exact hΔ', by rw [← rad2_swap23]; exact hR', by rw [← dih1_swap23]; exact hd'⟩

theorem g23_swap (y1 a b a' b' α : ℝ) : g23 y1 a' b' a b α = g23 y1 a b a' b' α := by
  unfold g23
  ring

/-- **(Q10)** from `TEWNSCJ`, `PEMKWKU`, (Q8) and (Q12). -/
theorem claimQ10_of (h632 : Entry0632) (h633 : Entry0633) (h568 : Entry0568) (h569 : Entry0569)
    (hQ12 : ClaimQ12) (hQ8 : ClaimQ8) : ClaimQ10 := by
  intro y1 a b a' b' c α hw hα hs
  rcases hs with ⟨hs, he⟩ | ⟨hs', he'⟩
  · rw [← g23_swap]
    exact q10_main h632 h633 h568 h569 hQ12 hQ8 (wedge23_swap hw) hα hs he
  · exact q10_main h632 h633 h568 h569 hQ12 hQ8 hw hα hs' he'

end Cells

end Kepler
