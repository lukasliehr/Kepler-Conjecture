import Kepler.Analytic.Cells.GenSupport

/-!
# Claims of Computation `cluster` from the entries of (C1) (Section 5.7)

* (Q1) from `BIXPCGW 9455898160` (entries 235, 236);
* (Q2) from `QITNPEA 5653753305` (586, 587), `6206775865` (590, 591), `3848804089` (583, 584);
* (Q3) from `FHBVYXZv2 a` (244, 245), with the symmetry `v₂ ↔ v₃` for the other leaf;
* (Q4) for 4-cells from `BIXPCGW 6652007036 a2` (231);
* (Q12) from `JSPEVYT` (335).

A quarter has `k = 1`, `β = 0`, so `g = γ₄` (`g4_quarter`); the entries are stated on the boxes
`[2h₋, 2.52] × [2, 2h₋]⁵` and `[2.52, 2h₊] × [2, 2h₋]⁵` (split at `2 h₀`, where `L(y₁/2)` becomes `0`).
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-- The data of a quarter, for the boxes of the entries. -/
structure QuarterBox (y1 y2 y3 y4 y5 y6 : ℝ) : Prop where
  n1 : 0 ≤ y1
  n2 : 0 ≤ y2
  n3 : 0 ≤ y3
  n4 : 0 ≤ y4
  n5 : 0 ≤ y5
  n6 : 0 ≤ y6
  c1 : 2 * hm ≤ y1
  c2 : y1 ≤ 2 * hp
  a2 : 2 ≤ y2
  a3 : 2 ≤ y3
  a4 : 2 ≤ y4
  a5 : 2 ≤ y5
  a6 : 2 ≤ y6
  q2 : y2 < 2 * hm
  q3 : y3 < 2 * hm
  q4 : y4 < 2 * hm
  q5 : y5 < 2 * hm
  q6 : y6 < 2 * hm

theorem quarterBox {y1 y2 y3 y4 y5 y6 : ℝ} (hc : Cell4 y1 y2 y3 y4 y5 y6) (hq : Quarter y2 y3 y4 y5 y6) :
    QuarterBox y1 y2 y3 y4 y5 y6 := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cell4_nonneg hc
  obtain ⟨⟨c1, c2⟩, a2, -, a3, -, a4, -, a5, -, a6, -, -, -, -, -⟩ := hc
  obtain ⟨q2, q3, q4, q5, q6⟩ := hq
  exact ⟨n1, n2, n3, n4, n5, n6, c1, c2, a2, a3, a4, a5, a6, q2, q3, q4, q5, q6⟩

theorem QuarterBox.low {y1 y2 y3 y4 y5 y6 : ℝ} (h : QuarterBox y1 y2 y3 y4 y5 y6) :
    cf y2 = gchi y2 ∧ cf y3 = gchi y3 ∧ cf y4 = gchi y4 ∧ cf y5 = gchi y5 ∧ cf y6 = gchi y6 := by
  have := hm_bounds
  exact ⟨cf_low (by linarith [h.q2]), cf_low (by linarith [h.q3]), cf_low (by linarith [h.q4]),
    cf_low (by linarith [h.q5]), cf_low (by linarith [h.q6])⟩

/-- The sides of a quarter in the entries' form: `√(yᵢ²) = yᵢ` and the boxes. -/
theorem QuarterBox.sq {y1 y2 y3 y4 y5 y6 : ℝ} (h : QuarterBox y1 y2 y3 y4 y5 y6) :
    Real.sqrt (y1 ^ 2) = y1 ∧ Real.sqrt (y2 ^ 2) = y2 ∧ Real.sqrt (y3 ^ 2) = y3 ∧ Real.sqrt (y4 ^ 2) = y4 ∧
      Real.sqrt (y5 ^ 2) = y5 ∧ Real.sqrt (y6 ^ 2) = y6 :=
  ⟨Real.sqrt_sq h.n1, Real.sqrt_sq h.n2, Real.sqrt_sq h.n3, Real.sqrt_sq h.n4, Real.sqrt_sq h.n5,
    Real.sqrt_sq h.n6⟩

/-- A lower bound `γ₄ > c₀ + c₁ dih` from a pair of entries of the γ₄ form on the two quarter boxes. -/
theorem quarter_bound {y1 y2 y3 y4 y5 y6 : ℝ} (h : QuarterBox y1 y2 y3 y4 y5 y6) {c0 c1 : ℝ}
    (hlow : y1 ≤ 2 * 1.26 →
      vol_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * -1 +
        1 * 8 * π * const1 * Ineq.sqrt8 * -(1 / (4 * π + 20 * π * -const1)) +
        gchi y1 * dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
        gchi y2 * dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
        gchi y3 * dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
        gchi y4 * dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
        gchi y5 * dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
        gchi y6 * dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) + c0 +
        c1 * dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) < 0)
    (hhigh : 2 * 1.26 ≤ y1 →
      vol_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * -1 +
        1 * 8 * π * const1 * Ineq.sqrt8 * -(1 / (4 * π + 20 * π * -const1)) +
        dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * 4 * π * const1 * Ineq.sqrt8 *
          (1 / (4 * π + 20 * π * -const1)) * (1 / π) +
        gchi y2 * dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
        gchi y3 * dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
        gchi y4 * dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
        gchi y5 * dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
        gchi y6 * dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) + c0 +
        c1 * dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) < 0) :
    c0 + c1 * dih1 y1 y2 y3 y4 y5 y6 < gamma4 y1 y2 y3 y4 y5 y6 := by
  obtain ⟨l2, l3, l4, l5, l6⟩ := h.low
  rw [gamma4_eq]
  unfold dih1
  have h8 := e8 1
  rcases le_total y1 (2 * 1.26) with hy1 | hy1
  · have H := hlow hy1
    rw [← cf_low hy1, ← l2, ← l3, ← l4, ← l5, ← l6] at H
    linarith
  · have H := hhigh hy1
    rw [← l2, ← l3, ← l4, ← l5, ← l6, e4] at H
    rw [cf_high hy1]
    linarith

/-- The boxes of the quarter entries, for `x = y²`. -/
theorem QuarterBox.boxes {y1 y2 y3 y4 y5 y6 : ℝ} (h : QuarterBox y1 y2 y3 y4 y5 y6) :
    ((4 : ℝ) ≤ y2 ^ 2 ∧ y2 ^ 2 ≤ 2 * hminus * 2 * hminus) ∧ ((4 : ℝ) ≤ y3 ^ 2 ∧ y3 ^ 2 ≤ 2 * hminus * 2 * hminus) ∧
      ((4 : ℝ) ≤ y4 ^ 2 ∧ y4 ^ 2 ≤ 2 * hminus * 2 * hminus) ∧
      ((4 : ℝ) ≤ y5 ^ 2 ∧ y5 ^ 2 ≤ 2 * hminus * 2 * hminus) ∧
      ((4 : ℝ) ≤ y6 ^ 2 ∧ y6 ^ 2 ≤ 2 * hminus * 2 * hminus) :=
  ⟨⟨bx_lo4 h.a2, bx_hihm h.n2 h.q2⟩, ⟨bx_lo4 h.a3, bx_hihm h.n3 h.q3⟩, ⟨bx_lo4 h.a4, bx_hihm h.n4 h.q4⟩,
    ⟨bx_lo4 h.a5, bx_hihm h.n5 h.q5⟩, ⟨bx_lo4 h.a6, bx_hihm h.n6 h.q6⟩⟩

/-- **(Q1)** from `BIXPCGW 9455898160`. -/
theorem claimQ1_of (h235 : Entry0235) (h236 : Entry0236) : ClaimQ1 := by
  intro y1 y2 y3 y4 y5 y6 hc hq
  have h := quarterBox hc hq
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h.sq
  obtain ⟨b2, b3, b4, b5, b6⟩ := h.boxes
  rw [g4_quarter hc.crit hq]
  have := quarter_bound h (c0 := -0.00569) (c1 := 0) (fun hy1 => by
      have H := h235 _ _ _ _ _ _ ⟨bx_lohm h.c1, bx_hi252 h.n1 hy1⟩ b2 b3 b4 b5 b6
      simp only [unit6, s1, s2, s3, s4, s5, s6] at H
      linarith)
    (fun hy1 => by
      have H := h236 _ _ _ _ _ _ ⟨bx_lo252 hy1, bx_hihp h.n1 h.c2⟩ b2 b3 b4 b5 b6
      simp only [unit6, s2, s3, s4, s5, s6] at H
      linarith)
  linarith

/-- **(Q2)** from `QITNPEA 5653753305`, `6206775865`, `3848804089`. -/
theorem claimQ2_of (h586 : Entry0586) (h587 : Entry0587) (h590 : Entry0590) (h591 : Entry0591)
    (h583 : Entry0583) (h584 : Entry0584) : ClaimQ2 := by
  intro y1 y2 y3 y4 y5 y6 hc hq
  have h := quarterBox hc hq
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h.sq
  obtain ⟨b2, b3, b4, b5, b6⟩ := h.boxes
  rw [g4_quarter hc.crit hq]
  refine ⟨?_, ?_, ?_⟩
  · have := quarter_bound h (c0 := -0.0659) (c1 := 0.042) (fun hy1 => by
        have H := h586 _ _ _ _ _ _ ⟨bx_lohm h.c1, bx_hi252 h.n1 hy1⟩ b2 b3 b4 b5 b6
        simp only [unit6, s1, s2, s3, s4, s5, s6] at H
        linarith)
      (fun hy1 => by
        have H := h587 _ _ _ _ _ _ ⟨bx_lo252 hy1, bx_hihp h.n1 h.c2⟩ b2 b3 b4 b5 b6
        simp only [unit6, s2, s3, s4, s5, s6] at H
        linarith)
    linarith
  · have := quarter_bound h (c0 := -0.0142852) (c1 := 0.00609451) (fun hy1 => by
        have H := h590 _ _ _ _ _ _ ⟨bx_lohm h.c1, bx_hi252 h.n1 hy1⟩ b2 b3 b4 b5 b6
        simp only [unit6, s1, s2, s3, s4, s5, s6] at H
        linarith)
      (fun hy1 => by
        have H := h591 _ _ _ _ _ _ ⟨bx_lo252 hy1, bx_hihp h.n1 h.c2⟩ b2 b3 b4 b5 b6
        simp only [unit6, s2, s3, s4, s5, s6] at H
        linarith)
    linarith
  · have := quarter_bound h (c0 := 0.161517) (c1 := -0.119482) (fun hy1 => by
        have H := h583 _ _ _ _ _ _ ⟨bx_lohm h.c1, bx_hi252 h.n1 hy1⟩ b2 b3 b4 b5 b6
        simp only [unit6, s1, s2, s3, s4, s5, s6] at H
        linarith)
      (fun hy1 => by
        have H := h584 _ _ _ _ _ _ ⟨bx_lo252 hy1, bx_hihp h.n1 h.c2⟩ b2 b3 b4 b5 b6
        simp only [unit6, s2, s3, s4, s5, s6] at H
        linarith)
    linarith

theorem eta_nonneg (a b c : ℝ) : 0 ≤ eta a b c := Real.sqrt_nonneg _

/-- (Q3) for the leaf `(y₁, y₃, y₅)`. -/
theorem claimQ3_aux (h244 : Entry0244) (h245 : Entry0245) {y1 y2 y3 y4 y5 y6 : ℝ}
    (hc : Cell4 y1 y2 y3 y4 y5 y6) (hq : Quarter y2 y3 y4 y5 y6) (he : EtaP y1 y3 y5) :
    eps < g4 y1 y2 y3 y4 y5 y6 := by
  have h := quarterBox hc hq
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h.sq
  obtain ⟨b2, b3, b4, b5, b6⟩ := h.boxes
  rw [g4_quarter hc.crit hq]
  have hR := hc.rad_lt
  unfold rad2 at hR
  unfold EtaP eta at he
  have hen := eta_nonneg y1 y3 y5
  unfold eta at hen
  have heps : eps = 0.0057 := rfl
  have := quarter_bound h (c0 := 0.0057) (c1 := 0) (fun hy1 => by
      rcases h244 _ _ _ _ _ _ ⟨bx_lohm h.c1, bx_hi252 h.n1 hy1⟩ b2 b3 b4 b5 b6 with H | H | H
      · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        nlinarith)
    (fun hy1 => by
      rcases h245 _ _ _ _ _ _ ⟨bx_lo252 hy1, bx_hihp h.n1 h.c2⟩ b2 b3 b4 b5 b6 with H | H | H
      · simp only [unit6, s2, s3, s4, s5, s6] at H
        linarith
      · simp only [unit6] at H
        linarith
      · simp only [unit6] at H
        nlinarith)
  linarith

/-- **(Q3)** from `FHBVYXZv2 a`. -/
theorem claimQ3_of (h244 : Entry0244) (h245 : Entry0245) : ClaimQ3 := by
  intro y1 y2 y3 y4 y5 y6 hc hq he
  rcases he with he | he
  · rw [← g4_swap23]
    exact claimQ3_aux h244 h245 (cell4_swap23 hc) (quarter_swap23 hq) he
  · exact claimQ3_aux h244 h245 hc hq he

/-- **(Q4)** for 4-cells from `BIXPCGW 6652007036 a2`. -/
theorem claimQ4a_of (h231 : Entry0231) : ClaimQ4a := by
  intro y1 y2 y3 y4 y5 y6 hc
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cell4_nonneg hc
  obtain ⟨⟨c1, c2⟩, a2, a2', a3, a3', a4, a4', a5, a5', a6, a6', -, -, -, -⟩ := hc
  have H := h231 _ _ _ _ _ _ ⟨bx_lohm c1, bx_hihp n1 c2⟩ ⟨bx_lo4 a2, bx_hi8 n2 a2'⟩ ⟨bx_lo4 a3, bx_hi8 n3 a3'⟩
    ⟨bx_lo4 a4, bx_hi8 n4 a4'⟩ ⟨bx_lo4 a5, bx_hi8 n5 a5'⟩ ⟨bx_lo4 a6, bx_hi8 n6 a6'⟩
  simp only [unit6] at H
  unfold dih1
  linarith

/-- **(Q12)** from `JSPEVYT`: a leaf with two sides `≥ 2h₋` has `η > 1.34`. -/
theorem claimQ12_of (h335 : Entry0335) : ClaimQ12 := by
  intro y1 a b hl hs
  obtain ⟨⟨c1, c2⟩, a1, a2, b1, b2, -⟩ := hl
  have hmb := hm_bounds
  have n1 : 0 ≤ y1 := by linarith
  have na : 0 ≤ a := by linarith
  have nb : 0 ≤ b := by linarith
  have hy8 : y1 ^ 2 ≤ 8 := by rw [hp_eq] at c2; nlinarith
  have key : ∀ p q : ℝ, 0 ≤ p → 2 * hm ≤ p → p < Ineq.sqrt8 → 2 ≤ q → q < Ineq.sqrt8 → 0 ≤ q →
      1.34 < eta y1 p q := by
    intro p q np hp1 hp2 hq1 hq2 nq
    have H := h335 1 1 1 (y1 ^ 2) (p ^ 2) (q ^ 2) (by norm_num) (by norm_num) (by norm_num)
      ⟨bx_lohm c1, hy8⟩ ⟨bx_lohm hp1, bx_hi8 np hp2⟩ ⟨bx_lo4 hq1, bx_hi8 nq hq2⟩
    simp only [unit6] at H
    have hen := eta_nonneg y1 p q
    unfold eta at hen ⊢
    nlinarith
  unfold Small at hs
  unfold EtaP
  by_cases ha : a < 2 * hm
  · have hb : 2 * hm ≤ b := by
      by_contra hb
      push Not at hb
      exact hs ⟨ha, hb⟩
    rw [← eta_swap23]
    exact key b a nb hb b2 a1 a2 na
  · push Not at ha
    exact key a b na ha a2 b1 b2 nb

end Cells

end Kepler

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-! ## (Q6) -/

/-- A non-quarter with two small leaves and `y₄ > 2h₊`: `k = 1`, `β = 0`. -/
theorem g4_super4 {y1 y2 y3 y4 y5 y6 : ℝ} (hc : CritY y1) (q2 : y2 < 2 * hm) (q3 : y3 < 2 * hm)
    (h4 : 2 * hp < y4) (q5 : y5 < 2 * hm) (q6 : y6 < 2 * hm) :
    g4 y1 y2 y3 y4 y5 y6 = gamma4 y1 y2 y3 y4 y5 y6 := by
  unfold g4 kcount betaY
  rw [if_pos hc, if_neg (not_critY_of_lt q2), if_neg (not_critY_of_lt q3), if_neg (not_critY_of_gt h4),
    if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6), if_neg (fun h => not_critY_of_gt h4 h.1)]
  ring

/-- A `β`-cell: `k = 2`, `β = β₀(y₁/2) - β₀(y₄/2) ≥ -0.005`, so `g ≥ γ₄/2 - 0.005`. -/
theorem g4_beta_ge {y1 y2 y3 y4 y5 y6 : ℝ} (hc : CritY y1) (q2 : y2 < 2 * hm) (q3 : y3 < 2 * hm)
    (h4 : CritY y4) (q5 : y5 < 2 * hm) (q6 : y6 < 2 * hm) :
    g4 y1 y2 y3 y4 y5 y6 = gamma4 y1 y2 y3 y4 y5 y6 / 2 + (bump (y1 / 2) - bump (y4 / 2)) ∧
      gamma4 y1 y2 y3 y4 y5 y6 / 2 - 0.005 ≤ g4 y1 y2 y3 y4 y5 y6 := by
  have heq : g4 y1 y2 y3 y4 y5 y6 = gamma4 y1 y2 y3 y4 y5 y6 / 2 + (bump (y1 / 2) - bump (y4 / 2)) := by
    unfold g4 kcount betaY
    rw [if_pos hc, if_neg (not_critY_of_lt q2), if_neg (not_critY_of_lt q3), if_pos h4,
      if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6), if_pos ⟨h4, q2, q3, q5, q6⟩]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  have b1 := CellSystem.bump_nonneg (h := y1 / 2) (by linarith [hc.1]) (by linarith [hc.2])
  have b2 := CellSystem.bump_le (y4 / 2)
  linarith

/-- **(Q6)** from `QITNPEA 2134082733` and `QITNPEA 9939613598`. -/
theorem claimQ6_of (h578 : Entry0578) (h579 : Entry0579) (h580 : Entry0580) (h581 : Entry0581)
    (h592 : Entry0592) (h593 : Entry0593) : ClaimQ6 := by
  intro y1 y2 y3 y4 y5 y6 hc hq hs1 hs2
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cell4_nonneg hc
  have s1 := Real.sqrt_sq n1
  have s2 := Real.sqrt_sq n2
  have s3 := Real.sqrt_sq n3
  have s5 := Real.sqrt_sq n5
  have s6 := Real.sqrt_sq n6
  obtain ⟨q2, q6⟩ := hs1
  obtain ⟨q3, q5⟩ := hs2
  have hy4 : 2 * hm ≤ y4 := by
    by_contra h
    push Not at h
    exact hq ⟨q2, q3, h, q5, q6⟩
  have hR := hc.rad_lt
  have c1 := hc.crit.1
  have c2 := hc.crit.2
  have hd := dihatn_nonneg (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)
  have l2 := cf_low (lt252_of_lthm q2)
  have l3 := cf_low (lt252_of_lthm q3)
  have l5 := cf_low (lt252_of_lthm q5)
  have l6 := cf_low (lt252_of_lthm q6)
  have b2 : (4 : ℝ) ≤ y2 ^ 2 ∧ y2 ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩
  have b3 : (4 : ℝ) ≤ y3 ^ 2 ∧ y3 ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hc.lo3, bx_hihm n3 q3⟩
  have b5 : (4 : ℝ) ≤ y5 ^ 2 ∧ y5 ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩
  have b6 : (4 : ℝ) ≤ y6 ^ 2 ∧ y6 ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
  -- `y₄ > 2h₊`: `g = γ₄ > 0.00457511 + 0.00609451 α`
  have part2 : 2 * hp < y4 → 0.00457511 + 0.00609451 * dih1 y1 y2 y3 y4 y5 y6 < gamma4 y1 y2 y3 y4 y5 y6 := by
    intro h4
    have H4 := ge252_of_gthp h4.le
    have b4 : (2 : ℝ) * 1.3254 * 2 * 1.3254 ≤ y4 ^ 2 ∧ y4 ^ 2 ≤ 8 := ⟨bx_lohp h4.le, bx_hi8 n4 hc.hi4⟩
    rw [gamma4_eq]
    unfold dih1
    rcases le_total y1 (2 * 1.26) with L1 | H1
    · rcases h592 _ _ _ _ _ _ ⟨bx_lohm c1, bx_hi252 n1 L1⟩ b2 b3 b4 b5 b6 with H | H
      · simp only [unit6, s1, s2, s3, s5, s6] at H
        rw [← cf_low L1, ← l2, ← l3, ← l5, ← l6] at H
        simp only [e4, e8] at H
        rw [cf_high H4]
        linarith
      · exact absurd H (rad_contra hR)
    · rcases h593 _ _ _ _ _ _ ⟨bx_lo252 H1, bx_hihp n1 c2⟩ b2 b3 b4 b5 b6 with H | H
      · simp only [unit6, s2, s3, s5, s6] at H
        rw [← l2, ← l3, ← l5, ← l6] at H
        simp only [e4, e8] at H
        rw [cf_high H4, cf_high H1]
        linarith
      · exact absurd H (rad_contra hR)
  -- `γ₄/2 - 0.005 > 0.213849 - 0.119482 α` on `y₄ ∈ [2h₋, √8)`
  have part1 : 0.213849 - 0.119482 * dih1 y1 y2 y3 y4 y5 y6 < gamma4 y1 y2 y3 y4 y5 y6 / 2 - 0.005 := by
    rw [gamma4_eq]
    unfold dih1
    rcases le_total y1 (2 * 1.26) with L1 | H1 <;> rcases le_total y4 (2 * 1.26) with L4 | H4
    · rcases h578 _ _ _ _ _ _ ⟨bx_lohm c1, bx_hi252 n1 L1⟩ b2 b3 ⟨bx_lohm hy4, bx_hi252 n4 L4⟩ b5 b6
        with H | H
      · simp only [unit6, s1, s2, s3, s5, s6, Real.sqrt_sq n4] at H
        rw [← cf_low L1, ← l2, ← l3, ← cf_low L4, ← l5, ← l6] at H
        simp only [e8p] at H
        linarith
      · exact absurd H (rad_contra hR)
    · rcases h579 _ _ _ _ _ _ ⟨bx_lohm c1, bx_hi252 n1 L1⟩ b2 b3 ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ b5 b6
        with H | H
      · simp only [unit6, s1, s2, s3, s5, s6] at H
        rw [← cf_low L1, ← l2, ← l3, ← l5, ← l6] at H
        simp only [e4, e8p] at H
        rw [cf_high H4]
        linarith
      · exact absurd H (rad_contra hR)
    · rcases h580 _ _ _ _ _ _ ⟨bx_lo252 H1, bx_hihp n1 c2⟩ b2 b3 ⟨bx_lohm hy4, bx_hi252 n4 L4⟩ b5 b6
        with H | H
      · simp only [unit6, s2, s3, s5, s6, Real.sqrt_sq n4] at H
        rw [← l2, ← l3, ← cf_low L4, ← l5, ← l6] at H
        simp only [e4, e8p] at H
        rw [cf_high H1]
        linarith
      · exact absurd H (rad_contra hR)
    · rcases h581 _ _ _ _ _ _ ⟨bx_lo252 H1, bx_hihp n1 c2⟩ b2 b3 ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ b5 b6
        with H | H
      · simp only [unit6, s2, s3, s5, s6] at H
        rw [← l2, ← l3, ← l5, ← l6] at H
        simp only [e4, e8p] at H
        rw [cf_high H1, cf_high H4]
        linarith
      · exact absurd H (rad_contra hR)
  rcases le_or_gt y4 (2 * hp) with h4 | h4
  · -- a `β`-cell: `g ≥ γ₄/2 - 0.005`
    obtain ⟨-, hge⟩ := g4_beta_ge hc.crit q2 q3 ⟨hy4, h4⟩ q5 q6
    exact ⟨by linarith, fun h => absurd h (not_lt.mpr h4)⟩
  · rw [g4_super4 hc.crit q2 q3 h4 q5 q6]
    have p2 := part2 h4
    have : 0 ≤ dih1 y1 y2 y3 y4 y5 y6 := hd
    exact ⟨by linarith, fun _ => p2⟩

end Cells

end Kepler
