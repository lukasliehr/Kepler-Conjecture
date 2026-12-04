import Kepler.Analytic.Cells.GenSupport

/-!
# (Q5), a non-quarter with exactly one small leaf, from `QITNPEA1 i j 9063653052 A`

Written by a script: the case split of the entries 594 to 617 over `y₁` (below or above `2.52`), `y₃ ∈ I₀`
(critical, below or above `2.52`) or `I₊`, and `y₄ ∈ I₋, I₀` (below or above `2.52`) or `I₊`. The entry states
`γ₄/k > ε` or `R² > 2`, with `k = 1 + [y₃ ∈ I₀] + [y₄ ∈ I₀]` the number of critical edges.
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-- The entries `QITNPEA1 i j 9063653052 A split(…)`. -/
structure EntriesQITNPEA1 : Prop where
  e594 : Entry0594
  e595 : Entry0595
  e596 : Entry0596
  e597 : Entry0597
  e598 : Entry0598
  e599 : Entry0599
  e600 : Entry0600
  e601 : Entry0601
  e602 : Entry0602
  e603 : Entry0603
  e604 : Entry0604
  e605 : Entry0605
  e606 : Entry0606
  e607 : Entry0607
  e608 : Entry0608
  e609 : Entry0609
  e610 : Entry0610
  e611 : Entry0611
  e612 : Entry0612
  e613 : Entry0613
  e614 : Entry0614
  e615 : Entry0615
  e616 : Entry0616
  e617 : Entry0617

set_option maxHeartbeats 4000000 in
/-- A 4-cell with the small leaf `(y₁, y₂, y₆)`, `y₃ ≥ 2h₋` and `y₅ < 2h₋` has `g > ε`. -/
theorem q5c_core (hE : EntriesQITNPEA1) {y1 y2 y3 y4 y5 y6 : ℝ} (hc : Cell4 y1 y2 y3 y4 y5 y6)
    (q2 : y2 < 2 * hm) (q6 : y6 < 2 * hm) (hy3 : 2 * hm ≤ y3) (q5 : y5 < 2 * hm) :
    eps < g4 y1 y2 y3 y4 y5 y6 := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cell4_nonneg hc
  have s1 := Real.sqrt_sq n1
  have s2 := Real.sqrt_sq n2
  have s3 := Real.sqrt_sq n3
  have s4 := Real.sqrt_sq n4
  have s5 := Real.sqrt_sq n5
  have s6 := Real.sqrt_sq n6
  have hR := hc.rad_lt
  have c1 := hc.crit.1
  have c2 := hc.crit.2
  have heps : eps = 0.0057 := rfl
  have lw2 := lt252_of_lthm q2
  have lw5 := lt252_of_lthm q5
  have lw6 := lt252_of_lthm q6
  rcases le_total y1 (2 * 1.26) with L1 | H1
  · -- y₁ below 2.52
    rcases lt_or_ge (2 * hp) y3 with P3 | N3
    · -- y₃ ∈ I₊
      rcases lt_or_ge y4 (2 * hm) with S4 | T4
      · -- y₄ ∈ I₋
        have H := hE.e610 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohp P3.le, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
        rcases H with H | H
        · simp only [unit6, s1, s2, s4, s5, s6] at H
          rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low lw5, ← cf_low lw6] at H
          simp only [e4, e8] at H
          rw [g4_eq_div (K := 1) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_neg (not_critY_of_gt P3), if_neg (not_critY_of_lt S4), if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
            (betaY_zero_of_y3 hy3), gamma4_eq]
          rw [cf_high (ge252_of_gthp P3.le)]
          linarith
        · exact absurd H (rad_contra hR)
      · rcases lt_or_ge (2 * hp) y4 with P4 | N4
        · -- y₄ ∈ I₊
          have H := hE.e616 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohp P3.le, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohp P4.le, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
          rcases H with H | H
          · simp only [unit6, s1, s2, s5, s6] at H
            rw [← cf_low L1, ← cf_low lw2, ← cf_low lw5, ← cf_low lw6] at H
            simp only [e4, e8] at H
            rw [g4_eq_div (K := 1) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_neg (not_critY_of_gt P3), if_neg (not_critY_of_gt P4), if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
              (betaY_zero_of_y3 hy3), gamma4_eq]
            rw [cf_high (ge252_of_gthp P3.le), cf_high (ge252_of_gthp P4.le)]
            linarith
          · exact absurd H (rad_contra hR)
        · rcases le_total y4 (2 * 1.26) with L4 | H4
          · -- y₄ ∈ I₀, below 2.52
            have H := hE.e612 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohp P3.le, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
            rcases H with H | H
            · simp only [unit6, s1, s2, s4, s5, s6] at H
              rw [← cf_low L1, ← cf_low lw2, ← cf_low L4, ← cf_low lw5, ← cf_low lw6] at H
              simp only [e4, e8p] at H
              rw [g4_eq_div (K := 2) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_neg (not_critY_of_gt P3), if_pos ⟨T4, N4⟩, if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
                (betaY_zero_of_y3 hy3), gamma4_eq]
              rw [cf_high (ge252_of_gthp P3.le)]
              linarith
            · exact absurd H (rad_contra hR)
          · -- y₄ ∈ I₀, above 2.52
            have H := hE.e613 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohp P3.le, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hihp n4 N4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
            rcases H with H | H
            · simp only [unit6, s1, s2, s5, s6] at H
              rw [← cf_low L1, ← cf_low lw2, ← cf_low lw5, ← cf_low lw6] at H
              simp only [e4, e8p] at H
              rw [g4_eq_div (K := 2) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_neg (not_critY_of_gt P3), if_pos ⟨T4, N4⟩, if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
                (betaY_zero_of_y3 hy3), gamma4_eq]
              rw [cf_high (ge252_of_gthp P3.le), cf_high H4]
              linarith
            · exact absurd H (rad_contra hR)
    · rcases le_total y3 (2 * 1.26) with L3 | H3
      · -- y₃ ∈ I₀, below 2.52
        rcases lt_or_ge y4 (2 * hm) with S4 | T4
        · -- y₄ ∈ I₋
          have H := hE.e594 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm hy3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
          rcases H with H | H
          · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
            rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low lw5, ← cf_low lw6] at H
            simp only [e8p] at H
            rw [g4_eq_div (K := 2) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_pos ⟨hy3, N3⟩, if_neg (not_critY_of_lt S4), if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
              (betaY_zero_of_y3 hy3), gamma4_eq]
            linarith
          · exact absurd H (rad_contra hR)
        · rcases lt_or_ge (2 * hp) y4 with P4 | N4
          · -- y₄ ∈ I₊
            have H := hE.e606 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm hy3, bx_hi252 n3 L3⟩ ⟨bx_lohp P4.le, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
            rcases H with H | H
            · simp only [unit6, s1, s2, s3, s5, s6] at H
              rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low lw5, ← cf_low lw6] at H
              simp only [e4, e8p] at H
              rw [g4_eq_div (K := 2) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_pos ⟨hy3, N3⟩, if_neg (not_critY_of_gt P4), if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
                (betaY_zero_of_y3 hy3), gamma4_eq]
              rw [cf_high (ge252_of_gthp P4.le)]
              linarith
            · exact absurd H (rad_contra hR)
          · rcases le_total y4 (2 * 1.26) with L4 | H4
            · -- y₄ ∈ I₀, below 2.52
              have H := hE.e598 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm hy3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
              rcases H with H | H
              · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
                rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low lw5, ← cf_low lw6] at H
                simp only [e8p] at H
                rw [g4_eq_div (K := 3) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_pos ⟨hy3, N3⟩, if_pos ⟨T4, N4⟩, if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
                  (betaY_zero_of_y3 hy3), gamma4_eq]
                linarith
              · exact absurd H (rad_contra hR)
            · -- y₄ ∈ I₀, above 2.52
              have H := hE.e599 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm hy3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hihp n4 N4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
              rcases H with H | H
              · simp only [unit6, s1, s2, s3, s5, s6] at H
                rw [← cf_low L1, ← cf_low lw2, ← cf_low L3, ← cf_low lw5, ← cf_low lw6] at H
                simp only [e4, e8p] at H
                rw [g4_eq_div (K := 3) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_pos ⟨hy3, N3⟩, if_pos ⟨T4, N4⟩, if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
                  (betaY_zero_of_y3 hy3), gamma4_eq]
                rw [cf_high H4]
                linarith
              · exact absurd H (rad_contra hR)
      · -- y₃ ∈ I₀, above 2.52
        rcases lt_or_ge y4 (2 * hm) with S4 | T4
        · -- y₄ ∈ I₋
          have H := hE.e595 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hihp n3 N3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
          rcases H with H | H
          · simp only [unit6, s1, s2, s4, s5, s6] at H
            rw [← cf_low L1, ← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low lw5, ← cf_low lw6] at H
            simp only [e4, e8p] at H
            rw [g4_eq_div (K := 2) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_pos ⟨hy3, N3⟩, if_neg (not_critY_of_lt S4), if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
              (betaY_zero_of_y3 hy3), gamma4_eq]
            rw [cf_high H3]
            linarith
          · exact absurd H (rad_contra hR)
        · rcases lt_or_ge (2 * hp) y4 with P4 | N4
          · -- y₄ ∈ I₊
            have H := hE.e607 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hihp n3 N3⟩ ⟨bx_lohp P4.le, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
            rcases H with H | H
            · simp only [unit6, s1, s2, s5, s6] at H
              rw [← cf_low L1, ← cf_low lw2, ← cf_low lw5, ← cf_low lw6] at H
              simp only [e4, e8p] at H
              rw [g4_eq_div (K := 2) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_pos ⟨hy3, N3⟩, if_neg (not_critY_of_gt P4), if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
                (betaY_zero_of_y3 hy3), gamma4_eq]
              rw [cf_high H3, cf_high (ge252_of_gthp P4.le)]
              linarith
            · exact absurd H (rad_contra hR)
          · rcases le_total y4 (2 * 1.26) with L4 | H4
            · -- y₄ ∈ I₀, below 2.52
              have H := hE.e600 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hihp n3 N3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
              rcases H with H | H
              · simp only [unit6, s1, s2, s4, s5, s6] at H
                rw [← cf_low L1, ← cf_low lw2, ← cf_low L4, ← cf_low lw5, ← cf_low lw6] at H
                simp only [e4, e8p] at H
                rw [g4_eq_div (K := 3) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_pos ⟨hy3, N3⟩, if_pos ⟨T4, N4⟩, if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
                  (betaY_zero_of_y3 hy3), gamma4_eq]
                rw [cf_high H3]
                linarith
              · exact absurd H (rad_contra hR)
            · -- y₄ ∈ I₀, above 2.52
              have H := hE.e601 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lohm c1, bx_hi252 n1 L1⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hihp n3 N3⟩ ⟨bx_lo252 H4, bx_hihp n4 N4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
              rcases H with H | H
              · simp only [unit6, s1, s2, s5, s6] at H
                rw [← cf_low L1, ← cf_low lw2, ← cf_low lw5, ← cf_low lw6] at H
                simp only [e4, e8p] at H
                rw [g4_eq_div (K := 3) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_pos ⟨hy3, N3⟩, if_pos ⟨T4, N4⟩, if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
                  (betaY_zero_of_y3 hy3), gamma4_eq]
                rw [cf_high H3, cf_high H4]
                linarith
              · exact absurd H (rad_contra hR)
  · -- y₁ above 2.52
    rcases lt_or_ge (2 * hp) y3 with P3 | N3
    · -- y₃ ∈ I₊
      rcases lt_or_ge y4 (2 * hm) with S4 | T4
      · -- y₄ ∈ I₋
        have H := hE.e611 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohp P3.le, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
        rcases H with H | H
        · simp only [unit6, s2, s4, s5, s6] at H
          rw [← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low lw5, ← cf_low lw6] at H
          simp only [e4, e8] at H
          rw [g4_eq_div (K := 1) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_neg (not_critY_of_gt P3), if_neg (not_critY_of_lt S4), if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
            (betaY_zero_of_y3 hy3), gamma4_eq]
          rw [cf_high H1, cf_high (ge252_of_gthp P3.le)]
          linarith
        · exact absurd H (rad_contra hR)
      · rcases lt_or_ge (2 * hp) y4 with P4 | N4
        · -- y₄ ∈ I₊
          have H := hE.e617 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohp P3.le, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohp P4.le, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
          rcases H with H | H
          · simp only [unit6, s2, s5, s6] at H
            rw [← cf_low lw2, ← cf_low lw5, ← cf_low lw6] at H
            simp only [e4, e8] at H
            rw [g4_eq_div (K := 1) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_neg (not_critY_of_gt P3), if_neg (not_critY_of_gt P4), if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
              (betaY_zero_of_y3 hy3), gamma4_eq]
            rw [cf_high H1, cf_high (ge252_of_gthp P3.le), cf_high (ge252_of_gthp P4.le)]
            linarith
          · exact absurd H (rad_contra hR)
        · rcases le_total y4 (2 * 1.26) with L4 | H4
          · -- y₄ ∈ I₀, below 2.52
            have H := hE.e614 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohp P3.le, bx_hi8 n3 hc.hi3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
            rcases H with H | H
            · simp only [unit6, s2, s4, s5, s6] at H
              rw [← cf_low lw2, ← cf_low L4, ← cf_low lw5, ← cf_low lw6] at H
              simp only [e4, e8p] at H
              rw [g4_eq_div (K := 2) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_neg (not_critY_of_gt P3), if_pos ⟨T4, N4⟩, if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
                (betaY_zero_of_y3 hy3), gamma4_eq]
              rw [cf_high H1, cf_high (ge252_of_gthp P3.le)]
              linarith
            · exact absurd H (rad_contra hR)
          · -- y₄ ∈ I₀, above 2.52
            have H := hE.e615 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohp P3.le, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo252 H4, bx_hihp n4 N4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
            rcases H with H | H
            · simp only [unit6, s2, s5, s6] at H
              rw [← cf_low lw2, ← cf_low lw5, ← cf_low lw6] at H
              simp only [e4, e8p] at H
              rw [g4_eq_div (K := 2) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_neg (not_critY_of_gt P3), if_pos ⟨T4, N4⟩, if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
                (betaY_zero_of_y3 hy3), gamma4_eq]
              rw [cf_high H1, cf_high (ge252_of_gthp P3.le), cf_high H4]
              linarith
            · exact absurd H (rad_contra hR)
    · rcases le_total y3 (2 * 1.26) with L3 | H3
      · -- y₃ ∈ I₀, below 2.52
        rcases lt_or_ge y4 (2 * hm) with S4 | T4
        · -- y₄ ∈ I₋
          have H := hE.e596 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm hy3, bx_hi252 n3 L3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
          rcases H with H | H
          · simp only [unit6, s2, s3, s4, s5, s6] at H
            rw [← cf_low lw2, ← cf_low L3, ← cf_low (lt252_of_lthm S4), ← cf_low lw5, ← cf_low lw6] at H
            simp only [e4, e8p] at H
            rw [g4_eq_div (K := 2) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_pos ⟨hy3, N3⟩, if_neg (not_critY_of_lt S4), if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
              (betaY_zero_of_y3 hy3), gamma4_eq]
            rw [cf_high H1]
            linarith
          · exact absurd H (rad_contra hR)
        · rcases lt_or_ge (2 * hp) y4 with P4 | N4
          · -- y₄ ∈ I₊
            have H := hE.e608 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm hy3, bx_hi252 n3 L3⟩ ⟨bx_lohp P4.le, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
            rcases H with H | H
            · simp only [unit6, s2, s3, s5, s6] at H
              rw [← cf_low lw2, ← cf_low L3, ← cf_low lw5, ← cf_low lw6] at H
              simp only [e4, e8p] at H
              rw [g4_eq_div (K := 2) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_pos ⟨hy3, N3⟩, if_neg (not_critY_of_gt P4), if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
                (betaY_zero_of_y3 hy3), gamma4_eq]
              rw [cf_high H1, cf_high (ge252_of_gthp P4.le)]
              linarith
            · exact absurd H (rad_contra hR)
          · rcases le_total y4 (2 * 1.26) with L4 | H4
            · -- y₄ ∈ I₀, below 2.52
              have H := hE.e602 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm hy3, bx_hi252 n3 L3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
              rcases H with H | H
              · simp only [unit6, s2, s3, s4, s5, s6] at H
                rw [← cf_low lw2, ← cf_low L3, ← cf_low L4, ← cf_low lw5, ← cf_low lw6] at H
                simp only [e4, e8p] at H
                rw [g4_eq_div (K := 3) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_pos ⟨hy3, N3⟩, if_pos ⟨T4, N4⟩, if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
                  (betaY_zero_of_y3 hy3), gamma4_eq]
                rw [cf_high H1]
                linarith
              · exact absurd H (rad_contra hR)
            · -- y₄ ∈ I₀, above 2.52
              have H := hE.e603 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lohm hy3, bx_hi252 n3 L3⟩ ⟨bx_lo252 H4, bx_hihp n4 N4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
              rcases H with H | H
              · simp only [unit6, s2, s3, s5, s6] at H
                rw [← cf_low lw2, ← cf_low L3, ← cf_low lw5, ← cf_low lw6] at H
                simp only [e4, e8p] at H
                rw [g4_eq_div (K := 3) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_pos ⟨hy3, N3⟩, if_pos ⟨T4, N4⟩, if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
                  (betaY_zero_of_y3 hy3), gamma4_eq]
                rw [cf_high H1, cf_high H4]
                linarith
              · exact absurd H (rad_contra hR)
      · -- y₃ ∈ I₀, above 2.52
        rcases lt_or_ge y4 (2 * hm) with S4 | T4
        · -- y₄ ∈ I₋
          have H := hE.e597 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hihp n3 N3⟩ ⟨bx_lo4 hc.lo4, bx_hihm n4 S4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
          rcases H with H | H
          · simp only [unit6, s2, s4, s5, s6] at H
            rw [← cf_low lw2, ← cf_low (lt252_of_lthm S4), ← cf_low lw5, ← cf_low lw6] at H
            simp only [e4, e8p] at H
            rw [g4_eq_div (K := 2) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_pos ⟨hy3, N3⟩, if_neg (not_critY_of_lt S4), if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
              (betaY_zero_of_y3 hy3), gamma4_eq]
            rw [cf_high H1, cf_high H3]
            linarith
          · exact absurd H (rad_contra hR)
        · rcases lt_or_ge (2 * hp) y4 with P4 | N4
          · -- y₄ ∈ I₊
            have H := hE.e609 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hihp n3 N3⟩ ⟨bx_lohp P4.le, bx_hi8 n4 hc.hi4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
            rcases H with H | H
            · simp only [unit6, s2, s5, s6] at H
              rw [← cf_low lw2, ← cf_low lw5, ← cf_low lw6] at H
              simp only [e4, e8p] at H
              rw [g4_eq_div (K := 2) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_pos ⟨hy3, N3⟩, if_neg (not_critY_of_gt P4), if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
                (betaY_zero_of_y3 hy3), gamma4_eq]
              rw [cf_high H1, cf_high H3, cf_high (ge252_of_gthp P4.le)]
              linarith
            · exact absurd H (rad_contra hR)
          · rcases le_total y4 (2 * 1.26) with L4 | H4
            · -- y₄ ∈ I₀, below 2.52
              have H := hE.e604 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hihp n3 N3⟩ ⟨bx_lohm T4, bx_hi252 n4 L4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
              rcases H with H | H
              · simp only [unit6, s2, s4, s5, s6] at H
                rw [← cf_low lw2, ← cf_low L4, ← cf_low lw5, ← cf_low lw6] at H
                simp only [e4, e8p] at H
                rw [g4_eq_div (K := 3) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_pos ⟨hy3, N3⟩, if_pos ⟨T4, N4⟩, if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
                  (betaY_zero_of_y3 hy3), gamma4_eq]
                rw [cf_high H1, cf_high H3]
                linarith
              · exact absurd H (rad_contra hR)
            · -- y₄ ∈ I₀, above 2.52
              have H := hE.e605 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ⟨bx_lo252 H1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩ ⟨bx_lo252 H3, bx_hihp n3 N3⟩ ⟨bx_lo252 H4, bx_hihp n4 N4⟩ ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩ ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
              rcases H with H | H
              · simp only [unit6, s2, s5, s6] at H
                rw [← cf_low lw2, ← cf_low lw5, ← cf_low lw6] at H
                simp only [e4, e8p] at H
                rw [g4_eq_div (K := 3) (by unfold kcount; rw [if_pos hc.crit, if_neg (not_critY_of_lt q2), if_pos ⟨hy3, N3⟩, if_pos ⟨T4, N4⟩, if_neg (not_critY_of_lt q5), if_neg (not_critY_of_lt q6)]; norm_num)
                  (betaY_zero_of_y3 hy3), gamma4_eq]
                rw [cf_high H1, cf_high H3, cf_high H4]
                linarith
              · exact absurd H (rad_contra hR)

end Cells

end Kepler
