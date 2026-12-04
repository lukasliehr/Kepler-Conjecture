import Kepler.Analytic.Cells.GenGLF
import Kepler.Analytic.Cells.GenQ5c
import Kepler.Analytic.Cells.ClaimsC1

/-!
# (Q5) from the entries (Section 5.7)

A non-quarter has
* `g ≥ 0`: `γ₄ > 0` (`gamma4_pos_of_nonquarter`, from `GLFVCVK4 2477216213`), so `γ₄/k ≥ 0`; a `β`-cell has
  `g = γ₄/2 + β > 0` by `GLFVCVK4a 8328676778` (entries 326 to 329);
* `g > ε` if `α ≥ 2.3`: `BIXPCGW 7080972881 a2` (232) and `BIXPCGW 1738910218 a2` (230) force `y₂, y₃, y₅, y₆ < 2h₋`
  (with the symmetries `v₂ ↔ v₃`, `v₀ ↔ v₁`) and `y₄ > 2h₊`; then `k = 1`, `β = 0` and `BIXPCGW 7274157868 a`
  (233, 234) gives `γ₄ > ε`;
* `g > ε` if exactly one leaf is small: by symmetry `(y₁, y₂, y₆)` is small and `y₃ ≥ 2h₋`; `CIHTIUM` (238) applied
  to the leaf `(y₁, y₃, y₅)` gives `y₅ < 2h₋`, and `q5c_core` (from `QITNPEA1`) applies.
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-- **`CIHTIUM`**: a triangle with sides in `[2h₋, √8]` has circumradius `> √2`; so a leaf with `y₁, y₃ ≥ 2h₋` has
`y₅ < 2h₋`. -/
theorem lt_of_cihtium (h238 : Entry0238) {a b c : ℝ} (ha : 2 * hm ≤ a) (ha' : a ^ 2 ≤ 8) (hb : 2 * hm ≤ b)
    (hb' : b < Ineq.sqrt8) (hc0 : 0 ≤ c) (hc' : c < Ineq.sqrt8) (heta : eta a b c < Real.sqrt 2) : c < 2 * hm := by
  by_contra h
  push Not at h
  have hb0 : 0 ≤ b := by have := hm_bounds; linarith
  have H := h238 1 1 1 (a ^ 2) (b ^ 2) (c ^ 2) (by norm_num) (by norm_num) (by norm_num) ⟨bx_lohm ha, ha'⟩
    ⟨bx_lohm hb, bx_hi8 hb0 hb'⟩ ⟨bx_lohm h, bx_hi8 hc0 hc'⟩
  simp only [unit6] at H
  unfold eta at heta
  have hn := Real.sqrt_nonneg (2 : ℝ)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have he0 : 0 ≤ eta_x (a ^ 2) (b ^ 2) (c ^ 2) := Real.sqrt_nonneg _
  nlinarith

theorem y1sq_le8 {y1 : ℝ} (h : CritY y1) : y1 ^ 2 ≤ 8 := by
  have := hm_bounds
  have h2 := h.2
  rw [hp_eq] at h2
  nlinarith [h.1]

/-- (Q5), exactly one small leaf. -/
theorem q5c_of (hE : EntriesQITNPEA1) (h238 : Entry0238) {y1 y2 y3 y4 y5 y6 : ℝ} (hc : Cell4 y1 y2 y3 y4 y5 y6)
    (hs : ¬ (Small y2 y6 ↔ Small y3 y5)) : eps < g4 y1 y2 y3 y4 y5 y6 := by
  -- the case: `(y₁, y₂, y₆)` small, `(y₁, y₃, y₅)` not small
  have main : ∀ {z1 z2 z3 z4 z5 z6 : ℝ}, Cell4 z1 z2 z3 z4 z5 z6 → Small z2 z6 → ¬ Small z3 z5 →
      eps < g4 z1 z2 z3 z4 z5 z6 := by
    intro z1 z2 z3 z4 z5 z6 hz hs1 hs2
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cell4_nonneg hz
    have key : ∀ {w1 w2 w3 w4 w5 w6 : ℝ}, Cell4 w1 w2 w3 w4 w5 w6 → w2 < 2 * hm → w6 < 2 * hm →
        2 * hm ≤ w3 → eps < g4 w1 w2 w3 w4 w5 w6 := by
      intro w1 w2 w3 w4 w5 w6 hw q2 q6 hy3
      obtain ⟨m1, m2, m3, m4, m5, m6⟩ := cell4_nonneg hw
      have q5 := lt_of_cihtium h238 hw.crit.1 (y1sq_le8 hw.crit) hy3 hw.hi3 m5 hw.hi5 hw.eta_r
      exact q5c_core hE hw q2 q6 hy3 q5
    unfold Small at hs1 hs2
    by_cases h3 : 2 * hm ≤ z3
    · exact key hz hs1.1 hs1.2 h3
    · -- `z₅ ≥ 2h₋`: the symmetry `v₀ ↔ v₁`
      push Not at h3
      have h5 : 2 * hm ≤ z5 := by
        by_contra h5
        push Not at h5
        exact hs2 ⟨h3, h5⟩
      rw [← g4_swapB]
      exact key (cell4_swapB hz) hs1.2 hs1.1 h5
  by_cases h1 : Small y2 y6
  · exact main hc h1 (fun h2 => hs ⟨fun _ => h2, fun _ => h1⟩)
  · have h2 : Small y3 y5 := by
      by_contra h2
      exact hs ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    rw [← g4_swap23]
    exact main (cell4_swap23 hc) h2 h1

/-- (Q5), `α ≥ 2.3`. -/
theorem q5b_of (h230 : Entry0230) (h232 : Entry0232) (h233 : Entry0233) (h234 : Entry0234)
    {y1 y2 y3 y4 y5 y6 : ℝ} (hc : Cell4 y1 y2 y3 y4 y5 y6) (hα : 2.3 ≤ dih1 y1 y2 y3 y4 y5 y6) :
    eps < g4 y1 y2 y3 y4 y5 y6 := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cell4_nonneg hc
  have c1 := hc.crit.1
  have c2 := hc.crit.2
  -- `BIXPCGW 7080972881 a2`: a long edge `y₂` forces `α < 2.3`
  have k232 : ∀ {z1 z2 z3 z4 z5 z6 : ℝ}, Cell4 z1 z2 z3 z4 z5 z6 → 2 * hm ≤ z2 →
      dih1 z1 z2 z3 z4 z5 z6 < 2.3 := by
    intro z1 z2 z3 z4 z5 z6 hz h2
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := cell4_nonneg hz
    have H := h232 _ _ _ _ _ _ ⟨bx_lohm hz.crit.1, bx_hihp m1 hz.crit.2⟩ ⟨bx_lohm h2, bx_hi8 m2 hz.hi2⟩
      ⟨bx_lo4 hz.lo3, bx_hi8 m3 hz.hi3⟩ ⟨bx_lo4 hz.lo4, bx_hi8 m4 hz.hi4⟩ ⟨bx_lo4 hz.lo5, bx_hi8 m5 hz.hi5⟩
      ⟨bx_lo4 hz.lo6, bx_hi8 m6 hz.hi6⟩
    simp only [unit6] at H
    unfold dih1
    linarith
  have q2 : y2 < 2 * hm := by
    by_contra h
    push Not at h
    linarith [k232 hc h]
  have q3 : y3 < 2 * hm := by
    by_contra h
    push Not at h
    have := k232 (cell4_swap23 hc) h
    rw [dih1_swap23] at this
    linarith
  have q6 : y6 < 2 * hm := by
    by_contra h
    push Not at h
    have := k232 (cell4_swapB hc) h
    rw [dih1_swapB] at this
    linarith
  have q5 : y5 < 2 * hm := by
    by_contra h
    push Not at h
    have := k232 (cell4_swap23 (cell4_swapB hc)) h
    rw [dih1_swap23, dih1_swapB] at this
    linarith
  -- `BIXPCGW 1738910218 a2`: `y₄ ≤ 2h₊` forces `α < 2.3`
  have h4 : 2 * hp < y4 := by
    by_contra h
    push Not at h
    have H := h230 _ _ _ _ _ _ ⟨bx_lohm c1, bx_hihp n1 c2⟩ ⟨bx_lo4 hc.lo2, bx_hi8 n2 hc.hi2⟩
      ⟨bx_lo4 hc.lo3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hihp n4 h⟩ ⟨bx_lo4 hc.lo5, bx_hi8 n5 hc.hi5⟩
      ⟨bx_lo4 hc.lo6, bx_hi8 n6 hc.hi6⟩
    simp only [unit6] at H
    unfold dih1 at hα
    linarith
  -- `k = 1`, `β = 0`, and `BIXPCGW 7274157868 a`
  rw [g4_super4 hc.crit q2 q3 h4 q5 q6, gamma4_eq]
  unfold dih1 at hα
  have heps : eps = 0.0057 := rfl
  have H4 := ge252_of_gthp h4.le
  have b2 : (4 : ℝ) ≤ y2 ^ 2 ∧ y2 ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩
  have b3 : (4 : ℝ) ≤ y3 ^ 2 ∧ y3 ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hc.lo3, bx_hihm n3 q3⟩
  have b4 : (2 : ℝ) * 1.3254 * 2 * 1.3254 ≤ y4 ^ 2 ∧ y4 ^ 2 ≤ 8 := ⟨bx_lohp h4.le, bx_hi8 n4 hc.hi4⟩
  have b5 : (4 : ℝ) ≤ y5 ^ 2 ∧ y5 ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩
  have b6 : (4 : ℝ) ≤ y6 ^ 2 ∧ y6 ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
  have l2 := cf_low (lt252_of_lthm q2)
  have l3 := cf_low (lt252_of_lthm q3)
  have l5 := cf_low (lt252_of_lthm q5)
  have l6 := cf_low (lt252_of_lthm q6)
  rw [cf_high H4]
  rcases le_total y1 (2 * 1.26) with L1 | H1
  · rcases h233 _ _ _ _ _ _ ⟨bx_lohm c1, bx_hi252 n1 L1⟩ b2 b3 b4 b5 b6 with H | H
    · simp only [unit6, Real.sqrt_sq n1, Real.sqrt_sq n2, Real.sqrt_sq n3, Real.sqrt_sq n5,
        Real.sqrt_sq n6] at H
      rw [← cf_low L1, ← l2, ← l3, ← l5, ← l6] at H
      simp only [e4, e8] at H
      linarith
    · simp only [unit6] at H
      linarith
  · rcases h234 _ _ _ _ _ _ ⟨bx_lo252 H1, bx_hihp n1 c2⟩ b2 b3 b4 b5 b6 with H | H
    · simp only [unit6, Real.sqrt_sq n2, Real.sqrt_sq n3, Real.sqrt_sq n5, Real.sqrt_sq n6] at H
      rw [← l2, ← l3, ← l5, ← l6] at H
      simp only [e4, e8] at H
      rw [cf_high H1]
      linarith
    · simp only [unit6] at H
      linarith

/-- The entries `GLFVCVK4a 8328676778` (the `β`-cells). -/
structure EntriesGLFa : Prop where
  e326 : Entry0326
  e327 : Entry0327
  e328 : Entry0328
  e329 : Entry0329

/-- (Q5), `g ≥ 0`. -/
theorem q5a_of (hG : EntriesGLF) (hGa : EntriesGLFa) {y1 y2 y3 y4 y5 y6 : ℝ} (hc : Cell4 y1 y2 y3 y4 y5 y6)
    (hq : ¬ Quarter y2 y3 y4 y5 y6) : 0 ≤ g4 y1 y2 y3 y4 y5 y6 := by
  have hpos := gamma4_pos_of_nonquarter hG hc hq
  by_cases hb : CritY y4 ∧ y2 < 2 * hm ∧ y3 < 2 * hm ∧ y5 < 2 * hm ∧ y6 < 2 * hm
  · -- a `β`-cell
    obtain ⟨h4, q2, q3, q5, q6⟩ := hb
    rw [(g4_beta_ge hc.crit q2 q3 h4 q5 q6).1]
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cell4_nonneg hc
    have c1 := hc.crit.1
    have c2 := hc.crit.2
    have hR := hc.rad_lt
    have b2 : (4 : ℝ) ≤ y2 ^ 2 ∧ y2 ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩
    have b3 : (4 : ℝ) ≤ y3 ^ 2 ∧ y3 ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hc.lo3, bx_hihm n3 q3⟩
    have b5 : (4 : ℝ) ≤ y5 ^ 2 ∧ y5 ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩
    have b6 : (4 : ℝ) ≤ y6 ^ 2 ∧ y6 ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
    have l2 := cf_low (lt252_of_lthm q2)
    have l3 := cf_low (lt252_of_lthm q3)
    have l5 := cf_low (lt252_of_lthm q5)
    have l6 := cf_low (lt252_of_lthm q6)
    have s1 := Real.sqrt_sq n1
    have s2 := Real.sqrt_sq n2
    have s3 := Real.sqrt_sq n3
    have s4 := Real.sqrt_sq n4
    have s5 := Real.sqrt_sq n5
    have s6 := Real.sqrt_sq n6
    rw [gamma4_eq]
    rcases le_total y1 (2 * 1.26) with L1 | H1 <;> rcases le_total y4 (2 * 1.26) with L4 | H4
    · rcases hGa.e326 _ _ _ _ _ _ ⟨bx_lohm c1, bx_hi252 n1 L1⟩ b2 b3 ⟨bx_lohm h4.1, bx_hi252 n4 L4⟩ b5 b6
        with H | H
      · simp only [unit6, halfbump_x1, halfbump_x4, s1, s2, s3, s4, s5, s6] at H
        rw [← cf_low L1, ← l2, ← l3, ← cf_low L4, ← l5, ← l6] at H
        simp only [e8p] at H
        linarith
      · exact absurd H (rad_contra hR)
    · rcases hGa.e327 _ _ _ _ _ _ ⟨bx_lohm c1, bx_hi252 n1 L1⟩ b2 b3 ⟨bx_lo252 H4, bx_hihp n4 h4.2⟩ b5 b6
        with H | H
      · simp only [unit6, halfbump_x1, halfbump_x4, s1, s2, s3, s4, s5, s6] at H
        rw [← cf_low L1, ← l2, ← l3, ← l5, ← l6] at H
        simp only [e4, e8p] at H
        rw [cf_high H4]
        linarith
      · exact absurd H (rad_contra hR)
    · rcases hGa.e328 _ _ _ _ _ _ ⟨bx_lo252 H1, bx_hihp n1 c2⟩ b2 b3 ⟨bx_lohm h4.1, bx_hi252 n4 L4⟩ b5 b6
        with H | H
      · simp only [unit6, halfbump_x1, halfbump_x4, s1, s2, s3, s4, s5, s6] at H
        rw [← l2, ← l3, ← cf_low L4, ← l5, ← l6] at H
        simp only [e4, e8p] at H
        rw [cf_high H1]
        linarith
      · exact absurd H (rad_contra hR)
    · rcases hGa.e329 _ _ _ _ _ _ ⟨bx_lo252 H1, bx_hihp n1 c2⟩ b2 b3 ⟨bx_lo252 H4, bx_hihp n4 h4.2⟩ b5 b6
        with H | H
      · simp only [unit6, halfbump_x1, halfbump_x4, s1, s2, s3, s4, s5, s6] at H
        rw [← l2, ← l3, ← l5, ← l6] at H
        simp only [e4, e8p] at H
        rw [cf_high H1, cf_high H4]
        linarith
      · exact absurd H (rad_contra hR)
  · -- not a `β`-cell: `β = 0`, `g = γ₄ / k > 0`
    have hb0 : betaY y1 y2 y3 y4 y5 y6 = 0 := by
      unfold betaY
      rw [if_neg hb]
    have hk : 1 ≤ kcount y1 y2 y3 y4 y5 y6 := by
      unfold kcount
      rw [if_pos hc.crit]
      have : ∀ p : Prop, ∀ _ : Decidable p, (0 : ℝ) ≤ if p then 1 else 0 := fun p _ => by
        split_ifs <;> norm_num
      linarith [this (CritY y2) inferInstance, this (CritY y3) inferInstance, this (CritY y4) inferInstance,
        this (CritY y5) inferInstance, this (CritY y6) inferInstance]
    unfold g4
    rw [hb0, add_zero]
    exact (div_pos hpos (by linarith)).le

/-- **(Q5)** from the entries. -/
theorem claimQ5_of (hG : EntriesGLF) (hGa : EntriesGLFa) (hE : EntriesQITNPEA1) (h230 : Entry0230)
    (h232 : Entry0232) (h233 : Entry0233) (h234 : Entry0234) (h238 : Entry0238) : ClaimQ5 := by
  intro y1 y2 y3 y4 y5 y6 hc hq
  exact ⟨q5a_of hG hGa hc hq, fun hα => q5b_of h230 h232 h233 h234 hc hα, fun hs => q5c_of hE h238 hc hs⟩

end Cells

end Kepler
