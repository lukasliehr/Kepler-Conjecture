import Kepler.Analytic.Cells.GenGLF
import Kepler.Analytic.Cells.ClaimsC1

/-!
# (Q9) from the entries and (Q8)

A 4-cell sharing the small leaf `ℓ = (y₁, y₂, y₆)` with a 23-cell (Section 5.7):
* a quarter: `FHBVYXZ a` (240, 241): `γ₄ > 0` or `R² > 2` or `η(ℓ) < 1.34`; `FHBVYXZ b` (242, 243):
  `γ₄ + γ₃(ℓ) > 0` or `R² > 2` or `η(ℓ) > 1.34`;
* a non-quarter with two small leaves: `QITNPEA 5400790175 a, b` (570 to 577), the same with `γ₄/2 - 0.005` and `ε`;
  `g ≥ γ₄/2 - 0.005` (a `β`-cell, or `y₄ > 2h₊` with `γ₄ > 0`).
For `η(ℓ) ≥ 1.34` the first entry applies and `g₃(ℓ) ≥ 0` (from (Q8)); for `η(ℓ) ≤ 1.34` the second, with
`g₃(ℓ) = γ₃(ℓ)` (`k₃ = 1`). The entries write `γ₃` for the simplex `(u₀, u₁, v, ξ)` (squared edges
`(y₁², y₂², 2, 2, 2, y₆²)`); `gamma3_entry_low`, `gamma3_entry_high` relabel it (`rel1` … `rel4`, `vol_rel`).
The other leaf follows by the symmetry `v₂ ↔ v₃`.
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-! ## Relabelling the 3-cell -/

theorem rel1 (A B C : ℝ) : dihatn_x A B 2 2 2 C = dihatn_x A 2 C 2 B 2 :=
  (dihatn_swapA A 2 B 2 C 2).trans (dihatn_swapB A 2 C 2 B 2)

theorem rel6 (A B C : ℝ) : dihatn_x C A 2 2 2 B = dihatn_x C 2 B 2 A 2 :=
  (dihatn_swapA C 2 A 2 B 2).trans (dihatn_swapB C 2 B 2 A 2)

theorem rel3 (A B C : ℝ) : dihatn_x 2 A B C 2 2 = dihatn_x 2 2 2 C A B :=
  (dihatn_swapB 2 2 2 C B A).trans (dihatn_swapA 2 2 2 C A B)

theorem rel4 (A B C : ℝ) : dihatn_x 2 B C A 2 2 = dihatn_x 2 2 2 A B C :=
  (dihatn_swapB 2 2 2 A C B).trans (dihatn_swapA 2 2 2 A B C)

theorem vol_rel (A B C : ℝ) : vol_x A B 2 2 2 C = vol_x 2 2 2 A B C := by
  unfold vol_x delta_x
  congr 2
  ring

/-- `γ₃` in the form of the entries, all sides `≤ 2.52`. -/
theorem gamma3_entry_low {a b c : ℝ} (na : 0 ≤ a) (nb : 0 ≤ b) (nc : 0 ≤ c) (ha : a ≤ 2 * 1.26)
    (hb : b ≤ 2 * 1.26) (hc : c ≤ 2 * 1.26) :
    gamma3 a b c = vol_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) -
      2 * (Ineq.mm1 / π) * (2 * dihatn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) + 2 * dih2atn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) +
        2 * dih6atn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) + dih3atn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) +
        dih4atn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) + (dih5atn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) - 3 * π)) +
      8 * (Ineq.mm2 / π) * (ldihatn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) + ldih2atn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) +
        ldih6atn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2)) := by
  unfold gamma3
  rw [vol_rel]
  simp only [dih2atn_x, dih3atn_x, dih4atn_x, dih5atn_x, dih6atn_x, ldihatn_x, ldih2atn_x, ldih6atn_x,
    Real.sqrt_sq na, Real.sqrt_sq nb, Real.sqrt_sq nc]
  rw [rel1, rel6, rel3, rel4, Lfun_of_le (by unfold h0; linarith), Lfun_of_le (by unfold h0; linarith),
    Lfun_of_le (by unfold h0; linarith)]
  unfold lfun h0
  ring

/-- `γ₃` in the form of the entries, the first side `≥ 2.52` (its weight `L` is `0`). -/
theorem gamma3_entry_high {a b c : ℝ} (nb : 0 ≤ b) (nc : 0 ≤ c) (ha : 2 * 1.26 ≤ a)
    (hb : b ≤ 2 * 1.26) (hc : c ≤ 2 * 1.26) :
    gamma3 a b c = vol_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) -
      2 * (Ineq.mm1 / π) * (2 * dihatn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) + 2 * dih2atn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) +
        2 * dih6atn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) + dih3atn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) +
        dih4atn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) + (dih5atn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) - 3 * π)) +
      8 * (Ineq.mm2 / π) * (ldih2atn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) + ldih6atn_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2)) := by
  unfold gamma3
  rw [vol_rel]
  simp only [dih2atn_x, dih3atn_x, dih4atn_x, dih5atn_x, dih6atn_x, ldih2atn_x, ldih6atn_x,
    Real.sqrt_sq nb, Real.sqrt_sq nc]
  rw [rel1, rel6, rel3, rel4, Lfun_of_ge (by unfold h0; linarith), Lfun_of_le (by unfold h0; linarith),
    Lfun_of_le (by unfold h0; linarith)]
  unfold lfun h0
  ring

/-- The 3-cell at a leaf is not flat: `Δ(a², b², 2, 2, 2, c²) = 2 υ(a², b², c²) - a² b² c² > 0` when
`η(a, b, c) < √2` (sides in `[2, √8)`). -/
theorem delta3_pos {a b c : ℝ} (ha : 2 ≤ a) (ha' : a < Ineq.sqrt8) (hb : 2 ≤ b) (hb' : b < Ineq.sqrt8)
    (hc : 2 ≤ c) (hc' : c < Ineq.sqrt8) (heta : eta a b c < Real.sqrt 2) :
    0 < delta_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) := by
  have hs := sqrt8_bounds
  have hid : delta_x (a ^ 2) (b ^ 2) 2 2 2 (c ^ 2) = 2 * ups_x (a ^ 2) (b ^ 2) (c ^ 2) - a ^ 2 * b ^ 2 * c ^ 2 := by
    unfold delta_x ups_x
    ring
  have hfac : ups_x (a ^ 2) (b ^ 2) (c ^ 2) = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
    unfold ups_x
    ring
  have hups : 0 < ups_x (a ^ 2) (b ^ 2) (c ^ 2) := by
    rw [hfac]
    have h1 : 0 < a + b + c := by linarith
    have h2 : 0 < -a + b + c := by linarith
    have h3 : 0 < a - b + c := by linarith
    have h4 : 0 < a + b - c := by linarith
    positivity
  unfold eta eta_x at heta
  have hnn : 0 ≤ a ^ 2 * b ^ 2 * c ^ 2 / ups_x (a ^ 2) (b ^ 2) (c ^ 2) := by positivity
  rw [Real.sqrt_lt_sqrt_iff hnn, div_lt_iff₀ hups] at heta
  rw [hid]
  linarith

theorem eta_sq_ge {e : ℝ} (h : 1.34 ≤ e) : 1.34 * 1.34 ≤ e ^ 2 := by nlinarith

theorem eta_sq_lt {e : ℝ} (h0 : 0 ≤ e) (h : e < 1.34) : e ^ 2 < 1.34 * 1.34 := by nlinarith

theorem critY_bounds {y : ℝ} (h : CritY y) : 2 ≤ y ∧ y < Ineq.sqrt8 := by
  have := hm_bounds
  have := sqrt8_bounds
  have h2 := h.2
  rw [hp_eq] at h2
  exact ⟨by linarith [h.1], by linarith⟩

/-- A small leaf has `k₃ = 1`, so `g₃ = γ₃`. -/
theorem g3_small {y1 a b : ℝ} (hc : CritY y1) (ha : a < 2 * hm) (hb : b < 2 * hm) : g3 y1 a b = gamma3 y1 a b := by
  unfold g3 k3
  rw [if_pos hc, if_neg (not_critY_of_lt ha), if_neg (not_critY_of_lt hb)]
  norm_num

/-- (Q8) gives `g₃ ≥ 0` on leaves. -/
theorem g3_nonneg_of_q8 (hQ8 : ClaimQ8) {y1 a b : ℝ} (hl : Leaf y1 a b) : 0 ≤ g3 y1 a b :=
  le_trans (mul_nonneg (by norm_num) (dl_nonneg _ _ _)) (hQ8 _ _ _ hl)

theorem cell4_leaf_l {y1 y2 y3 y4 y5 y6 : ℝ} (hc : Cell4 y1 y2 y3 y4 y5 y6) : Leaf y1 y2 y6 :=
  ⟨hc.crit, hc.lo2, hc.hi2, hc.lo6, hc.hi6, hc.eta_l⟩

/-! ## Quarters -/

/-- (Q9) for a quarter and its leaf `(y₁, y₂, y₆)`. -/
theorem q9_quarter (h240 : Entry0240) (h241 : Entry0241) (h242 : Entry0242) (h243 : Entry0243) (hQ8 : ClaimQ8)
    {y1 y2 y3 y4 y5 y6 : ℝ} (hc : Cell4 y1 y2 y3 y4 y5 y6) (hq : Quarter y2 y3 y4 y5 y6) :
    0 < g4 y1 y2 y3 y4 y5 y6 + g3 y1 y2 y6 := by
  have h := quarterBox hc hq
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h.sq
  obtain ⟨b2, b3, b4, b5, b6⟩ := h.boxes
  obtain ⟨l2, l3, l4, l5, l6⟩ := h.low
  have g3nn := g3_nonneg_of_q8 hQ8 (cell4_leaf_l hc)
  rw [g4_quarter hc.crit hq]
  have hR := hc.rad_lt
  have hen := eta_nonneg y1 y2 y6
  unfold eta at hen
  have h8 := e8 1
  have lw2 := lt252_of_lthm h.q2
  have lw6 := lt252_of_lthm h.q6
  by_cases he : 1.34 ≤ eta y1 y2 y6
  · -- `FHBVYXZ a`: `γ₄ > 0`
    unfold eta at he
    suffices 0 < gamma4 y1 y2 y3 y4 y5 y6 by linarith
    rw [gamma4_eq]
    rcases le_total y1 (2 * 1.26) with L1 | H1
    · rcases h240 _ _ _ _ _ _ ⟨bx_lohm h.c1, bx_hi252 h.n1 L1⟩ b2 b3 b4 b5 b6 with H | H | H
      · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
        rw [← cf_low L1, ← l2, ← l3, ← l4, ← l5, ← l6] at H
        simp only [e8] at H
        linarith
      · exact absurd H (rad_contra hR)
      · simp only [unit6] at H
        linarith [eta_sq_ge he]
    · rcases h241 _ _ _ _ _ _ ⟨bx_lo252 H1, bx_hihp h.n1 h.c2⟩ b2 b3 b4 b5 b6 with H | H | H
      · simp only [unit6, s2, s3, s4, s5, s6] at H
        rw [← l2, ← l3, ← l4, ← l5, ← l6] at H
        simp only [e4, e8] at H
        rw [cf_high H1]
        linarith
      · exact absurd H (rad_contra hR)
      · simp only [unit6] at H
        linarith [eta_sq_ge he]
  · -- `FHBVYXZ b`: `γ₄ + γ₃ > 0`
    push Not at he
    unfold eta at he
    rw [g3_small hc.crit h.q2 h.q6, gamma4_eq]
    rcases le_total y1 (2 * 1.26) with L1 | H1
    · rcases h242 _ _ _ _ _ _ ⟨bx_lohm h.c1, bx_hi252 h.n1 L1⟩ b2 b3 b4 b5 b6 with H | H | H
      · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
        rw [← cf_low L1, ← l2, ← l3, ← l4, ← l5, ← l6] at H
        simp only [e8] at H
        have hγ := gamma3_entry_low h.n1 h.n2 h.n6 L1 lw2 lw6
        linarith
      · exact absurd H (rad_contra hR)
      · simp only [unit6] at H
        linarith [eta_sq_lt hen he]
    · rcases h243 _ _ _ _ _ _ ⟨bx_lo252 H1, bx_hihp h.n1 h.c2⟩ b2 b3 b4 b5 b6 with H | H | H | H
      · exact absurd H (not_le.mpr (delta3_pos (critY_bounds hc.crit).1 (critY_bounds hc.crit).2 hc.lo2 hc.hi2
          hc.lo6 hc.hi6 hc.eta_l))
      · simp only [unit6, s2, s3, s4, s5, s6] at H
        rw [← l2, ← l3, ← l4, ← l5, ← l6] at H
        simp only [e4, e8] at H
        rw [cf_high H1]
        have hγ := gamma3_entry_high h.n2 h.n6 H1 lw2 lw6
        linarith
      · exact absurd H (rad_contra hR)
      · simp only [unit6] at H
        linarith [eta_sq_lt hen he]

/-! ## Non-quarters with two small leaves -/

/-- `g ≥ γ₄/2 - 0.005` for a non-quarter with two small leaves. -/
theorem g4_ge_half (hG : EntriesGLF) {y1 y2 y3 y4 y5 y6 : ℝ} (hc : Cell4 y1 y2 y3 y4 y5 y6)
    (hq : ¬ Quarter y2 y3 y4 y5 y6) (hs1 : Small y2 y6) (hs2 : Small y3 y5) :
    gamma4 y1 y2 y3 y4 y5 y6 / 2 - 0.005 ≤ g4 y1 y2 y3 y4 y5 y6 := by
  obtain ⟨q2, q6⟩ := hs1
  obtain ⟨q3, q5⟩ := hs2
  have hy4 : 2 * hm ≤ y4 := by
    by_contra h
    push Not at h
    exact hq ⟨q2, q3, h, q5, q6⟩
  rcases le_or_gt y4 (2 * hp) with h4 | h4
  · exact (g4_beta_ge hc.crit q2 q3 ⟨hy4, h4⟩ q5 q6).2
  · rw [g4_super4 hc.crit q2 q3 h4 q5 q6]
    have := gamma4_pos_of_nonquarter hG hc hq
    linarith

/-- (Q9) for a non-quarter with two small leaves and its leaf `(y₁, y₂, y₆)`. -/
theorem q9_nonquarter (h570 : Entry0570) (h571 : Entry0571) (h572 : Entry0572) (h573 : Entry0573)
    (h574 : Entry0574) (h575 : Entry0575) (h576 : Entry0576) (h577 : Entry0577) (hG : EntriesGLF)
    (hQ8 : ClaimQ8) {y1 y2 y3 y4 y5 y6 : ℝ} (hc : Cell4 y1 y2 y3 y4 y5 y6) (hq : ¬ Quarter y2 y3 y4 y5 y6)
    (hs1 : Small y2 y6) (hs2 : Small y3 y5) : eps < g4 y1 y2 y3 y4 y5 y6 + g3 y1 y2 y6 := by
  have hhalf := g4_ge_half hG hc hq hs1 hs2
  obtain ⟨q2, q6⟩ := hs1
  obtain ⟨q3, q5⟩ := hs2
  have hy4 : 2 * hm ≤ y4 := by
    by_contra h
    push Not at h
    exact hq ⟨q2, q3, h, q5, q6⟩
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cell4_nonneg hc
  have s1 := Real.sqrt_sq n1
  have s2 := Real.sqrt_sq n2
  have s3 := Real.sqrt_sq n3
  have s4 := Real.sqrt_sq n4
  have s5 := Real.sqrt_sq n5
  have s6 := Real.sqrt_sq n6
  have c1 := hc.crit.1
  have c2 := hc.crit.2
  have hR := hc.rad_lt
  have heps : eps = 0.0057 := rfl
  have g3nn := g3_nonneg_of_q8 hQ8 (cell4_leaf_l hc)
  have hen := eta_nonneg y1 y2 y6
  unfold eta at hen
  have lw2 := lt252_of_lthm q2
  have lw3 := lt252_of_lthm q3
  have lw5 := lt252_of_lthm q5
  have lw6 := lt252_of_lthm q6
  have b2 : (4 : ℝ) ≤ y2 ^ 2 ∧ y2 ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hc.lo2, bx_hihm n2 q2⟩
  have b3 : (4 : ℝ) ≤ y3 ^ 2 ∧ y3 ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hc.lo3, bx_hihm n3 q3⟩
  have b5 : (4 : ℝ) ≤ y5 ^ 2 ∧ y5 ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hc.lo5, bx_hihm n5 q5⟩
  have b6 : (4 : ℝ) ≤ y6 ^ 2 ∧ y6 ^ 2 ≤ 2 * hminus * 2 * hminus := ⟨bx_lo4 hc.lo6, bx_hihm n6 q6⟩
  rw [gamma4_eq] at hhalf
  by_cases he : 1.34 ≤ eta y1 y2 y6
  · -- `QITNPEA 5400790175 a`: `γ₄/2 - 0.005 > ε`
    unfold eta at he
    suffices eps < gamma4 y1 y2 y3 y4 y5 y6 / 2 - 0.005 by
      rw [gamma4_eq] at this
      linarith
    rw [gamma4_eq]
    rcases le_total y1 (2 * 1.26) with L1 | H1 <;> rcases le_total y4 (2 * 1.26) with L4 | H4
    · rcases h570 _ _ _ _ _ _ ⟨bx_lohm c1, bx_hi252 n1 L1⟩ b2 b3 ⟨bx_lohm hy4, bx_hi252 n4 L4⟩ b5 b6
        with H | H | H
      · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
        rw [← cf_low L1, ← cf_low lw2, ← cf_low lw3, ← cf_low L4, ← cf_low lw5, ← cf_low lw6] at H
        simp only [e8p] at H
        linarith
      · exact absurd H (rad_contra hR)
      · simp only [unit6] at H
        linarith [eta_sq_ge he]
    · rcases h571 _ _ _ _ _ _ ⟨bx_lohm c1, bx_hi252 n1 L1⟩ b2 b3 ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ b5 b6
        with H | H | H
      · simp only [unit6, s1, s2, s3, s5, s6] at H
        rw [← cf_low L1, ← cf_low lw2, ← cf_low lw3, ← cf_low lw5, ← cf_low lw6] at H
        simp only [e4, e8p] at H
        rw [cf_high H4]
        linarith
      · exact absurd H (rad_contra hR)
      · simp only [unit6] at H
        linarith [eta_sq_ge he]
    · rcases h572 _ _ _ _ _ _ ⟨bx_lo252 H1, bx_hihp n1 c2⟩ b2 b3 ⟨bx_lohm hy4, bx_hi252 n4 L4⟩ b5 b6
        with H | H | H
      · simp only [unit6, s2, s3, s4, s5, s6] at H
        rw [← cf_low lw2, ← cf_low lw3, ← cf_low L4, ← cf_low lw5, ← cf_low lw6] at H
        simp only [e4, e8p] at H
        rw [cf_high H1]
        linarith
      · exact absurd H (rad_contra hR)
      · simp only [unit6] at H
        linarith [eta_sq_ge he]
    · rcases h573 _ _ _ _ _ _ ⟨bx_lo252 H1, bx_hihp n1 c2⟩ b2 b3 ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ b5 b6
        with H | H | H
      · simp only [unit6, s2, s3, s5, s6] at H
        rw [← cf_low lw2, ← cf_low lw3, ← cf_low lw5, ← cf_low lw6] at H
        simp only [e4, e8p] at H
        rw [cf_high H1, cf_high H4]
        linarith
      · exact absurd H (rad_contra hR)
      · simp only [unit6] at H
        linarith [eta_sq_ge he]
  · -- `QITNPEA 5400790175 b`: `γ₄/2 - 0.005 + γ₃ > ε`
    push Not at he
    unfold eta at he
    rw [g3_small hc.crit q2 q6]
    rcases le_total y1 (2 * 1.26) with L1 | H1 <;> rcases le_total y4 (2 * 1.26) with L4 | H4
    · rcases h574 _ _ _ _ _ _ ⟨bx_lohm c1, bx_hi252 n1 L1⟩ b2 b3 ⟨bx_lohm hy4, bx_hi252 n4 L4⟩ b5 b6
        with H | H | H
      · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
        rw [← cf_low L1, ← cf_low lw2, ← cf_low lw3, ← cf_low L4, ← cf_low lw5, ← cf_low lw6] at H
        simp only [e8p] at H
        have hγ := gamma3_entry_low n1 n2 n6 L1 lw2 lw6
        linarith
      · exact absurd H (rad_contra hR)
      · simp only [unit6] at H
        linarith [eta_sq_lt hen he]
    · rcases h575 _ _ _ _ _ _ ⟨bx_lohm c1, bx_hi252 n1 L1⟩ b2 b3 ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ b5 b6
        with H | H | H
      · simp only [unit6, s1, s2, s3, s5, s6] at H
        rw [← cf_low L1, ← cf_low lw2, ← cf_low lw3, ← cf_low lw5, ← cf_low lw6] at H
        simp only [e4, e8p] at H
        rw [cf_high H4] at hhalf
        have hγ := gamma3_entry_low n1 n2 n6 L1 lw2 lw6
        linarith
      · exact absurd H (rad_contra hR)
      · simp only [unit6] at H
        linarith [eta_sq_lt hen he]
    · rcases h576 _ _ _ _ _ _ ⟨bx_lo252 H1, bx_hihp n1 c2⟩ b2 b3 ⟨bx_lohm hy4, bx_hi252 n4 L4⟩ b5 b6
        with H | H | H | H
      · exact absurd H (not_le.mpr (delta3_pos (critY_bounds hc.crit).1 (critY_bounds hc.crit).2 hc.lo2 hc.hi2
          hc.lo6 hc.hi6 hc.eta_l))
      · simp only [unit6, s2, s3, s4, s5, s6] at H
        rw [← cf_low lw2, ← cf_low lw3, ← cf_low L4, ← cf_low lw5, ← cf_low lw6] at H
        simp only [e4, e8p] at H
        rw [cf_high H1] at hhalf
        have hγ := gamma3_entry_high n2 n6 H1 lw2 lw6
        linarith
      · exact absurd H (rad_contra hR)
      · simp only [unit6] at H
        linarith [eta_sq_lt hen he]
    · rcases h577 _ _ _ _ _ _ ⟨bx_lo252 H1, bx_hihp n1 c2⟩ b2 b3 ⟨bx_lo252 H4, bx_hi8 n4 hc.hi4⟩ b5 b6
        with H | H | H | H
      · exact absurd H (not_le.mpr (delta3_pos (critY_bounds hc.crit).1 (critY_bounds hc.crit).2 hc.lo2 hc.hi2
          hc.lo6 hc.hi6 hc.eta_l))
      · simp only [unit6, s2, s3, s5, s6] at H
        rw [← cf_low lw2, ← cf_low lw3, ← cf_low lw5, ← cf_low lw6] at H
        simp only [e4, e8p] at H
        rw [cf_high H1, cf_high H4] at hhalf
        have hγ := gamma3_entry_high n2 n6 H1 lw2 lw6
        linarith
      · exact absurd H (rad_contra hR)
      · simp only [unit6] at H
        linarith [eta_sq_lt hen he]

/-- **(Q9)** from `FHBVYXZ a, b`, `QITNPEA 5400790175 a, b`, `GLFVCVK4 2477216213` and (Q8). -/
theorem claimQ9_of (h240 : Entry0240) (h241 : Entry0241) (h242 : Entry0242) (h243 : Entry0243)
    (h570 : Entry0570) (h571 : Entry0571) (h572 : Entry0572) (h573 : Entry0573) (h574 : Entry0574)
    (h575 : Entry0575) (h576 : Entry0576) (h577 : Entry0577) (hG : EntriesGLF) (hQ8 : ClaimQ8) : ClaimQ9 := by
  intro y1 y2 y3 y4 y5 y6 hc
  refine ⟨fun hq => ⟨q9_quarter h240 h241 h242 h243 hQ8 hc hq, ?_⟩, fun hq hs1 hs2 =>
    ⟨q9_nonquarter h570 h571 h572 h573 h574 h575 h576 h577 hG hQ8 hc hq hs1 hs2, ?_⟩⟩
  · have := q9_quarter h240 h241 h242 h243 hQ8 (cell4_swap23 hc) (quarter_swap23 hq)
    rwa [g4_swap23] at this
  · have := q9_nonquarter h570 h571 h572 h573 h574 h575 h576 h577 hG hQ8 (cell4_swap23 hc)
      (fun h => hq (quarter_swap23 h)) hs2 hs1
    rwa [g4_swap23] at this

end Cells

end Kepler
