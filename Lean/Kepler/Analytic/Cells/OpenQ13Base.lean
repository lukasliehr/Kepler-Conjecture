import Kepler.Analytic.Cells.ClaimsC1

/-!
# (Q13): common lemmas

* The terms `8 m₁` and `(4 m₁/π) d` as the entries `OXLZLEZ 6346351218 i n` write them (with `σ₀/π` for
  `const1`; `ox8h`, `ox8q`, `ox4h`, `ox4q`).
* The boxes of the entries for `x = y²`, from bounds of `y` (`xlo_*`, `xhi_*`).
* `Q13Hyp`: the data of a configuration of (Q13) (the `β`-cell `0` = `(y₁, a₀, a₁, c₀, b₁, b₀)` and the quarters
  `j = 1, 2, 3` = `(y₁, aⱼ, aⱼ₊₁, cⱼ, bⱼ₊₁, bⱼ)`, indices mod 4), derived from the hypotheses of `ClaimQ13`
  (`q13hyp_of`): the bounds of the edges, `Σ αⱼ = 2π`, `g₀ = γ₄/2 + β₀(y₁/2) - β₀(c₀/2)` and `gⱼ = γ₄` for the
  quarters.
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-! ## The terms `8 m₁`, `(4 m₁/π) d` -/

theorem ox_tau : (4 : ℝ) * π + 20 * π * -(sol0 / π) = Ineq.tau0 := tau0_eq'

theorem ox8h : (1 : ℝ) * 8 * π * (sol0 / π) * Ineq.sqrt8 * (1 / (4 * π + 20 * π * -(sol0 / π))) * -(1 / 2) =
    -(8 * Ineq.mm1) * (1 / 2) := by
  rw [ox_tau]
  have ht : Ineq.tau0 ≠ 0 := tau0_pos'.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold Ineq.mm1
  field_simp

theorem ox8q : (1 : ℝ) * 8 * π * (sol0 / π) * Ineq.sqrt8 * -(1 / (4 * π + 20 * π * -(sol0 / π))) =
    -(8 * Ineq.mm1) := by
  rw [ox_tau]
  have ht : Ineq.tau0 ≠ 0 := tau0_pos'.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold Ineq.mm1
  field_simp

theorem ox4h (d : ℝ) :
    d * 4 * π * (sol0 / π) * Ineq.sqrt8 * (1 / (4 * π + 20 * π * -(sol0 / π))) * (1 / π) * (1 / 2) =
      4 * Ineq.mm1 / π * d * (1 / 2) := by
  rw [ox_tau]
  have ht : Ineq.tau0 ≠ 0 := tau0_pos'.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold Ineq.mm1
  field_simp

theorem ox4q (d : ℝ) :
    d * 4 * π * (sol0 / π) * Ineq.sqrt8 * (1 / (4 * π + 20 * π * -(sol0 / π))) * (1 / π) =
      4 * Ineq.mm1 / π * d := by
  rw [ox_tau]
  have ht : Ineq.tau0 ≠ 0 := tau0_pos'.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold Ineq.mm1
  field_simp

/-! ## Boxes -/

theorem hminus_pos : 0 < hminus := by
  unfold hminus
  norm_num

theorem xlo_dy {E y : ℝ} (hE : 0 ≤ E) (h : E ≤ y) : E * E ≤ y ^ 2 := by
  nlinarith [mul_self_le_mul_self hE h]

theorem xhi_dy {E y : ℝ} (hy : 0 ≤ y) (h : y ≤ E) : y ^ 2 ≤ E * E := by
  nlinarith [mul_self_le_mul_self hy h]

theorem xlo_hm {y : ℝ} (h : (2 : ℝ) * hminus ≤ y) : (2 : ℝ) * hminus * 2 * hminus ≤ y ^ 2 := by
  have := xlo_dy (by linarith [hminus_pos]) h
  linarith

theorem xlo_252 {y : ℝ} (h : (2 : ℝ) * 1.26 ≤ y) : (2 : ℝ) * 1.26 * 2 * 1.26 ≤ y ^ 2 := by
  have := xlo_dy (by norm_num) h
  linarith

theorem xlo_2 {y : ℝ} (h : (2 : ℝ) ≤ y) : (4 : ℝ) ≤ y ^ 2 := by
  nlinarith

theorem xhi_hm {y : ℝ} (hy : 0 ≤ y) (h : y ≤ (2 : ℝ) * hminus) : y ^ 2 ≤ (2 : ℝ) * hminus * 2 * hminus := by
  have := xhi_dy hy h
  linarith

theorem xhi_252 {y : ℝ} (hy : 0 ≤ y) (h : y ≤ (2 : ℝ) * 1.26) : y ^ 2 ≤ (2 : ℝ) * 1.26 * 2 * 1.26 := by
  have := xhi_dy hy h
  linarith

theorem xhi_hp {y : ℝ} (hy : 0 ≤ y) (h : y ≤ (2 : ℝ) * 1.3254) : y ^ 2 ≤ (2 : ℝ) * 1.3254 * 2 * 1.3254 := by
  have := xhi_dy hy h
  linarith

/-! ## The data of a configuration of (Q13) -/

/-- The data of (Q13) used by the record lemmas. -/
structure Q13Hyp (y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ) : Prop where
  y1lo : (2 : ℝ) * hminus ≤ y1
  y1hi : y1 ≤ (2 : ℝ) * (1.3254 : ℝ)
  c0lo : (2 : ℝ) * hminus ≤ c0
  c0hi : c0 ≤ (2 : ℝ) * (1.3254 : ℝ)
  c1lo : (2 : ℝ) ≤ c1
  c1hi : c1 ≤ (2 : ℝ) * hminus
  c2lo : (2 : ℝ) ≤ c2
  c2hi : c2 ≤ (2 : ℝ) * hminus
  c3lo : (2 : ℝ) ≤ c3
  c3hi : c3 ≤ (2 : ℝ) * hminus
  ny1 : 0 ≤ y1
  na0 : 0 ≤ a0
  na1 : 0 ≤ a1
  na2 : 0 ≤ a2
  na3 : 0 ≤ a3
  nb0 : 0 ≤ b0
  nb1 : 0 ≤ b1
  nb2 : 0 ≤ b2
  nb3 : 0 ≤ b3
  nc0 : 0 ≤ c0
  nc1 : 0 ≤ c1
  nc2 : 0 ≤ c2
  nc3 : 0 ≤ c3
  sa0 : (4 : ℝ) ≤ a0 ^ 2 ∧ a0 ^ 2 ≤ (2 : ℝ) * hminus * 2 * hminus
  sa1 : (4 : ℝ) ≤ a1 ^ 2 ∧ a1 ^ 2 ≤ (2 : ℝ) * hminus * 2 * hminus
  sa2 : (4 : ℝ) ≤ a2 ^ 2 ∧ a2 ^ 2 ≤ (2 : ℝ) * hminus * 2 * hminus
  sa3 : (4 : ℝ) ≤ a3 ^ 2 ∧ a3 ^ 2 ≤ (2 : ℝ) * hminus * 2 * hminus
  sb0 : (4 : ℝ) ≤ b0 ^ 2 ∧ b0 ^ 2 ≤ (2 : ℝ) * hminus * 2 * hminus
  sb1 : (4 : ℝ) ≤ b1 ^ 2 ∧ b1 ^ 2 ≤ (2 : ℝ) * hminus * 2 * hminus
  sb2 : (4 : ℝ) ≤ b2 ^ 2 ∧ b2 ^ 2 ≤ (2 : ℝ) * hminus * 2 * hminus
  sb3 : (4 : ℝ) ≤ b3 ^ 2 ∧ b3 ^ 2 ≤ (2 : ℝ) * hminus * 2 * hminus
  ta0 : a0 ≤ 2 * 1.26
  ta1 : a1 ≤ 2 * 1.26
  ta2 : a2 ≤ 2 * 1.26
  ta3 : a3 ≤ 2 * 1.26
  tb0 : b0 ≤ 2 * 1.26
  tb1 : b1 ≤ 2 * 1.26
  tb2 : b2 ≤ 2 * 1.26
  tb3 : b3 ≤ 2 * 1.26
  tc1 : c1 ≤ 2 * 1.26
  tc2 : c2 ≤ 2 * 1.26
  tc3 : c3 ≤ 2 * 1.26
  z0 : (2 : ℝ) ≤ (a0 + b0) / 2 ∧ (a0 + b0) / 2 ≤ (2 : ℝ) * hminus
  z1 : (2 : ℝ) ≤ (a1 + b1) / 2 ∧ (a1 + b1) / 2 ≤ (2 : ℝ) * hminus
  z2 : (2 : ℝ) ≤ (a2 + b2) / 2 ∧ (a2 + b2) / 2 ≤ (2 : ℝ) * hminus
  z3 : (2 : ℝ) ≤ (a3 + b3) / 2 ∧ (a3 + b3) / 2 ≤ (2 : ℝ) * hminus
  hsum : dihatn_x (y1 ^ 2) (a0 ^ 2) (a1 ^ 2) (c0 ^ 2) (b1 ^ 2) (b0 ^ 2) +
      dihatn_x (y1 ^ 2) (a1 ^ 2) (a2 ^ 2) (c1 ^ 2) (b2 ^ 2) (b1 ^ 2) +
      dihatn_x (y1 ^ 2) (a2 ^ 2) (a3 ^ 2) (c2 ^ 2) (b3 ^ 2) (b2 ^ 2) +
      dihatn_x (y1 ^ 2) (a3 ^ 2) (a0 ^ 2) (c3 ^ 2) (b0 ^ 2) (b3 ^ 2) = 2 * π
  g0 : g4 y1 a0 a1 c0 b1 b0 = gamma4 y1 a0 a1 c0 b1 b0 / 2 + (bump (y1 / 2) - bump (c0 / 2))
  g1 : g4 y1 a1 a2 c1 b2 b1 = gamma4 y1 a1 a2 c1 b2 b1
  g2 : g4 y1 a2 a3 c2 b3 b2 = gamma4 y1 a2 a3 c2 b3 b2
  g3 : g4 y1 a3 a0 c3 b0 b3 = gamma4 y1 a3 a0 c3 b0 b3

/-- The data of (Q13) from the hypotheses of `ClaimQ13`. -/
theorem q13hyp_of {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ}
    (h0 : Cell4 y1 a0 a1 c0 b1 b0) (h1 : Cell4 y1 a1 a2 c1 b2 b1) (h2 : Cell4 y1 a2 a3 c2 b3 b2)
    (h3 : Cell4 y1 a3 a0 c3 b0 b3)
    (hs : dih1 y1 a0 a1 c0 b1 b0 + dih1 y1 a1 a2 c1 b2 b1 + dih1 y1 a2 a3 c2 b3 b2 + dih1 y1 a3 a0 c3 b0 b3 =
      2 * π)
    (_s0 : Small a0 b0) (_s1 : Small a1 b1) (hc0 : c0 ≤ 2 * hp) (nq : ¬ Quarter a0 a1 c0 b1 b0)
    (q1 : Quarter a1 a2 c1 b2 b1) (q2 : Quarter a2 a3 c2 b3 b2) (q3 : Quarter a3 a0 c3 b0 b3) :
    Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 := by
  have hmb := hm_bounds
  have hpe : hp = 1.3254 := hp_eq
  obtain ⟨A1, A2, C1, B2, B1⟩ := q1
  obtain ⟨-, A3, C2, B3, -⟩ := q2
  obtain ⟨-, A0, C3, B0, -⟩ := q3
  have C0 : 2 * hm ≤ c0 := by
    by_contra h
    push Not at h
    exact nq ⟨A0, A1, h, B1, B0⟩
  have hy := h0.crit
  have y1hi : y1 ≤ (2 : ℝ) * (1.3254 : ℝ) := by
    have := hy.2
    rw [hpe] at this
    exact this
  have c0hi : c0 ≤ (2 : ℝ) * (1.3254 : ℝ) := by
    rw [hpe] at hc0
    exact hc0
  have la0 := h0.lo2
  have la1 := h0.lo3
  have lc0 := h0.lo4
  have lb1 := h0.lo5
  have lb0 := h0.lo6
  have la2 := h1.lo3
  have lc1 := h1.lo4
  have lb2 := h1.lo5
  have la3 := h2.lo3
  have lc2 := h2.lo4
  have lb3 := h2.lo5
  have lc3 := h3.lo4
  have na0 : 0 ≤ a0 := by linarith
  have na1 : 0 ≤ a1 := by linarith
  have na2 : 0 ≤ a2 := by linarith
  have na3 : 0 ≤ a3 := by linarith
  have nb0 : 0 ≤ b0 := by linarith
  have nb1 : 0 ≤ b1 := by linarith
  have nb2 : 0 ≤ b2 := by linarith
  have nb3 : 0 ≤ b3 := by linarith
  exact {
    y1lo := hy.1, y1hi := y1hi, c0lo := C0, c0hi := c0hi
    c1lo := lc1, c1hi := C1.le, c2lo := lc2, c2hi := C2.le, c3lo := lc3, c3hi := C3.le
    ny1 := by linarith [hy.1], na0 := na0, na1 := na1, na2 := na2, na3 := na3
    nb0 := nb0, nb1 := nb1, nb2 := nb2, nb3 := nb3
    nc0 := by linarith, nc1 := by linarith, nc2 := by linarith, nc3 := by linarith
    sa0 := ⟨bx_lo4 la0, bx_hihm na0 A0⟩, sa1 := ⟨bx_lo4 la1, bx_hihm na1 A1⟩
    sa2 := ⟨bx_lo4 la2, bx_hihm na2 A2⟩, sa3 := ⟨bx_lo4 la3, bx_hihm na3 A3⟩
    sb0 := ⟨bx_lo4 lb0, bx_hihm nb0 B0⟩, sb1 := ⟨bx_lo4 lb1, bx_hihm nb1 B1⟩
    sb2 := ⟨bx_lo4 lb2, bx_hihm nb2 B2⟩, sb3 := ⟨bx_lo4 lb3, bx_hihm nb3 B3⟩
    ta0 := lt252_of_lthm A0, ta1 := lt252_of_lthm A1, ta2 := lt252_of_lthm A2, ta3 := lt252_of_lthm A3
    tb0 := lt252_of_lthm B0, tb1 := lt252_of_lthm B1, tb2 := lt252_of_lthm B2, tb3 := lt252_of_lthm B3
    tc1 := lt252_of_lthm C1, tc2 := lt252_of_lthm C2, tc3 := lt252_of_lthm C3
    z0 := ⟨by linarith, by linarith⟩, z1 := ⟨by linarith, by linarith⟩
    z2 := ⟨by linarith, by linarith⟩, z3 := ⟨by linarith, by linarith⟩
    hsum := by unfold dih1 at hs; exact hs
    g0 := (g4_beta_ge hy A0 A1 ⟨C0, hc0⟩ B1 B0).1
    g1 := g4_quarter hy ⟨A1, A2, C1, B2, B1⟩
    g2 := g4_quarter hy ⟨A2, A3, C2, B3, B2⟩
    g3 := g4_quarter hy ⟨A3, A0, C3, B0, B3⟩ }

end Cells

end Kepler
