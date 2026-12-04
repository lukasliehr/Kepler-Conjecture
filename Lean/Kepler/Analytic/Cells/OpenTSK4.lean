import Kepler.Analytic.Cells.OpenSym

/-!
# Computation `TSKAJXY` for 4-cells

Section 5.7: by symmetry (`tsk4_wlog`) `y₁ = max yᵢ` and `y₂ = max (y₂, y₃, y₅, y₆)`. The entries:
`TSKAJXY-RIBCYXU sharp` (`Corner0`), `RIBCYXU sym` (636), `TADIAMB` (637), `IYOUOBF sym` (635),
`IYOUOBF sharp v2` (`Corner1`, 807, 808), `WKGUESB sym` (638), `XLLIPLS` (639), and for `y₁, y₄ ≥ 2.8`,
`y₂, y₃, y₅, y₆ ≤ 2.01` the rescaled form: `GXSABWC DIV` (634, `G₄ ≥ 0` or `Δ < 0`), `eulerA` (641, `a > 0` at
`v₀`, applied after renumbering at every vertex) and `delta_x4` (640, `Δ₄ > 0`, applied along the edges
`y₂, y₃, y₅, y₆`). There `γ₄ = √Δ · G₄` (`gamma4_rescaled`): the solid angles by Eriksson's formula, the dihedral
angles along `y₂, y₃, y₅, y₆` rescaled, and the edges `y₁, y₄ ≥ 2h₀` have weight `L = 0`.
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-! ## Boxes -/

theorem bx_lo2001 {y : ℝ} (h : 2.001 ≤ y) : (2.001 : ℝ) * 2.001 ≤ y ^ 2 := by nlinarith

theorem bx_hi2001 {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ 2.001) : y ^ 2 ≤ (2.001 : ℝ) * 2.001 := by nlinarith

theorem bx_lo28 {y : ℝ} (h : 2.8 ≤ y) : (2.8 : ℝ) * 2.8 ≤ y ^ 2 := by nlinarith

theorem bx_hi28 {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ 2.8) : y ^ 2 ≤ (2.8 : ℝ) * 2.8 := by nlinarith

/-! ## The constants of `GXSABWC DIV` -/

theorem k6tau : (6 : ℝ) * 4 * π + 6 * 20 * π * -const1 = 6 * Ineq.tau0 := by
  rw [← tau0_eq']
  ring

theorem ksol (u : ℝ) :
    u * 2 * π * const1 * Ineq.sqrt8 * (1 / (4 * π + 20 * π * -const1)) * (1 / π) = 2 * Ineq.mm1 / π * u := by
  rw [tau0_eq']
  have ht : Ineq.tau0 ≠ 0 := tau0_pos'.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold const1 Ineq.mm1
  field_simp

theorem kl1 (u : ℝ) :
    u * 8 * 6 * π * const1 * 0.5 * Ineq.sqrt8 * (1 / (6 * 4 * π + 6 * 20 * π * -const1)) * -(1 / π) =
      -(4 * Ineq.mm1 / π) * u := by
  rw [k6tau]
  have ht : Ineq.tau0 ≠ 0 := tau0_pos'.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold const1 Ineq.mm1
  field_simp
  ring

theorem kl2 (u : ℝ) :
    u * 8 * π * 0.5 * Ineq.sqrt8 * (1 / (6 * 4 * π + 6 * 20 * π * -const1)) * (1 / π) =
      (4 * Ineq.mm1 / π - 8 * Ineq.mm2 / π) * u := by
  rw [k6tau]
  have ht : Ineq.tau0 ≠ 0 := tau0_pos'.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold Ineq.mm1 Ineq.mm2 Ineq.sqrt2
  rw [sqrt8_eq_two_sqrt2]
  field_simp
  ring

/-- `GXSABWC DIV` in the form `G₄ ≥ 0`. -/
theorem g4div_of_634 (h634 : Entry0634) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : (2.8 : ℝ) * 2.8 ≤ x1 ∧ x1 ≤ 8)
    (b2 : (4 : ℝ) ≤ x2 ∧ x2 ≤ (2.01 : ℝ) * 2.01) (b3 : (4 : ℝ) ≤ x3 ∧ x3 ≤ (2.01 : ℝ) * 2.01)
    (b4 : (2.8 : ℝ) * 2.8 ≤ x4 ∧ x4 ≤ 8) (b5 : (4 : ℝ) ≤ x5 ∧ x5 ≤ (2.01 : ℝ) * 2.01)
    (b6 : (4 : ℝ) ≤ x6 ∧ x6 ≤ (2.01 : ℝ) * 2.01) (hΔ : 0 < delta_x x1 x2 x3 x4 x5 x6) :
    0 ≤ 1 / 12 - 2 * Ineq.mm1 / π * (sol_euler_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 +
        sol_euler156_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 + sol_euler246_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 +
        sol_euler345_x_div_sqrtdelta x1 x2 x3 x4 x5 x6) +
      8 * Ineq.mm2 / π * (ldih2_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 +
        ldih3_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 + ldih5_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 +
        ldih6_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6) := by
  rcases h634 x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6 with H | H
  · simp only [unit6, ksol, kl1, kl2] at H
    linarith
  · linarith

/-! ## The rescaled case -/

/-- `λ > 0` at a vertex of a simplex with edges in `[2, √8]`. -/
theorem lam_tet {p q r u t s : ℝ} (hp : 2 ≤ p) (hp' : p ≤ Ineq.sqrt8) (hq : 2 ≤ q) (hq' : q ≤ Ineq.sqrt8)
    (hr : 2 ≤ r) (hr' : r ≤ Ineq.sqrt8) (hu : 2 ≤ u) (ht : 2 ≤ t) (hs : 2 ≤ s) :
    0 < (u ^ 2 - (Real.sqrt (p ^ 2) - Real.sqrt (q ^ 2)) ^ 2) *
      (t ^ 2 - (Real.sqrt (p ^ 2) - Real.sqrt (r ^ 2)) ^ 2) *
      (s ^ 2 - (Real.sqrt (q ^ 2) - Real.sqrt (r ^ 2)) ^ 2) := by
  rw [Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)]
  exact mul_pos (mul_pos (tri_sq_pos hp hp' hq hq' hu) (tri_sq_pos hp hp' hr hr' ht)) (tri_sq_pos hq hq' hr hr' hs)

/-- **`γ₄ = √Δ · G₄`** for `y₁, y₄ ∈ [2.8, √8]`, `y₂, y₃, y₅, y₆ ∈ [2, 2.01]`. -/
theorem gamma4_rescaled (h640 : Entry0640) (h641 : Entry0641) {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy : TskHyp y1 y2 y3 y4 y5 y6) (h1 : 2.8 ≤ y1) (h4 : 2.8 ≤ y4) (h2 : y2 ≤ 2.01) (h3 : y3 ≤ 2.01)
    (h5 : y5 ≤ 2.01) (h6 : y6 ≤ 2.01) :
    gamma4 y1 y2 y3 y4 y5 y6 = Real.sqrt (delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) *
      (1 / 12 - 2 * Ineq.mm1 / π *
        (sol_euler_x_div_sqrtdelta (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
          sol_euler156_x_div_sqrtdelta (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
          sol_euler246_x_div_sqrtdelta (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
          sol_euler345_x_div_sqrtdelta (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) +
        8 * Ineq.mm2 / π *
          (ldih2_x_div_sqrtdelta_posbranch (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
            ldih3_x_div_sqrtdelta_posbranch (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
            ldih5_x_div_sqrtdelta_posbranch (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
            ldih6_x_div_sqrtdelta_posbranch (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2))) := by
  have n1 : 0 < y1 := by linarith [hy.l1]
  have n2 : 0 < y2 := by linarith [hy.l2]
  have n3 : 0 < y3 := by linarith [hy.l3]
  have n4 : 0 < y4 := by linarith [hy.l4]
  have n5 : 0 < y5 := by linarith [hy.l5]
  have n6 : 0 < y6 := by linarith [hy.l6]
  have X1 : 0 < y1 ^ 2 := by positivity
  have X2 : 0 < y2 ^ 2 := by positivity
  have X3 : 0 < y3 ^ 2 := by positivity
  have X4 : 0 < y4 ^ 2 := by positivity
  have X5 : 0 < y5 ^ 2 := by positivity
  have X6 : 0 < y6 ^ 2 := by positivity
  have hΔ : 0 < delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := hy.dpos
  have hs8 := sqrt8_bounds
  -- the boxes of 640, 641
  have bl1 : (2.8 : ℝ) * 2.8 ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ 8 := ⟨bx_lo28 h1, bx_hi8' n1.le hy.u1⟩
  have bl4 : (2.8 : ℝ) * 2.8 ≤ y4 ^ 2 ∧ y4 ^ 2 ≤ 8 := ⟨bx_lo28 h4, bx_hi8' n4.le hy.u4⟩
  have bs2 : (4 : ℝ) ≤ y2 ^ 2 ∧ y2 ^ 2 ≤ (2.01 : ℝ) * 2.01 := ⟨bx_lo4 hy.l2, bx_hi201 n2.le h2⟩
  have bs3 : (4 : ℝ) ≤ y3 ^ 2 ∧ y3 ^ 2 ≤ (2.01 : ℝ) * 2.01 := ⟨bx_lo4 hy.l3, bx_hi201 n3.le h3⟩
  have bs5 : (4 : ℝ) ≤ y5 ^ 2 ∧ y5 ^ 2 ≤ (2.01 : ℝ) * 2.01 := ⟨bx_lo4 hy.l5, bx_hi201 n5.le h5⟩
  have bs6 : (4 : ℝ) ≤ y6 ^ 2 ∧ y6 ^ 2 ≤ (2.01 : ℝ) * 2.01 := ⟨bx_lo4 hy.l6, bx_hi201 n6.le h6⟩
  -- `Δ` of the renumbered simplices
  have dT1 : delta_x (y6 ^ 2) (y1 ^ 2) (y5 ^ 2) (y3 ^ 2) (y4 ^ 2) (y2 ^ 2) =
      delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := by unfold delta_x; ring
  have dT2 : delta_x (y4 ^ 2) (y2 ^ 2) (y6 ^ 2) (y1 ^ 2) (y5 ^ 2) (y3 ^ 2) =
      delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := by unfold delta_x; ring
  have dT3 : delta_x (y5 ^ 2) (y3 ^ 2) (y4 ^ 2) (y2 ^ 2) (y6 ^ 2) (y1 ^ 2) =
      delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := by unfold delta_x; ring
  have dP2 := odelta_perm2 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)
  have dP3 := odelta_perm3 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)
  -- `a > 0` at the four vertices (`TSKAJXY-eulerA` after renumbering)
  have A0 := h641 _ _ _ _ _ _ bl1 bs2 bs3 bl4 bs5 bs6
  have A1 := h641 _ _ _ _ _ _ bl1 bs5 bs6 bl4 bs2 bs3
  have A2 := h641 _ _ _ _ _ _ bl4 bs2 bs6 bl1 bs5 bs3
  have A3 := h641 _ _ _ _ _ _ bl4 bs5 bs3 bl1 bs2 bs6
  have eA1 : eulerA_x (y6 ^ 2) (y1 ^ 2) (y5 ^ 2) (y3 ^ 2) (y4 ^ 2) (y2 ^ 2) =
      eulerA_x (y1 ^ 2) (y5 ^ 2) (y6 ^ 2) (y4 ^ 2) (y2 ^ 2) (y3 ^ 2) := by unfold eulerA_x; ring
  have eA3 : eulerA_x (y5 ^ 2) (y3 ^ 2) (y4 ^ 2) (y2 ^ 2) (y6 ^ 2) (y1 ^ 2) =
      eulerA_x (y4 ^ 2) (y5 ^ 2) (y3 ^ 2) (y1 ^ 2) (y2 ^ 2) (y6 ^ 2) := by unfold eulerA_x; ring
  -- `Δ₄ > 0` along `y₂, y₃, y₅, y₆` (`TSKAJXY-delta_x4` after renumbering)
  have E2 := h640 _ _ _ _ _ _ bs2 bs3 bl1 bs5 bs6 bl4
  have E3 := h640 _ _ _ _ _ _ bs3 bs2 bl1 bs6 bs5 bl4
  have E5 := h640 _ _ _ _ _ _ bs5 bs3 bl4 bs2 bs6 bl1
  have E6 := h640 _ _ _ _ _ _ bs6 bs5 bl1 bs3 bs2 bl4
  rw [delta_x4_swapA] at E3
  rw [delta_x4_swapA] at E6
  -- Eriksson's formula at the four vertices
  have S0 := sol_eriksson X1 X2 X3 hΔ (by linarith [A0])
    (lam_tet hy.l1 hy.u1 hy.l2 hy.u2 hy.l3 hy.u3 hy.l6 hy.l5 hy.l4)
  have S1 := sol_eriksson (x1 := y6 ^ 2) (x2 := y1 ^ 2) (x3 := y5 ^ 2) (x4 := y3 ^ 2) (x5 := y4 ^ 2)
    (x6 := y2 ^ 2) X6 X1 X5 (by rw [dT1]; exact hΔ) (by rw [eA1]; linarith [A1])
    (lam_tet hy.l6 hy.u6 hy.l1 hy.u1 hy.l5 hy.u5 hy.l2 hy.l4 hy.l3)
  have S2 := sol_eriksson (x1 := y4 ^ 2) (x2 := y2 ^ 2) (x3 := y6 ^ 2) (x4 := y1 ^ 2) (x5 := y5 ^ 2)
    (x6 := y3 ^ 2) X4 X2 X6 (by rw [dT2]; exact hΔ) (by linarith [A2])
    (lam_tet hy.l4 hy.u4 hy.l2 hy.u2 hy.l6 hy.u6 hy.l3 hy.l5 hy.l1)
  have S3 := sol_eriksson (x1 := y5 ^ 2) (x2 := y3 ^ 2) (x3 := y4 ^ 2) (x4 := y2 ^ 2) (x5 := y6 ^ 2)
    (x6 := y1 ^ 2) X5 X3 X4 (by rw [dT3]; exact hΔ) (by rw [eA3]; linarith [A3])
    (lam_tet hy.l5 hy.u5 hy.l3 hy.u3 hy.l4 hy.u4 hy.l1 hy.l6 hy.l2)
  rw [dT1] at S1
  rw [dT2] at S2
  rw [dT3] at S3
  -- the vertex sums of `γ₄` as solid angles of the renumbered simplices
  have V1 : dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
      dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
      dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) - π =
      solA (y6 ^ 2) (y1 ^ 2) (y5 ^ 2) (y3 ^ 2) (y4 ^ 2) (y2 ^ 2) := by
    unfold solA dih2atn_x dih3atn_x dih5atn_x dih6atn_x
    rw [dihatn_swapAB (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2),
      dihatn_swapAB (y5 ^ 2) (y3 ^ 2) (y4 ^ 2) (y2 ^ 2) (y6 ^ 2) (y1 ^ 2)]
    ring
  have V2 : dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
      dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
      dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) - π =
      solA (y4 ^ 2) (y2 ^ 2) (y6 ^ 2) (y1 ^ 2) (y5 ^ 2) (y3 ^ 2) := by
    unfold solA dih2atn_x dih3atn_x dih4atn_x dih6atn_x
    rw [dihatn_swapAB (y2 ^ 2) (y3 ^ 2) (y1 ^ 2) (y5 ^ 2) (y6 ^ 2) (y4 ^ 2),
      dihatn_swapAB (y6 ^ 2) (y1 ^ 2) (y5 ^ 2) (y3 ^ 2) (y4 ^ 2) (y2 ^ 2)]
    ring
  have V3 : dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
      dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
      dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) - π =
      solA (y5 ^ 2) (y3 ^ 2) (y4 ^ 2) (y2 ^ 2) (y6 ^ 2) (y1 ^ 2) := by
    unfold solA dih2atn_x dih3atn_x dih4atn_x dih5atn_x
    rw [dihatn_swapAB (y3 ^ 2) (y1 ^ 2) (y2 ^ 2) (y6 ^ 2) (y4 ^ 2) (y5 ^ 2),
      dihatn_swapAB (y4 ^ 2) (y2 ^ 2) (y6 ^ 2) (y1 ^ 2) (y5 ^ 2) (y3 ^ 2)]
    ring
  -- the dihedral angles along `y₂, y₃, y₅, y₆`
  have D2 : dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) =
      Real.sqrt (delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) *
        dih_x_div_sqrtdelta_posbranch (y2 ^ 2) (y3 ^ 2) (y1 ^ 2) (y5 ^ 2) (y6 ^ 2) (y4 ^ 2) := by
    unfold dih2atn_x
    rw [dihatn_rescaled (x2 := y3 ^ 2) (x3 := y1 ^ 2) (x4 := y5 ^ 2) (x5 := y6 ^ 2) (x6 := y4 ^ 2) X2
      (by rw [dP2]; exact hΔ) (by linarith [E2]), dP2]
  have D3 : dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) =
      Real.sqrt (delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) *
        dih_x_div_sqrtdelta_posbranch (y3 ^ 2) (y1 ^ 2) (y2 ^ 2) (y6 ^ 2) (y4 ^ 2) (y5 ^ 2) := by
    unfold dih3atn_x
    rw [dihatn_rescaled (x2 := y1 ^ 2) (x3 := y2 ^ 2) (x4 := y6 ^ 2) (x5 := y4 ^ 2) (x6 := y5 ^ 2) X3
      (by rw [dP3]; exact hΔ) (by linarith [E3]), dP3]
  have D5 : dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) =
      Real.sqrt (delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) *
        dih_x_div_sqrtdelta_posbranch (y5 ^ 2) (y3 ^ 2) (y4 ^ 2) (y2 ^ 2) (y6 ^ 2) (y1 ^ 2) := by
    unfold dih5atn_x
    rw [dihatn_rescaled (x2 := y3 ^ 2) (x3 := y4 ^ 2) (x4 := y2 ^ 2) (x5 := y6 ^ 2) (x6 := y1 ^ 2) X5
      (by rw [dT3]; exact hΔ) (by linarith [E5]), dT3]
  have D6 : dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) =
      Real.sqrt (delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) *
        dih_x_div_sqrtdelta_posbranch (y6 ^ 2) (y1 ^ 2) (y5 ^ 2) (y3 ^ 2) (y4 ^ 2) (y2 ^ 2) := by
    unfold dih6atn_x
    rw [dihatn_rescaled (x2 := y1 ^ 2) (x3 := y5 ^ 2) (x4 := y3 ^ 2) (x5 := y4 ^ 2) (x6 := y2 ^ 2) X6
      (by rw [dT1]; exact hΔ) (by linarith [E6]), dT1]
  -- the weights
  have L1 : Lfun (y1 / 2) = 0 := Lfun_of_ge (by unfold h0; linarith)
  have L4 : Lfun (y4 / 2) = 0 := Lfun_of_ge (by unfold h0; linarith)
  have hL : ∀ y : ℝ, 0 < y → y ≤ 2.01 → Lfun (y / 2) = lfun (Real.sqrt (y ^ 2) / 2) := by
    intro y hy0 hy1
    rw [Lfun_of_le (by unfold h0; linarith), Real.sqrt_sq hy0.le]
    unfold h0 lfun
    ring
  have hg : gamma4 y1 y2 y3 y4 y5 y6 = vol_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) -
      2 * Ineq.mm1 / π * (solA (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
        solA (y6 ^ 2) (y1 ^ 2) (y5 ^ 2) (y3 ^ 2) (y4 ^ 2) (y2 ^ 2) +
        solA (y4 ^ 2) (y2 ^ 2) (y6 ^ 2) (y1 ^ 2) (y5 ^ 2) (y3 ^ 2) +
        solA (y5 ^ 2) (y3 ^ 2) (y4 ^ 2) (y2 ^ 2) (y6 ^ 2) (y1 ^ 2)) +
      8 * Ineq.mm2 / π * (dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * Lfun (y2 / 2) +
        dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * Lfun (y3 / 2) +
        dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * Lfun (y5 / 2) +
        dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * Lfun (y6 / 2)) := by
    rw [← V1, ← V2, ← V3]
    unfold gamma4 solA
    rw [L1, L4]
    ring
  rw [hg, S0, S1, S2, S3, D2, D3, D5, D6, hL y2 n2 h2, hL y3 n3 h3, hL y5 n5 h5, hL y6 n6 h6]
  unfold vol_x sol_euler156_x_div_sqrtdelta sol_euler246_x_div_sqrtdelta sol_euler345_x_div_sqrtdelta
    ldih2_x_div_sqrtdelta_posbranch ldih3_x_div_sqrtdelta_posbranch ldih5_x_div_sqrtdelta_posbranch
    ldih6_x_div_sqrtdelta_posbranch
  ring

/-! ## The cases -/

theorem not_crit_cases {y : ℝ} (h : ¬ CritY y) : y < 2 * hm ∨ 2 * hp < y := by
  by_contra hh
  push Not at hh
  exact h ⟨hh.1, hh.2⟩

/-- The main case: `y₁ = max yᵢ`, `y₂ = max (y₂, y₃, y₅, y₆)`. -/
theorem tsk4_main (h634 : Entry0634) (h635 : Entry0635) (h636 : Entry0636) (h637 : Entry0637)
    (h638 : Entry0638) (h639 : Entry0639) (h640 : Entry0640) (h641 : Entry0641) (h807 : Entry0807)
    (h808 : Entry0808) (c0 : Corner0) (c1 : Corner1) {y1 y2 y3 y4 y5 y6 : ℝ}
    (m2 : y2 ≤ y1) (m3 : y3 ≤ y1) (m4 : y4 ≤ y1) (m5 : y5 ≤ y1) (m6 : y6 ≤ y1)
    (k3 : y3 ≤ y2) (k5 : y5 ≤ y2) (k6 : y6 ≤ y2) (hy : TskHyp y1 y2 y3 y4 y5 y6) :
    0 ≤ gamma4 y1 y2 y3 y4 y5 y6 := by
  have hmb := hm_bounds
  have hpe := hp_eq
  have hs8 := sqrt8_bounds
  have n1 : 0 ≤ y1 := by linarith [hy.l1]
  have n2 : 0 ≤ y2 := by linarith [hy.l2]
  have n3 : 0 ≤ y3 := by linarith [hy.l3]
  have n4 : 0 ≤ y4 := by linarith [hy.l4]
  have n5 : 0 ≤ y5 := by linarith [hy.l5]
  have n6 : 0 ≤ y6 := by linarith [hy.l6]
  have s1 := Real.sqrt_sq n1
  have s2 := Real.sqrt_sq n2
  have s3 := Real.sqrt_sq n3
  have s4 := Real.sqrt_sq n4
  have s5 := Real.sqrt_sq n5
  have s6 := Real.sqrt_sq n6
  rw [gamma4_eq]
  rcases not_crit_cases hy.n1 with A1 | A1
  · -- `y₁ < 2h₋`: all edges `< 2h₋`
    have l1 := cf_low (lt252_of_lthm A1)
    have l2 := cf_low (lt252_of_lthm (lt_of_le_of_lt m2 A1))
    have l3 := cf_low (lt252_of_lthm (lt_of_le_of_lt m3 A1))
    have l4 := cf_low (lt252_of_lthm (lt_of_le_of_lt m4 A1))
    have l5 := cf_low (lt252_of_lthm (lt_of_le_of_lt m5 A1))
    have l6 := cf_low (lt252_of_lthm (lt_of_le_of_lt m6 A1))
    rcases le_total y1 2.001 with B1 | B1
    · -- `RIBCYXU sharp`
      have H := c0 _ _ _ _ _ _ ⟨bx_lo4 hy.l1, bx_hi2001 n1 B1⟩ ⟨bx_lo4 hy.l2, bx_hi2001 n2 (by linarith)⟩
        ⟨bx_lo4 hy.l3, bx_hi2001 n3 (by linarith)⟩ ⟨bx_lo4 hy.l4, bx_hi2001 n4 (by linarith)⟩
        ⟨bx_lo4 hy.l5, bx_hi2001 n5 (by linarith)⟩ ⟨bx_lo4 hy.l6, bx_hi2001 n6 (by linarith)⟩
      simp only [unit6, s1, s2, s3, s4, s5, s6] at H
      rw [← l1, ← l2, ← l3, ← l4, ← l5, ← l6] at H
      simp only [e8] at H
      linarith
    · -- `RIBCYXU sym`
      rcases h636 _ _ _ _ _ _ ⟨bx_lo2001 B1, bx_hihm n1 A1⟩
        ⟨bx_lo4 hy.l2, bx_hihm n2 (lt_of_le_of_lt m2 A1)⟩ ⟨bx_lo4 hy.l3, bx_hihm n3 (lt_of_le_of_lt m3 A1)⟩
        ⟨bx_lo4 hy.l4, bx_hihm n4 (lt_of_le_of_lt m4 A1)⟩ ⟨bx_lo4 hy.l5, bx_hihm n5 (lt_of_le_of_lt m5 A1)⟩
        ⟨bx_lo4 hy.l6, bx_hihm n6 (lt_of_le_of_lt m6 A1)⟩ with H | H | H | H | H | H | H | H | H
      · simp only [unit6, s1, s2, s3, s4, s5, s6] at H
        rw [← l1, ← l2, ← l3, ← l4, ← l5, ← l6] at H
        simp only [e8] at H
        linarith
      all_goals
        simp only [sqrt_x1, sqrt_x2, sqrt_x3, sqrt_x4, sqrt_x5, sqrt_x6, s1, s2, s3, s4, s5, s6] at H
        linarith
  · -- `y₁ > 2h₊`
    have H1 : 2 * 1.26 ≤ y1 := by rw [hp_eq] at A1; linarith
    have bx1 : (2 : ℝ) * 1.3254 * 2 * 1.3254 ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ 8 := ⟨bx_lohp A1.le, bx_hi8' n1 hy.u1⟩
    rcases not_crit_cases hy.n2 with A2 | A2
    · have l2 := cf_low (lt252_of_lthm A2)
      have l3 := cf_low (lt252_of_lthm (lt_of_le_of_lt k3 A2))
      have l5 := cf_low (lt252_of_lthm (lt_of_le_of_lt k5 A2))
      have l6 := cf_low (lt252_of_lthm (lt_of_le_of_lt k6 A2))
      rcases not_crit_cases hy.n4 with A4 | A4
      · have l4 := cf_low (lt252_of_lthm A4)
        rcases le_total 2.001 y2 with B2 | B2
        · -- `IYOUOBF sym`
          rcases h635 _ _ _ _ _ _ bx1 ⟨bx_lo2001 B2, bx_hihm n2 A2⟩
            ⟨bx_lo4 hy.l3, bx_hihm n3 (lt_of_le_of_lt k3 A2)⟩ ⟨bx_lo4 hy.l4, bx_hihm n4 A4⟩
            ⟨bx_lo4 hy.l5, bx_hihm n5 (lt_of_le_of_lt k5 A2)⟩
            ⟨bx_lo4 hy.l6, bx_hihm n6 (lt_of_le_of_lt k6 A2)⟩ with H | H | H | H
          · simp only [unit6, s2, s3, s4, s5, s6] at H
            rw [← l2, ← l3, ← l4, ← l5, ← l6] at H
            simp only [e4, e8] at H
            rw [cf_high H1]
            linarith
          all_goals
            simp only [sqrt_x2, sqrt_x3, sqrt_x5, sqrt_x6, s2, s3, s5, s6] at H
            linarith
        · -- `IYOUOBF sharp v2`
          have b2 : (4 : ℝ) ≤ y2 ^ 2 ∧ y2 ^ 2 ≤ (2.001 : ℝ) * 2.001 := ⟨bx_lo4 hy.l2, bx_hi2001 n2 B2⟩
          have b3 : (4 : ℝ) ≤ y3 ^ 2 ∧ y3 ^ 2 ≤ (2.001 : ℝ) * 2.001 := ⟨bx_lo4 hy.l3, bx_hi2001 n3 (by linarith)⟩
          have b5 : (4 : ℝ) ≤ y5 ^ 2 ∧ y5 ^ 2 ≤ (2.001 : ℝ) * 2.001 := ⟨bx_lo4 hy.l5, bx_hi2001 n5 (by linarith)⟩
          have b6 : (4 : ℝ) ≤ y6 ^ 2 ∧ y6 ^ 2 ≤ (2.001 : ℝ) * 2.001 := ⟨bx_lo4 hy.l6, bx_hi2001 n6 (by linarith)⟩
          have key : ∀ H : vol_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * -1 +
              unit6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * 8 * π * const1 * Ineq.sqrt8 *
                -(1 / (4 * π + 20 * π * -const1)) +
              dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) * 4 * π * const1 * Ineq.sqrt8 *
                (1 / (4 * π + 20 * π * -const1)) * (1 / π) +
              gchi (Real.sqrt (y2 ^ 2)) * dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
              gchi (Real.sqrt (y3 ^ 2)) * dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
              gchi (Real.sqrt (y4 ^ 2)) * dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
              gchi (Real.sqrt (y5 ^ 2)) * dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
              gchi (Real.sqrt (y6 ^ 2)) * dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) ≤ 0,
              0 ≤ vol_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) + 8 * Ineq.mm1 -
                (cf y1 * dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
                  cf y2 * dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
                  cf y3 * dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
                  cf y4 * dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
                  cf y5 * dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
                  cf y6 * dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) := by
            intro H
            simp only [unit6, s2, s3, s4, s5, s6] at H
            rw [← l2, ← l3, ← l4, ← l5, ← l6] at H
            simp only [e4, e8] at H
            rw [cf_high H1]
            linarith
          rcases le_total (y1 ^ 2) 7.99 with C1 | C1
          · exact key (h807 _ _ _ _ _ _ ⟨bx1.1, C1⟩ b2 b3 ⟨bx_lo4 hy.l4, bx_hihm n4 A4⟩ b5 b6)
          · rcases le_total y4 2.001 with C4 | C4
            · exact key (c1 _ _ _ _ _ _ ⟨C1, bx1.2⟩ b2 b3 ⟨bx_lo4 hy.l4, bx_hi2001 n4 C4⟩ b5 b6)
            · exact key (h808 _ _ _ _ _ _ bx1 b2 b3 ⟨bx_lo2001 C4, bx_hihm n4 A4⟩ b5 b6)
      · -- `y₄ > 2h₊`
        have H4 : 2 * 1.26 ≤ y4 := by rw [hp_eq] at A4; linarith
        rcases le_total 2.01 y2 with B2 | B2
        · -- `WKGUESB sym`
          rcases h638 _ _ _ _ _ _ bx1 ⟨bx_lo201 B2, bx_hihm n2 A2⟩
            ⟨bx_lo4 hy.l3, bx_hihm n3 (lt_of_le_of_lt k3 A2)⟩ ⟨bx_lohp A4.le, bx_hi8' n4 hy.u4⟩
            ⟨bx_lo4 hy.l5, bx_hihm n5 (lt_of_le_of_lt k5 A2)⟩
            ⟨bx_lo4 hy.l6, bx_hihm n6 (lt_of_le_of_lt k6 A2)⟩ with H | H | H | H | H
          · simp only [unit6, s2, s3, s5, s6] at H
            rw [← l2, ← l3, ← l5, ← l6] at H
            simp only [e4, e8] at H
            rw [cf_high H1, cf_high H4]
            linarith
          all_goals
            simp only [sqrt_x1, sqrt_x2, sqrt_x3, sqrt_x4, sqrt_x5, sqrt_x6, s1, s2, s3, s4, s5, s6] at H
            linarith
        · have b2 : (4 : ℝ) ≤ y2 ^ 2 ∧ y2 ^ 2 ≤ (2.01 : ℝ) * 2.01 := ⟨bx_lo4 hy.l2, bx_hi201 n2 B2⟩
          have b3 : (4 : ℝ) ≤ y3 ^ 2 ∧ y3 ^ 2 ≤ (2.01 : ℝ) * 2.01 := ⟨bx_lo4 hy.l3, bx_hi201 n3 (by linarith)⟩
          have b5 : (4 : ℝ) ≤ y5 ^ 2 ∧ y5 ^ 2 ≤ (2.01 : ℝ) * 2.01 := ⟨bx_lo4 hy.l5, bx_hi201 n5 (by linarith)⟩
          have b6 : (4 : ℝ) ≤ y6 ^ 2 ∧ y6 ^ 2 ≤ (2.01 : ℝ) * 2.01 := ⟨bx_lo4 hy.l6, bx_hi201 n6 (by linarith)⟩
          rcases le_total y4 2.8 with C4 | C4
          · -- `XLLIPLS`
            have H := h639 _ _ _ _ _ _ bx1 b2 b3 ⟨bx_lohp A4.le, bx_hi28 n4 C4⟩ b5 b6
            simp only [unit6, s2, s3, s5, s6] at H
            rw [← l2, ← l3, ← l5, ← l6] at H
            simp only [e4, e8] at H
            rw [cf_high H1, cf_high H4]
            linarith
          · -- the rescaled form
            rw [← gamma4_eq]
            rw [gamma4_rescaled h640 h641 hy (by linarith) C4 B2 (by linarith) (by linarith) (by linarith)]
            exact mul_nonneg (Real.sqrt_nonneg _) (g4div_of_634 h634 ⟨bx_lo28 (by linarith), bx_hi8' n1 hy.u1⟩
              b2 b3 ⟨bx_lo28 C4, bx_hi8' n4 hy.u4⟩ b5 b6 hy.dpos)
    · -- `y₂ > 2h₊`: `TADIAMB`
      exfalso
      have H := h637 _ _ _ _ _ _ bx1 ⟨bx_lohp A2.le, bx_hi8' n2 hy.u2⟩ ⟨bx_lo4 hy.l3, bx_hi8' n3 hy.u3⟩
        ⟨bx_lo4 hy.l4, bx_hi8' n4 hy.u4⟩ ⟨bx_lo4 hy.l5, bx_hi8' n5 hy.u5⟩ ⟨bx_lo4 hy.l6, bx_hi8' n6 hy.u6⟩
      exact rad_contra hy.rlt H

/-- **Computation `TSKAJXY` for 4-cells.** -/
theorem claimTSK4_of (h634 : Entry0634) (h635 : Entry0635) (h636 : Entry0636) (h637 : Entry0637)
    (h638 : Entry0638) (h639 : Entry0639) (h640 : Entry0640) (h641 : Entry0641) (h807 : Entry0807)
    (h808 : Entry0808) (c0 : Corner0) (c1 : Corner1) : ClaimTSK4 := by
  have key : ∀ y1 y2 y3 y4 y5 y6 : ℝ, TskHyp y1 y2 y3 y4 y5 y6 → 0 ≤ gamma4 y1 y2 y3 y4 y5 y6 := by
    apply tsk4_wlog (fun y1 y2 y3 y4 y5 y6 => TskHyp y1 y2 y3 y4 y5 y6 → 0 ≤ gamma4 y1 y2 y3 y4 y5 y6)
    · intro y1 y2 y3 y4 y5 y6 H hy
      rw [← gamma4_rot]
      exact H hy.rot
    · intro y1 y2 y3 y4 y5 y6 H hy
      rw [← gamma4_opp]
      exact H hy.opp
    · intro y1 y2 y3 y4 y5 y6 H hy
      rw [← gamma4_swap23]
      exact H hy.swapA
    · intro y1 y2 y3 y4 y5 y6 H hy
      rw [← gamma4_swapB]
      exact H hy.swapB
    · intro y1 y2 y3 y4 y5 y6 m2 m3 m4 m5 m6 k3 k5 k6 hy
      exact tsk4_main h634 h635 h636 h637 h638 h639 h640 h641 h807 h808 c0 c1 m2 m3 m4 m5 m6 k3 k5 k6 hy
  intro y1 y2 y3 y4 y5 y6 l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 n1 n2 n3 n4 n5 n6 hd hr
  exact key _ _ _ _ _ _ ⟨l1, u1, l2, u2, l3, u3, l4, u4, l5, u5, l6, u6, n1, n2, n3, n4, n5, n6, hd, hr⟩

end Cells

end Kepler
