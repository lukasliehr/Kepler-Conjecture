import Kepler.Analytic.Cells.Claims

/-!
# From the entries of (C1) to the claims: common lemmas

* Bounds for `y²` in the forms in which the boxes of the entries are written (`bx_*`).
* `γ₄` in the form of the entries (`gamma4_eq`): `γ₄ = vol + 8 m₁ - Σ cf(yᵢ) dᵢ` with
  `cf(y) = 4m₁/π - (8m₂/π) L(y/2)`, which is the function `gchi` of the list for `y ≤ 2.52` (`cf_low`) and `4m₁/π`
  for `y ≥ 2.52` (`cf_high`); the terms `8 m₁` and `(4 m₁/π) d` as the entries write them (`e8`, `e4`).
* The symmetries of the dihedral angle (`dihatn_swapA`: `v₂ ↔ v₃`, `dihatn_swapB`: `v₀ ↔ v₁`) and of `γ₄`, `R²`,
  `η`, `k`, `β` under `v₂ ↔ v₃` (`*_swap23`).
* For a quarter, `g₄ = γ₄` (`g4_quarter`).
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-! ## Boxes -/

theorem hm_bounds : 1.2317 < hm ∧ hm < 1.2318 := by
  rw [hm_eq]
  constructor <;> norm_num

theorem bx_lo4 {y : ℝ} (h : 2 ≤ y) : (4 : ℝ) ≤ y ^ 2 := by nlinarith

theorem bx_hi8 {y : ℝ} (h0 : 0 ≤ y) (h : y < Ineq.sqrt8) : y ^ 2 ≤ (8 : ℝ) := by
  have := sqrt8_sq
  nlinarith

theorem bx_hi8' {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ Ineq.sqrt8) : y ^ 2 ≤ (8 : ℝ) := by
  have := sqrt8_sq
  nlinarith

theorem bx_lohm {y : ℝ} (h : 2 * hm ≤ y) : (2 : ℝ) * hminus * 2 * hminus ≤ y ^ 2 := by
  have := hm_bounds
  nlinarith

theorem bx_hihm {y : ℝ} (h0 : 0 ≤ y) (h : y < 2 * hm) : y ^ 2 ≤ (2 : ℝ) * hminus * 2 * hminus := by
  have := hm_bounds
  nlinarith

theorem bx_hihm' {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ 2 * hm) : y ^ 2 ≤ (2 : ℝ) * hminus * 2 * hminus := by
  have := hm_bounds
  nlinarith

theorem bx_lo252 {y : ℝ} (h : 2 * 1.26 ≤ y) : (2 : ℝ) * 1.26 * 2 * 1.26 ≤ y ^ 2 := by nlinarith

theorem bx_hi252 {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ 2 * 1.26) : y ^ 2 ≤ (2 : ℝ) * 1.26 * 2 * 1.26 := by nlinarith

theorem bx_lohp {y : ℝ} (h : 2 * hp ≤ y) : (2 : ℝ) * 1.3254 * 2 * 1.3254 ≤ y ^ 2 := by
  rw [hp_eq] at h
  nlinarith

theorem bx_hihp {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ 2 * hp) : y ^ 2 ≤ (2 : ℝ) * 1.3254 * 2 * 1.3254 := by
  rw [hp_eq] at h
  nlinarith

/-! ## `γ₄` in the form of the entries -/

/-- The coefficient of a dihedral angle in `γ₄`: `4m₁/π - (8m₂/π) L(y/2)`. -/
noncomputable def cf (y : ℝ) : ℝ := 4 * Ineq.mm1 / π - 8 * Ineq.mm2 / π * Lfun (y / 2)

theorem gamma4_eq (y1 y2 y3 y4 y5 y6 : ℝ) :
    gamma4 y1 y2 y3 y4 y5 y6 = vol_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) + 8 * Ineq.mm1 -
      (cf y1 * dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
        cf y2 * dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
        cf y3 * dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
        cf y4 * dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
        cf y5 * dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) +
        cf y6 * dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold gamma4 cf
  field_simp
  ring

theorem cf_low {y : ℝ} (h : y ≤ 2 * 1.26) : cf y = gchi y := by
  unfold cf gchi
  rw [Lfun_of_le (by unfold h0; linarith)]
  unfold h0
  ring

theorem cf_high {y : ℝ} (h : 2 * 1.26 ≤ y) : cf y = 4 * Ineq.mm1 / π := by
  unfold cf
  rw [Lfun_of_ge (by unfold h0; linarith)]
  ring

theorem tau0_eq' : (4 : ℝ) * π + 20 * π * -const1 = Ineq.tau0 := by
  unfold const1 Ineq.tau0
  field_simp
  ring

/-- The term `8 m₁` as the entries write it. -/
theorem e8 (u : ℝ) :
    u * 8 * π * const1 * Ineq.sqrt8 * -(1 / (4 * π + 20 * π * -const1)) = -(8 * Ineq.mm1) * u := by
  rw [tau0_eq']
  have ht : Ineq.tau0 ≠ 0 := tau0_pos'.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold const1 Ineq.mm1
  field_simp

/-- The term `(4 m₁/π) d` as the entries write it. -/
theorem e4 (d : ℝ) :
    d * 4 * π * const1 * Ineq.sqrt8 * (1 / (4 * π + 20 * π * -const1)) * (1 / π) = 4 * Ineq.mm1 / π * d := by
  rw [tau0_eq']
  have ht : Ineq.tau0 ≠ 0 := tau0_pos'.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold const1 Ineq.mm1
  field_simp

/-! ## Symmetries -/

theorem delta_x_swapA (x1 x2 x3 x4 x5 x6 : ℝ) : delta_x x1 x3 x2 x4 x6 x5 = delta_x x1 x2 x3 x4 x5 x6 := by
  unfold delta_x
  ring

theorem delta_x_swapB (x1 x2 x3 x4 x5 x6 : ℝ) : delta_x x1 x6 x5 x4 x3 x2 = delta_x x1 x2 x3 x4 x5 x6 := by
  unfold delta_x
  ring

theorem delta_x4_swapA (x1 x2 x3 x4 x5 x6 : ℝ) : delta_x4 x1 x3 x2 x4 x6 x5 = delta_x4 x1 x2 x3 x4 x5 x6 := by
  unfold delta_x4
  ring

theorem delta_x4_swapB (x1 x2 x3 x4 x5 x6 : ℝ) : delta_x4 x1 x6 x5 x4 x3 x2 = delta_x4 x1 x2 x3 x4 x5 x6 := by
  unfold delta_x4
  ring

/-- The dihedral angle along `v₀v₁` does not change under `v₂ ↔ v₃`. -/
theorem dihatn_swapA (x1 x2 x3 x4 x5 x6 : ℝ) : dihatn_x x1 x3 x2 x4 x6 x5 = dihatn_x x1 x2 x3 x4 x5 x6 := by
  unfold dihatn_x
  rw [delta_x_swapA, delta_x4_swapA]

/-- The dihedral angle along `v₀v₁` does not change under `v₀ ↔ v₁`. -/
theorem dihatn_swapB (x1 x2 x3 x4 x5 x6 : ℝ) : dihatn_x x1 x6 x5 x4 x3 x2 = dihatn_x x1 x2 x3 x4 x5 x6 := by
  unfold dihatn_x
  rw [delta_x_swapB, delta_x4_swapB]

theorem rho_x_swapA (x1 x2 x3 x4 x5 x6 : ℝ) : rho_x x1 x3 x2 x4 x6 x5 = rho_x x1 x2 x3 x4 x5 x6 := by
  unfold rho_x
  ring

theorem ups_x_swap23 (a b c : ℝ) : ups_x a c b = ups_x a b c := by
  unfold ups_x
  ring

theorem ups_x_swap12 (a b c : ℝ) : ups_x b a c = ups_x a b c := by
  unfold ups_x
  ring

theorem eta_swap23 (a b c : ℝ) : eta a c b = eta a b c := by
  unfold eta eta_x
  rw [ups_x_swap23]
  ring_nf

theorem eta_swap12 (a b c : ℝ) : eta b a c = eta a b c := by
  unfold eta eta_x
  rw [ups_x_swap12]
  ring_nf

theorem delta_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) : delta y1 y3 y2 y4 y6 y5 = delta y1 y2 y3 y4 y5 y6 := by
  unfold delta
  exact delta_x_swapA _ _ _ _ _ _

theorem rad2_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) : rad2 y1 y3 y2 y4 y6 y5 = rad2 y1 y2 y3 y4 y5 y6 := by
  unfold rad2 rad2_x
  rw [rho_x_swapA, delta_x_swapA]

theorem dih1_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) : dih1 y1 y3 y2 y4 y6 y5 = dih1 y1 y2 y3 y4 y5 y6 := by
  unfold dih1
  exact dihatn_swapA _ _ _ _ _ _

theorem vol_x_swapA (x1 x2 x3 x4 x5 x6 : ℝ) : vol_x x1 x3 x2 x4 x6 x5 = vol_x x1 x2 x3 x4 x5 x6 := by
  unfold vol_x
  rw [delta_x_swapA]

/-- `γ₄` does not change under `v₂ ↔ v₃`. -/
theorem gamma4_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) : gamma4 y1 y3 y2 y4 y6 y5 = gamma4 y1 y2 y3 y4 y5 y6 := by
  rw [gamma4_eq, gamma4_eq, vol_x_swapA]
  have h1 : dihatn_x (y1 ^ 2) (y3 ^ 2) (y2 ^ 2) (y4 ^ 2) (y6 ^ 2) (y5 ^ 2) =
      dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := dihatn_swapA _ _ _ _ _ _
  have h2 : dih2atn_x (y1 ^ 2) (y3 ^ 2) (y2 ^ 2) (y4 ^ 2) (y6 ^ 2) (y5 ^ 2) =
      dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := by
    unfold dih2atn_x dih3atn_x
    exact dihatn_swapA _ _ _ _ _ _
  have h3 : dih3atn_x (y1 ^ 2) (y3 ^ 2) (y2 ^ 2) (y4 ^ 2) (y6 ^ 2) (y5 ^ 2) =
      dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := by
    unfold dih2atn_x dih3atn_x
    exact dihatn_swapA _ _ _ _ _ _
  have h4 : dih4atn_x (y1 ^ 2) (y3 ^ 2) (y2 ^ 2) (y4 ^ 2) (y6 ^ 2) (y5 ^ 2) =
      dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := by
    unfold dih4atn_x
    exact dihatn_swapB _ _ _ _ _ _
  have h5 : dih5atn_x (y1 ^ 2) (y3 ^ 2) (y2 ^ 2) (y4 ^ 2) (y6 ^ 2) (y5 ^ 2) =
      dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := by
    unfold dih5atn_x dih6atn_x
    exact dihatn_swapB _ _ _ _ _ _
  have h6 : dih6atn_x (y1 ^ 2) (y3 ^ 2) (y2 ^ 2) (y4 ^ 2) (y6 ^ 2) (y5 ^ 2) =
      dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := by
    unfold dih5atn_x dih6atn_x
    exact dihatn_swapB _ _ _ _ _ _
  rw [h1, h2, h3, h4, h5, h6]
  ring

theorem kcount_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) : kcount y1 y3 y2 y4 y6 y5 = kcount y1 y2 y3 y4 y5 y6 := by
  unfold kcount
  ring

theorem betaY_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) : betaY y1 y3 y2 y4 y6 y5 = betaY y1 y2 y3 y4 y5 y6 := by
  unfold betaY
  congr 1
  apply propext
  tauto

theorem g4_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) : g4 y1 y3 y2 y4 y6 y5 = g4 y1 y2 y3 y4 y5 y6 := by
  unfold g4
  rw [gamma4_swap23, kcount_swap23, betaY_swap23]

theorem cell4_swap23 {y1 y2 y3 y4 y5 y6 : ℝ} (h : Cell4 y1 y2 y3 y4 y5 y6) : Cell4 y1 y3 y2 y4 y6 y5 :=
  ⟨h.crit, h.lo3, h.hi3, h.lo2, h.hi2, h.lo4, h.hi4, h.lo6, h.hi6, h.lo5, h.hi5,
    by rw [delta_swap23]; exact h.delta_pos, by rw [rad2_swap23]; exact h.rad_lt, h.eta_r, h.eta_l⟩

theorem quarter_swap23 {y2 y3 y4 y5 y6 : ℝ} (h : Quarter y2 y3 y4 y5 y6) : Quarter y3 y2 y4 y6 y5 := by
  obtain ⟨a, b, c, d, e⟩ := h
  exact ⟨b, a, c, e, d⟩


/-! ## The symmetry `v₀ ↔ v₁`: `y ↦ (y₁, y₆, y₅, y₄, y₃, y₂)` -/

theorem rho_x_swapB (x1 x2 x3 x4 x5 x6 : ℝ) : rho_x x1 x6 x5 x4 x3 x2 = rho_x x1 x2 x3 x4 x5 x6 := by
  unfold rho_x
  ring

theorem delta_swapB (y1 y2 y3 y4 y5 y6 : ℝ) : delta y1 y6 y5 y4 y3 y2 = delta y1 y2 y3 y4 y5 y6 := by
  unfold delta
  exact delta_x_swapB _ _ _ _ _ _

theorem rad2_swapB (y1 y2 y3 y4 y5 y6 : ℝ) : rad2 y1 y6 y5 y4 y3 y2 = rad2 y1 y2 y3 y4 y5 y6 := by
  unfold rad2 rad2_x
  rw [rho_x_swapB, delta_x_swapB]

theorem dih1_swapB (y1 y2 y3 y4 y5 y6 : ℝ) : dih1 y1 y6 y5 y4 y3 y2 = dih1 y1 y2 y3 y4 y5 y6 := by
  unfold dih1
  exact dihatn_swapB _ _ _ _ _ _

theorem vol_x_swapB (x1 x2 x3 x4 x5 x6 : ℝ) : vol_x x1 x6 x5 x4 x3 x2 = vol_x x1 x2 x3 x4 x5 x6 := by
  unfold vol_x
  rw [delta_x_swapB]

/-- `γ₄` does not change under `v₀ ↔ v₁`. -/
theorem gamma4_swapB (y1 y2 y3 y4 y5 y6 : ℝ) : gamma4 y1 y6 y5 y4 y3 y2 = gamma4 y1 y2 y3 y4 y5 y6 := by
  rw [gamma4_eq, gamma4_eq, vol_x_swapB]
  have h1 : dihatn_x (y1 ^ 2) (y6 ^ 2) (y5 ^ 2) (y4 ^ 2) (y3 ^ 2) (y2 ^ 2) =
      dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := dihatn_swapB _ _ _ _ _ _
  have h2 : dih2atn_x (y1 ^ 2) (y6 ^ 2) (y5 ^ 2) (y4 ^ 2) (y3 ^ 2) (y2 ^ 2) =
      dih6atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := by
    unfold dih2atn_x dih6atn_x
    exact dihatn_swapA _ _ _ _ _ _
  have h3 : dih3atn_x (y1 ^ 2) (y6 ^ 2) (y5 ^ 2) (y4 ^ 2) (y3 ^ 2) (y2 ^ 2) =
      dih5atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := by
    unfold dih3atn_x dih5atn_x
    exact dihatn_swapB _ _ _ _ _ _
  have h4 : dih4atn_x (y1 ^ 2) (y6 ^ 2) (y5 ^ 2) (y4 ^ 2) (y3 ^ 2) (y2 ^ 2) =
      dih4atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := by
    unfold dih4atn_x
    exact dihatn_swapA _ _ _ _ _ _
  have h5 : dih5atn_x (y1 ^ 2) (y6 ^ 2) (y5 ^ 2) (y4 ^ 2) (y3 ^ 2) (y2 ^ 2) =
      dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := by
    unfold dih3atn_x dih5atn_x
    exact dihatn_swapB _ _ _ _ _ _
  have h6 : dih6atn_x (y1 ^ 2) (y6 ^ 2) (y5 ^ 2) (y4 ^ 2) (y3 ^ 2) (y2 ^ 2) =
      dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) := by
    unfold dih2atn_x dih6atn_x
    exact dihatn_swapA _ _ _ _ _ _
  rw [h1, h2, h3, h4, h5, h6]
  ring

theorem kcount_swapB (y1 y2 y3 y4 y5 y6 : ℝ) : kcount y1 y6 y5 y4 y3 y2 = kcount y1 y2 y3 y4 y5 y6 := by
  unfold kcount
  ring

theorem betaY_swapB (y1 y2 y3 y4 y5 y6 : ℝ) : betaY y1 y6 y5 y4 y3 y2 = betaY y1 y2 y3 y4 y5 y6 := by
  unfold betaY
  congr 1
  apply propext
  tauto

theorem g4_swapB (y1 y2 y3 y4 y5 y6 : ℝ) : g4 y1 y6 y5 y4 y3 y2 = g4 y1 y2 y3 y4 y5 y6 := by
  unfold g4
  rw [gamma4_swapB, kcount_swapB, betaY_swapB]

theorem cell4_swapB {y1 y2 y3 y4 y5 y6 : ℝ} (h : Cell4 y1 y2 y3 y4 y5 y6) : Cell4 y1 y6 y5 y4 y3 y2 :=
  ⟨h.crit, h.lo6, h.hi6, h.lo5, h.hi5, h.lo4, h.hi4, h.lo3, h.hi3, h.lo2, h.hi2,
    by rw [delta_swapB]; exact h.delta_pos, by rw [rad2_swapB]; exact h.rad_lt,
    by rw [eta_swap23]; exact h.eta_l, by rw [eta_swap23]; exact h.eta_r⟩

theorem g4_eq_div {y1 y2 y3 y4 y5 y6 K : ℝ} (hk : kcount y1 y2 y3 y4 y5 y6 = K)
    (hb : betaY y1 y2 y3 y4 y5 y6 = 0) : g4 y1 y2 y3 y4 y5 y6 = gamma4 y1 y2 y3 y4 y5 y6 / K := by
  unfold g4
  rw [hk, hb, add_zero]

theorem betaY_zero_of_y3 {y1 y2 y3 y4 y5 y6 : ℝ} (h : 2 * hm ≤ y3) : betaY y1 y2 y3 y4 y5 y6 = 0 := by
  unfold betaY
  rw [if_neg]
  rintro ⟨-, -, h3, -⟩
  linarith

theorem not_critY_of_gt {y : ℝ} (h : 2 * hp < y) : ¬ CritY y := fun hc => by linarith [hc.2]

theorem lt252_of_lthm {y : ℝ} (h : y < 2 * hm) : y ≤ 2 * 1.26 := by
  have := hm_bounds
  linarith

theorem ge252_of_gthp {y : ℝ} (h : 2 * hp ≤ y) : 2 * 1.26 ≤ y := by
  rw [hp_eq] at h
  linarith

theorem le_2hp_of_le252 {y : ℝ} (h : y ≤ 2 * 1.26) : y ≤ 2 * hp := by
  rw [hp_eq]
  linarith

theorem ge_2hm_of_ge252 {y : ℝ} (h : 2 * 1.26 ≤ y) : 2 * hm ≤ y := by
  have := hm_bounds
  linarith

/-! ## Quarters -/

theorem not_critY_of_lt {y : ℝ} (h : y < 2 * hm) : ¬ CritY y := fun hc => by linarith [hc.1]

theorem g4_quarter {y1 y2 y3 y4 y5 y6 : ℝ} (hc : CritY y1) (hq : Quarter y2 y3 y4 y5 y6) :
    g4 y1 y2 y3 y4 y5 y6 = gamma4 y1 y2 y3 y4 y5 y6 := by
  obtain ⟨a, b, c, d, e⟩ := hq
  unfold g4 kcount betaY
  rw [if_pos hc, if_neg (not_critY_of_lt a), if_neg (not_critY_of_lt b), if_neg (not_critY_of_lt c),
    if_neg (not_critY_of_lt d), if_neg (not_critY_of_lt e), if_neg (fun h => not_critY_of_lt c h.1)]
  ring

theorem cell4_nonneg {y1 y2 y3 y4 y5 y6 : ℝ} (h : Cell4 y1 y2 y3 y4 y5 y6) :
    0 ≤ y1 ∧ 0 ≤ y2 ∧ 0 ≤ y3 ∧ 0 ≤ y4 ∧ 0 ≤ y5 ∧ 0 ≤ y6 := by
  have := hm_bounds
  have := h.crit.1
  refine ⟨by linarith, by linarith [h.lo2], by linarith [h.lo3], by linarith [h.lo4], by linarith [h.lo5],
    by linarith [h.lo6]⟩

end Cells

end Kepler
