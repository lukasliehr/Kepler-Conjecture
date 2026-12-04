import Kepler.Ineq.Statements
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# (C1) Nonlinear inequalities: the values at the corners of the five sharp cases

The five corner cases of the sharp inequalities (`Kepler.Ineq.Corner0`, …, `Corner4`) hold with equality at a
corner of their boxes. This file proves the five values (Section 10 of the text):

* `corner0_value`: `TSKAJXY-RIBCYXU sharp` at the regular simplex of edge `2` (`x = (4, …, 4)`);
* `corner1_value`: `TSKAJXY-IYOUOBF sharp v2` at a quarter of the regular octahedron (`x₁ = 8`, the others `4`);
* `corner2_value`: `OMKYNLT 3336871894` at the regular simplex;
* `corner3_value`: `GRKIBMP B V2` at `x₁ = 8`;
* `corner4_value`: `QZECFIC wt0 corner` at the eighth of the regular octahedron (`x₄ = x₅ = x₆ = 4`).

With `θ = atan √8` (the dihedral angle of the regular simplex): `sol0 = 3 θ - π`, the dihedral angles of the
octahedron are `2 atan √2 = π - θ`, and `2 atan (3 - 2 √2) = π / 2 - θ`.
-/

namespace Kepler.Nonlinear

open Kepler.Ineq Real

/-! ## Square roots and arc tangents -/

theorem sqrt8_pos : 0 < sqrt8 := Real.sqrt_pos.mpr (by norm_num)

theorem sqrt2_pos : 0 < sqrt2 := Real.sqrt_pos.mpr (by norm_num)

theorem sqrt2_mul_self : sqrt2 * sqrt2 = 2 := Real.mul_self_sqrt (by norm_num)

theorem sqrt8_mul_self : sqrt8 * sqrt8 = 8 := Real.mul_self_sqrt (by norm_num)

theorem sqrt8_eq : sqrt8 = 2 * sqrt2 := by
  unfold sqrt8 sqrt2
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem sqrt2_eq : sqrt2 = sqrt8 / 2 := by
  rw [sqrt8_eq]
  ring

theorem sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem sqrt2_gt : (1.4 : ℝ) < sqrt2 := by
  have h := sqrt2_mul_self
  have hp := sqrt2_pos
  nlinarith

theorem sqrt2_lt : sqrt2 < (1.5 : ℝ) := by
  have h := sqrt2_mul_self
  have hp := sqrt2_pos
  nlinarith

/-- `atan (1 / √8) = π / 2 - atan √8`. -/
theorem arctan_inv_sqrt8 : Real.arctan sqrt8⁻¹ = π / 2 - Real.arctan sqrt8 :=
  Real.arctan_inv_of_pos sqrt8_pos

/-- `atan (1 / √2) = π / 2 - atan √2`. -/
theorem arctan_inv_sqrt2 : Real.arctan sqrt2⁻¹ = π / 2 - Real.arctan sqrt2 :=
  Real.arctan_inv_of_pos sqrt2_pos

/-- `2 atan √2 = π - atan √8`. -/
theorem two_arctan_sqrt2 : 2 * Real.arctan sqrt2 = π - Real.arctan sqrt8 := by
  have h := Real.arctan_add_eq_add_pi (x := sqrt2) (y := sqrt2) (by rw [sqrt2_mul_self]; norm_num) sqrt2_pos
  have e : (sqrt2 + sqrt2) / (1 - sqrt2 * sqrt2) = -sqrt8 := by
    rw [sqrt2_mul_self, sqrt8_eq]
    ring
  rw [e, Real.arctan_neg] at h
  linarith

/-- `2 atan (3 - 2 √2) = π / 2 - atan √8`. -/
theorem two_arctan_small : 2 * Real.arctan (3 - 2 * sqrt2) = π / 2 - Real.arctan sqrt8 := by
  have h1 := sqrt2_gt
  have h2 := sqrt2_lt
  have hlt : (3 - 2 * sqrt2) * (3 - 2 * sqrt2) < 1 := by nlinarith
  have h := Real.arctan_add (x := 3 - 2 * sqrt2) (y := 3 - 2 * sqrt2) hlt
  have e : ((3 - 2 * sqrt2) + (3 - 2 * sqrt2)) / (1 - (3 - 2 * sqrt2) * (3 - 2 * sqrt2)) = sqrt8⁻¹ := by
    have hne : (1 - (3 - 2 * sqrt2) * (3 - 2 * sqrt2)) ≠ 0 := by nlinarith
    have hne8 : sqrt8 ≠ 0 := sqrt8_pos.ne'
    rw [div_eq_iff hne, sqrt8_eq]
    have hs := sqrt2_mul_self
    have hne2 : (2 * sqrt2) ≠ 0 := by positivity
    field_simp
    nlinarith
  rw [e, arctan_inv_sqrt8] at h
  linarith

/-- `τ₀ > 0`. -/
theorem tau0_pos : 0 < tau0 := by
  have hw := arctan_inv_sqrt8
  have hwpos : 0 < sqrt8⁻¹ := inv_pos.mpr sqrt8_pos
  have hw2 : sqrt8⁻¹ * sqrt8⁻¹ = 1 / 8 := by
    rw [← mul_inv, sqrt8_mul_self]
    norm_num
  have hlow : (0.35 : ℝ) ≤ sqrt8⁻¹ := by nlinarith
  have h3 := (abs_le.mp (abs_arctan_sub_self_le sqrt8⁻¹)).1
  rw [abs_of_pos hwpos] at h3
  have hw3 : sqrt8⁻¹ ^ 3 = sqrt8⁻¹ * (1 / 8) := by
    rw [pow_succ, sq, hw2]
    ring
  rw [hw3] at h3
  have hpi := Real.pi_lt_d2
  unfold tau0 sol0
  linarith

theorem pi_mul_const1 : Real.pi * const1 = sol0 := by
  unfold const1
  field_simp

/-- The denominator `4 π + 20 π (- const1)` of the list is `τ₀`. -/
theorem den_tau0 : ((4 : ℝ) * Real.pi) + (((20 : ℝ) * Real.pi) * (-const1)) = tau0 := by
  have h := pi_mul_const1
  unfold tau0
  linear_combination (-20 : ℝ) * h

/-! ## The functions at the corners -/

theorem delta_x_444444 : delta_x 4 4 4 4 4 4 = 128 := by unfold delta_x; norm_num
theorem delta_x4_444444 : delta_x4 4 4 4 4 4 4 = 16 := by unfold delta_x4; norm_num
theorem delta_x_844444 : delta_x 8 4 4 4 4 4 = 128 := by unfold delta_x; norm_num
theorem delta_x4_844444 : delta_x4 8 4 4 4 4 4 = 0 := by unfold delta_x4; norm_num
theorem delta_x_448444 : delta_x 4 4 8 4 4 4 = 128 := by unfold delta_x; norm_num
theorem delta_x4_448444 : delta_x4 4 4 8 4 4 4 = 32 := by unfold delta_x4; norm_num
theorem delta_x_484444 : delta_x 4 8 4 4 4 4 = 128 := by unfold delta_x; norm_num
theorem delta_x4_484444 : delta_x4 4 8 4 4 4 4 = 32 := by unfold delta_x4; norm_num
theorem delta_x_444844 : delta_x 4 4 4 8 4 4 = 128 := by unfold delta_x; norm_num
theorem delta_x4_444844 : delta_x4 4 4 4 8 4 4 = -16 := by unfold delta_x4; norm_num
theorem delta_x_444448 : delta_x 4 4 4 4 4 8 = 128 := by unfold delta_x; norm_num
theorem delta_x4_444448 : delta_x4 4 4 4 4 4 8 = 32 := by unfold delta_x4; norm_num
theorem delta_x_424242 : delta_x 4 2 4 2 4 2 = 32 := by unfold delta_x; norm_num
theorem delta_x4_424242 : delta_x4 4 2 4 2 4 2 = 16 := by unfold delta_x4; norm_num

/-- The dihedral angle `dihatn_x` at a point with `x₁ = 4` and `Δ = 128`. -/
theorem dihatn_4 {x2 x3 x4 x5 x6 d4 : ℝ} (hd : delta_x 4 x2 x3 x4 x5 x6 = 128)
    (h4 : delta_x4 4 x2 x3 x4 x5 x6 = d4) :
    dihatn_x 4 x2 x3 x4 x5 x6 = π / 2 + Real.arctan (-d4 / (16 * sqrt8)) := by
  unfold dihatn_x
  rw [hd, h4]
  have e : ((4 : ℝ) * 4) * 128 = (16 * sqrt8) ^ 2 := by
    rw [mul_pow, sq sqrt8, sqrt8_mul_self]
    norm_num
  rw [e, Real.sqrt_sq (by have := sqrt8_pos; positivity)]

/-- The dihedral angle of the regular simplex. -/
theorem dihatn_reg {x2 x3 x4 x5 x6 : ℝ} (hd : delta_x 4 x2 x3 x4 x5 x6 = 128)
    (h4 : delta_x4 4 x2 x3 x4 x5 x6 = 16) : dihatn_x 4 x2 x3 x4 x5 x6 = Real.arctan sqrt8 := by
  rw [dihatn_4 hd h4]
  have e : (-(16 : ℝ)) / (16 * sqrt8) = -sqrt8⁻¹ := by
    have := sqrt8_pos.ne'
    field_simp
  rw [e, Real.arctan_neg, arctan_inv_sqrt8]
  ring

/-- A dihedral angle `(π - θ) / 2` of the octahedron. -/
theorem dihatn_oct {x2 x3 x4 x5 x6 : ℝ} (hd : delta_x 4 x2 x3 x4 x5 x6 = 128)
    (h4 : delta_x4 4 x2 x3 x4 x5 x6 = 32) : dihatn_x 4 x2 x3 x4 x5 x6 = Real.arctan sqrt2 := by
  rw [dihatn_4 hd h4]
  have e : (-(32 : ℝ)) / (16 * sqrt8) = -sqrt2⁻¹ := by
    rw [sqrt8_eq]
    have := sqrt2_pos.ne'
    field_simp
    ring
  rw [e, Real.arctan_neg, arctan_inv_sqrt2]
  ring

/-- The dihedral angle `π - θ` of the octahedron. -/
theorem dihatn_opp {x2 x3 x4 x5 x6 : ℝ} (hd : delta_x 4 x2 x3 x4 x5 x6 = 128)
    (h4 : delta_x4 4 x2 x3 x4 x5 x6 = -16) : dihatn_x 4 x2 x3 x4 x5 x6 = π - Real.arctan sqrt8 := by
  rw [dihatn_4 hd h4]
  have e : (-(-16 : ℝ)) / (16 * sqrt8) = sqrt8⁻¹ := by
    have := sqrt8_pos.ne'
    field_simp
  rw [e, arctan_inv_sqrt8]
  ring

/-- The right dihedral angle at the diagonal of the octahedron. -/
theorem dihatn_844444 : dihatn_x 8 4 4 4 4 4 = π / 2 := by
  unfold dihatn_x
  rw [delta_x4_844444]
  simp

theorem sqrt_128 : Real.sqrt (128 : ℝ) = 4 * sqrt8 := by
  have e : (128 : ℝ) = (4 * sqrt8) ^ 2 := by
    rw [mul_pow, sq sqrt8, sqrt8_mul_self]
    norm_num
  rw [e, Real.sqrt_sq (by have := sqrt8_pos; positivity)]

theorem vol_444444 : vol_x 4 4 4 4 4 4 = sqrt8 / 3 := by
  unfold vol_x
  rw [delta_x_444444, sqrt_128]
  ring

theorem vol_844444 : vol_x 8 4 4 4 4 4 = sqrt8 / 3 := by
  unfold vol_x
  rw [delta_x_844444, sqrt_128]
  ring

/-- `gchi 2 = 4 (m₁ - 2 m₂) / π`. -/
theorem gchi_two : gchi (Real.sqrt (4 : ℝ)) = 4 * (mm1 - 2 * mm2) / Real.pi := by
  rw [sqrt_four]
  unfold gchi
  have := Real.pi_ne_zero
  field_simp
  ring

/-! ## The five values -/

/-- **`OMKYNLT 3336871894`** at the regular simplex. -/
theorem corner2_value : cornerFn2 (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) ≤ 0 := by
  have hr : rho_fun (Real.sqrt (4 : ℝ)) = 1 := by
    rw [sqrt_four]
    unfold rho_fun
    norm_num
  have hd := dihatn_reg delta_x_444444 delta_x4_444444
  have hpi := Real.pi_ne_zero
  have e : cornerFn2 (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) = 0 := by
    unfold cornerFn2 rhazimatn_x rhazim2atn_x rhazim3atn_x unit6
    rw [hr, hd]
    unfold const1 sol0
    field_simp
    ring
  exact le_of_eq e

/-- **`TSKAJXY-RIBCYXU sharp`** at the regular simplex. -/
theorem corner0_value : cornerFn0 (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) ≤ 0 := by
  have hd := dihatn_reg delta_x_444444 delta_x4_444444
  have hpi := Real.pi_ne_zero
  have hT := tau0_pos.ne'
  have e : cornerFn0 (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) = 0 := by
    unfold cornerFn0 dih2atn_x dih3atn_x dih4atn_x dih5atn_x dih6atn_x unit6
    rw [den_tau0, gchi_two, vol_444444, hd]
    unfold mm1 mm2
    rw [sqrt2_eq]
    have hs : sol0 = 3 * Real.arctan sqrt8 - Real.pi := rfl
    have hc : Real.pi * const1 = sol0 := pi_mul_const1
    have hc' : const1 = sol0 / Real.pi := rfl
    rw [hc']
    have ht : tau0 = 4 * Real.pi - 20 * sol0 := rfl
    have hθ : Real.arctan sqrt8 = (sol0 + Real.pi) / 3 := by rw [hs]; ring
    rw [hθ]
    field_simp
    rw [ht]
    ring
  exact le_of_eq e

/-- **`TSKAJXY-IYOUOBF sharp v2`** at a quarter of the regular octahedron. -/
theorem corner1_value : cornerFn1 (8 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) ≤ 0 := by
  have h2 := dihatn_oct delta_x_448444 delta_x4_448444
  have h3 := dihatn_oct delta_x_484444 delta_x4_484444
  have h4 := dihatn_opp delta_x_444844 delta_x4_444844
  have h5 := dihatn_oct delta_x_444448 delta_x4_444448
  have hpi := Real.pi_ne_zero
  have hT := tau0_pos.ne'
  have e : cornerFn1 (8 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) = 0 := by
    have hs : sol0 = 3 * Real.arctan sqrt8 - Real.pi := rfl
    have hc' : const1 = sol0 / Real.pi := rfl
    have ht : tau0 = 4 * Real.pi - 20 * sol0 := rfl
    have hθ : Real.arctan sqrt8 = (sol0 + Real.pi) / 3 := by rw [hs]; ring
    have hφ : Real.arctan sqrt2 = (Real.pi - (sol0 + Real.pi) / 3) / 2 := by
      have := two_arctan_sqrt2
      rw [hθ] at this
      linarith
    unfold cornerFn1 dih2atn_x dih3atn_x dih4atn_x dih5atn_x dih6atn_x unit6
    rw [den_tau0, gchi_two, vol_844444, dihatn_844444, h2, h3, h4, h5, hφ, hθ]
    unfold mm1 mm2
    rw [sqrt2_eq, hc']
    field_simp
    rw [ht]
    ring
  exact le_of_eq e

/-- **`GRKIBMP B V2`** at `x₁ = 8`. -/
theorem corner3_value : cornerFn3 (8 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) ≤ 0 := by
  have h8 : Real.sqrt (8 : ℝ) / sqrt8 = 1 := div_self sqrt8_pos.ne'
  have e : cornerFn3 (8 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) = 0 := by
    unfold cornerFn3 gamma2_x1_div_a_v2 gamma2_x_div_azim_v2
    rw [h8]
    ring
  exact le_of_eq e

/-- The solid angle term of the eighth of the octahedron. -/
theorem sol_euler_424242 :
    sol_euler_x_div_sqrtdelta 4 2 4 2 4 2 = Real.arctan (3 - 2 * sqrt2) / sqrt8 := by
  have hr := sqrt2_mul_self
  have hrp := sqrt2_pos
  have hRp := sqrt8_pos
  have h32 : Real.sqrt (((4 : ℝ) * 2) * 4) = 4 * sqrt2 := by
    have e : ((4 : ℝ) * 2) * 4 = (4 * sqrt2) ^ 2 := by
      rw [mul_pow, sq sqrt2, hr]
      norm_num
    rw [e, Real.sqrt_sq (by positivity)]
  have h2 : Real.sqrt (2 : ℝ) = sqrt2 := rfl
  -- the denominator `a`
  have ha : Real.sqrt (((4 : ℝ) * 2) * 4) + (Real.sqrt (4 : ℝ) * (((2 : ℝ) + 4) - 2)) / 2 +
      (Real.sqrt (2 : ℝ) * (((4 : ℝ) + 4) - 4)) / 2 + (Real.sqrt (4 : ℝ) * (((4 : ℝ) + 2) - 2)) / 2 =
      8 + 6 * sqrt2 := by
    rw [h32, sqrt_four, h2]
    ring
  unfold sol_euler_x_div_sqrtdelta
  rw [delta_x_424242, ha]
  have hapos : (0 : ℝ) < 8 + 6 * sqrt2 := by positivity
  have hu : (32 : ℝ) / (4 * (8 + 6 * sqrt2) ^ 2) = (sqrt8 / (8 + 6 * sqrt2)) ^ 2 := by
    rw [div_pow, sq sqrt8, sqrt8_mul_self]
    field_simp
    ring
  have hupos : (0 : ℝ) < (32 : ℝ) / (4 * (8 + 6 * sqrt2) ^ 2) := by positivity
  rw [matan_of_pos hupos, hu, Real.sqrt_sq (by positivity)]
  have hq : sqrt8 / (8 + 6 * sqrt2) = 3 - 2 * sqrt2 := by
    rw [div_eq_iff hapos.ne', sqrt8_eq]
    nlinarith
  rw [hq]
  have hq0 : (3 - 2 * sqrt2) ≠ 0 := by
    have := sqrt2_lt
    intro h
    linarith
  rw [← hq]
  field_simp

/-- The dihedral angle term of the eighth of the octahedron. -/
theorem dih_div_424242 :
    dih_x_div_sqrtdelta_posbranch 4 2 4 2 4 2 = Real.arctan sqrt2 / (4 * sqrt2) := by
  have hrp := sqrt2_pos
  unfold dih_x_div_sqrtdelta_posbranch
  rw [delta_x_424242, delta_x4_424242]
  have h16 : Real.sqrt ((4 : ℝ) * 4) = 4 := by
    rw [show (4 : ℝ) * 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hu : (((4 : ℝ) * 4) * 32) / ((16 : ℝ) ^ 2) = 2 := by norm_num
  rw [h16, hu, matan_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : Real.sqrt (2 : ℝ) = sqrt2 := rfl
  rw [h2]
  field_simp
  ring

theorem lfun_one : lfun (Real.sqrt (4 : ℝ) * (0.5 : ℝ)) = 1 := by
  rw [sqrt_four]
  unfold lfun
  norm_num

/-- **`QZECFIC wt0 corner`** at the eighth of the regular octahedron. -/
theorem corner4_value : cornerFn4 (1 : ℝ) (1 : ℝ) (1 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) ≤ 0 := by
  have hpi := Real.pi_ne_zero
  have hT := tau0_pos.ne'
  have hR := sqrt8_pos.ne'
  have hr := sqrt2_pos.ne'
  have e : cornerFn4 (1 : ℝ) (1 : ℝ) (1 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) = 0 := by
    unfold cornerFn4 gamma3f_x_div_sqrtdelta
    rw [sol_euler_424242, dih_div_424242, lfun_one]
    unfold mm1 mm2
    have hs : sol0 = 3 * Real.arctan sqrt8 - Real.pi := rfl
    have ht : tau0 = 4 * Real.pi - 20 * sol0 := rfl
    have hθ : Real.arctan sqrt8 = (sol0 + Real.pi) / 3 := by rw [hs]; ring
    have hφ : Real.arctan sqrt2 = (Real.pi - (sol0 + Real.pi) / 3) / 2 := by
      have := two_arctan_sqrt2
      rw [hθ] at this
      linarith
    have hα : Real.arctan (3 - 2 * sqrt2) = (Real.pi / 2 - (sol0 + Real.pi) / 3) / 2 := by
      have := two_arctan_small
      rw [hθ] at this
      linarith
    rw [hφ, hα]
    field_simp
    rw [ht]
    ring
  exact le_of_eq e

end Kepler.Nonlinear
