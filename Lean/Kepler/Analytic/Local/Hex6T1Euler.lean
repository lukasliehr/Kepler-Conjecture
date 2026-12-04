import Kepler.Analytic.Local.Hex6T1Stmt
import Kepler.Analytic.Local.TriTau
import Kepler.Analytic.Geom.Slice
import Kepler.Analytic.Cells.OpenSol

/-!
# Lemma `6T1` (Section 7), step (b): `𝒜(C) > 0`

For a convex hexagon `x 0, …, x 5` with `τ < 0.712` and the simplex `C = {0, x 0, x 2, x 4}`:

* `σ(hexagon) < π`: since `ρ ≥ 1`, `τ ≥ σ - 4σ₀` (`σ` the solid angle of the cone of the hexagon, Girard's formula
  `ConvPoly.solid_wcone`), and `0.712 + 4σ₀ < π`;
* `0 ≤ σ(C) ≤ σ(hexagon)`: the cone of the triangle `x 0, x 2, x 4` (`h6C`) lies in the cone of the hexagon
  (`h6_wcone_sub`, by Cramer's rule), the solid angle is monotone (`h6_solid_mono`), and by Girard's formula
  `σ(C)` is the solid angle `solA` of `C` at `0` (`h6_solid_C`);
* **`h6_eulerA_pos`** (Eriksson's formula, Lemma `CM`): if `Δ > 0` and `0 ≤ solA < π`, then `𝒜 = eulerA > 0`.
  With the notation of `Cells.sol_eriksson`, the three dihedral angles add up to `π + 2 arg(2𝒜 + √Δ i)` modulo
  `2π`; if `𝒜 ≤ 0`, then `arg ∈ [π/2, π)` and the sum, which lies in `[π, 2π)`, cannot be congruent to it.

**`h6_eulerA_C`**: `𝒜(C) > 0`.
-/

namespace Kepler

open Set MeasureTheory GGraph
open scoped Real RealInnerProductSpace

/-! ## Eriksson's formula: `0 ≤ sol < π` gives `𝒜 > 0` -/

/-- **`𝒜 > 0` from `0 ≤ sol < π`** (Eriksson's formula). -/
theorem h6_eulerA_pos {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3)
    (hΔ : 0 < Ineq.delta_x x1 x2 x3 x4 x5 x6)
    (hl : 0 < (x6 - (√x1 - √x2) ^ 2) * (x5 - (√x1 - √x3) ^ 2) * (x4 - (√x2 - √x3) ^ 2))
    (hs0 : 0 ≤ Cells.solA x1 x2 x3 x4 x5 x6) (hsπ : Cells.solA x1 x2 x3 x4 x5 x6 < π) :
    0 < Ineq.eulerA_x x1 x2 x3 x4 x5 x6 := by
  obtain ⟨y1, hy1, rfl⟩ : ∃ y, 0 < y ∧ x1 = y ^ 2 :=
    ⟨√x1, Real.sqrt_pos.mpr h1, (Real.sq_sqrt h1.le).symm⟩
  obtain ⟨y2, hy2, rfl⟩ : ∃ y, 0 < y ∧ x2 = y ^ 2 :=
    ⟨√x2, Real.sqrt_pos.mpr h2, (Real.sq_sqrt h2.le).symm⟩
  obtain ⟨y3, hy3, rfl⟩ : ∃ y, 0 < y ∧ x3 = y ^ 2 :=
    ⟨√x3, Real.sqrt_pos.mpr h3, (Real.sq_sqrt h3.le).symm⟩
  have r1 : √(y1 ^ 2) = y1 := Real.sqrt_sq hy1.le
  have r2 : √(y2 ^ 2) = y2 := Real.sqrt_sq hy2.le
  have r3 : √(y3 ^ 2) = y3 := Real.sqrt_sq hy3.le
  rw [r1, r2, r3] at hl
  have haE : Ineq.eulerA_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 = Cells.aE y1 y2 y3 x4 x5 x6 := by
    unfold Ineq.eulerA_x Cells.aE
    rw [r1, r2, r3]
  rw [haE]
  by_contra ha
  push Not at ha
  have Rre := Cells.erik_re y1 y2 y3 x4 x5 x6
  have Rim := Cells.erik_im y1 y2 y3 x4 x5 x6
  have hl' : 0 < Cells.lamE y1 y2 y3 x4 x5 x6 := hl
  -- the three dihedral angles
  have hs : ∀ y : ℝ, 0 < y → √(4 * y ^ 2 * Ineq.delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6) =
      2 * y * √(Ineq.delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6) := by
    intro y hy
    have hD0 := Real.sqrt_nonneg (Ineq.delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6)
    have e : (2 * y * √(Ineq.delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6)) ^ 2 =
        4 * y ^ 2 * Ineq.delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 := by
      rw [mul_pow, Real.sq_sqrt hΔ.le]
      ring
    rw [← e]
    exact Real.sqrt_sq (by positivity)
  have e1 : Ineq.dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 =
      π / 2 + Real.arctan (-Ineq.delta_x4 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 /
        (2 * y1 * √(Ineq.delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6))) := by
    unfold Ineq.dihatn_x
    rw [hs y1 hy1]
  have e2 : Ineq.dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 =
      π / 2 + Real.arctan (-Ineq.delta_x4 (y2 ^ 2) (y3 ^ 2) (y1 ^ 2) x5 x6 x4 /
        (2 * y2 * √(Ineq.delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6))) := by
    unfold Ineq.dih2atn_x Ineq.dihatn_x
    rw [Cells.odelta_perm2 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6, hs y2 hy2]
  have e3 : Ineq.dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 =
      π / 2 + Real.arctan (-Ineq.delta_x4 (y3 ^ 2) (y1 ^ 2) (y2 ^ 2) x6 x4 x5 /
        (2 * y3 * √(Ineq.delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6))) := by
    unfold Ineq.dih3atn_x Ineq.dihatn_x
    rw [Cells.odelta_perm3 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6, hs y3 hy3]
  unfold Cells.solA at hs0 hsπ
  rw [e1, e2, e3] at hs0 hsπ
  -- abbreviations
  set Δ := Ineq.delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 with hΔdef
  set D := √Δ with hDdef
  set a := Cells.aE y1 y2 y3 x4 x5 x6 with hadef
  set lam := Cells.lamE y1 y2 y3 x4 x5 x6 with hlamdef
  set d1 := Ineq.delta_x4 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 with hd1
  set d2 := Ineq.delta_x4 (y2 ^ 2) (y3 ^ 2) (y1 ^ 2) x5 x6 x4 with hd2
  set d3 := Ineq.delta_x4 (y3 ^ 2) (y1 ^ 2) (y2 ^ 2) x6 x4 x5 with hd3
  have hD : 0 < D := Real.sqrt_pos.mpr hΔ
  have hD2 : D ^ 2 = Δ := Real.sq_sqrt hΔ.le
  -- the product of the three complex numbers
  have key : (⟨d1, 2 * y1 * D⟩ : ℂ) * ⟨d2, 2 * y2 * D⟩ * ⟨d3, 2 * y3 * D⟩ =
      -((lam : ℂ) * ((⟨2 * a, D⟩ : ℂ) * ⟨2 * a, D⟩)) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination (-(4 * (y2 * y3 * d1 + y1 * y3 * d2 + y1 * y2 * d3)) - lam) * hD2 + Rre
    · simp only [Complex.mul_re, Complex.mul_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination (-8 * y1 * y2 * y3 * D) * hD2 + (2 * D) * Rim
  have s1 : 0 < 2 * y1 * D := mul_pos (mul_pos two_pos hy1) hD
  have s2 : 0 < 2 * y2 * D := mul_pos (mul_pos two_pos hy2) hD
  have s3 : 0 < 2 * y3 * D := mul_pos (mul_pos two_pos hy3) hD
  have hw : (⟨2 * a, D⟩ : ℂ) ≠ 0 := Cells.mk_ne_zero_of_im_pos hD
  have hang := Cells.angle_prod (Cells.mk_ne_zero_of_im_pos (d := d1) s1)
    (Cells.mk_ne_zero_of_im_pos (d := d2) s2) (Cells.mk_ne_zero_of_im_pos (d := d3) s3) hw hl' key
  rw [← Cells.angle_dih (d := d1) s1, ← Cells.angle_dih (d := d2) s2, ← Cells.angle_dih (d := d3) s3] at hang
  simp only [← Real.Angle.coe_add] at hang
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
  -- `π/2 ≤ arg (2𝒜 + √Δ i) < π`
  have harg1 : π / 2 ≤ Complex.arg ⟨2 * a, D⟩ := by
    have hnn : 0 ≤ Complex.arg ⟨2 * a, D⟩ := Complex.arg_nonneg_iff.mpr hD.le
    have hnot : ¬ |Complex.arg ⟨2 * a, D⟩| < π / 2 := by
      rw [Complex.abs_arg_lt_pi_div_two_iff]
      push Not
      exact ⟨show 2 * a ≤ 0 by linarith, hw⟩
    rw [abs_of_nonneg hnn] at hnot
    push Not at hnot
    exact hnot
  have harg2 : Complex.arg ⟨2 * a, D⟩ < π := Complex.arg_lt_pi_iff.mpr (Or.inr hD.ne')
  have hpi := Real.pi_pos
  have hlt : 2 * π * (k : ℝ) < 2 * π * 0 := by
    rw [← hk]
    linarith
  have hgt : 2 * π * (-1) < 2 * π * (k : ℝ) := by
    rw [← hk]
    linarith
  have hk1 : (k : ℝ) < 0 := lt_of_mul_lt_mul_left hlt (by linarith)
  have hk2 : -1 < (k : ℝ) := lt_of_mul_lt_mul_left hgt (by linarith)
  have i1 : k < 0 := by exact_mod_cast hk1
  have i2 : -1 < k := by exact_mod_cast hk2
  omega

/-! ## The triangle `x 0, x 2, x 4` of a convex hexagon -/

/-- The triangle `x 0, x 2, x 4` of a hexagon (`3`-periodic). -/
def h6C (x : ℕ → R3) : ℕ → R3 := fun n => x (2 * n)

theorem h6C_conv {x : ℕ → R3} (hw : ConvPoly x 6) : ConvPoly (h6C x) 3 where
  three := le_rfl
  per n := by
    show x (2 * (n + 3)) = x (2 * n)
    rw [show 2 * (n + 3) = 2 * n + 6 by ring]
    exact hw.per _
  convex j l h1 h2 := by
    obtain rfl : l = 2 := by omega
    have h := (hw.shift (2 * j)).chord_pos (a := 0) (i := 2) (b := 4) (by norm_num) (by norm_num) (by norm_num)
    show 0 < det3 (x (2 * j)) (x (2 * (j + 1))) (x (2 * (j + 2)))
    have e0 : 0 + 2 * j = 2 * j := by ring
    have e1 : 2 + 2 * j = 2 * (j + 1) := by ring
    have e2 : 4 + 2 * j = 2 * (j + 2) := by ring
    simp only [e0, e1, e2] at h
    exact h

/-- The cone of the triangle `x 0, x 2, x 4` lies in the cone of the hexagon. -/
theorem h6_wcone_sub {x : ℕ → R3} (hw : ConvPoly x 6) : wcone (h6C x) 3 ⊆ wcone x 6 := by
  intro p hp
  have hp' : ∀ j < 3, 0 ≤ det3 (h6C x j) (h6C x (j + 1)) p := hp
  have hp0 : 0 ≤ det3 (x 0) (x 2) p := hp' 0 (by norm_num)
  have hp1 : 0 ≤ det3 (x 2) (x 4) p := hp' 1 (by norm_num)
  have hp2 : 0 ≤ det3 (x 4) (x 6) p := hp' 2 (by norm_num)
  rw [hw.x_k] at hp2
  have hD : 0 < det3 (x 0) (x 2) (x 4) := hw.chord_pos (by norm_num) (by norm_num) (by norm_num)
  show ∀ j < 6, 0 ≤ det3 (x j) (x (j + 1)) p
  intro j _
  have e := congrArg (det3 (x j) (x (j + 1))) (cramer (x 0) (x 2) (x 4) p)
  rw [det3_smul3, det3_lin3_3] at e
  have c1 : det3 p (x 2) (x 4) = det3 (x 2) (x 4) p := (det3_cyc p (x 2) (x 4)).symm
  have c2 : det3 (x 0) p (x 4) = det3 (x 4) (x 0) p := det3_cyc (x 4) (x 0) p
  rw [c1, c2] at e
  have n0 := hw.det_nonneg j 0
  have n2 := hw.det_nonneg j 2
  have n4 := hw.det_nonneg j 4
  have hpos : 0 ≤ det3 (x 0) (x 2) (x 4) * det3 (x j) (x (j + 1)) p := by
    rw [e]
    exact add_nonneg (add_nonneg (mul_nonneg hp1 n0) (mul_nonneg hp2 n2)) (mul_nonneg hp0 n4)
  exact nonneg_of_mul_nonneg_right hpos hD

/-- The solid angle is monotone. -/
theorem h6_solid_mono {K L : Set R3} (h : K ⊆ L) : solid K ≤ solid L := by
  unfold solid
  have hfin : volume (L ∩ Metric.ball (0 : R3) 1) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
  have := ENNReal.toReal_mono hfin (measure_mono (inter_subset_inter_left _ h))
  linarith

/-- The solid angle of the cone of the triangle `x 0, x 2, x 4` is `solA` of `C = {0, x 0, x 2, x 4}`. -/
theorem h6_solid_C {x : ℕ → R3} (hw : ConvPoly x 6) :
    solid (wcone (h6C x) 3) = Cells.solA (sx (x 0) (x 2) (x 4)).x1 (sx (x 0) (x 2) (x 4)).x2
      (sx (x 0) (x 2) (x 4)).x3 (sx (x 0) (x 2) (x 4)).x4 (sx (x 0) (x 2) (x 4)).x5 (sx (x 0) (x 2) (x 4)).x6 := by
  have hc := h6C_conv hw
  have x6 : x 6 = x 0 := hw.x_k
  have x8 : x 8 = x 2 := hw.per 2
  have a0 : azim (x 2) (x 4) (x 0) = dihSX (sx (x 2) (x 4) (x 0)) := hc.corner_eq_dihatn 0
  have a1 : azim (x 4) (x 6) (x 2) = dihSX (sx (x 4) (x 6) (x 2)) := hc.corner_eq_dihatn 1
  have a2 : azim (x 6) (x 8) (x 4) = dihSX (sx (x 6) (x 8) (x 4)) := hc.corner_eq_dihatn 2
  rw [x6] at a1
  rw [x6, x8] at a2
  have hs : ∑ j ∈ Finset.range 3, azim (h6C x (j + 1)) (h6C x (j + 2)) (h6C x j) =
      azim (x 2) (x 4) (x 0) + azim (x 4) (x 0) (x 2) + azim (x 0) (x 2) (x 4) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    show azim (x 2) (x 4) (x 0) + azim (x 4) (x 6) (x 2) + azim (x 6) (x 8) (x 4) = _
    rw [x6, x8]
  have s1 : sx (x 2) (x 4) (x 0) = ⟨(sx (x 0) (x 2) (x 4)).x2, (sx (x 0) (x 2) (x 4)).x3,
      (sx (x 0) (x 2) (x 4)).x1, (sx (x 0) (x 2) (x 4)).x5, (sx (x 0) (x 2) (x 4)).x6,
      (sx (x 0) (x 2) (x 4)).x4⟩ := sx_cyc (x 0) (x 2) (x 4)
  have s2 : sx (x 4) (x 0) (x 2) = ⟨(sx (x 0) (x 2) (x 4)).x3, (sx (x 0) (x 2) (x 4)).x1,
      (sx (x 0) (x 2) (x 4)).x2, (sx (x 0) (x 2) (x 4)).x6, (sx (x 0) (x 2) (x 4)).x4,
      (sx (x 0) (x 2) (x 4)).x5⟩ := by
    simp only [sx_cyc (x 2) (x 4) (x 0), s1]
  rw [hc.solid_wcone, hs, a0, a1, a2, s1, s2]
  simp only [dihSX, Cells.solA, Ineq.dih2atn_x, Ineq.dih3atn_x]
  push_cast
  ring

/-! ## `σ(C) < π` and `𝒜(C) > 0` -/

theorem h6_rho_ge {y : ℝ} (hy : 2 ≤ y) : 1 ≤ rho y := by
  unfold rho
  have hs : 0 < Ineq.sol0 := by linarith [sol0_bounds.1]
  have h1 : 0 ≤ Ineq.sol0 / π := div_nonneg hs.le Real.pi_pos.le
  have h2 : 0 ≤ (y - 2) / (2 * h0 - 2) := div_nonneg (by linarith) (by norm_num [h0])
  nlinarith [mul_nonneg h1 h2]

/-- `0 ≤ σ(C) < π` if `τ < 0.712`. -/
theorem h6_solA {x : ℕ → R3} (hL : LFan x 6) (hτ : tauP x 6 < 0.712) :
    0 ≤ Cells.solA (sx (x 0) (x 2) (x 4)).x1 (sx (x 0) (x 2) (x 4)).x2 (sx (x 0) (x 2) (x 4)).x3
        (sx (x 0) (x 2) (x 4)).x4 (sx (x 0) (x 2) (x 4)).x5 (sx (x 0) (x 2) (x 4)).x6 ∧
      Cells.solA (sx (x 0) (x 2) (x 4)).x1 (sx (x 0) (x 2) (x 4)).x2 (sx (x 0) (x 2) (x 4)).x3
        (sx (x 0) (x 2) (x 4)).x4 (sx (x 0) (x 2) (x 4)).x5 (sx (x 0) (x 2) (x 4)).x6 < π := by
  rw [← h6_solid_C hL.conv]
  refine ⟨by unfold solid; exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg, ?_⟩
  have hm := h6_solid_mono (h6_wcone_sub hL.conv)
  rw [hL.conv.solid_wcone] at hm
  have hsum : ∑ j ∈ Finset.range 6, azim (x (j + 1)) (x (j + 2)) (x j) ≤
      ∑ j ∈ Finset.range 6, rho ‖x (j + 1)‖ * azim (x (j + 1)) (x (j + 2)) (x j) := by
    apply Finset.sum_le_sum
    intro j _
    exact le_mul_of_one_le_left (azim_mem _ _ _).1 (h6_rho_ge (hL.norm_ge _))
  have ht : tauP x 6 = ∑ j ∈ Finset.range 6, rho ‖x (j + 1)‖ * azim (x (j + 1)) (x (j + 2)) (x j) -
      (π + Ineq.sol0) * ((6 : ℕ) - 2) := rfl
  have hs0 := sol0_bounds.2
  have hpi := Real.pi_gt_d2
  push_cast at hm ht
  linarith

/-- **`𝒜(C) > 0`** for a convex hexagon with `τ < 0.712` and diagonals `≥ 3.01`. -/
theorem h6_eulerA_C {x : ℕ → R3} (hL : LFan x 6) (hD : DiagGe x 6 3.01) (hτ : tauP x 6 < 0.712) :
    0 < Ineq.eulerA_x (sx (x 0) (x 2) (x 4)).x1 (sx (x 0) (x 2) (x 4)).x2 (sx (x 0) (x 2) (x 4)).x3
      (sx (x 0) (x 2) (x 4)).x4 (sx (x 0) (x 2) (x 4)).x5 (sx (x 0) (x 2) (x 4)).x6 := by
  obtain ⟨hs0, hsπ⟩ := h6_solA hL hτ
  have hh : h0 = 1.26 := rfl
  have f : ∀ {p q : R3}, 2 ≤ ‖p‖ → ‖p‖ ≤ 2 * h0 → 2 ≤ ‖q‖ → ‖q‖ ≤ 2 * h0 → 3.01 ≤ dist p q →
      0 < ‖q - p‖ ^ 2 - (√(‖p‖ ^ 2) - √(‖q‖ ^ 2)) ^ 2 := by
    intro p q hp1 hp2 hq1 hq2 hd
    rw [sqrt_norm_sq, sqrt_norm_sq]
    have e : ‖q - p‖ = dist p q := by rw [dist_comm, dist_eq_norm]
    rw [e]
    rw [hh] at hp2 hq2
    have h1 : (‖p‖ - ‖q‖) ^ 2 ≤ 0.2704 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 0.52 - (‖p‖ - ‖q‖) by linarith)
        (show (0 : ℝ) ≤ 0.52 + (‖p‖ - ‖q‖) by linarith)]
    have h2 : 9.0601 ≤ dist p q ^ 2 := by nlinarith
    linarith
  have d02 : 3.01 ≤ dist (x 0) (x 2) := hD 0 2 (by norm_num) (by norm_num) (by norm_num)
  have d04 : 3.01 ≤ dist (x 0) (x 4) := hD 0 4 (by norm_num) (by norm_num) (by norm_num)
  have d24 : 3.01 ≤ dist (x 2) (x 4) := hD 2 4 (by norm_num) (by norm_num) (by norm_num)
  have l1 := f (hL.norm_ge 0) (hL.norm_le 0) (hL.norm_ge 2) (hL.norm_le 2) d02
  have l2 := f (hL.norm_ge 0) (hL.norm_le 0) (hL.norm_ge 4) (hL.norm_le 4) d04
  have l3 := f (hL.norm_ge 2) (hL.norm_le 2) (hL.norm_ge 4) (hL.norm_le 4) d24
  have hdet : 0 < det3 (x 0) (x 2) (x 4) := hL.conv.chord_pos (by norm_num) (by norm_num) (by norm_num)
  have hΔ : 0 < (sx (x 0) (x 2) (x 4)).delta := by
    rw [delta_eq]
    exact mul_pos (by norm_num) (pow_pos hdet 2)
  have p0 : 0 < ‖x 0‖ ^ 2 := pow_pos (lt_of_lt_of_le two_pos (hL.norm_ge 0)) 2
  have p2 : 0 < ‖x 2‖ ^ 2 := pow_pos (lt_of_lt_of_le two_pos (hL.norm_ge 2)) 2
  have p4 : 0 < ‖x 4‖ ^ 2 := pow_pos (lt_of_lt_of_le two_pos (hL.norm_ge 4)) 2
  exact h6_eulerA_pos p0 p2 p4 hΔ (mul_pos (mul_pos l1 l2) l3) hs0 hsπ

end Kepler

#print axioms Kepler.h6_eulerA_C
