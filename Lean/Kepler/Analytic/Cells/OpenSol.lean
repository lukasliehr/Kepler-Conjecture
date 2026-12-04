import Kepler.Analytic.Cells.EntryLemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The rescaled forms of the list: dihedral angles and Eriksson's formula for the solid angle

Section 5.7, *Rescaled forms*: the list writes an acute dihedral angle and the solid angle at a vertex of a simplex
divided by `√Δ` (`dih_x_div_sqrtdelta_posbranch`, `sol_euler_x_div_sqrtdelta`). Here:

* `dihatn_rescaled`: if `Δ > 0` and `Δ₄ > 0`, the dihedral angle along edge 1 is
  `√Δ · dih_x_div_sqrtdelta_posbranch` (as `dihatn_pos_branch` of `Local/Outer.lean`);
* `sol_eriksson` (**Eriksson's formula**): if `Δ > 0`, the number `a` of Lemma `CM` (5) at `v₀` (`eulerA_x`) is
  positive and the three faces at `v₀` are triangles, then the solid angle at `v₀`, the sum of the three dihedral
  angles at `v₀` minus `π` (`solA`, Lemma `CM` (5)), is `√Δ · sol_euler_x_div_sqrtdelta = 2 arctan (√Δ / (2a))`.

Proof of `sol_eriksson`: with `yᵢ = √xᵢ`, `sᵢ = √(4 xᵢ Δ) = 2 yᵢ √Δ` and `dᵢ` the numbers `Δ₄` along the three
edges at `v₀`, the dihedral angle `π/2 + arctan (-dᵢ/sᵢ)` along edge `i` is the argument of `dᵢ + sᵢ i`
(`angle_dih`), and `(d₁ + s₁ i)(d₂ + s₂ i)(d₃ + s₃ i) = -λ (2a + √Δ i)²` with
`λ = ∏ (x_{opp} - (yᵢ - yⱼ)²) > 0` (the polynomial identities `erik_re`, `erik_im`). So the three angles add up
to `π + 2 arctan (√Δ/(2a))` modulo `2π` (`angle_prod`), and `0 < dihᵢ < π` fixes the multiple of `2π`.
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-! ## Symmetries of `Δ` -/

theorem odelta_perm2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    delta_x x2 x3 x1 x5 x6 x4 = delta_x x1 x2 x3 x4 x5 x6 := by
  unfold delta_x
  ring

theorem odelta_perm3 (x1 x2 x3 x4 x5 x6 : ℝ) :
    delta_x x3 x1 x2 x6 x4 x5 = delta_x x1 x2 x3 x4 x5 x6 := by
  unfold delta_x
  ring

/-! ## The rescaled dihedral angle -/

/-- An acute dihedral angle (`Δ₄ > 0`) is `√Δ · dih_x_div_sqrtdelta_posbranch`. -/
theorem dihatn_rescaled {x1 x2 x3 x4 x5 x6 : ℝ} (hx1 : 0 < x1) (hΔ : 0 < delta_x x1 x2 x3 x4 x5 x6)
    (hD4 : 0 < delta_x4 x1 x2 x3 x4 x5 x6) :
    dihatn_x x1 x2 x3 x4 x5 x6 =
      Real.sqrt (delta_x x1 x2 x3 x4 x5 x6) * dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 := by
  set D := delta_x x1 x2 x3 x4 x5 x6 with hD
  set D4 := delta_x4 x1 x2 x3 x4 x5 x6 with hD4def
  have hq : 0 < Real.sqrt (4 * x1 * D) := Real.sqrt_pos.mpr (by positivity)
  have hu : 0 < 4 * x1 * D / D4 ^ 2 := by positivity
  have hsu : Real.sqrt (4 * x1 * D / D4 ^ 2) = Real.sqrt (4 * x1 * D) / D4 := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hD4.le]
  have e : dihatn_x x1 x2 x3 x4 x5 x6 = Real.arctan (Real.sqrt (4 * x1 * D) / D4) := by
    unfold dihatn_x
    rw [← hD4def, ← hD, neg_div, Real.arctan_neg]
    have := Real.arctan_inv_of_pos (div_pos hD4 hq)
    rw [inv_div] at this
    linarith
  rw [e]
  unfold dih_x_div_sqrtdelta_posbranch matan
  rw [← hD, ← hD4def, if_neg hu.ne', if_pos hu, hsu]
  have hsq : Real.sqrt (4 * x1 * D) = Real.sqrt (4 * x1) * Real.sqrt D := Real.sqrt_mul (by positivity) _
  rw [hsq]
  have h1 : 0 < Real.sqrt (4 * x1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt D := Real.sqrt_pos.mpr hΔ
  field_simp

theorem dihatn_pos_lt (x1 x2 x3 x4 x5 x6 : ℝ) :
    0 < dihatn_x x1 x2 x3 x4 x5 x6 ∧ dihatn_x x1 x2 x3 x4 x5 x6 < π := by
  unfold dihatn_x
  constructor
  · linarith [Real.neg_pi_div_two_lt_arctan
      ((-(delta_x4 x1 x2 x3 x4 x5 x6)) / Real.sqrt ((4 : ℝ) * x1 * delta_x x1 x2 x3 x4 x5 x6))]
  · linarith [Real.arctan_lt_pi_div_two
      ((-(delta_x4 x1 x2 x3 x4 x5 x6)) / Real.sqrt ((4 : ℝ) * x1 * delta_x x1 x2 x3 x4 x5 x6))]

/-! ## Arguments of complex numbers -/

theorem arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.arg z = Real.arctan (z.im / z.re) := by
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← Complex.tan_arg, Real.arctan_tan h.1 h.2]

theorem arg_mk_of_re_pos {r i : ℝ} (hr : 0 < r) : Complex.arg ⟨r, i⟩ = Real.arctan (i / r) :=
  arg_eq_arctan_of_re_pos (z := ⟨r, i⟩) hr

theorem mk_ne_zero_of_im_pos {d s : ℝ} (hs : 0 < s) : (⟨d, s⟩ : ℂ) ≠ 0 := by
  intro h
  have h' : (⟨d, s⟩ : ℂ).im = (0 : ℂ).im := by rw [h]
  have : s = 0 := h'
  linarith

theorem mk_ne_zero_of_re_pos {r i : ℝ} (hr : 0 < r) : (⟨r, i⟩ : ℂ) ≠ 0 := by
  intro h
  have h' : (⟨r, i⟩ : ℂ).re = (0 : ℂ).re := by rw [h]
  have : r = 0 := h'
  linarith

/-- `π/2 + arctan (-d/s)` is the argument of `d + s i` (`s > 0`), as an angle. -/
theorem angle_dih {d s : ℝ} (hs : 0 < s) :
    ((π / 2 + Real.arctan (-d / s) : ℝ) : Real.Angle) = (Complex.arg ⟨d, s⟩ : Real.Angle) := by
  have hz : (⟨d, s⟩ : ℂ) = Complex.I * ⟨s, -d⟩ := by
    apply Complex.ext <;> simp
  rw [hz, Complex.arg_mul_coe_angle Complex.I_ne_zero (mk_ne_zero_of_re_pos hs), Complex.arg_I,
    arg_mk_of_re_pos hs, Real.Angle.coe_add]

/-- If `z₁ z₂ z₃ = -(λ w²)` with `λ > 0`, then `arg z₁ + arg z₂ + arg z₃ = π + 2 arg w` as angles. -/
theorem angle_prod {z1 z2 z3 w : ℂ} {lam : ℝ} (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) (h3 : z3 ≠ 0) (hw : w ≠ 0)
    (hl : 0 < lam) (h : z1 * z2 * z3 = -((lam : ℂ) * (w * w))) :
    (Complex.arg z1 : Real.Angle) + Complex.arg z2 + Complex.arg z3 =
      (π : Real.Angle) + (Complex.arg w + Complex.arg w) := by
  have h12 : z1 * z2 ≠ 0 := mul_ne_zero h1 h2
  have hww : w * w ≠ 0 := mul_ne_zero hw hw
  have hl0 : (lam : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hlww : (lam : ℂ) * (w * w) ≠ 0 := mul_ne_zero hl0 hww
  have e1 : (Complex.arg (z1 * z2 * z3) : Real.Angle) =
      Complex.arg z1 + Complex.arg z2 + Complex.arg z3 := by
    rw [Complex.arg_mul_coe_angle h12 h3, Complex.arg_mul_coe_angle h1 h2]
  have e2 : (Complex.arg (-((lam : ℂ) * (w * w))) : Real.Angle) =
      (π : Real.Angle) + (Complex.arg w + Complex.arg w) := by
    rw [Complex.arg_neg_coe_angle hlww, Complex.arg_real_mul _ hl, Complex.arg_mul_coe_angle hw hw]
    abel
  rw [← e1, h, e2]

/-! ## The polynomial identities -/

/-- `λ` at `v₀`: `∏ (x_{opp} - (yᵢ - yⱼ)²)` over the three faces at `v₀`. -/
noncomputable def lamE (y1 y2 y3 x4 x5 x6 : ℝ) : ℝ :=
  (x6 - (y1 - y2) ^ 2) * (x5 - (y1 - y3) ^ 2) * (x4 - (y2 - y3) ^ 2)

/-- The number `a` of Lemma `CM` (5) at `v₀`, in the lengths `yᵢ = √xᵢ` of the edges at `v₀`. -/
noncomputable def aE (y1 y2 y3 x4 x5 x6 : ℝ) : ℝ :=
  y1 * y2 * y3 + y1 * (y2 ^ 2 + y3 ^ 2 - x4) / 2 + y2 * (y1 ^ 2 + y3 ^ 2 - x5) / 2 +
    y3 * (y1 ^ 2 + y2 ^ 2 - x6) / 2

/-- The real part of `(d₁ + s₁ i)(d₂ + s₂ i)(d₃ + s₃ i) = -λ (2a + √Δ i)²`, with `√Δ²` replaced by `Δ`. -/
theorem erik_re (y1 y2 y3 x4 x5 x6 : ℝ) :
    delta_x4 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 * delta_x4 (y2 ^ 2) (y3 ^ 2) (y1 ^ 2) x5 x6 x4 *
        delta_x4 (y3 ^ 2) (y1 ^ 2) (y2 ^ 2) x6 x4 x5 -
      4 * delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 *
        (y2 * y3 * delta_x4 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 +
          y1 * y3 * delta_x4 (y2 ^ 2) (y3 ^ 2) (y1 ^ 2) x5 x6 x4 +
          y1 * y2 * delta_x4 (y3 ^ 2) (y1 ^ 2) (y2 ^ 2) x6 x4 x5) +
      lamE y1 y2 y3 x4 x5 x6 *
        (4 * aE y1 y2 y3 x4 x5 x6 ^ 2 - delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6) = 0 := by
  unfold delta_x4 delta_x lamE aE
  ring

/-- The imaginary part (divided by `2√Δ`). -/
theorem erik_im (y1 y2 y3 x4 x5 x6 : ℝ) :
    y1 * delta_x4 (y2 ^ 2) (y3 ^ 2) (y1 ^ 2) x5 x6 x4 * delta_x4 (y3 ^ 2) (y1 ^ 2) (y2 ^ 2) x6 x4 x5 +
      y2 * delta_x4 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 * delta_x4 (y3 ^ 2) (y1 ^ 2) (y2 ^ 2) x6 x4 x5 +
      y3 * delta_x4 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 * delta_x4 (y2 ^ 2) (y3 ^ 2) (y1 ^ 2) x5 x6 x4 -
      4 * y1 * y2 * y3 * delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 +
      2 * lamE y1 y2 y3 x4 x5 x6 * aE y1 y2 y3 x4 x5 x6 = 0 := by
  unfold delta_x4 delta_x lamE aE
  ring

/-! ## Eriksson's formula -/

/-- The solid angle at `v₀` by Girard's formula (Lemma `CM` (5)): the three dihedral angles at `v₀` minus `π`. -/
noncomputable def solA (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  dihatn_x x1 x2 x3 x4 x5 x6 + dih2atn_x x1 x2 x3 x4 x5 x6 + dih3atn_x x1 x2 x3 x4 x5 x6 - π

/-- **Eriksson's formula**: the solid angle at `v₀` is `√Δ · sol_euler_x_div_sqrtdelta`. -/
theorem sol_eriksson {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3)
    (hΔ : 0 < delta_x x1 x2 x3 x4 x5 x6) (ha : 0 < eulerA_x x1 x2 x3 x4 x5 x6)
    (hl : 0 < (x6 - (Real.sqrt x1 - Real.sqrt x2) ^ 2) * (x5 - (Real.sqrt x1 - Real.sqrt x3) ^ 2) *
      (x4 - (Real.sqrt x2 - Real.sqrt x3) ^ 2)) :
    solA x1 x2 x3 x4 x5 x6 =
      Real.sqrt (delta_x x1 x2 x3 x4 x5 x6) * sol_euler_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 := by
  obtain ⟨y1, hy1, rfl⟩ : ∃ y, 0 < y ∧ x1 = y ^ 2 :=
    ⟨Real.sqrt x1, Real.sqrt_pos.mpr h1, (Real.sq_sqrt h1.le).symm⟩
  obtain ⟨y2, hy2, rfl⟩ : ∃ y, 0 < y ∧ x2 = y ^ 2 :=
    ⟨Real.sqrt x2, Real.sqrt_pos.mpr h2, (Real.sq_sqrt h2.le).symm⟩
  obtain ⟨y3, hy3, rfl⟩ : ∃ y, 0 < y ∧ x3 = y ^ 2 :=
    ⟨Real.sqrt x3, Real.sqrt_pos.mpr h3, (Real.sq_sqrt h3.le).symm⟩
  have r1 : Real.sqrt (y1 ^ 2) = y1 := Real.sqrt_sq hy1.le
  have r2 : Real.sqrt (y2 ^ 2) = y2 := Real.sqrt_sq hy2.le
  have r3 : Real.sqrt (y3 ^ 2) = y3 := Real.sqrt_sq hy3.le
  rw [r1, r2, r3] at hl
  have haE : eulerA_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 = aE y1 y2 y3 x4 x5 x6 := by
    unfold eulerA_x aE
    rw [r1, r2, r3]
  rw [haE] at ha
  have hA' : Real.sqrt (y1 ^ 2 * y2 ^ 2 * y3 ^ 2) + Real.sqrt (y1 ^ 2) * (y2 ^ 2 + y3 ^ 2 - x4) / 2 +
      Real.sqrt (y2 ^ 2) * (y1 ^ 2 + y3 ^ 2 - x5) / 2 + Real.sqrt (y3 ^ 2) * (y1 ^ 2 + y2 ^ 2 - x6) / 2 =
      aE y1 y2 y3 x4 x5 x6 := by
    rw [show y1 ^ 2 * y2 ^ 2 * y3 ^ 2 = (y1 * y2 * y3) ^ 2 by ring, Real.sqrt_sq (by positivity), r1, r2, r3]
    unfold aE
    ring
  have Rre := erik_re y1 y2 y3 x4 x5 x6
  have Rim := erik_im y1 y2 y3 x4 x5 x6
  have hl' : 0 < lamE y1 y2 y3 x4 x5 x6 := hl
  -- the three dihedral angles
  have hs : ∀ y : ℝ, 0 < y → Real.sqrt (4 * y ^ 2 * delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6) =
      2 * y * Real.sqrt (delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6) := by
    intro y hy
    have hD0 := Real.sqrt_nonneg (delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6)
    have e : (2 * y * Real.sqrt (delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6)) ^ 2 =
        4 * y ^ 2 * delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 := by
      rw [mul_pow, Real.sq_sqrt hΔ.le]
      ring
    rw [← e]
    exact Real.sqrt_sq (by positivity)
  have e1 : dihatn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 =
      π / 2 + Real.arctan (-delta_x4 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 /
        (2 * y1 * Real.sqrt (delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6))) := by
    unfold dihatn_x
    rw [hs y1 hy1]
  have e2 : dih2atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 =
      π / 2 + Real.arctan (-delta_x4 (y2 ^ 2) (y3 ^ 2) (y1 ^ 2) x5 x6 x4 /
        (2 * y2 * Real.sqrt (delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6))) := by
    unfold dih2atn_x dihatn_x
    rw [odelta_perm2 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6, hs y2 hy2]
  have e3 : dih3atn_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 =
      π / 2 + Real.arctan (-delta_x4 (y3 ^ 2) (y1 ^ 2) (y2 ^ 2) x6 x4 x5 /
        (2 * y3 * Real.sqrt (delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6))) := by
    unfold dih3atn_x dihatn_x
    rw [odelta_perm3 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6, hs y3 hy3]
  unfold solA sol_euler_x_div_sqrtdelta
  rw [e1, e2, e3, hA']
  -- abbreviations
  set Δ := delta_x (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 with hΔdef
  set D := Real.sqrt Δ with hDdef
  set a := aE y1 y2 y3 x4 x5 x6 with hadef
  set lam := lamE y1 y2 y3 x4 x5 x6 with hlamdef
  set d1 := delta_x4 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) x4 x5 x6 with hd1
  set d2 := delta_x4 (y2 ^ 2) (y3 ^ 2) (y1 ^ 2) x5 x6 x4 with hd2
  set d3 := delta_x4 (y3 ^ 2) (y1 ^ 2) (y2 ^ 2) x6 x4 x5 with hd3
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
  have ha2 : 0 < 2 * a := by linarith
  have s1 : 0 < 2 * y1 * D := mul_pos (mul_pos two_pos hy1) hD
  have s2 : 0 < 2 * y2 * D := mul_pos (mul_pos two_pos hy2) hD
  have s3 : 0 < 2 * y3 * D := mul_pos (mul_pos two_pos hy3) hD
  have hang := angle_prod (mk_ne_zero_of_im_pos (d := d1) s1) (mk_ne_zero_of_im_pos (d := d2) s2)
    (mk_ne_zero_of_im_pos (d := d3) s3) (mk_ne_zero_of_re_pos (i := D) ha2) hl' key
  rw [← angle_dih (d := d1) s1, ← angle_dih (d := d2) s2, ← angle_dih (d := d3) s3,
    arg_mk_of_re_pos (i := D) ha2] at hang
  simp only [← Real.Angle.coe_add] at hang
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
  -- bounds
  have b1 := Real.neg_pi_div_two_lt_arctan (-d1 / (2 * y1 * D))
  have b1' := Real.arctan_lt_pi_div_two (-d1 / (2 * y1 * D))
  have b2 := Real.neg_pi_div_two_lt_arctan (-d2 / (2 * y2 * D))
  have b2' := Real.arctan_lt_pi_div_two (-d2 / (2 * y2 * D))
  have b3 := Real.neg_pi_div_two_lt_arctan (-d3 / (2 * y3 * D))
  have b3' := Real.arctan_lt_pi_div_two (-d3 / (2 * y3 * D))
  have hq : 0 < D / (2 * a) := div_pos hD ha2
  have bw := Real.arctan_pos.mpr hq
  have bw' := Real.arctan_lt_pi_div_two (D / (2 * a))
  have hpi := Real.pi_pos
  have hlt : 2 * π * (k : ℝ) < 2 * π * 1 := by
    rw [← hk]
    linarith only [b1, b1', b2, b2', b3, b3', bw, bw', hpi]
  have hgt : 2 * π * (-1) < 2 * π * (k : ℝ) := by
    rw [← hk]
    linarith only [b1, b1', b2, b2', b3, b3', bw, bw', hpi]
  have hk1 : (k : ℝ) < 1 := lt_of_mul_lt_mul_left hlt (by linarith only [hpi])
  have hk2 : -1 < (k : ℝ) := lt_of_mul_lt_mul_left hgt (by linarith only [hpi])
  have hk0 : k = 0 := by
    have i1 : k < 1 := by exact_mod_cast hk1
    have i2 : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0, Int.cast_zero, mul_zero] at hk
  -- the right-hand side
  have hpos : 0 < Δ / (4 * a ^ 2) := by positivity
  have hsq : Real.sqrt (Δ / (4 * a ^ 2)) = D / (2 * a) := by
    rw [Real.sqrt_div' _ (by positivity), ← hDdef, show (4 : ℝ) * a ^ 2 = (2 * a) ^ 2 by ring,
      Real.sqrt_sq ha2.le]
  rw [matan_of_pos hpos, hsq]
  have hfin : D * (Real.arctan (D / (2 * a)) / (D / (2 * a)) / a) = 2 * Real.arctan (D / (2 * a)) := by
    have hD0 : D ≠ 0 := hD.ne'
    have ha0 : a ≠ 0 := ha.ne'
    field_simp
  rw [hfin]
  linarith only [hk]

end Cells

end Kepler
