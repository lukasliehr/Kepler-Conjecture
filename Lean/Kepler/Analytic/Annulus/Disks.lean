import Kepler.Analytic.Annulus.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Lemma `disks` of the text

`g(h) = arccos(h/2) - π/6`. **Lemma `disks`** (`disks`): for `h, h' ∈ [1, h0]`,
`arc(2h, 2h', 2) ≥ g(h) + g(h')`, where `arc(2h, 2h', 2) = arccos((h² + h'² - 1)/(2 h h'))`.
Consequence (`angle_ge_gdisk`): two points of a packing in `𝔹` subtend an angle at least `g(h_v) + g(h_w)` at the
origin, so the spherical caps of these radii have disjoint interiors.

The proof: `Φ(x) = arc(2x, 2h', 2) - arccos(x/2)` is increasing on `[1, h0]` (its derivative is
`1/√(4 - x²) - (x² - h'² + 1)/(x √V)` with `V = 4x²h'² - (x² + h'² - 1)²`, and
`x² V - (x² - h'² + 1)² (4 - x²) = 4 (h'² - 1)(2x² - h'² + 1) ≥ 0`), and `Φ(1) = arccos(h'/2) - π/3`.
-/

namespace Kepler

open Set
open scoped Real RealInnerProductSpace

/-- `g(h) = arccos(h/2) - π/6`. -/
noncomputable def gdisk (h : ℝ) : ℝ := Real.arccos (h / 2) - π / 6

theorem arccos_half : Real.arccos (1 / 2) = π / 3 := by
  rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

theorem disks_mono {h' : ℝ} (h1' : 1 ≤ h') (h2' : h' ≤ h0) :
    MonotoneOn (fun x => Real.arccos ((x ^ 2 + h' ^ 2 - 1) / (2 * x * h')) - Real.arccos (x / 2))
      (Icc 1 h0) := by
  have hh0 : h0 = 1.26 := rfl
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (f' := fun x => -(1 / √(1 - ((x ^ 2 + h' ^ 2 - 1) / (2 * x * h')) ^ 2)) *
      ((x ^ 2 - h' ^ 2 + 1) / (2 * x ^ 2 * h')) - -(1 / √(1 - (x / 2) ^ 2)) * (1 / 2))
  · apply ContinuousOn.sub
    · apply Real.continuous_arccos.comp_continuousOn
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx
      have := hx.1
      positivity
    · exact (Real.continuous_arccos.comp (continuous_id.div_const 2)).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hxp : 0 < x := by linarith
    have hhp : 0 < h' := by linarith
    -- the argument of the first arccos lies in `(-1, 1)`
    have hV : 0 < 4 * x ^ 2 * h' ^ 2 - (x ^ 2 + h' ^ 2 - 1) ^ 2 := by
      have e : 4 * x ^ 2 * h' ^ 2 - (x ^ 2 + h' ^ 2 - 1) ^ 2 =
          (1 - (x - h') ^ 2) * ((x + h') ^ 2 - 1) := by ring
      rw [e]
      apply mul_pos
      · nlinarith [hh0]
      · nlinarith
    have hu1 : (x ^ 2 + h' ^ 2 - 1) / (2 * x * h') ≠ -1 := by
      intro h
      rw [div_eq_iff (by positivity)] at h
      nlinarith
    have hu2 : (x ^ 2 + h' ^ 2 - 1) / (2 * x * h') ≠ 1 := by
      intro h
      rw [div_eq_iff (by positivity)] at h
      nlinarith
    have hdu : HasDerivAt (fun x => (x ^ 2 + h' ^ 2 - 1) / (2 * x * h'))
        ((x ^ 2 - h' ^ 2 + 1) / (2 * x ^ 2 * h')) x := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + h' ^ 2 - 1) (2 * x) x := by
        simpa using ((hasDerivAt_pow 2 x).add_const (h' ^ 2)).sub_const 1
      have h2 : HasDerivAt (fun x : ℝ => 2 * x * h') (2 * h') x := by
        simpa using ((hasDerivAt_id x).const_mul 2).mul_const h'
      have := h1.div h2 (by positivity)
      have e : (2 * x * (2 * x * h') - (x ^ 2 + h' ^ 2 - 1) * (2 * h')) / (2 * x * h') ^ 2 =
          (x ^ 2 - h' ^ 2 + 1) / (2 * x ^ 2 * h') := by
        rw [div_eq_div_iff (by positivity) (by positivity)]; ring
      rw [e] at this
      exact this
    have hd1 := (Real.hasDerivAt_arccos hu1 hu2).comp x hdu
    have hd2 : HasDerivAt (fun x : ℝ => Real.arccos (x / 2)) (-(1 / √(1 - (x / 2) ^ 2)) * (1 / 2)) x := by
      have hv1 : x / 2 ≠ -1 := by intro h; linarith
      have hv2 : x / 2 ≠ 1 := by intro h; nlinarith [hh0]
      have hd2' := (Real.hasDerivAt_arccos hv1 hv2).comp x ((hasDerivAt_id x).div_const 2)
      exact hd2'
    exact (hd1.sub hd2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hxp : 0 < x := by linarith
    have hhp : 0 < h' := by linarith
    set u' := (x ^ 2 - h' ^ 2 + 1) / (2 * x ^ 2 * h') with hu'
    set A := 1 - ((x ^ 2 + h' ^ 2 - 1) / (2 * x * h')) ^ 2 with hA
    set B := 1 - (x / 2) ^ 2 with hB
    have hBp : 0 < B := by rw [hB]; nlinarith [hh0]
    have hAp : 0 < A := by
      have e : A = (4 * x ^ 2 * h' ^ 2 - (x ^ 2 + h' ^ 2 - 1) ^ 2) / (4 * x ^ 2 * h' ^ 2) := by
        rw [hA]; field_simp; ring
      rw [e]
      apply div_pos _ (by positivity)
      have e2 : 4 * x ^ 2 * h' ^ 2 - (x ^ 2 + h' ^ 2 - 1) ^ 2 = (1 - (x - h') ^ 2) * ((x + h') ^ 2 - 1) := by
        ring
      rw [e2]
      apply mul_pos
      · nlinarith [hh0]
      · nlinarith
    have hsA := Real.sqrt_pos.mpr hAp
    have hsB := Real.sqrt_pos.mpr hBp
    show 0 ≤ -(1 / √A) * u' - -(1 / √B) * (1 / 2)
    rcases le_or_gt u' 0 with hu | hu
    · have : 0 ≤ -(1 / √A) * u' := by
        have := div_pos one_pos hsA
        nlinarith
      have : 0 ≤ 1 / √B * (1 / 2) := by positivity
      linarith
    · -- `4 u'² B ≤ A`
      have key : 4 * u' ^ 2 * B ≤ A := by
        have e : A - 4 * u' ^ 2 * B =
            4 * (h' ^ 2 - 1) * (2 * x ^ 2 - h' ^ 2 + 1) / (4 * x ^ 4 * h' ^ 2) := by
          rw [hA, hu', hB]
          field_simp
          ring
        have : 0 ≤ 4 * (h' ^ 2 - 1) * (2 * x ^ 2 - h' ^ 2 + 1) / (4 * x ^ 4 * h' ^ 2) := by
          apply div_nonneg _ (by positivity)
          apply mul_nonneg (mul_nonneg (by norm_num) (by nlinarith))
          nlinarith [hh0]
        linarith
      have h2 : 2 * u' * √B ≤ √A := by
        have hnn : 0 ≤ 2 * u' * √B := by positivity
        calc 2 * u' * √B = √((2 * u' * √B) ^ 2) := (Real.sqrt_sq hnn).symm
          _ ≤ √A := by
            apply Real.sqrt_le_sqrt
            rw [mul_pow, mul_pow, Real.sq_sqrt hBp.le]
            nlinarith
      have h3 : u' / √A ≤ 1 / √B * (1 / 2) := by
        rw [div_le_iff₀ hsA]
        have : 1 / √B * (1 / 2) * √A = √A / (2 * √B) := by field_simp
        rw [this, le_div_iff₀ (by positivity)]
        linarith
      have : -(1 / √A) * u' = -(u' / √A) := by ring
      rw [this]
      linarith

/-- **Lemma `disks`.** -/
theorem disks {h h' : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ h0) (h1' : 1 ≤ h') (h2' : h' ≤ h0) :
    gdisk h + gdisk h' ≤ Real.arccos ((h ^ 2 + h' ^ 2 - 1) / (2 * h * h')) := by
  have hm := disks_mono h1' h2' ⟨le_rfl, by norm_num [h0]⟩ ⟨h1, h2⟩ h1
  have hhp : 0 < h' := by linarith
  have e1 : ((1 : ℝ) ^ 2 + h' ^ 2 - 1) / (2 * 1 * h') = h' / 2 := by field_simp; ring
  simp only at hm
  rw [e1, arccos_half] at hm
  unfold gdisk
  linarith

/-- Two points of a packing in `𝔹` subtend at the origin an angle at least `g(h_v) + g(h_w)`. -/
theorem angle_ge_gdisk {v w : R3} (hv1 : 2 ≤ ‖v‖) (hv2 : ‖v‖ ≤ 2 * h0) (hw1 : 2 ≤ ‖w‖) (hw2 : ‖w‖ ≤ 2 * h0)
    (hd : 2 ≤ dist v w) : gdisk (‖v‖ / 2) + gdisk (‖w‖ / 2) ≤ InnerProductGeometry.angle v w := by
  have h := disks (h := ‖v‖ / 2) (h' := ‖w‖ / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  refine le_trans h ?_
  unfold InnerProductGeometry.angle
  apply Real.arccos_le_arccos
  have hvp : 0 < ‖v‖ := by linarith
  have hwp : 0 < ‖w‖ := by linarith
  have hin : ⟪v, w⟫ = (‖v‖ ^ 2 + ‖w‖ ^ 2 - dist v w ^ 2) / 2 := by
    rw [dist_eq_norm, @norm_sub_sq_real]; ring
  have hd2 : (2 : ℝ) ^ 2 ≤ dist v w ^ 2 := pow_le_pow_left₀ (by norm_num) hd 2
  rw [hin, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (‖v‖ ^ 2 + ‖w‖ ^ 2 - dist v w ^ 2) / 2 ≤ (‖v‖ ^ 2 + ‖w‖ ^ 2 - 4) / 2 := by linarith
  have e : ((‖v‖ / 2) ^ 2 + (‖w‖ / 2) ^ 2 - 1) * (‖v‖ * ‖w‖) =
      (‖v‖ ^ 2 + ‖w‖ ^ 2 - 4) / 2 * (2 * (‖v‖ / 2) * (‖w‖ / 2)) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right this (by positivity)

end Kepler

#print axioms Kepler.disks
#print axioms Kepler.angle_ge_gdisk
