import Kepler.Analytic.Geom.Simplex
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Cylindrical coordinates

For an orthonormal frame `(p, q, e)` of `ℝ³` the map `Ψ x = (⟨e, x⟩, (⟨p, x⟩, ⟨q, x⟩))` to `ℝ × ℝ²` preserves volume
(`Frame.measurePreserving_psi`). In the plane `ℝ²` polar coordinates give the volume of a set described by the
distance `r` from the axis `ℝe`, the height `z` along it and the angle `θ` about it (`volume_cyl`):

  `vol {x : (r, z) ∈ D, θ ∈ I} = (∫⁻ z, ∫⁻ r > 0, r 1_D(r, z)) · |I ∩ (-π, π)|`.

The angle is `θ = arg(⟨p, x⟩ + i ⟨q, x⟩)`.
-/

namespace Kepler

open MeasureTheory Set
open scoped Real RealInnerProductSpace ENNReal

/-- An orthonormal frame of `ℝ³`. -/
structure Frame where
  p : R3
  q : R3
  e : R3
  hon : Orthonormal ℝ ![p, q, e]

/-- The orthonormal basis of a frame. -/
noncomputable def Frame.basis (F : Frame) : OrthonormalBasis (Fin 3) ℝ R3 :=
  (basisOfOrthonormalOfCardEqFinrank F.hon (by simp)).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact F.hon)

theorem Frame.basis_apply (F : Frame) (i : Fin 3) : F.basis i = ![F.p, F.q, F.e] i := by
  simp [Frame.basis]

/-- The cylindrical coordinates of a point: the height along `e`, and the coordinates in the plane of `p, q`. -/
noncomputable def Frame.psi (F : Frame) (x : R3) : ℝ × (ℝ × ℝ) := (⟪F.e, x⟫, (⟪F.p, x⟫, ⟪F.q, x⟫))

/-- The map `f ↦ (f 2, (f 0, f 1))` from `ℝ^(Fin 3)` to `ℝ × ℝ²` preserves volume. -/
theorem measurePreserving_coords_fun :
    MeasurePreserving (fun f : Fin 3 → ℝ => (f 2, (f 0, f 1))) volume volume := by
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have hfun : (fun f : Fin 3 → ℝ => (f 2, (f 0, f 1))) =
      Prod.map id MeasurableEquiv.finTwoArrow ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2 := by
    funext f
    rfl
  rw [hfun]
  exact h3.comp h2

/-- The volume of the preimage of a set under `y ↦ (y 2, (y 0, y 1))`. -/
theorem volume_preimage_coords (T : Set (ℝ × (ℝ × ℝ))) (hT : MeasurableSet T) :
    volume ((fun y : R3 => (y 2, (y 0, y 1))) ⁻¹' T) = volume T := by
  have hm : MeasurableSet ((fun y : R3 => (y 2, (y 0, y 1))) ⁻¹' T) := by
    apply hT.preimage
    fun_prop
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage hm.nullMeasurableSet]
  exact measurePreserving_coords_fun.measure_preimage hT.nullMeasurableSet

theorem Frame.psi_eq (F : Frame) :
    F.psi = (fun y : R3 => (y 2, (y 0, y 1))) ∘ F.basis.repr := by
  funext x
  simp only [Frame.psi, Function.comp, OrthonormalBasis.repr_apply_apply, Frame.basis_apply]
  rfl

/-- **The cylindrical coordinates preserve volume.** -/
theorem Frame.volume_preimage_psi (F : Frame) (T : Set (ℝ × (ℝ × ℝ))) (hT : MeasurableSet T) :
    volume (F.psi ⁻¹' T) = volume T := by
  have hm : MeasurableSet ((fun y : R3 => (y 2, (y 0, y 1))) ⁻¹' T) := by
    apply hT.preimage
    fun_prop
  rw [F.psi_eq, Set.preimage_comp, F.basis.repr.measurePreserving.measure_preimage hm.nullMeasurableSet,
    volume_preimage_coords T hT]

/-! ## Polar coordinates in the plane -/

/-- The distance from the origin and the angle of a point of the plane. -/
noncomputable def pr (w : ℝ × ℝ) : ℝ := Real.sqrt (w.1 ^ 2 + w.2 ^ 2)
noncomputable def parg (w : ℝ × ℝ) : ℝ := Complex.arg (Complex.equivRealProd.symm w)

theorem pr_polar {r θ : ℝ} (hr : 0 < r) : pr (r * Real.cos θ, r * Real.sin θ) = r := by
  unfold pr
  rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
    nlinarith [Real.sin_sq_add_cos_sq θ]]
  exact Real.sqrt_sq hr.le

theorem parg_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-π) π) :
    parg (r * Real.cos θ, r * Real.sin θ) = θ := by
  unfold parg
  have : Complex.equivRealProd.symm (r * Real.cos θ, r * Real.sin θ) = r * Complex.exp (θ * Complex.I) := by
    apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [this, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨hθ.1, by linarith [hθ.2]⟩

/-- **The area of a planar set described in polar coordinates.** -/
theorem volume_polar_set (g : ℝ → Prop) (I : Set ℝ) (hg : MeasurableSet {r | g r}) (hI : MeasurableSet I) :
    volume {w : ℝ × ℝ | g (pr w) ∧ parg w ∈ I} =
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * {r | g r}.indicator 1 r) * volume (I ∩ Ioo (-π) π) := by
  have hm : MeasurableSet {w : ℝ × ℝ | g (pr w) ∧ parg w ∈ I} := by
    apply MeasurableSet.inter
    · exact (show Measurable pr by unfold pr; fun_prop) hg
    · exact (show Measurable parg by
        unfold parg
        exact Complex.measurable_arg.comp Complex.measurableEquivRealProd.symm.measurable) hI
  rw [← lintegral_indicator_one hm, ← lintegral_comp_polarCoord_symm]
  have key : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      {w : ℝ × ℝ | g (pr w) ∧ parg w ∈ I}.indicator 1 (polarCoord.symm p) =
      (ENNReal.ofReal p.1 * {r | g r}.indicator 1 p.1) * I.indicator 1 p.2 := by
    classical
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    simp only [mem_Ioi] at hr
    have h1 : pr (r * Real.cos θ, r * Real.sin θ) = r := pr_polar hr
    have h2 : parg (r * Real.cos θ, r * Real.sin θ) = θ := parg_polar (θ := θ) hr hθ
    rw [polarCoord_symm_apply, smul_eq_mul, Set.indicator_apply, Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_setOf_eq, h1, h2, Pi.one_apply]
    by_cases ha : g r <;> by_cases hb : θ ∈ I <;> simp [ha, hb]
  rw [setLIntegral_congr_fun (by
    rw [polarCoord_target]
    exact measurableSet_Ioi.prod measurableSet_Ioo) key]
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [lintegral_prod_mul (f := fun r => ENNReal.ofReal r * {r | g r}.indicator 1 r) (g := I.indicator 1)
    (ENNReal.measurable_ofReal.mul (measurable_one.indicator hg)).aemeasurable
    (measurable_one.indicator hI).aemeasurable]
  rw [lintegral_indicator_one hI, Measure.restrict_apply hI]

/-! ## Cylindrical coordinates in space -/

/-- The height of a point along the axis of a frame. -/
noncomputable def Frame.z (F : Frame) (x : R3) : ℝ := ⟪F.e, x⟫
/-- The distance of a point from the axis of a frame. -/
noncomputable def Frame.r (F : Frame) (x : R3) : ℝ := pr (⟪F.p, x⟫, ⟪F.q, x⟫)
/-- The angle of a point about the axis of a frame, in `(-π, π]`, from `p` towards `q`. -/
noncomputable def Frame.θ (F : Frame) (x : R3) : ℝ := parg (⟪F.p, x⟫, ⟪F.q, x⟫)

theorem measurable_pr : Measurable pr := by unfold pr; fun_prop

theorem measurable_parg : Measurable parg := by
  unfold parg
  exact Complex.measurable_arg.comp Complex.measurableEquivRealProd.symm.measurable

/-- **Volumes in cylindrical coordinates.** -/
theorem Frame.volume_cyl (F : Frame) (D : Set (ℝ × ℝ)) (I : Set ℝ) (hD : MeasurableSet D)
    (hI : MeasurableSet I) :
    volume {x : R3 | (F.r x, F.z x) ∈ D ∧ F.θ x ∈ I} =
      (∫⁻ z, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * D.indicator 1 (r, z)) * volume (I ∩ Ioo (-π) π) := by
  have hT : MeasurableSet {y : ℝ × (ℝ × ℝ) | (pr y.2, y.1) ∈ D ∧ parg y.2 ∈ I} := by
    apply MeasurableSet.inter
    · exact ((measurable_pr.comp measurable_snd).prodMk measurable_fst) hD
    · exact (measurable_parg.comp measurable_snd) hI
  have e : {x : R3 | (F.r x, F.z x) ∈ D ∧ F.θ x ∈ I} =
      F.psi ⁻¹' {y : ℝ × (ℝ × ℝ) | (pr y.2, y.1) ∈ D ∧ parg y.2 ∈ I} := rfl
  rw [e, F.volume_preimage_psi _ hT, Measure.volume_eq_prod, Measure.prod_apply hT]
  have hslice : ∀ z : ℝ, volume (Prod.mk z ⁻¹' {y : ℝ × (ℝ × ℝ) | (pr y.2, y.1) ∈ D ∧ parg y.2 ∈ I}) =
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * D.indicator 1 (r, z)) * volume (I ∩ Ioo (-π) π) := by
    intro z
    have hg : MeasurableSet {r : ℝ | (r, z) ∈ D} := measurable_prodMk_right hD
    have h := volume_polar_set (fun r => (r, z) ∈ D) I hg hI
    have e1 : Prod.mk z ⁻¹' {y : ℝ × (ℝ × ℝ) | (pr y.2, y.1) ∈ D ∧ parg y.2 ∈ I} =
        {w : ℝ × ℝ | (fun r => (r, z) ∈ D) (pr w) ∧ parg w ∈ I} := rfl
    rw [e1, h]
    congr 1
  simp_rw [hslice]
  rw [lintegral_mul_const' _ _ (measure_ne_top_of_subset inter_subset_right
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))]

/-! ## The unit ball in cylindrical coordinates -/

theorem lintegral_ofReal_id_Ioo {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ r in Ioo (0 : ℝ) a, ENNReal.ofReal r = ENNReal.ofReal (a ^ 2 / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha, integral_id]
    ring_nf
  · exact (continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hr.1.le

/-- The inner integral for the unit ball: `∫_{r > 0, r² + z² < 1} r dr = (1 - z²) / 2` for `|z| < 1`. -/
theorem inner_ball (z : ℝ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1}.indicator 1 (r, z) =
      ENNReal.ofReal ((1 - z ^ 2) / 2) := by
  classical
  by_cases hz : z ^ 2 < 1
  · set a := Real.sqrt (1 - z ^ 2) with ha
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hsq : a ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by linarith)
    have e : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r * {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1}.indicator 1 (r, z) =
        (Ioo (0 : ℝ) a).indicator (fun r => ENNReal.ofReal r) r := by
      intro r hr
      simp only [mem_Ioi] at hr
      simp only [Set.indicator_apply, Set.mem_setOf_eq, mem_Ioo, Pi.one_apply]
      have : r ^ 2 + z ^ 2 < 1 ↔ r < a := by
        constructor
        · intro h
          nlinarith [sq_nonneg (r - a), sq_nonneg (r + a)]
        · intro h
          nlinarith
      by_cases h1 : r ^ 2 + z ^ 2 < 1
      · rw [if_pos h1, if_pos ⟨hr, this.mp h1⟩, mul_one]
      · rw [if_neg h1, if_neg (fun h => h1 (this.mpr h.2)), mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
      lintegral_ofReal_id_Ioo ha0, hsq]
  · push Not at hz
    have e : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r * {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1}.indicator 1 (r, z) = 0 := by
      intro r hr
      simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
      rw [if_neg (by nlinarith [sq_nonneg r]), mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_zero, ENNReal.ofReal_eq_zero.mpr (by linarith)]

/-- `∫ (1 - z²) / 2 dz = 2 / 3` over `|z| < 1` (and the integrand vanishes elsewhere). -/
theorem outer_ball : ∫⁻ z : ℝ, ENNReal.ofReal ((1 - z ^ 2) / 2) = ENNReal.ofReal (2 / 3) := by
  have e : ∀ z : ℝ, ENNReal.ofReal ((1 - z ^ 2) / 2) = (Ioo (-1 : ℝ) 1).indicator (fun z => ENNReal.ofReal ((1 - z ^ 2) / 2)) z := by
    intro z
    by_cases hz : z ∈ Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, ENNReal.ofReal_eq_zero]
      simp only [mem_Ioo, not_and_or, not_lt] at hz
      rcases hz with h | h <;> nlinarith
  rw [lintegral_congr e, lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    norm_num [integral_pow, sub_div]
  · exact (by fun_prop : Continuous fun z : ℝ => (1 - z ^ 2) / 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    simp only [mem_Ioo] at hz
    simp only [Pi.zero_apply]
    nlinarith

/-- `‖x‖² = r² + z²` in a frame. -/
theorem Frame.norm_sq (F : Frame) (x : R3) : ‖x‖ ^ 2 = F.r x ^ 2 + F.z x ^ 2 := by
  have h := F.basis.sum_inner_mul_inner x x
  simp only [Fin.sum_univ_three, Frame.basis_apply] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h
  have hr : F.r x ^ 2 = ⟪F.p, x⟫ ^ 2 + ⟪F.q, x⟫ ^ 2 := by
    unfold Frame.r pr
    rw [Real.sq_sqrt (by positivity)]
  rw [hr, Frame.z, ← real_inner_self_eq_norm_sq, ← h, real_inner_comm x F.p, real_inner_comm x F.q,
    real_inner_comm x F.e]
  ring

/-- **The volume of a wedge of the unit ball**: the points of the unit ball with angle in `I` about the axis
have volume `(2/3) |I ∩ (-π, π)|`. -/
theorem Frame.volume_ball_angle (F : Frame) (I : Set ℝ) (hI : MeasurableSet I) :
    volume {x : R3 | x ∈ Metric.ball (0 : R3) 1 ∧ F.θ x ∈ I} =
      ENNReal.ofReal (2 / 3) * volume (I ∩ Ioo (-π) π) := by
  have hD : MeasurableSet {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1} :=
    measurableSet_lt (by fun_prop) measurable_const
  have e : {x : R3 | x ∈ Metric.ball (0 : R3) 1 ∧ F.θ x ∈ I} =
      {x : R3 | (F.r x, F.z x) ∈ {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1} ∧ F.θ x ∈ I} := by
    ext x
    simp only [Metric.mem_ball, dist_zero_right, mem_setOf_eq]
    rw [← F.norm_sq x]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith [norm_nonneg x], h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      nlinarith [norm_nonneg x]
  rw [e, F.volume_cyl _ I hD hI]
  simp_rw [inner_ball]
  rw [outer_ball]

end Kepler
