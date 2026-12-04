import Kepler.Analytic.Geom.Azim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Lemma `poly-area` of the text

**Volumes in cylindrical coordinates, general form** (`Frame.volume_cyl_theta`): for a measurable set `S` of
triples `(r, θ, z)`,

  `vol {x : (r, θ, z)(x) ∈ S} = ∫_{θ ∈ (-π, π)} ∫_z ∫_{r > 0} r 1_S(r, θ, z)`.

For the region of the unit ball above the plane `z = 0` where `r C ≤ z tan a` (`C > 0` fixed) the inner double
integral is `(1 - C/√(C² + tan² a))/3` (`inner_cone`).
-/

namespace Kepler

open MeasureTheory Set
open scoped Real RealInnerProductSpace ENNReal

/-! ## Polar and cylindrical coordinates, general form -/

/-- **Areas in polar coordinates** (general form). -/
theorem volume_polar_gen (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    volume {w : ℝ × ℝ | (pr w, parg w) ∈ S} =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * S.indicator 1 p := by
  have hm : MeasurableSet {w : ℝ × ℝ | (pr w, parg w) ∈ S} := (measurable_pr.prodMk measurable_parg) hS
  rw [← lintegral_indicator_one hm, ← lintegral_comp_polarCoord_symm, polarCoord_target]
  apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  rintro ⟨r, θ⟩ ⟨hr, hθ⟩
  simp only [mem_Ioi] at hr
  have h1 : pr (r * Real.cos θ, r * Real.sin θ) = r := pr_polar hr
  have h2 : parg (r * Real.cos θ, r * Real.sin θ) = θ := parg_polar (θ := θ) hr hθ
  dsimp only
  rw [polarCoord_symm_apply, smul_eq_mul]
  have hmem : (r * Real.cos θ, r * Real.sin θ) ∈ {w : ℝ × ℝ | (pr w, parg w) ∈ S} ↔ (r, θ) ∈ S := by
    rw [Set.mem_setOf_eq, h1, h2]
  by_cases hrθ : (r, θ) ∈ S
  · rw [Set.indicator_of_mem (hmem.mpr hrθ), Set.indicator_of_mem hrθ, Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem (fun h => hrθ (hmem.mp h)), Set.indicator_of_notMem hrθ]

/-- **Volumes in cylindrical coordinates** (general form). -/
theorem Frame.volume_cyl_gen (F : Frame) (S : Set (ℝ × ℝ × ℝ)) (hS : MeasurableSet S) :
    volume {x : R3 | (F.r x, F.θ x, F.z x) ∈ S} =
      ∫⁻ z, ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * S.indicator 1 (p.1, p.2, z) := by
  have hT : MeasurableSet {y : ℝ × (ℝ × ℝ) | (pr y.2, parg y.2, y.1) ∈ S} :=
    ((measurable_pr.comp measurable_snd).prodMk
      ((measurable_parg.comp measurable_snd).prodMk measurable_fst)) hS
  have e : {x : R3 | (F.r x, F.θ x, F.z x) ∈ S} =
      F.psi ⁻¹' {y : ℝ × (ℝ × ℝ) | (pr y.2, parg y.2, y.1) ∈ S} := rfl
  rw [e, F.volume_preimage_psi _ hT, Measure.volume_eq_prod, Measure.prod_apply hT]
  congr 1
  funext z
  have hSz : MeasurableSet {p : ℝ × ℝ | (p.1, p.2, z) ∈ S} :=
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)) hS
  have h := volume_polar_gen _ hSz
  have e1 : Prod.mk z ⁻¹' {y : ℝ × (ℝ × ℝ) | (pr y.2, parg y.2, y.1) ∈ S} =
      {w : ℝ × ℝ | (pr w, parg w) ∈ {p : ℝ × ℝ | (p.1, p.2, z) ∈ S}} := rfl
  rw [e1, h]
  rfl

/-- **Volumes in cylindrical coordinates**, with the angle outside. -/
theorem Frame.volume_cyl_theta (F : Frame) (S : Set (ℝ × ℝ × ℝ)) (hS : MeasurableSet S) :
    volume {x : R3 | (F.r x, F.θ x, F.z x) ∈ S} =
      ∫⁻ θ in Ioo (-π) π, ∫⁻ z, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * S.indicator 1 (r, θ, z) := by
  have hf : Measurable fun q : ℝ × ℝ × ℝ => ENNReal.ofReal q.1 * S.indicator 1 q :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (measurable_one.indicator hS)
  rw [F.volume_cyl_gen S hS]
  have step : ∀ z : ℝ, ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * S.indicator 1 (p.1, p.2, z) =
      ∫⁻ θ in Ioo (-π) π, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * S.indicator 1 (r, θ, z) := by
    intro z
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm]
    exact (hf.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).aemeasurable
  simp_rw [step]
  rw [lintegral_lintegral_swap]
  have hg : Measurable fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal q.2 * S.indicator 1 (q.2, q.1.2, q.1.1) :=
    hf.comp (measurable_snd.prodMk (measurable_fst.snd.prodMk measurable_fst.fst))
  exact (hg.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).aemeasurable

/-! ## The inner integral over a circular cone -/

theorem integral_sq_div (z0 c t : ℝ) :
    ∫ z in (0 : ℝ)..z0, (z * t / c) ^ 2 / 2 = t ^ 2 * z0 ^ 3 / (6 * c ^ 2) := by
  have : (fun z : ℝ => (z * t / c) ^ 2 / 2) = fun z => (t ^ 2 / (2 * c ^ 2)) * z ^ 2 := by
    funext z; ring
  rw [this, intervalIntegral.integral_const_mul, integral_pow]
  ring

theorem integral_one_sub_sq (z0 : ℝ) :
    ∫ z in z0..(1 : ℝ), (1 - z ^ 2) / 2 = (1 - z0) / 2 - (1 - z0 ^ 3) / 6 := by
  have : (fun z : ℝ => (1 - z ^ 2) / 2) = fun z => 1 / 2 - (1 / 2) * z ^ 2 := by
    funext z; ring
  rw [this, intervalIntegral.integral_sub (by simp) (by
      apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
  simp only [smul_eq_mul]
  ring

/-- **The inner integral over a circular cone**, a lower bound: if `S` contains the triples `(r, θ, z)` with
`0 < z`, `r² + z² < 1`, `r c ≤ z t`, then `∫_z ∫_{r > 0} r 1_S ≥ (1 - c/√(c² + t²))/3`. -/
theorem inner_cone_ge {c t θ : ℝ} (hc : 0 < c) (ht : 0 < t) (S : Set (ℝ × ℝ × ℝ))
    (hS : ∀ r z, 0 < r → 0 < z → r ^ 2 + z ^ 2 < 1 → r * c ≤ z * t → (r, θ, z) ∈ S) :
    ENNReal.ofReal ((1 - c / √(c ^ 2 + t ^ 2)) / 3) ≤
      ∫⁻ z, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * S.indicator 1 (r, θ, z) := by
  set z0 := c / √(c ^ 2 + t ^ 2) with hz0
  have hct : 0 < c ^ 2 + t ^ 2 := by positivity
  have hsq := Real.sqrt_pos.mpr hct
  have hz0p : 0 < z0 := div_pos hc hsq
  have hz0sq : z0 ^ 2 = c ^ 2 / (c ^ 2 + t ^ 2) := by
    rw [hz0, div_pow, Real.sq_sqrt hct.le]
  have hz01 : z0 < 1 := by
    rw [hz0, div_lt_one hsq]
    calc c = √(c ^ 2) := (Real.sqrt_sq hc.le).symm
      _ < √(c ^ 2 + t ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  -- the integrand in `z`
  set ρ : ℝ → ℝ := fun z => min (√(1 - z ^ 2)) (z * t / c) with hρ
  have step1 : ∀ z ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (ρ z ^ 2 / 2) ≤
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * S.indicator 1 (r, θ, z) := by
    intro z hz
    have hρ0 : 0 ≤ ρ z := le_min (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg hz.1.le ht.le) hc.le)
    rw [← lintegral_ofReal_id_Ioo hρ0]
    calc ∫⁻ r in Ioo (0 : ℝ) (ρ z), ENNReal.ofReal r
        = ∫⁻ r in Ioo (0 : ℝ) (ρ z), ENNReal.ofReal r * S.indicator 1 (r, θ, z) := by
          apply setLIntegral_congr_fun measurableSet_Ioo
          intro r hr
          dsimp only
          have h1 : r < √(1 - z ^ 2) := lt_of_lt_of_le hr.2 (min_le_left _ _)
          have h2 : r < z * t / c := lt_of_lt_of_le hr.2 (min_le_right _ _)
          have hmem : (r, θ, z) ∈ S := by
            apply hS r z hr.1 hz.1
            · have h1' : r ^ 2 < 1 - z ^ 2 := by
                have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - z ^ 2 by nlinarith [hz.1, hz.2])
                nlinarith [hr.1]
              linarith
            · rw [lt_div_iff₀ hc] at h2; linarith
          rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      _ ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * S.indicator 1 (r, θ, z) :=
          lintegral_mono_set Ioo_subset_Ioi_self
  -- the two pieces of the interval `(0, 1)`
  have hA : ∀ z ∈ Ioo (0 : ℝ) z0, ρ z = z * t / c := by
    intro z hz
    apply min_eq_right
    apply Real.le_sqrt_of_sq_le
    have : z ^ 2 ≤ c ^ 2 / (c ^ 2 + t ^ 2) := by
      rw [← hz0sq]; exact pow_le_pow_left₀ hz.1.le hz.2.le 2
    rw [le_div_iff₀ hct] at this
    rw [div_pow, mul_pow, div_le_iff₀ (by positivity)]
    nlinarith
  have hB : ∀ z ∈ Ioo z0 1, ρ z = √(1 - z ^ 2) := by
    intro z hz
    apply min_eq_left
    rw [Real.sqrt_le_left]
    · have : c ^ 2 / (c ^ 2 + t ^ 2) ≤ z ^ 2 := by
        rw [← hz0sq]; exact pow_le_pow_left₀ hz0p.le hz.1.le 2
      rw [div_le_iff₀ hct] at this
      rw [div_pow, mul_pow, le_div_iff₀ (by positivity)]
      nlinarith
    · exact div_nonneg (mul_nonneg (by linarith [hz.1]) ht.le) hc.le
  have hF1 : ∫⁻ z in Ioo (0 : ℝ) z0, ENNReal.ofReal ((z * t / c) ^ 2 / 2) =
      ∫⁻ z in Ioo (0 : ℝ) z0, ENNReal.ofReal (ρ z ^ 2 / 2) :=
    setLIntegral_congr_fun measurableSet_Ioo (fun z hz => by rw [hA z hz])
  have hF2 : ∫⁻ z in Ioo z0 1, ENNReal.ofReal ((1 - z ^ 2) / 2) =
      ∫⁻ z in Ioo z0 1, ENNReal.ofReal (ρ z ^ 2 / 2) :=
    setLIntegral_congr_fun measurableSet_Ioo (fun z hz => by
      rw [hB z hz, Real.sq_sqrt (by nlinarith [hz.1, hz.2, hz0p])])
  have hsplit : (∫⁻ z in Ioo (0 : ℝ) z0, ENNReal.ofReal ((z * t / c) ^ 2 / 2)) +
      ∫⁻ z in Ioo z0 1, ENNReal.ofReal ((1 - z ^ 2) / 2) ≤
      ∫⁻ z, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * S.indicator 1 (r, θ, z) := by
    rw [hF1, hF2, ← lintegral_union measurableSet_Ioo (Set.disjoint_left.mpr
      fun z (h1 : z ∈ Ioo (0 : ℝ) z0) (h2 : z ∈ Ioo z0 1) => by linarith [h1.2, h2.1])]
    calc ∫⁻ z in Ioo (0 : ℝ) z0 ∪ Ioo z0 1, ENNReal.ofReal (ρ z ^ 2 / 2)
        ≤ ∫⁻ z in Ioo (0 : ℝ) z0 ∪ Ioo z0 1,
            ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * S.indicator 1 (r, θ, z) := by
          apply setLIntegral_mono' (measurableSet_Ioo.union measurableSet_Ioo)
          intro z hz
          rcases hz with hz | hz
          · exact step1 z ⟨hz.1, lt_trans hz.2 hz01⟩
          · exact step1 z ⟨lt_trans hz0p hz.1, hz.2⟩
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have i1 : IntegrableOn (fun z : ℝ => (z * t / c) ^ 2 / 2) (Ioo 0 z0) :=
    (by fun_prop : Continuous fun z : ℝ => (z * t / c) ^ 2 / 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have i2 : IntegrableOn (fun z : ℝ => (1 - z ^ 2) / 2) (Ioo z0 1) :=
    (by fun_prop : Continuous fun z : ℝ => (1 - z ^ 2) / 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have n1 : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) z0)] fun z : ℝ => (z * t / c) ^ 2 / 2 :=
    ae_of_all _ fun z => by simp only [Pi.zero_apply]; positivity
  have n2 : 0 ≤ᵐ[volume.restrict (Ioo z0 1)] fun z : ℝ => (1 - z ^ 2) / 2 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun z hz => by
      simp only [Pi.zero_apply]; nlinarith [hz.1, hz.2, hz0p]
  refine le_trans ?_ hsplit
  rw [← ofReal_integral_eq_lintegral_ofReal i1 n1, ← ofReal_integral_eq_lintegral_ofReal i2 n2,
    ← ENNReal.ofReal_add (integral_nonneg_of_ae n1) (integral_nonneg_of_ae n2)]
  apply ENNReal.ofReal_le_ofReal
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz0p.le, integral_sq_div,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz01.le, integral_one_sub_sq]
  have e1 : t ^ 2 * z0 ^ 3 / (6 * c ^ 2) = (1 - z0 ^ 2) * z0 / 6 := by
    have h : t ^ 2 * z0 ^ 2 = c ^ 2 * (1 - z0 ^ 2) := by
      rw [hz0sq]; field_simp; ring
    have hc2 : c ^ 2 ≠ 0 := by positivity
    field_simp
    nlinarith [h]
  rw [e1]
  nlinarith

/-! ## Angles near a given angle -/

/-- The angles in `(-π, π)` within `s` of `ψ` (modulo `2π`) have measure at most `2 s`. -/
theorem vol_cos_ge (ψ : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ π) :
    volume {θ ∈ Ioo (-π) π | Real.cos s ≤ Real.cos (θ - ψ)} ≤ ENNReal.ofReal (2 * s) := by
  have hπ := Real.pi_pos
  set ψ' := toIcoMod Real.two_pi_pos (-π) ψ with hψ'
  have hψ'm : ψ' ∈ Ico (-π) (-π + 2 * π) := toIcoMod_mem_Ico _ _ _
  have hψ1 := hψ'm.1
  have hψ2 := hψ'm.2
  have hcos : ∀ θ, Real.cos (θ - ψ) = Real.cos (θ - ψ') := by
    intro θ
    have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-π) ψ
    rw [← h, zsmul_eq_mul]
    rw [show θ - (ψ' + ↑(toIcoDiv Real.two_pi_pos (-π) ψ) * (2 * π)) =
      (θ - ψ') - ↑(toIcoDiv Real.two_pi_pos (-π) ψ) * (2 * π) by ring]
    exact Real.cos_sub_int_mul_two_pi _ _
  have key : ∀ u, -(2 * π) < u → u < 2 * π → Real.cos s ≤ Real.cos u →
      (-s ≤ u ∧ u ≤ s) ∨ 2 * π - s ≤ u ∨ u ≤ -(2 * π) + s := by
    intro u h1 h2 hc
    rw [← Real.cos_abs u] at hc
    by_cases hu : |u| ≤ π
    · left
      have : |u| ≤ s := by
        by_contra h
        push Not at h
        exact absurd hc (not_le.mpr (Real.cos_lt_cos_of_nonneg_of_le_pi hs0 hu h))
      exact abs_le.mp this
    · push Not at hu
      rw [← Real.cos_two_pi_sub |u|] at hc
      have hlt : |u| < 2 * π := abs_lt.mpr ⟨h1, h2⟩
      have : 2 * π - |u| ≤ s := by
        by_contra h
        push Not at h
        exact absurd hc (not_le.mpr (Real.cos_lt_cos_of_nonneg_of_le_pi hs0 (by linarith) h))
      rcases abs_cases u with ⟨hu1, _⟩ | ⟨hu1, _⟩
      · right; left; linarith
      · right; right; linarith
  have hsub : {θ ∈ Ioo (-π) π | Real.cos s ≤ Real.cos (θ - ψ)} ⊆
      (Icc (ψ' - s) (ψ' + s) ∩ Ioo (-π) π) ∪ (Ici (ψ' + 2 * π - s) ∩ Ioo (-π) π) ∪
        (Iic (ψ' - 2 * π + s) ∩ Ioo (-π) π) := by
    rintro θ ⟨hθ, hc⟩
    rw [hcos] at hc
    rcases key (θ - ψ') (by linarith [hθ.1, hψ'm.2]) (by linarith [hθ.2, hψ'm.1]) hc with h | h | h
    · left; left; exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, hθ⟩
    · left; right; exact ⟨by simp only [mem_Ici]; linarith, hθ⟩
    · right; exact ⟨by simp only [mem_Iic]; linarith, hθ⟩
  refine le_trans (measure_mono hsub) ?_
  by_cases hB : π < ψ' + s
  · -- the interval wraps around at `π`
    have e2 : Ici (ψ' + 2 * π - s) ∩ Ioo (-π) π = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
      rintro θ ⟨h1, h2, h3⟩; simp only [mem_Ici] at h1; linarith)
    rw [e2, union_empty]
    refine le_trans (measure_union_le _ _) ?_
    have m1 : volume (Icc (ψ' - s) (ψ' + s) ∩ Ioo (-π) π) ≤ ENNReal.ofReal (π - (ψ' - s)) := by
      rw [← Real.volume_Icc]
      exact measure_mono fun θ h => ⟨h.1.1, h.2.2.le⟩
    have m3 : volume (Iic (ψ' - 2 * π + s) ∩ Ioo (-π) π) ≤ ENNReal.ofReal (ψ' - 2 * π + s - (-π)) := by
      rw [← Real.volume_Icc]
      exact measure_mono fun θ h => ⟨h.2.1.le, h.1⟩
    refine le_trans (add_le_add m1 m3) ?_
    rw [← ENNReal.ofReal_add (by linarith [hψ'm.2]) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hB
    by_cases hC : ψ' - s < -π
    · have e3 : Iic (ψ' - 2 * π + s) ∩ Ioo (-π) π = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
        rintro θ ⟨h1, h2, h3⟩; simp only [mem_Iic] at h1; linarith)
      rw [e3, union_empty]
      refine le_trans (measure_union_le _ _) ?_
      have m1 : volume (Icc (ψ' - s) (ψ' + s) ∩ Ioo (-π) π) ≤ ENNReal.ofReal (ψ' + s - (-π)) := by
        rw [← Real.volume_Icc]
        exact measure_mono fun θ h => ⟨h.2.1.le, h.1.2⟩
      have m2 : volume (Ici (ψ' + 2 * π - s) ∩ Ioo (-π) π) ≤ ENNReal.ofReal (π - (ψ' + 2 * π - s)) := by
        rw [← Real.volume_Icc]
        exact measure_mono fun θ h => ⟨h.1, h.2.2.le⟩
      refine le_trans (add_le_add m1 m2) ?_
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · push Not at hC
      have e2 : Ici (ψ' + 2 * π - s) ∩ Ioo (-π) π = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
        rintro θ ⟨h1, h2, h3⟩; simp only [mem_Ici] at h1; linarith)
      have e3 : Iic (ψ' - 2 * π + s) ∩ Ioo (-π) π = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
        rintro θ ⟨h1, h2, h3⟩; simp only [mem_Iic] at h1; linarith)
      rw [e2, e3, union_empty, union_empty]
      refine le_trans (measure_mono inter_subset_left) ?_
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ## The functions of the estimate -/

/-- `H(s) = 1 - cos s / √(cos² s + t²)`: `3/(2π)` times the volume over an angle `dθ` of the part of the unit
ball over a tangent plane at angle `s`. -/
noncomputable def Hf (t s : ℝ) : ℝ := 1 - Real.cos s / √(Real.cos s ^ 2 + t ^ 2)

/-- `H'(s)`. -/
noncomputable def h1f (t s : ℝ) : ℝ :=
  t ^ 2 * Real.sin s / ((Real.cos s ^ 2 + t ^ 2) * √(Real.cos s ^ 2 + t ^ 2))

/-- `G(s) = s - arcsin(cos a sin s) = ∫_0^s H`. -/
noncomputable def Gf (a s : ℝ) : ℝ := s - Real.arcsin (Real.cos a * Real.sin s)

theorem hasDerivAt_Hf {t : ℝ} (ht : 0 < t) (s : ℝ) : HasDerivAt (Hf t) (h1f t s) s := by
  have hw : 0 < Real.cos s ^ 2 + t ^ 2 := by positivity
  have hsq := Real.sqrt_pos.mpr hw
  have hdw : HasDerivAt (fun s => Real.cos s ^ 2 + t ^ 2) (2 * Real.cos s * -Real.sin s) s := by
    have := ((Real.hasDerivAt_cos s).pow 2).add_const (t ^ 2)
    simpa using this
  have hds : HasDerivAt (fun s => √(Real.cos s ^ 2 + t ^ 2))
      (1 / (2 * √(Real.cos s ^ 2 + t ^ 2)) * (2 * Real.cos s * -Real.sin s)) s :=
    (Real.hasDerivAt_sqrt hw.ne').comp s hdw
  have hq := ((Real.hasDerivAt_cos s).div hds hsq.ne').const_sub 1
  have e : h1f t s = -((-Real.sin s * √(Real.cos s ^ 2 + t ^ 2) - Real.cos s *
      (1 / (2 * √(Real.cos s ^ 2 + t ^ 2)) * (2 * Real.cos s * -Real.sin s))) /
        √(Real.cos s ^ 2 + t ^ 2) ^ 2) := by
    unfold h1f
    generalize hQ : √(Real.cos s ^ 2 + t ^ 2) = Q at hsq ⊢
    have hQ2 : Q ^ 2 = Real.cos s ^ 2 + t ^ 2 := by rw [← hQ, Real.sq_sqrt hw.le]
    rw [← hQ2]
    field_simp
    rw [hQ2]
    ring
  rw [e]
  exact hq

theorem Hf_tan {a s : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) :
    Hf (Real.tan a) s = 1 - Real.cos a * Real.cos s / √(1 - (Real.cos a * Real.sin s) ^ 2) := by
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩
  have e : Real.cos s ^ 2 + Real.tan a ^ 2 = (1 - (Real.cos a * Real.sin s) ^ 2) / Real.cos a ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq s]
  have hpos : 0 < 1 - (Real.cos a * Real.sin s) ^ 2 := by
    have h1 : Real.cos a < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) ha0
    have h2 : Real.sin s ^ 2 ≤ 1 := Real.sin_sq_le_one s
    nlinarith [sq_nonneg (Real.sin s)]
  unfold Hf
  rw [e, Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ Real.cos a ^ 2), Real.sqrt_sq hc.le]
  field_simp

theorem hasDerivAt_Gf {a : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) (s : ℝ) :
    HasDerivAt (Gf a) (Hf (Real.tan a) s) s := by
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩
  have hc1 : Real.cos a < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) ha0
  have hb : |Real.cos a * Real.sin s| < 1 := by
    rw [abs_mul, abs_of_pos hc]
    calc Real.cos a * |Real.sin s| ≤ Real.cos a * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one s) hc.le
      _ < 1 := by linarith
  have h1 : Real.cos a * Real.sin s ≠ -1 := by intro h; rw [h] at hb; norm_num at hb
  have h2 : Real.cos a * Real.sin s ≠ 1 := by intro h; rw [h] at hb; norm_num at hb
  have hd := (Real.hasDerivAt_arcsin h1 h2).comp s ((Real.hasDerivAt_sin s).const_mul (Real.cos a))
  have h3 := (hasDerivAt_id s).sub hd
  have e : Hf (Real.tan a) s =
      1 - 1 / √(1 - (Real.cos a * Real.sin s) ^ 2) * (Real.cos a * Real.cos s) := by
    rw [Hf_tan ha0 ha1]; ring
  rw [e]
  exact h3

theorem h1f_nonneg {t s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ π) : 0 ≤ h1f t s := by
  unfold h1f
  have := Real.sin_nonneg_of_nonneg_of_le_pi hs0 hs
  positivity

/-! ## The layer cake -/

/-- `reg(a, k) = 2π - 2k arcsin(cos a sin(π/k))`, the area of the regular `k`-gon circumscribed about a cap of
radius `a`. -/
noncomputable def reg (a : ℝ) (k : ℕ) : ℝ := 2 * π - 2 * k * Real.arcsin (Real.cos a * Real.sin (π / k))

theorem layer_cake {a : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) {k : ℕ} (hk : 3 ≤ k) (D : ℝ → ℝ)
    (hDm : Measurable D) (hD0 : ∀ θ, 0 ≤ D θ) (hD1 : ∀ θ, D θ ≤ π / k)
    (hmeas : ∀ s ∈ Ioo (0 : ℝ) (π / k),
      ENNReal.ofReal (2 * π - 2 * k * s) ≤ volume {θ ∈ Ioo (-π) π | s < D θ}) :
    ENNReal.ofReal (reg a k) ≤ ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (Hf (Real.tan a) (D θ)) := by
  set t := Real.tan a with htdef
  have ht : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two ha0 ha1
  have hπ := Real.pi_pos
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set b := π / k with hb
  have hb0 : 0 < b := div_pos hπ hkpos
  have hbπ : b ≤ π := div_le_self hπ.le (by exact_mod_cast (show 1 ≤ k by omega))
  have hcont : Continuous (h1f t) := by
    unfold h1f
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro s
    have : 0 < Real.cos s ^ 2 + t ^ 2 := by positivity
    have := Real.sqrt_pos.mpr this
    positivity
  have hH0 : 0 ≤ Hf t 0 := by
    unfold Hf
    rw [Real.cos_zero, sub_nonneg, div_le_one (Real.sqrt_pos.mpr (by positivity))]
    calc (1 : ℝ) = √(1 ^ 2) := by simp
      _ ≤ √(1 ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  -- `H(D θ) = H(0) + ∫_0^b H'(s) 1[s < D θ] ds`
  set A := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < D p.1} with hA
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd (hDm.comp measurable_fst))
  have step1 : ∀ θ, ENNReal.ofReal (Hf t (D θ)) = ENNReal.ofReal (Hf t 0) +
      ∫⁻ s in Ioo 0 b, ENNReal.ofReal (h1f t s) * A.indicator 1 (θ, s) := by
    intro θ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := D θ)
      (fun s _ => hasDerivAt_Hf ht s) (hcont.intervalIntegrable _ _)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 (D θ))] h1f t :=
      (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
        h1f_nonneg hs.1.le (by linarith [hs.2, hD1 θ])
    have hint : IntegrableOn (h1f t) (Ioo 0 (D θ)) := hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have e1 : ENNReal.ofReal (Hf t (D θ) - Hf t 0) = ∫⁻ s in Ioo 0 (D θ), ENNReal.ofReal (h1f t s) := by
      rw [← hftc, intervalIntegral.integral_of_le (hD0 θ), integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal hint hnn]
    have e2 : ∫⁻ s in Ioo 0 (D θ), ENNReal.ofReal (h1f t s) =
        ∫⁻ s in Ioo 0 b, ENNReal.ofReal (h1f t s) * A.indicator 1 (θ, s) := by
      have : ∀ s, ENNReal.ofReal (h1f t s) * A.indicator 1 (θ, s) =
          (Ioo 0 (D θ)).indicator (fun s => ENNReal.ofReal (h1f t s)) s := by
        intro s
        by_cases hs : s ∈ Ioo 0 (D θ)
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (θ, s) ∈ A from hs), Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (θ, s) ∉ A from hs), mul_zero]
      simp_rw [this]
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo_right (hD1 θ))]
    have hdiff : 0 ≤ Hf t (D θ) - Hf t 0 := by
      rw [← hftc]
      exact intervalIntegral.integral_nonneg (hD0 θ) fun s hs => h1f_nonneg hs.1 (by linarith [hs.2, hD1 θ])
    rw [← e2, ← e1, ← ENNReal.ofReal_add hH0 hdiff]
    congr 1
    ring
  simp_rw [step1]
  have hmf : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (h1f t p.2) * A.indicator 1 p :=
    (ENNReal.measurable_ofReal.comp (hcont.measurable.comp measurable_snd)).mul (measurable_one.indicator hAm)
  rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioo,
    lintegral_lintegral_swap hmf.aemeasurable]
  -- the inner integral over `θ` is the measure of `{θ : s < D θ}`
  have step2 : ∀ s ∈ Ioo 0 b, ENNReal.ofReal (h1f t s) * ENNReal.ofReal (2 * π - 2 * k * s) ≤
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (h1f t s) * A.indicator 1 (θ, s) := by
    intro s hs
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    refine le_trans (hmeas s hs) (le_of_eq ?_)
    have : ∀ θ, A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (θ, s) = {θ | s < D θ}.indicator 1 θ := by
      intro θ
      by_cases h : s < D θ
      · rw [Set.indicator_of_mem (show (θ, s) ∈ A from ⟨hs.1, h⟩),
          Set.indicator_of_mem (show θ ∈ {θ | s < D θ} from h)]; rfl
      · rw [Set.indicator_of_notMem (show (θ, s) ∉ A from fun h' => h h'.2),
          Set.indicator_of_notMem (show θ ∉ {θ | s < D θ} from h)]
    simp_rw [this]
    rw [lintegral_indicator_one (measurableSet_lt measurable_const hDm), Measure.restrict_apply
      (measurableSet_lt measurable_const hDm), inter_comm]
    rfl
  have hle : ∫⁻ s in Ioo 0 b, ENNReal.ofReal (h1f t s * (2 * π - 2 * k * s)) ≤
      ∫⁻ s in Ioo 0 b, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (h1f t s) * A.indicator 1 (θ, s) := by
    apply setLIntegral_mono' measurableSet_Ioo
    intro s hs
    rw [ENNReal.ofReal_mul (h1f_nonneg hs.1.le (by linarith [hs.2]))]
    exact step2 s hs
  refine le_trans ?_ (add_le_add le_rfl hle)
  -- the remaining integral, by the fundamental theorem of calculus
  set Ψ : ℝ → ℝ := fun s => Hf t s * (2 * π - 2 * k * s) + 2 * k * Gf a s with hΨ
  have hΨd : ∀ s, HasDerivAt Ψ (h1f t s * (2 * π - 2 * k * s)) s := by
    intro s
    have h1 := (hasDerivAt_Hf ht s).mul (((hasDerivAt_id' s).const_mul (2 * (k : ℝ))).const_sub (2 * π))
    have h2 := (hasDerivAt_Gf ha0 ha1 s).const_mul (2 * (k : ℝ))
    exact (h1.add h2).congr_deriv (by ring)
  have hint2 : ∫ s in Ioo 0 b, h1f t s * (2 * π - 2 * k * s) = reg a k - 2 * π * Hf t 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb0.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hΨd s)
        ((hcont.mul (by fun_prop)).intervalIntegrable _ _)]
    simp only [hΨ, Gf, reg]
    have hkb : (k : ℝ) * b = π := by rw [hb]; field_simp
    rw [show 2 * π - 2 * (k : ℝ) * b = 0 by linarith [hkb], ← hb]
    simp only [mul_zero, Real.sin_zero, Real.arcsin_zero, sub_zero]
    linear_combination 2 * hkb
  have hnn2 : 0 ≤ᵐ[volume.restrict (Ioo 0 b)] fun s => h1f t s * (2 * π - 2 * k * s) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
      have hks : (k : ℝ) * s ≤ π := by
        have := hs.2.le
        rw [hb, le_div_iff₀ hkpos] at this
        linarith
      exact mul_nonneg (h1f_nonneg hs.1.le (by linarith [hs.2])) (by linarith)
  have hint3 : IntegrableOn (fun s => h1f t s * (2 * π - 2 * k * s)) (Ioo 0 b) :=
    (hcont.mul (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint3 hnn2, hint2, ← ENNReal.ofReal_mul hH0,
    ← ENNReal.ofReal_add (mul_nonneg hH0 (by linarith)) (by rw [← hint2]; exact integral_nonneg_of_ae hnn2)]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-! ## Lemma `poly-area` -/

theorem exists_indep {n : R3} (hn : n ≠ 0) : ∃ u, Indep2 n u := by
  by_contra h
  push Not at h
  have hc : ∀ u, cross n u = 0 := by
    intro u
    have h1 := h u
    unfold Indep2 at h1
    push Not at h1
    have h2 : ‖cross n u‖ ^ 2 = 0 := by rw [norm_cross_sq]; exact h1
    simpa using h2
  apply hn
  have e0 := hc (EuclideanSpace.single 0 1)
  have e1 := hc (EuclideanSpace.single 1 1)
  ext i
  fin_cases i
  · have := congrArg (fun v : R3 => v 2) e1
    simpa using this
  · have := congrArg (fun v : R3 => v 2) e0
    simpa using this
  · have := congrArg (fun v : R3 => v 1) e0
    simpa using this

theorem exists_frame {n : R3} (hn : ‖n‖ = 1) : ∃ F : Frame, F.e = n := by
  have hn0 : n ≠ 0 := by intro h; rw [h, norm_zero] at hn; norm_num at hn
  obtain ⟨u, hu⟩ := exists_indep hn0
  exact ⟨azimFrame n u hu, by rw [azimFrame_e, hn, inv_one, one_smul]⟩

theorem Frame.inner_eq (F : Frame) (x y : R3) :
    ⟪x, y⟫ = ⟪F.p, x⟫ * ⟪F.p, y⟫ + ⟪F.q, x⟫ * ⟪F.q, y⟫ + ⟪F.e, x⟫ * ⟪F.e, y⟫ := by
  conv_lhs => rw [F.expand x]
  rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]

theorem Frame.on (F : Frame) :
    ⟪F.p, F.p⟫ = 1 ∧ ⟪F.q, F.q⟫ = 1 ∧ ⟪F.e, F.e⟫ = 1 ∧ ⟪F.p, F.q⟫ = 0 ∧ ⟪F.p, F.e⟫ = 0 ∧
      ⟪F.q, F.e⟫ = 0 := by
  have h := orthonormal_iff_ite.mp F.hon
  refine ⟨by simpa using h 0 0, by simpa using h 1 1, by simpa using h 2 2, by simpa using h 0 1,
    by simpa using h 0 2, by simpa using h 1 2⟩

theorem continuous_fold_max {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) : Continuous fun θ => s.fold max b (fun i => f i θ) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.fold_empty]; exact continuous_const
  | insert i s hi ih =>
    simp only [Finset.fold_insert hi]
    exact (hf i).max ih

theorem Hf_nonneg (t s : ℝ) : 0 ≤ Hf t s := by
  unfold Hf
  rcases (show 0 ≤ Real.cos s ^ 2 + t ^ 2 by positivity).lt_or_eq with h | h
  · rw [sub_nonneg, div_le_one (Real.sqrt_pos.mpr h)]
    calc Real.cos s ≤ |Real.cos s| := le_abs_self _
      _ = √(Real.cos s ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √(Real.cos s ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  · rw [← h, Real.sqrt_zero, div_zero, sub_zero]; norm_num

/-- **Lemma `poly-area`** (cone form): a cone given by at most `k` linear inequalities that contains the circular
cone of half-angle `a` about the unit vector `n` has solid angle at least `reg(a, k)`. -/
theorem poly_area {n : R3} (hn : ‖n‖ = 1) {a : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) {k : ℕ} (hk : 3 ≤ k)
    (S : Finset R3) (hS : S.card ≤ k)
    (hcap : ∀ x : R3, Real.cos a * ‖x‖ ≤ ⟪x, n⟫ → ∀ m ∈ S, 0 ≤ ⟪x, m⟫) :
    reg a k ≤ solid {x | ∀ m ∈ S, 0 ≤ ⟪x, m⟫} := by
  by_cases hreg : reg a k ≤ 0
  · exact le_trans hreg (by unfold solid; positivity)
  push Not at hreg
  obtain ⟨F, hFe⟩ := exists_frame hn
  have hπ := Real.pi_pos
  set t := Real.tan a with htdef
  have ht : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two ha0 ha1
  have hca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hb0 : 0 < π / k := div_pos hπ hkpos
  have hb3 : π / k ≤ π / 3 := div_le_div_of_nonneg_left hπ.le (by norm_num) (by exact_mod_cast hk)
  set c0 := Real.cos (π / k) with hc0
  have hc0pos : 0 < c0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨opp, oqq, oee, opq, ope, oqe⟩ := F.on
  -- the normals in cylindrical coordinates
  set θm : R3 → ℝ := fun m => parg (⟪F.p, m⟫, ⟪F.q, m⟫) with hθm
  set βm : R3 → ℝ := fun m => pr (⟪F.p, m⟫, ⟪F.q, m⟫) with hβm
  have hβ0 : ∀ m, 0 ≤ βm m := fun m => Real.sqrt_nonneg _
  have hpq : ∀ m, ⟪F.p, m⟫ = βm m * Real.cos (θm m) ∧ ⟪F.q, m⟫ = βm m * Real.sin (θm m) :=
    fun m => polar_form (⟪F.p, m⟫, ⟪F.q, m⟫)
  have hx : ∀ x : R3, ⟪F.p, x⟫ = F.r x * Real.cos (F.θ x) ∧ ⟪F.q, x⟫ = F.r x * Real.sin (F.θ x) :=
    fun x => polar_form (⟪F.p, x⟫, ⟪F.q, x⟫)
  have hinner : ∀ x m, ⟪x, m⟫ = ⟪F.e, m⟫ * F.z x + βm m * F.r x * Real.cos (F.θ x - θm m) := by
    intro x m
    rw [F.inner_eq x m, (hx x).1, (hx x).2, (hpq m).1, (hpq m).2, Real.cos_sub]
    simp only [Frame.z]
    ring
  -- the cap gives `β t ≤ α`
  have hαβ : ∀ m ∈ S, βm m * t ≤ ⟪F.e, m⟫ := by
    intro m hm
    set x0 : R3 := Real.cos a • F.e - Real.sin a • (Real.cos (θm m) • F.p + Real.sin (θm m) • F.q)
      with hx0
    have ce : ⟪F.e, x0⟫ = Real.cos a := by
      rw [hx0, inner_sub_right, inner_smul_right, inner_smul_right, inner_add_right, inner_smul_right,
        inner_smul_right, oee, real_inner_comm F.p F.e, real_inner_comm F.q F.e, ope, oqe]
      ring
    have cp : ⟪F.p, x0⟫ = -(Real.sin a * Real.cos (θm m)) := by
      rw [hx0, inner_sub_right, inner_smul_right, inner_smul_right, inner_add_right, inner_smul_right,
        inner_smul_right, opp, opq, ope]
      ring
    have cq : ⟪F.q, x0⟫ = -(Real.sin a * Real.sin (θm m)) := by
      rw [hx0, inner_sub_right, inner_smul_right, inner_smul_right, inner_add_right, inner_smul_right,
        inner_smul_right, oqq, real_inner_comm F.p F.q, opq, oqe]
      ring
    have hsc := Real.sin_sq_add_cos_sq (θm m)
    have hsa := Real.sin_sq_add_cos_sq a
    have hnorm : ‖x0‖ = 1 := by
      have h2 : ‖x0‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, F.inner_eq x0 x0, cp, cq, ce]
        linear_combination (Real.sin a) ^ 2 * hsc + hsa
      have := (sq_eq_sq₀ (norm_nonneg x0) zero_le_one).mp (by rw [h2]; norm_num)
      exact this
    have hin : ⟪x0, n⟫ = Real.cos a := by rw [← hFe, real_inner_comm, ce]
    have h := hcap x0 (by rw [hnorm, mul_one, hin]) m hm
    rw [F.inner_eq x0 m, cp, cq, ce, (hpq m).1, (hpq m).2] at h
    have e : -(Real.sin a * Real.cos (θm m)) * (βm m * Real.cos (θm m)) +
        -(Real.sin a * Real.sin (θm m)) * (βm m * Real.sin (θm m)) = -(Real.sin a * βm m) := by
      linear_combination (-(Real.sin a * βm m)) * hsc
    rw [e] at h
    rw [htdef, Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_le_iff₀ hca]
    linarith
  -- the boundary of the region in each direction
  set chat : ℝ → ℝ := fun θ => S.fold max c0 (fun m => -Real.cos (θ - θm m)) with hchat
  have hchat_ge : ∀ θ, c0 ≤ chat θ := fun θ => (Finset.le_fold_max c0).mpr (Or.inl le_rfl)
  have hchat_le : ∀ θ, chat θ ≤ 1 := fun θ => (Finset.fold_max_le (1 : ℝ)).mpr
    ⟨Real.cos_le_one _, fun m _ => by linarith [Real.neg_one_le_cos (θ - θm m)]⟩
  have hchat_m : ∀ θ, ∀ m ∈ S, -Real.cos (θ - θm m) ≤ chat θ :=
    fun θ m hm => (Finset.le_fold_max _).mpr (Or.inr ⟨m, hm, le_rfl⟩)
  have hchat_cont : Continuous chat :=
    continuous_fold_max S c0 (fun m θ => -Real.cos (θ - θm m)) fun m => by fun_prop
  set D : ℝ → ℝ := fun θ => Real.arccos (chat θ) with hD
  have hcosD : ∀ θ, Real.cos (D θ) = chat θ := fun θ =>
    Real.cos_arccos (by linarith [hchat_ge θ]) (hchat_le θ)
  have hD0 : ∀ θ, 0 ≤ D θ := fun θ => Real.arccos_nonneg _
  have hD1 : ∀ θ, D θ ≤ π / k := by
    intro θ
    have := Real.arccos_le_arccos (hchat_ge θ)
    rwa [hc0, Real.arccos_cos hb0.le (by linarith)] at this
  have hDm : Measurable D := (Real.continuous_arccos.comp hchat_cont).measurable
  -- the directions far from all edges
  have hmeas : ∀ s ∈ Ioo (0 : ℝ) (π / k),
      ENNReal.ofReal (2 * π - 2 * k * s) ≤ volume {θ ∈ Ioo (-π) π | s < D θ} := by
    intro s hs
    have hsπ : s ≤ π := by linarith [hs.2]
    have hcs : c0 < Real.cos s := Real.cos_lt_cos_of_nonneg_of_le_pi hs.1.le (by linarith) hs.2
    set U := ⋃ m ∈ S, {θ ∈ Ioo (-π) π | Real.cos s ≤ Real.cos (θ - (θm m + π))} with hU
    have hsub : Ioo (-π) π \ U ⊆ {θ ∈ Ioo (-π) π | s < D θ} := by
      rintro θ ⟨hθ, hθU⟩
      refine ⟨hθ, ?_⟩
      have hlt : chat θ < Real.cos s := by
        apply (Finset.fold_max_lt (Real.cos s)).mpr
        refine ⟨hcs, fun m hm => ?_⟩
        by_contra hge
        push Not at hge
        apply hθU
        simp only [hU, Set.mem_iUnion]
        refine ⟨m, hm, hθ, ?_⟩
        rw [show θ - (θm m + π) = (θ - θm m) - π by ring, Real.cos_sub_pi]
        exact hge
      have := Real.arccos_lt_arccos (by linarith [hchat_ge θ]) hlt (Real.cos_le_one s)
      rwa [Real.arccos_cos hs.1.le hsπ] at this
    have hUle : volume U ≤ ENNReal.ofReal (2 * k * s) := by
      calc volume U ≤ ∑ m ∈ S, volume {θ ∈ Ioo (-π) π | Real.cos s ≤ Real.cos (θ - (θm m + π))} :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _m ∈ S, ENNReal.ofReal (2 * s) := Finset.sum_le_sum fun m _ => vol_cos_ge _ hs.1.le hsπ
        _ = S.card * ENNReal.ofReal (2 * s) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ k * ENNReal.ofReal (2 * s) := by gcongr
        _ = ENNReal.ofReal (2 * k * s) := by
          conv_rhs => rw [show (2 : ℝ) * k * s = k * (2 * s) by ring, ENNReal.ofReal_mul (Nat.cast_nonneg k),
            ENNReal.ofReal_natCast]
    calc ENNReal.ofReal (2 * π - 2 * k * s) = ENNReal.ofReal (2 * π) - ENNReal.ofReal (2 * k * s) :=
          ENNReal.ofReal_sub _ (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hs.1.le)
      _ ≤ volume (Ioo (-π) π) - volume U := by
          rw [Real.volume_Ioo, show π - -π = 2 * π by ring]
          exact tsub_le_tsub_left hUle _
      _ ≤ volume (Ioo (-π) π \ U) := le_measure_diff
      _ ≤ volume {θ ∈ Ioo (-π) π | s < D θ} := measure_mono hsub
  have hlc := layer_cake ha0 ha1 hk D hDm hD0 hD1 hmeas
  -- the region `R` inside the cone and the unit ball
  set S3 : Set (ℝ × ℝ × ℝ) := {q | 0 < q.2.2 ∧ q.1 ^ 2 + q.2.2 ^ 2 < 1 ∧ q.1 * chat q.2.1 ≤ q.2.2 * t}
    with hS3
  have hS3m : MeasurableSet S3 := by
    refine (measurableSet_lt measurable_const measurable_snd.snd).inter
      ((measurableSet_lt (f := fun q : ℝ × ℝ × ℝ => q.1 ^ 2 + q.2.2 ^ 2) (by fun_prop)
        measurable_const).inter (measurableSet_le (f := fun q : ℝ × ℝ × ℝ => q.1 * chat q.2.1)
          (g := fun q : ℝ × ℝ × ℝ => q.2.2 * t) ?_ ?_))
    · exact measurable_fst.mul (hchat_cont.measurable.comp measurable_snd.fst)
    · exact measurable_snd.snd.mul measurable_const
  have hsubR : {x : R3 | (F.r x, F.θ x, F.z x) ∈ S3} ⊆ {x | ∀ m ∈ S, 0 ≤ ⟪x, m⟫} ∩ Metric.ball 0 1 := by
    rintro x ⟨hz, hr, hc⟩
    have hr0 : 0 ≤ F.r x := Real.sqrt_nonneg _
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [hinner x m]
      have h1 := mul_le_mul_of_nonneg_right (hαβ m hm) hz.le
      have h2 : -(F.r x * Real.cos (F.θ x - θm m)) ≤ F.z x * t := by
        have := mul_le_mul_of_nonneg_left (hchat_m (F.θ x) m hm) hr0
        linarith
      have h3 := mul_nonneg (hβ0 m) (show 0 ≤ t * F.z x + F.r x * Real.cos (F.θ x - θm m) by linarith)
      nlinarith
    · rw [Metric.mem_ball, dist_zero_right]
      have hn2 := F.norm_sq x
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ zero_le_one hge 2
      linarith
  have hpt : ∀ θ, ENNReal.ofReal (Hf t (D θ) / 3) ≤
      ∫⁻ z, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * S3.indicator 1 (r, θ, z) := by
    intro θ
    have hcpos : 0 < chat θ := lt_of_lt_of_le hc0pos (hchat_ge θ)
    have h := inner_cone_ge (θ := θ) hcpos ht S3 (fun r z _ hz h1 h2 => ⟨hz, h1, h2⟩)
    have e : Hf t (D θ) / 3 = (1 - chat θ / √(chat θ ^ 2 + t ^ 2)) / 3 := by
      unfold Hf; rw [hcosD θ]
    rw [e]
    exact h
  have hvol : ENNReal.ofReal (reg a k / 3) ≤ volume ({x : R3 | ∀ m ∈ S, 0 ≤ ⟪x, m⟫} ∩ Metric.ball 0 1) := by
    calc ENNReal.ofReal (reg a k / 3) = ENNReal.ofReal (reg a k) * ENNReal.ofReal (1 / 3) := by
          rw [← ENNReal.ofReal_mul hreg.le]; ring_nf
      _ ≤ (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (Hf t (D θ))) * ENNReal.ofReal (1 / 3) := by gcongr
      _ = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (Hf t (D θ) / 3) := by
          rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          apply setLIntegral_congr_fun measurableSet_Ioo
          intro θ _
          show ENNReal.ofReal (Hf t (D θ)) * ENNReal.ofReal (1 / 3) = ENNReal.ofReal (Hf t (D θ) / 3)
          rw [← ENNReal.ofReal_mul (Hf_nonneg _ _)]
          ring_nf
      _ ≤ ∫⁻ θ in Ioo (-π) π, ∫⁻ z, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * S3.indicator 1 (r, θ, z) :=
          setLIntegral_mono' measurableSet_Ioo fun θ _ => hpt θ
      _ = volume {x : R3 | (F.r x, F.θ x, F.z x) ∈ S3} := (F.volume_cyl_theta S3 hS3m).symm
      _ ≤ _ := measure_mono hsubR
  unfold solid
  have hfin : volume ({x : R3 | ∀ m ∈ S, 0 ≤ ⟪x, m⟫} ∩ Metric.ball 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
  have := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hvol
  linarith

end Kepler

#print axioms Kepler.poly_area
