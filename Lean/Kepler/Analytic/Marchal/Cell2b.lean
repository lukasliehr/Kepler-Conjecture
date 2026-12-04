import Kepler.Analytic.Geom.PolyArea

/-!
# Two integrals in cylindrical coordinates (for the 2-cells)

For `0 < a < 1` (the cosine of the half-angle of the double cone of an edge) and `L > 0`, with `k = √(1 - a²)/a`:

* `int_dcone`: the double cone `D` over a segment of length `L` (`0 ≤ z ≤ L`, `a² (r² + z²) ≤ z²`,
  `a² (r² + (L - z)²) ≤ (L - z)²`) has `∫_z ∫_{r > 0} r 1_D = k² L³/24`;
* `int_scone`: the cone `D₁` in the unit ball (`0 ≤ z`, `a² (r² + z²) ≤ z²`, `r² + z² < 1`) has
  `∫_z ∫_{r > 0} r 1_{D₁} = (1 - a)/3`.
-/

namespace Kepler.Marchal

open MeasureTheory Set
open scoped Real ENNReal

/-- The inner integral `∫_{r > 0} r 1_S(r, z)`, when the slice of `S` is `(0, ρ)` up to its end point. -/
theorem inner_int {S : Set (ℝ × ℝ)} {z ρ : ℝ} (hρ : 0 ≤ ρ)
    (h1 : ∀ r, 0 < r → r < ρ → (r, z) ∈ S) (h2 : ∀ r, 0 < r → (r, z) ∈ S → r ≤ ρ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * S.indicator 1 (r, z) = ENNReal.ofReal (ρ ^ 2 / 2) := by
  classical
  have eIoo : ∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) ρ).indicator (fun r => ENNReal.ofReal r) r =
      ENNReal.ofReal (ρ ^ 2 / 2) := by
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Ioi_self, lintegral_ofReal_id_Ioo hρ]
  have eIoc : ∫⁻ r in Ioi (0 : ℝ), (Ioc (0 : ℝ) ρ).indicator (fun r => ENNReal.ofReal r) r =
      ENNReal.ofReal (ρ ^ 2 / 2) := by
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self, ← setLIntegral_congr Ioo_ae_eq_Ioc, lintegral_ofReal_id_Ioo hρ]
  apply le_antisymm
  · rw [← eIoc]
    refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
    simp only [mem_Ioi] at hr
    by_cases hS : (r, z) ∈ S
    · rw [indicator_of_mem hS, Pi.one_apply, mul_one,
        indicator_of_mem (show r ∈ Ioc (0 : ℝ) ρ from ⟨hr, h2 r hr hS⟩)]
    · rw [indicator_of_notMem hS, mul_zero]
      exact bot_le
  · rw [← eIoo]
    refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
    simp only [mem_Ioi] at hr
    by_cases hr' : r ∈ Ioo (0 : ℝ) ρ
    · rw [indicator_of_mem hr', indicator_of_mem (h1 r hr hr'.2), Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hr']
      exact bot_le

/-- The outer integral of a continuous nonnegative function supported in `[A, B]`. -/
theorem outer_int {g : ℝ → ℝ} {A B : ℝ} (hAB : A ≤ B) (hg : Continuous g) (hg0 : ∀ z ∈ Icc A B, 0 ≤ g z) :
    ∫⁻ z, (Icc A B).indicator (fun z => ENNReal.ofReal (g z)) z = ENNReal.ofReal (∫ z in A..B, g z) := by
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAB]
  · exact hg.integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    exact hg0 z hz

theorem sq_le_iff_le {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) : r ^ 2 ≤ ρ ^ 2 ↔ r ≤ ρ :=
  pow_le_pow_iff_left₀ hr hρ (by norm_num)

/-! ## The double cone -/

/-- The double cone over a segment of length `L`, in the coordinates `(r, z)`. -/
def dconeD (a L : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ a ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ≤ p.2 ^ 2 ∧ 0 ≤ L - p.2 ∧
    a ^ 2 * (p.1 ^ 2 + (L - p.2) ^ 2) ≤ (L - p.2) ^ 2}

/-- The cone in the unit ball, in the coordinates `(r, z)`. -/
def sconeD (a : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ a ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ≤ p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}

theorem measurableSet_dconeD (a L : ℝ) : MeasurableSet (dconeD a L) :=
  (measurableSet_le (f := fun _ : ℝ × ℝ => (0 : ℝ)) (g := fun p => p.2) (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (f := fun p : ℝ × ℝ => a ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) (g := fun p => p.2 ^ 2)
      (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (f := fun _ : ℝ × ℝ => (0 : ℝ)) (g := fun p => L - p.2) (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (f := fun p : ℝ × ℝ => a ^ 2 * (p.1 ^ 2 + (L - p.2) ^ 2)) (g := fun p => (L - p.2) ^ 2)
        (by fun_prop) (by fun_prop))))

theorem measurableSet_sconeD (a : ℝ) : MeasurableSet (sconeD a) :=
  (measurableSet_le (f := fun _ : ℝ × ℝ => (0 : ℝ)) (g := fun p => p.2) (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (f := fun p : ℝ × ℝ => a ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) (g := fun p => p.2 ^ 2)
      (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (f := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (g := fun _ => (1 : ℝ)) (by fun_prop)
      (by fun_prop)))

/-- `a² (r² + z²) ≤ z²` iff `r ≤ k z` (`r ≥ 0`, `z ≥ 0`, `k = √(1 - a²)/a`). -/
theorem cone_cond {a r z : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    a ^ 2 * (r ^ 2 + z ^ 2) ≤ z ^ 2 ↔ r ≤ Real.sqrt (1 - a ^ 2) / a * z := by
  have hk : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hkz : 0 ≤ Real.sqrt (1 - a ^ 2) / a * z := by positivity
  rw [← sq_le_iff_le hr hkz, mul_pow, div_pow, hk]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem int_dcone {a L : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hL : 0 < L) :
    ∫⁻ z, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * (dconeD a L).indicator 1 (r, z) =
      ENNReal.ofReal ((1 - a ^ 2) / a ^ 2 * L ^ 3 / 24) := by
  set k := Real.sqrt (1 - a ^ 2) / a with hk
  have hk0 : 0 ≤ k := by positivity
  have hk2 : k ^ 2 = (1 - a ^ 2) / a ^ 2 := by rw [hk, div_pow, Real.sq_sqrt (by nlinarith)]
  set g : ℝ → ℝ := fun z => k ^ 2 * min z (L - z) ^ 2 / 2 with hg
  have hgc : Continuous g := by
    rw [hg]
    exact (continuous_const.mul ((continuous_id.min (continuous_const.sub continuous_id)).pow 2)).div_const 2
  have hin : ∀ z : ℝ, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * (dconeD a L).indicator 1 (r, z) =
      (Icc 0 L).indicator (fun z => ENNReal.ofReal (g z)) z := by
    intro z
    by_cases hz : z ∈ Icc 0 L
    · rw [indicator_of_mem hz]
      obtain ⟨hz0, hzL⟩ := hz
      have hm : 0 ≤ min z (L - z) := le_min hz0 (by linarith)
      have e : g z = (k * min z (L - z)) ^ 2 / 2 := by rw [hg]; ring
      rw [e]
      refine inner_int (by positivity) (fun r hr hrρ => ?_) (fun r hr hS => ?_)
      · refine ⟨hz0, (cone_cond ha0 ha1 hr.le hz0).mpr ?_, by linarith, ?_⟩
        · have := mul_le_mul_of_nonneg_left (min_le_left z (L - z)) hk0
          linarith
        · have h' := (cone_cond ha0 ha1 hr.le (by linarith : 0 ≤ L - z)).mpr
          apply h'
          have := mul_le_mul_of_nonneg_left (min_le_right z (L - z)) hk0
          linarith
      · obtain ⟨-, c1, c2, c3⟩ := hS
        have r1 := (cone_cond ha0 ha1 hr.le hz0).mp c1
        have r2 := (cone_cond ha0 ha1 hr.le c2).mp c3
        rw [← hk] at r1 r2
        rcases min_cases z (L - z) with ⟨hmin, -⟩ | ⟨hmin, -⟩ <;> rw [hmin] <;> assumption
    · rw [indicator_of_notMem hz]
      have := inner_int (S := dconeD a L) (z := z) le_rfl (fun r hr hrρ => absurd hrρ (not_lt.mpr hr.le))
        (fun r hr hS => absurd (show z ∈ Icc 0 L from ⟨hS.1, by linarith [hS.2.2.1]⟩) hz)
      rw [this]
      simp
  simp_rw [hin]
  rw [outer_int hL.le hgc (fun z _ => by rw [hg]; positivity)]
  congr 1
  have hi1 : IntervalIntegrable g volume 0 (L / 2) := hgc.intervalIntegrable _ _
  have hi2 : IntervalIntegrable g volume (L / 2) L := hgc.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have e1 : ∫ z in (0 : ℝ)..L / 2, g z = ∫ z in (0 : ℝ)..L / 2, k ^ 2 / 2 * z ^ 2 := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le (by linarith)] at hz
    simp only [hg]
    rw [min_eq_left (by linarith [hz.2])]
    ring
  have e2 : ∫ z in L / 2..L, g z = ∫ z in L / 2..L, k ^ 2 / 2 * (L - z) ^ 2 := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le (by linarith)] at hz
    simp only [hg]
    rw [min_eq_right (by linarith [hz.1])]
    ring
  rw [e1, e2, intervalIntegral.integral_comp_sub_left (fun x => k ^ 2 / 2 * x ^ 2) L,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow, integral_pow, hk2]
  ring

theorem int_scone {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∫⁻ z, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * (sconeD a).indicator 1 (r, z) =
      ENNReal.ofReal ((1 - a) / 3) := by
  set k := Real.sqrt (1 - a ^ 2) / a with hk
  have hk0 : 0 ≤ k := by positivity
  have hk2 : k ^ 2 = (1 - a ^ 2) / a ^ 2 := by rw [hk, div_pow, Real.sq_sqrt (by nlinarith)]
  set g : ℝ → ℝ := fun z => min (k ^ 2 * z ^ 2) (1 - z ^ 2) / 2 with hg
  have hgc : Continuous g := by
    rw [hg]
    exact ((continuous_const.mul (continuous_id.pow 2)).min (continuous_const.sub (continuous_id.pow 2))).div_const 2
  have hin : ∀ z : ℝ, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * (sconeD a).indicator 1 (r, z) =
      (Icc 0 1).indicator (fun z => ENNReal.ofReal (g z)) z := by
    intro z
    by_cases hz : z ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hz]
      obtain ⟨hz0, hz1⟩ := hz
      have hs0 : 0 ≤ Real.sqrt (1 - z ^ 2) := Real.sqrt_nonneg _
      have hs2 : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by nlinarith)
      have e : g z = min (k * z) (Real.sqrt (1 - z ^ 2)) ^ 2 / 2 := by
        simp only [hg]
        rcases le_total (k * z) (Real.sqrt (1 - z ^ 2)) with h | h
        · have h' : k ^ 2 * z ^ 2 ≤ 1 - z ^ 2 := by
            rw [← mul_pow, ← hs2]; exact pow_le_pow_left₀ (by positivity) h 2
          rw [min_eq_left h, min_eq_left h', mul_pow]
        · have h' : 1 - z ^ 2 ≤ k ^ 2 * z ^ 2 := by
            rw [← mul_pow, ← hs2]; exact pow_le_pow_left₀ hs0 h 2
          rw [min_eq_right h, min_eq_right h', hs2]
      rw [e]
      refine inner_int (le_min (by positivity) hs0) (fun r hr hrρ => ?_) (fun r hr hS => ?_)
      · refine ⟨hz0, (cone_cond ha0 ha1 hr.le hz0).mpr ?_, ?_⟩
        · exact (lt_of_lt_of_le hrρ (min_le_left _ _)).le
        · have h1 := lt_of_lt_of_le hrρ (min_le_right _ _)
          have := pow_lt_pow_left₀ h1 hr.le (by norm_num : (2 : ℕ) ≠ 0)
          rw [hs2] at this
          linarith
      · obtain ⟨-, c1, c2⟩ := hS
        refine le_min ((cone_cond ha0 ha1 hr.le hz0).mp c1) ?_
        rw [← sq_le_iff_le hr.le hs0, hs2]
        linarith
    · rw [indicator_of_notMem hz]
      have := inner_int (S := sconeD a) (z := z) le_rfl (fun r hr hrρ => absurd hrρ (not_lt.mpr hr.le))
        (fun r hr hS => absurd (show z ∈ Icc (0 : ℝ) 1 from ⟨hS.1, by nlinarith [hS.2.2]⟩) hz)
      rw [this]
      simp
  simp_rw [hin]
  rw [outer_int zero_le_one hgc (fun z hz => by
    rw [hg]
    exact div_nonneg (le_min (by positivity) (by nlinarith [hz.1, hz.2])) (by norm_num))]
  congr 1
  have hi1 : IntervalIntegrable g volume 0 a := hgc.intervalIntegrable _ _
  have hi2 : IntervalIntegrable g volume a 1 := hgc.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have e1 : ∫ z in (0 : ℝ)..a, g z = ∫ z in (0 : ℝ)..a, k ^ 2 / 2 * z ^ 2 := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le ha0.le] at hz
    simp only [hg]
    rw [min_eq_left]
    · ring
    · rw [hk2]
      have : z ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hz.1 hz.2 2
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
  have e2 : ∫ z in a..1, g z = ∫ z in a..1, (1 - z ^ 2) / 2 := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le ha1.le] at hz
    simp only [hg]
    rw [min_eq_right]
    rw [hk2]
    have : a ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ ha0.le hz.1 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  rw [e1, e2, integral_one_sub_sq, intervalIntegral.integral_const_mul, integral_pow, hk2]
  field_simp
  ring

end Kepler.Marchal
