import Kepler.StatementHales
import Kepler.Analytic.Reduction

/-!
# Hales's statement: scaling and translation

For `R > 0` and a point `c`, the map `scaleMap R c p = R⁻¹ • (p - c)` takes balls of radius `R` to balls of radius
`1` and multiplies volumes by `R⁻³`. Hence `ballDensity R V x r = ballDensity 1 (T '' V) (T x) (r / R)` for
`T = scaleMap R c` (`ballDensity_scale`), and an `R`-packing goes to a packing (`isBallPacking_scale`). With
`c = x` the right side is `density (T '' V) (r / R)` of `Kepler/Statement.lean`, so the quantitative form
`KeplerConjecture` bounds the density of every packing of congruent balls (`packingDensity_le_of_kepler`).
-/

namespace Kepler

open MeasureTheory Metric Filter Module
open scoped Real Topology

/-- The map `p ↦ R⁻¹ • (p - c)`. -/
noncomputable def scaleMap (R : ℝ) (c : R3) (p : R3) : R3 := R⁻¹ • (p - c)

theorem dist_scaleMap {R : ℝ} (hR : 0 < R) (c p q : R3) :
    dist (scaleMap R c p) (scaleMap R c q) = dist p q / R := by
  have e : scaleMap R c p - scaleMap R c q = R⁻¹ • (p - q) := by
    simp only [scaleMap, ← smul_sub, sub_sub_sub_cancel_right]
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, dist_eq_norm, inv_mul_eq_div]

theorem volume_preimage_scaleMap {R : ℝ} (hR : 0 < R) (c : R3) (s : Set R3) :
    volume (scaleMap R c ⁻¹' s) = ENNReal.ofReal (R ^ 3) * volume s := by
  have h1 : scaleMap R c ⁻¹' s = (fun p => p + -c) ⁻¹' ((fun p => R⁻¹ • p) ⁻¹' s) := by
    ext p
    simp only [Set.mem_preimage, scaleMap, sub_eq_add_neg]
  rw [h1, measure_preimage_add_right, Measure.addHaar_preimage_smul volume (inv_ne_zero hR.ne')]
  congr 2
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hR 3)]

theorem preimage_scaleMap_ball {R : ℝ} (hR : 0 < R) (c x : R3) (r : ℝ) :
    scaleMap R c ⁻¹' ball (scaleMap R c x) (r / R) = ball x r := by
  ext p
  simp only [Set.mem_preimage, mem_ball, dist_scaleMap hR]
  exact div_lt_div_iff_of_pos_right hR

theorem preimage_scaleMap_union {R : ℝ} (hR : 0 < R) (c : R3) (V : Set R3) :
    scaleMap R c ⁻¹' (⋃ w ∈ scaleMap R c '' V, ball w 1) = ⋃ v ∈ V, ball v R := by
  ext p
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, mem_ball, exists_prop]
  constructor
  · rintro ⟨w, ⟨v, hv, rfl⟩, h⟩
    rw [dist_scaleMap hR, div_lt_one hR] at h
    exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨scaleMap R c v, ⟨v, hv, rfl⟩, by rw [dist_scaleMap hR, div_lt_one hR]; exact h⟩

/-- **Scaling and translation do not change the density.** -/
theorem ballDensity_scale {R : ℝ} (hR : 0 < R) (c : R3) (V : Set R3) (x : R3) (r : ℝ) :
    ballDensity R V x r = ballDensity 1 (scaleMap R c '' V) (scaleMap R c x) (r / R) := by
  unfold ballDensity
  rw [← preimage_scaleMap_ball hR c x r, ← preimage_scaleMap_union hR c V, ← Set.preimage_inter]
  simp only [volume_preimage_scaleMap hR]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hR 3).le,
    mul_div_mul_left _ _ (pow_pos hR 3).ne']

theorem isBallPacking_scale {R : ℝ} (hR : 0 < R) (c : R3) {V : Set R3} (hV : IsBallPacking R V) :
    IsBallPacking 1 (scaleMap R c '' V) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
  have hne : u ≠ v := fun h => huv (h ▸ rfl)
  rw [dist_scaleMap hR, le_div_iff₀ hR]
  linarith [hV u hu v hv hne]

theorem isPacking_of_isBallPacking_one {V : Set R3} (h : IsBallPacking 1 V) : IsPacking V :=
  fun u hu v hv huv => by simpa using h u hu v hv huv

theorem ballDensity_nonneg (R : ℝ) (V : Set R3) (x : R3) (r : ℝ) : 0 ≤ ballDensity R V x r :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem ballDensity_le_one (R : ℝ) (V : Set R3) (x : R3) (r : ℝ) : ballDensity R V x r ≤ 1 := by
  unfold ballDensity
  apply div_le_one_of_le₀ _ ENNReal.toReal_nonneg
  exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.inter_subset_left)

/-- **The quantitative form bounds the density of every packing of congruent balls.** -/
theorem packingDensity_le_of_kepler (hK : KeplerConjecture) {R : ℝ} (hR : 0 < R) {V : Set R3}
    (hV : IsBallPacking R V) (x : R3) : packingDensity R V x ≤ π / √18 := by
  obtain ⟨c, hc⟩ := hK _ (isPacking_of_isBallPacking_one (isBallPacking_scale hR x hV))
  have h0 : scaleMap R x x = 0 := by simp [scaleMap]
  have hb : ∀ r, R ≤ r → ballDensity R V x r ≤ π / √18 + c * R / r := by
    intro r hr
    have hr' : 1 ≤ r / R := (one_le_div hR).2 hr
    rw [ballDensity_scale hR x V x r, h0]
    calc ballDensity 1 (scaleMap R x '' V) 0 (r / R) = density (scaleMap R x '' V) (r / R) := rfl
      _ ≤ π / √18 + c / (r / R) := hc (r / R) hr'
      _ = π / √18 + c * R / r := by rw [div_div_eq_mul_div]
  have ht : Tendsto (fun r : ℝ => π / √18 + c * R / r) atTop (𝓝 (π / √18)) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := c * R)).div_atTop tendsto_id)
  unfold packingDensity
  calc limsup (ballDensity R V x) atTop ≤ limsup (fun r : ℝ => π / √18 + c * R / r) atTop :=
        limsup_le_limsup (eventually_atTop.2 ⟨R, hb⟩)
          (isCoboundedUnder_le_of_le atTop (ballDensity_nonneg R V x)) ht.isBoundedUnder_le
    _ = π / √18 := ht.limsup_eq

end Kepler
