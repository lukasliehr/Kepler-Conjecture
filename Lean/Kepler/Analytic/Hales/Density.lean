import Kepler.Analytic.Hales.Fcc

/-!
# Hales's statement: the density of the face-centred cubic packing, and the proof

The balls `B(v, 1)`, `v ∈ fcc 1`, are disjoint, so the covered volume of `B(y, r)` lies between
`(4π/3) N(y, r - 1)` and `(4π/3) N(y, r + 1)` (`fccCov_lower`, `fccCov_upper`). With the counts of
`Hales/Fcc.lean`, `vol B(y, ρ ∓ 4) ≷ 4√2 N(y, ρ)`, the density of `fcc 1` in `B(y, r)` lies between
`K (1 - 5/r)³` and `K (1 + 5/r)³` for `r ≥ 5`, where `K = (4π/3) / (4√2) = π / √18`; so it tends to `π / √18`
(`fcc_one_tendsto`), and by scaling the same holds for `fcc R` (`fcc_tendsto`).

**`hales_of_kepler`**: the quantitative form `KeplerConjecture` implies `KeplerConjectureHales`.
-/

namespace Kepler

open MeasureTheory Metric Filter
open scoped Real Topology

theorem fccCov_upper (y : R3) (r : ℝ) :
    (volume (ball y r ∩ ⋃ v ∈ fcc 1, ball v 1)).toReal ≤ ((fccPts y (r + 1)).card : ℝ) * (π * 4 / 3) := by
  have hsub : ball y r ∩ ⋃ v ∈ fcc 1, ball v 1 ⊆ ⋃ v ∈ fccPts y (r + 1), ball v 1 := by
    rintro p ⟨hp, hp'⟩
    simp only [Set.mem_iUnion] at hp' ⊢
    obtain ⟨v, hv, hpv⟩ := hp'
    refine ⟨v, mem_fccPts.2 ⟨hv, ?_⟩, hpv⟩
    rw [mem_ball] at hp hpv
    calc dist v y ≤ dist v p + dist p y := dist_triangle _ _ _
      _ < r + 1 := by rw [dist_comm v p]; linarith
  have h1 := (measure_mono (μ := volume) hsub).trans
    (measure_biUnion_finset_le (μ := volume) (fccPts y (r + 1)) (fun v => ball v 1))
  simp only [volume_ball_one, Finset.sum_const, nsmul_eq_mul] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h2

theorem fccCov_lower (y : R3) (r : ℝ) :
    ((fccPts y (r - 1)).card : ℝ) * (π * 4 / 3) ≤ (volume (ball y r ∩ ⋃ v ∈ fcc 1, ball v 1)).toReal := by
  have hsub : (⋃ v ∈ fccPts y (r - 1), ball v 1) ⊆ ball y r ∩ ⋃ v ∈ fcc 1, ball v 1 := by
    intro p hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨v, hv, hpv⟩ := hp
    rw [mem_fccPts] at hv
    refine ⟨?_, Set.mem_biUnion hv.1 hpv⟩
    rw [mem_ball] at hpv ⊢
    calc dist p y ≤ dist p v + dist v y := dist_triangle _ _ _
      _ < r := by linarith [hv.2]
  have hdisj : Set.PairwiseDisjoint (fccPts y (r - 1) : Set R3) (fun v => ball v 1) := fun u hu v hv huv =>
    disjoint_ball_of_packing fcc_one_isPacking (mem_fccPts.1 hu).1 (mem_fccPts.1 hv).1 huv
  have h1 : ∑ v ∈ fccPts y (r - 1), volume (ball v 1) ≤ volume (ball y r ∩ ⋃ v ∈ fcc 1, ball v 1) := by
    rw [← measure_biUnion_finset hdisj (fun v _ => measurableSet_ball)]
    exact measure_mono hsub
  simp only [volume_ball_one, Finset.sum_const, nsmul_eq_mul] at h1
  have h2 := ENNReal.toReal_mono
    (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_left)) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h2

theorem volume_ball_toReal (y : R3) {r : ℝ} (hr : 0 ≤ r) : (volume (ball y r)).toReal = π * 4 / 3 * r ^ 3 := by
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **The density of the unit face-centred cubic packing in `B(y, r)` tends to `π / √18`.** -/
theorem fcc_one_tendsto (y : R3) : Tendsto (ballDensity 1 (fcc 1) y) atTop (𝓝 (π / √18)) := by
  set K : ℝ := π * 4 / 3 / (4 * √2) with hK
  have hKval : K = π / √18 := by
    rw [hK, sqrt_eighteen]
    have : (0 : ℝ) < √2 := by positivity
    field_simp
  have h4 : (0 : ℝ) < 4 * √2 := by positivity
  have hup : ∀ r : ℝ, 5 ≤ r → ballDensity 1 (fcc 1) y r ≤ K * (1 + 5 / r) ^ 3 := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hr' : r ≠ 0 := hr0.ne'
    unfold ballDensity
    rw [volume_ball_toReal y hr0.le, div_le_iff₀ (by positivity)]
    have hN : ((fccPts y (r + 1)).card : ℝ) ≤ π * 4 / 3 * (r + 1 + 4) ^ 3 / (4 * √2) := by
      rw [le_div_iff₀ h4]
      exact fccPts_card_upper y (by linarith)
    calc (volume (ball y r ∩ ⋃ v ∈ fcc 1, ball v 1)).toReal
        ≤ ((fccPts y (r + 1)).card : ℝ) * (π * 4 / 3) := fccCov_upper y r
      _ ≤ π * 4 / 3 * (r + 1 + 4) ^ 3 / (4 * √2) * (π * 4 / 3) := by gcongr
      _ = K * (1 + 5 / r) ^ 3 * (π * 4 / 3 * r ^ 3) := by
        rw [hK]
        field_simp
        ring
  have hlo : ∀ r : ℝ, 5 ≤ r → K * (1 + -5 / r) ^ 3 ≤ ballDensity 1 (fcc 1) y r := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hr' : r ≠ 0 := hr0.ne'
    unfold ballDensity
    rw [volume_ball_toReal y hr0.le, le_div_iff₀ (by positivity)]
    have hN : π * 4 / 3 * (r - 1 - 4) ^ 3 / (4 * √2) ≤ ((fccPts y (r - 1)).card : ℝ) := by
      rw [div_le_iff₀ h4]
      exact fccPts_card_lower y (by linarith)
    calc K * (1 + -5 / r) ^ 3 * (π * 4 / 3 * r ^ 3)
        = π * 4 / 3 * (r - 1 - 4) ^ 3 / (4 * √2) * (π * 4 / 3) := by
          rw [hK]
          field_simp
          ring
      _ ≤ ((fccPts y (r - 1)).card : ℝ) * (π * 4 / 3) := by gcongr
      _ ≤ (volume (ball y r ∩ ⋃ v ∈ fcc 1, ball v 1)).toReal := fccCov_lower y r
  have hlim : ∀ c : ℝ, Tendsto (fun r : ℝ => K * (1 + c / r) ^ 3) atTop (𝓝 K) := by
    intro c
    have h : Tendsto (fun r : ℝ => 1 + c / r) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := c)).div_atTop tendsto_id)
    simpa using (h.pow 3).const_mul K
  rw [← hKval]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-5)) (hlim 5) (eventually_atTop.2 ⟨5, hlo⟩)
    (eventually_atTop.2 ⟨5, hup⟩)

theorem scaleMap_fcc {R : ℝ} (hR : 0 < R) : scaleMap R 0 '' fcc R = fcc 1 := by
  have e : R⁻¹ * (R * √2) = 1 * √2 := by field_simp
  ext p
  constructor
  · rintro ⟨q, ⟨a, b, c, he, rfl⟩, rfl⟩
    exact ⟨a, b, c, he, by simp only [scaleMap, sub_zero, smul_smul, e]⟩
  · rintro ⟨a, b, c, he, rfl⟩
    exact ⟨(R * √2) • WithLp.toLp 2 ![(a : ℝ), b, c], ⟨a, b, c, he, rfl⟩,
      by simp only [scaleMap, sub_zero, smul_smul, e]⟩

/-- **The density of the face-centred cubic packing of balls of radius `R` in `B(x, r)` tends to `π / √18`.** -/
theorem fcc_tendsto {R : ℝ} (hR : 0 < R) (x : R3) :
    Tendsto (ballDensity R (fcc R) x) atTop (𝓝 (π / √18)) := by
  refine ((fcc_one_tendsto (scaleMap R 0 x)).comp (tendsto_id.atTop_div_const hR)).congr (fun r => ?_)
  simp only [Function.comp_apply, id]
  rw [ballDensity_scale hR 0 (fcc R) x r, scaleMap_fcc hR]

theorem packingDensity_fcc {R : ℝ} (hR : 0 < R) (x : R3) : packingDensity R (fcc R) x = π / √18 :=
  (fcc_tendsto hR x).limsup_eq

/-- **The quantitative form of the Kepler conjecture implies Hales's statement.** -/
theorem hales_of_kepler (hK : KeplerConjecture) : KeplerConjectureHales := by
  refine ⟨fun R hR => fcc_isBallPacking hR, fun R hR x => fcc_tendsto hR x, fun R hR V hV x => ?_⟩
  rw [packingDensity_fcc hR x]
  exact packingDensity_le_of_kepler hK hR hV x

/-- The bound of `KeplerConjectureHales` in the form `ε`: eventually the density in `B(x, r)` is below
`π / √18 + ε`. -/
theorem ballDensity_eventually_le_of_kepler (hK : KeplerConjecture) {R : ℝ} (hR : 0 < R) {V : Set R3}
    (hV : IsBallPacking R V) (x : R3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ballDensity R V x r ≤ π / √18 + ε := by
  have h := packingDensity_le_of_kepler hK hR hV x
  have hlt : limsup (ballDensity R V x) atTop < π / √18 + ε := by
    unfold packingDensity at h
    linarith
  filter_upwards [eventually_lt_of_limsup_lt hlt
    (isBoundedUnder_of ⟨1, fun r => ballDensity_le_one R V x r⟩)] with r hr
  exact hr.le

end Kepler

#print axioms Kepler.hales_of_kepler
