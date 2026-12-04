import Kepler.Analytic.Marchal.Finite

/-!
# Locally conic sets: tangent cones and sums of solid angles

* `IsCone K`: `K` is invariant under the homotheties `x ↦ t x`, `t > 0`; tangent cones are cones (`isCone_tcone`).
* `tcone_eq_of_local`: if near `p` the set `X` coincides with `p + K` for a cone `K`, then `tcone X p = K`.
* `LocCone X p`: the tangent cone of `X` at `p` is measurable, and `p + x ∈ X` for its small vectors `x`.
* `tcone_aedisjoint`: if two sets are locally conic at `p` and overlap in a null set, their tangent cones at `p`
  overlap in a null set (a cone that is null near `0` is null).
* `sum_solid_le`, `sum_solid_eq`: for finitely many such sets, the solid angles of the tangent cones at `p` add up
  to at most `4π`, and to `4π` if the tangent cones cover space.
-/

namespace Kepler.Marchal

open MeasureTheory Metric
open scoped Real Pointwise

/-- `K` is a cone with apex `0`: it is invariant under the homotheties with positive ratio. -/
def IsCone (K : Set R3) : Prop := ∀ t : ℝ, 0 < t → ∀ x ∈ K, t • x ∈ K

theorem isCone_tcone (X : Set R3) (p : R3) : IsCone (tcone X p) := by
  rintro t ht x ⟨ε, hε, h⟩
  refine ⟨ε / t, div_pos hε ht, fun s hs hsε => ?_⟩
  rw [smul_smul]
  exact h (s * t) (mul_pos hs ht) (by rwa [lt_div_iff₀ ht] at hsε)

theorem isCone_union_zero {K : Set R3} (hK : IsCone K) : IsCone (K ∪ {0}) := by
  rintro t ht x (hx | hx)
  · exact Or.inl (hK t ht x hx)
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [smul_zero]
    exact Or.inr rfl

/-- A set closed under multiplication by nonnegative scalars is closed under division by positive ones. -/
theorem mem_of_smul_mem {K : Set R3} (hK : ∀ k : ℝ, 0 ≤ k → ∀ x ∈ K, k • x ∈ K) {t : ℝ} (ht : 0 < t) {x : R3}
    (h : t • x ∈ K) : x ∈ K := by
  have := hK t⁻¹ (inv_nonneg.mpr ht.le) _ h
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

/-- **If `X` coincides near `p` with `p + K` for a cone `K`, then `K` is the tangent cone of `X` at `p`.** -/
theorem tcone_eq_of_local {X K : Set R3} {p : R3} {δ : ℝ} (hK : IsCone K) (hδ : 0 < δ)
    (h : ∀ x : R3, ‖x‖ < δ → (p + x ∈ X ↔ x ∈ K)) : tcone X p = K := by
  ext d
  constructor
  · rintro ⟨ε, hε, hd⟩
    set t := min (ε / 2) (δ / (2 * (‖d‖ + 1))) with ht
    have ht0 : 0 < t := lt_min (by linarith) (by positivity)
    have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have htd : ‖t • d‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      have h1 : t ≤ δ / (2 * (‖d‖ + 1)) := min_le_right _ _
      have h2 : t * ‖d‖ ≤ δ / (2 * (‖d‖ + 1)) * ‖d‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      have h3 : δ / (2 * (‖d‖ + 1)) * ‖d‖ < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg d]
      linarith
    have hK' := (h _ htd).mp (hd t ht0 htε)
    have := hK t⁻¹ (inv_pos.mpr ht0) _ hK'
    rwa [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul] at this
  · intro hd
    refine ⟨δ / (‖d‖ + 1), by positivity, fun t ht htε => ?_⟩
    have htd : ‖t • d‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      rw [lt_div_iff₀ (by positivity)] at htε
      nlinarith [norm_nonneg d]
    exact (h _ htd).mpr (hK t ht d hd)

/-- `X` is *locally conic* at `p`: its tangent cone at `p` is measurable, and `p + x ∈ X` for the small vectors `x`
of the tangent cone. -/
def LocCone (X : Set R3) (p : R3) : Prop :=
  MeasurableSet (tcone X p) ∧ ∃ δ > 0, ∀ x ∈ tcone X p, ‖x‖ < δ → p + x ∈ X

theorem locCone_of_local {X K : Set R3} {p : R3} {δ : ℝ} (hK : IsCone K) (hKm : MeasurableSet K) (hδ : 0 < δ)
    (h : ∀ x : R3, ‖x‖ < δ → (p + x ∈ X ↔ x ∈ K)) : LocCone X p := by
  rw [LocCone, tcone_eq_of_local hK hδ h]
  exact ⟨hKm, δ, hδ, fun x hx hxδ => (h x hxδ).mpr hx⟩

theorem locCone_congr {X Y : Set R3} {p q : R3} (hXY : X = Y) (hpq : p = q) (h : LocCone X p) : LocCone Y q := by
  subst hXY hpq; exact h

/-- A cone that is null near `0` is null in the unit ball. -/
theorem null_cone {C : Set R3} (hC : IsCone C) {δ : ℝ} (hδ : 0 < δ) (h : volume (C ∩ ball (0 : R3) δ) = 0) :
    volume (C ∩ ball (0 : R3) 1) = 0 := by
  have hsub : C ∩ ball (0 : R3) 1 ⊆ δ⁻¹ • (C ∩ ball (0 : R3) δ) := by
    rintro x ⟨hxC, hx1⟩
    refine ⟨δ • x, ⟨hC δ hδ x hxC, ?_⟩, ?_⟩
    · rw [mem_ball, dist_zero_right] at hx1 ⊢
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      nlinarith
    · simp only [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  refine measure_mono_null hsub ?_
  rw [Measure.addHaar_smul, h, mul_zero]

/-- **Two sets that are locally conic at `p` and overlap in a null set have tangent cones at `p` that overlap in a
null set.** -/
theorem tcone_aedisjoint {X Y : Set R3} {p : R3} (hX : LocCone X p) (hY : LocCone Y p) (h : volume (X ∩ Y) = 0) :
    volume ((tcone X p ∩ ball (0 : R3) 1) ∩ (tcone Y p ∩ ball (0 : R3) 1)) = 0 := by
  obtain ⟨-, δ1, hδ1, h1⟩ := hX
  obtain ⟨-, δ2, hδ2, h2⟩ := hY
  have hC : IsCone (tcone X p ∩ tcone Y p) := fun t ht x hx =>
    ⟨isCone_tcone X p t ht x hx.1, isCone_tcone Y p t ht x hx.2⟩
  have hδ : 0 < min δ1 δ2 := lt_min hδ1 hδ2
  have hnull : volume ((tcone X p ∩ tcone Y p) ∩ ball (0 : R3) (min δ1 δ2)) = 0 := by
    refine measure_mono_null (t := (fun x => p + x) ⁻¹' (X ∩ Y)) ?_ ?_
    · rintro x ⟨⟨hxX, hxY⟩, hx⟩
      rw [mem_ball, dist_zero_right] at hx
      exact ⟨h1 x hxX (lt_of_lt_of_le hx (min_le_left _ _)), h2 x hxY (lt_of_lt_of_le hx (min_le_right _ _))⟩
    · rw [measure_preimage_add]
      exact h
  refine measure_mono_null ?_ (null_cone hC hδ hnull)
  rintro x ⟨⟨hxX, hx1⟩, hxY, -⟩
  exact ⟨⟨hxX, hxY⟩, hx1⟩

/-- The sum of the solid angles of the tangent cones of finitely many locally conic sets that overlap in null sets
is the solid angle of the union of the cones. -/
theorem sum_solid_tcone {F : Finset (Set R3)} {p : R3} (hF : ∀ X ∈ F, LocCone X p)
    (hd : ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → volume (X ∩ Y) = 0) :
    ∑ X ∈ F, solid (tcone X p) = 3 * (volume (⋃ X ∈ F, tcone X p ∩ ball (0 : R3) 1)).toReal := by
  rw [measure_biUnion_finset₀]
  · rw [ENNReal.toReal_sum, Finset.mul_sum]
    · rfl
    · intro X _
      exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
  · intro X hX Y hY hXY
    exact tcone_aedisjoint (hF X hX) (hF Y hY) (hd X hX Y hY hXY)
  · intro X hX
    exact ((hF X hX).1.inter measurableSet_ball).nullMeasurableSet

/-- **The solid angles of the tangent cones at `p` of finitely many locally conic sets that overlap in null sets
add up to at most `4π`.** -/
theorem sum_solid_le {F : Finset (Set R3)} {p : R3} (hF : ∀ X ∈ F, LocCone X p)
    (hd : ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → volume (X ∩ Y) = 0) : ∑ X ∈ F, solid (tcone X p) ≤ 4 * π := by
  rw [sum_solid_tcone hF hd]
  have h1 : volume (⋃ X ∈ F, tcone X p ∩ ball (0 : R3) 1) ≤ volume (ball (0 : R3) 1) :=
    measure_mono (Set.iUnion₂_subset fun X _ => Set.inter_subset_right)
  have h2 := ENNReal.toReal_mono measure_ball_lt_top.ne h1
  rw [volume_ball_one, ENNReal.toReal_ofReal (by positivity)] at h2
  linarith

/-- **If moreover the tangent cones cover space, the solid angles add up to `4π`.** -/
theorem sum_solid_eq {F : Finset (Set R3)} {p : R3} (hF : ∀ X ∈ F, LocCone X p)
    (hd : ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → volume (X ∩ Y) = 0) (hcov : ∀ x : R3, ∃ X ∈ F, x ∈ tcone X p) :
    ∑ X ∈ F, solid (tcone X p) = 4 * π := by
  rw [sum_solid_tcone hF hd]
  have e : (⋃ X ∈ F, tcone X p ∩ ball (0 : R3) 1) = ball 0 1 := by
    apply Set.Subset.antisymm (Set.iUnion₂_subset fun X _ => Set.inter_subset_right)
    intro x hx
    obtain ⟨X, hX, hxX⟩ := hcov x
    exact Set.mem_iUnion₂.mpr ⟨X, hX, hxX, hx⟩
  rw [e, volume_ball_one, ENNReal.toReal_ofReal (by positivity)]
  ring

end Kepler.Marchal
