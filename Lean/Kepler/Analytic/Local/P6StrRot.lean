import Kepler.Analytic.Local.P6StrSep

/-!
# Straight vertices of hexagons (Section 7): moving a straight vertex in its plane

A straight vertex `S = α A + β B` (`α, β > 0`) can move in the plane of `0, A, B`, staying straight:

* `p6s_rot_curve`: turning `S` about `0` towards `B` (`|S|` fixed; the rational parametrization
  `((1 - t²) S + 2t (|S|/|J|) J)/(1 + t²)`, `J` the component of `B` orthogonal to `S`): for `t > 0` the distance to
  `A` increases, and for small `t > 0` the distance to `B` decreases and `S` stays in the open cone of `A`, `B`;
* `p6s_replS`: replacing a straight vertex `v 1 = α v 0 + β v 2` by `y = α' v 0 + β' v 2` (`α', β' > 0`) with the
  bounds of a vertex gives a configuration of the closed hexagon system, and `τ` changes by `(ρ(|y|) - ρ(|v 1|)) π`
  (`ps_tau_remove`); the straight vertices are the same (`p6s_sep_replS`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- **Turning a straight vertex about `0` towards `B`.** -/
theorem p6s_rot_curve {A B S : R3} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hS : S = α • A + β • B)
    (iSB : Indep2 S B) (hSA : 0 ≤ ⟪S, A⟫) :
    ∃ y : ℝ → R3, Continuous y ∧ y 0 = S ∧ (∀ t, ‖y t‖ = ‖S‖) ∧ (∀ t, 0 < t → ⟪y t, A⟫ < ⟪S, A⟫) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪S, B⟫ < ⟪y t, B⟫ ∧
        ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ y t = a • A + b • B := by
  have hS0 : S ≠ 0 := iSB.ne_zero
  have hnS : 0 < ‖S‖ := norm_pos_iff.mpr hS0
  set J := perpTo S B with hJ
  have hJ0 : J ≠ 0 := perpTo_ne_zero iSB
  have hnJ : 0 < ‖J‖ := norm_pos_iff.mpr hJ0
  have hSJ : ⟪S, J⟫ = 0 := inner_perpTo_self S B hS0
  have hJS : ⟪J, S⟫ = 0 := by rw [real_inner_comm]; exact hSJ
  have hJB : ⟪J, B⟫ = ‖J‖ ^ 2 := by
    have e : B = J + (⟪S, B⟫ / ‖S‖ ^ 2) • S := by rw [hJ, perpTo, sub_add_cancel]
    have : ⟪J, B⟫ = ⟪J, J⟫ + (⟪S, B⟫ / ‖S‖ ^ 2) * ⟪J, S⟫ := by
      conv_lhs => rw [e]
      rw [inner_add_right, real_inner_smul_right]
    rw [this, hJS, real_inner_self_eq_norm_sq, mul_zero, add_zero]
  -- `⟨J, A⟩ < 0`: the components of `A`, `B` orthogonal to `S` are opposite
  have hJA : ⟪J, A⟫ < 0 := by
    have h0 : perpTo S S = 0 := qs_perp_self hS0
    have hl := qs_perp_lin S A B α β
    rw [← hS, h0] at hl
    have hpa : perpTo S A = (-β / α) • J := by
      have h2 : α • perpTo S A = (-β) • J := by
        rw [neg_smul, eq_neg_iff_add_eq_zero]
        exact hl.symm
      calc perpTo S A = α⁻¹ • (α • perpTo S A) := by rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
        _ = (-β / α) • J := by rw [h2, smul_smul, div_eq_inv_mul]
    have eA : A = perpTo S A + (⟪S, A⟫ / ‖S‖ ^ 2) • S := by rw [perpTo, sub_add_cancel]
    have : ⟪J, A⟫ = (-β / α) * ‖J‖ ^ 2 := by
      conv_lhs => rw [eA]
      rw [inner_add_right, real_inner_smul_right, hJS, mul_zero, add_zero, hpa, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    rw [this, neg_div, neg_mul]
    have : 0 < β / α := div_pos hβ hα
    have hJ2 : 0 < ‖J‖ ^ 2 := by positivity
    exact neg_neg_of_pos (mul_pos this hJ2)
  set k := ‖S‖ / ‖J‖ with hk
  have hk0 : 0 < k := div_pos hnS hnJ
  let y : ℝ → R3 := fun t => (1 / (1 + t ^ 2)) • ((1 - t ^ 2) • S + (2 * t * k) • J)
  have hinner : ∀ t (c : R3), ⟪y t, c⟫ = (1 / (1 + t ^ 2)) * ((1 - t ^ 2) * ⟪S, c⟫ + (2 * t * k) * ⟪J, c⟫) := by
    intro t c
    simp only [y, real_inner_smul_left, inner_add_left]
  refine ⟨y, ?_, ?_, fun t => ?_, fun t ht => ?_, ?_⟩
  · have h1 : Continuous fun t : ℝ => 1 / (1 + t ^ 2) :=
      Continuous.div continuous_const (by fun_prop) (fun t => by positivity)
    exact h1.smul ((by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2).smul continuous_const |>.add
      ((by fun_prop : Continuous fun t : ℝ => 2 * t * k).smul continuous_const))
  · simp [y]
  · have h1 : (1 + t ^ 2) ≠ 0 := by positivity
    have e : ‖y t‖ ^ 2 = ‖S‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hinner]
      simp only [y, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hSJ, hJS]
      have hk2 : k ^ 2 * ‖J‖ ^ 2 = ‖S‖ ^ 2 := by rw [hk, div_pow]; field_simp
      field_simp
      nlinarith [hk2]
    rw [← Real.sqrt_sq (norm_nonneg (y t)), e, Real.sqrt_sq (norm_nonneg S)]
  · rw [hinner]
    have h1 : 0 < 1 + t ^ 2 := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ h1]
    have : 2 * t * k * ⟪J, A⟫ < 0 := by
      have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ht) hk0
      nlinarith
    nlinarith [sq_nonneg t]
  · have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * ⟪S, B⟫ < k * ‖J‖ ^ 2 := by
      have := q4_ev (f := fun t => k * ‖J‖ ^ 2 - t * ⟪S, B⟫) (c := 0) (by fun_prop)
        (by simp only [zero_mul, sub_zero]; positivity)
      filter_upwards [this] with t ht
      linarith
    -- the coefficients of `y t` in the cone of `A`, `B`
    set κ := ⟪S, B⟫ / ‖S‖ ^ 2 with hκ
    have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < 1 - t ^ 2 - 2 * t * k * κ := by
      exact q4_ev (f := fun t => 1 - t ^ 2 - 2 * t * k * κ) (c := 0) (by fun_prop) (by norm_num)
    filter_upwards [hev1, hev2, self_mem_nhdsWithin] with t h1 h2 h3
    have ht : 0 < t := h3
    have hd : 0 < 1 + t ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · rw [hinner, hJB, div_mul_eq_mul_div, one_mul, lt_div_iff₀ hd]
      nlinarith
    · have eJ : J = B - κ • S := by rw [hJ, perpTo]
      refine ⟨(1 / (1 + t ^ 2)) * ((1 - t ^ 2 - 2 * t * k * κ) * α),
        (1 / (1 + t ^ 2)) * ((1 - t ^ 2 - 2 * t * k * κ) * β + 2 * t * k), by positivity, ?_, ?_⟩
      · have : 0 < (1 - t ^ 2 - 2 * t * k * κ) * β + 2 * t * k := by
          have := mul_pos h2 hβ
          have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ht) hk0
          linarith
        positivity
      · simp only [y]
        rw [eJ, hS]
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring

end Kepler

#print axioms Kepler.p6s_rot_curve
