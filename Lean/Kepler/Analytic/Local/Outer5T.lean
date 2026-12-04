import Kepler.Analytic.Local.LocalMain

/-!
# Outer simplices (Section 7): `τ > τ_d` and Lemma `taud-min`

An outer simplex has the apex `v` with `|v - u| = |v - w| = 2` and the base `|u - w|² = t`; with `a = |u|²`,
`b = |w|²` and the apex norm `z`, its squared edge lengths are `(z², a, b, t, 4, 4)`.

* `outer_taud_lt`: `τ > τ_d` (entries `2314572187` if `Δ ≥ 80`, `7796879304` otherwise, with `outer_tau_eq` and the
  entries `outer signs`), as in `4T3`.
* `τ_d` as a function of `z` (`tdf`): `tdf' = N₁/√Δ` (`tdf_hasDerivAt`, `N₁ = taud_D1_num_x`), and
  `N₁' Δ = N₂ + N₁ z Δ_{x₁}` (`tdN1_deriv_mul`, `N₂ = taud_D2_num_x`). Hence at an interior local minimum `N₁ = 0`
  and `N₂ ≥ 0` (`td_not_min`).
* **Lemma `taud-min`** (`taud_min`): on `Z = {z ∈ [2, 2h₀] : Δ ≥ d}` the minimum of `τ_d` is attained at `z = 2`,
  `z = 2h₀`, a point with `Δ = d`, or a point where `τ_d > 0.12` (entries `6601228004`, `1347067436`).
* `td_root`: a point of `Z` with `Δ = d > ...` is the larger root of the quadratic `Δ(z²) = d` (the point of the
  list function `edge2_flatD_x1`), when `Δ > d` at `z = 2` (`tdD_two_gt`: `Δ > 20` at `z = 2` if `t ≤ 3.237²`).
-/

namespace Kepler

open Set Filter Topology Real
open scoped RealInnerProductSpace

/-! ## `τ > τ_d` -/

theorem outer_taud_lt (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185) (h820 : Ineq.Entry0820)
    (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) {a1 a2 a3 t : ℝ} (b1 : 4 ≤ a1 ∧ a1 ≤ 6.3504)
    (b2 : 4 ≤ a2 ∧ a2 ≤ 6.3504) (b3 : 4 ≤ a3 ∧ a3 ≤ 6.3504) (ht : 3.01 * 3.01 ≤ t ∧ t ≤ 3.915 * 3.915)
    (hΔ : 0 < Ineq.delta_x a1 a2 a3 t 4 4) :
    Ineq.taud_x' a1 a2 a3 t 4 4 < tauTri ⟨a1, a2, a3, t, 4, 4⟩ := by
  have e4 : (4 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 4 := ⟨le_rfl, le_rfl⟩
  have s1 : Ineq.delta_x4 a1 a2 a3 t 4 4 < 0 := h820 a1 a2 a3 t 4 4 b1 b2 b3 ht e4 e4
  have s2 : 0 < Ineq.delta_x4 a2 a3 a1 4 4 t := by
    have := h821 a1 a2 a3 t 4 4 b1 b2 b3 ht e4 e4
    linarith
  have s3 : 0 < Ineq.delta_x4 a3 a1 a2 4 t 4 := by
    have := h822 a1 a2 a3 t 4 4 b1 b2 b3 ht e4 e4
    linarith
  rcases le_or_gt 80 (Ineq.delta_x a1 a2 a3 t 4 4) with h80 | h80
  · have e := h030 a1 a2 a3 t 4 4 b1 b2 b3 ht e4 e4
    simp only [Ineq.unit6] at e
    rcases e with e | e
    · simp only [tauTri]
      linarith
    · linarith
  · have e := h185 a1 a2 a3 t 4 4 b1 b2 b3 ht e4 e4
    simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3] at e
    rcases e with e | e | e
    · linarith
    · linarith
    · have hpos1 : 0 < a1 := by linarith [b1.1]
      have hpos2 : 0 < a2 := by linarith [b2.1]
      have hpos3 : 0 < a3 := by linarith [b3.1]
      have hout := outer_tau_eq hpos1 hpos2 hpos3 hΔ s1 s2 s3
      have hs : 0 < √(Ineq.delta_x a1 a2 a3 t 4 4) := Real.sqrt_pos.mpr hΔ
      have hmu : Ineq.mu_y (√a1) (√a2) (√a3) < Ineq.tau_residual_x a1 a2 a3 t 4 4 := by
        unfold Ineq.mu_y
        linarith
      have hm := mul_lt_mul_of_pos_left hmu hs
      simp only [tauTri]
      rw [hout]
      unfold Ineq.taud_x'
      rw [q4_flat]
      linarith

/-! ## `τ_d` as a function of the apex norm -/

section TD

variable (a b t : ℝ)

/-- `Δ` of the outer simplex with the apex norm `z`. -/
noncomputable def tdD (z : ℝ) : ℝ := Ineq.delta_x (z ^ 2) a b t 4 4

/-- `∂Δ/∂x₁` at `x₁ = z²`. -/
noncomputable def tdX (z : ℝ) : ℝ := Ineq.delta_x1 (z ^ 2) a b t 4 4

noncomputable def tdB : ℝ := Ineq.delta_x1 0 a b t 4 4

noncomputable def tdC : ℝ := Ineq.delta_x 0 a b t 4 4

/-- The constant part of `μ`. -/
noncomputable def tdc : ℝ := 0.01 * (5.04 - √a - √b)

/-- `μ` as a function of the apex norm. -/
noncomputable def tdmu (z : ℝ) : ℝ := 0.012 + 0.07 * (2.52 - z) + tdc a b

/-- `τ_d` as a function of the apex norm (for `z > 0`). -/
noncomputable def tdf (z : ℝ) : ℝ := Ineq.sol0 * (z - 2.52) / 0.52 + √(tdD a b t z) * tdmu a b z

/-- The numerator `taud_D1_num` (for `z > 0`). -/
noncomputable def tdN1 (z : ℝ) : ℝ :=
  -0.07 * tdD a b t z + tdmu a b z * tdX a b t z * z + Ineq.sol0 / 0.52 * √(tdD a b t z)

/-- The numerator `taud_D2_num` (for `z > 0`). -/
noncomputable def tdN2 (z : ℝ) : ℝ :=
  -0.07 * tdD a b t z * tdX a b t z * 2 * z - 0.25 * tdmu a b z * (tdX a b t z * 2 * z) ^ 2 +
    0.5 * tdmu a b z * tdD a b t z * (-8 * z ^ 2 * t + tdX a b t z * 2)

/-- The derivative of `N₁`. -/
noncomputable def tdN1' (z : ℝ) : ℝ :=
  -0.07 * (2 * z * tdX a b t z) + (-0.07 * tdX a b t z * z + tdmu a b z * (-(4 * t * z)) * z +
    tdmu a b z * tdX a b t z) + Ineq.sol0 / 0.52 * (2 * z * tdX a b t z / (2 * √(tdD a b t z)))

theorem tdD_eq (z : ℝ) : tdD a b t z = -t * z ^ 4 + tdB a b t * z ^ 2 + tdC a b t := by
  unfold tdD tdB tdC Ineq.delta_x Ineq.delta_x1
  ring

theorem tdX_eq (z : ℝ) : tdX a b t z = tdB a b t - 2 * t * z ^ 2 := by
  unfold tdX tdB Ineq.delta_x1
  ring

theorem taud_eq_tdf {z : ℝ} (hz : 0 < z) : Ineq.taud_x' (z ^ 2) a b t 4 4 = tdf a b t z := by
  unfold Ineq.taud_x' tdf tdmu tdc tdD
  rw [q4_flat, Real.sqrt_sq hz.le]
  unfold Ineq.mu_y
  ring

theorem D1_eq_tdN1 {z : ℝ} (hz : 0 < z) : Ineq.taud_D1_num_x (z ^ 2) a b t 4 4 = tdN1 a b t z := by
  unfold Ineq.taud_D1_num_x tdN1 tdmu tdc tdD tdX
  rw [Real.sqrt_sq hz.le]
  unfold Ineq.mu_y
  ring

theorem D2_eq_tdN2 {z : ℝ} (hz : 0 < z) : Ineq.taud_D2_num_x (z ^ 2) a b t 4 4 = tdN2 a b t z := by
  unfold Ineq.taud_D2_num_x tdN2 tdmu tdc tdD tdX
  rw [Real.sqrt_sq hz.le]
  unfold Ineq.mu_y
  ring

theorem tdD_continuous : Continuous (tdD a b t) := by
  have e : tdD a b t = fun z => -t * z ^ 4 + tdB a b t * z ^ 2 + tdC a b t := funext (tdD_eq a b t)
  rw [e]
  fun_prop

theorem tdf_continuous : Continuous (tdf a b t) := by
  have h := tdD_continuous a b t
  unfold tdf tdmu
  fun_prop

theorem tdD_hasDerivAt (z : ℝ) : HasDerivAt (tdD a b t) (2 * z * tdX a b t z) z := by
  have h := (((hasDerivAt_pow 4 z).const_mul (-t)).add ((hasDerivAt_pow 2 z).const_mul (tdB a b t))).add_const
    (tdC a b t)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · rw [tdX_eq]
    push_cast
    ring
  · rw [tdD_eq]
    simp only [Pi.add_apply]

theorem tdX_hasDerivAt (z : ℝ) : HasDerivAt (tdX a b t) (-(4 * t * z)) z := by
  have h := ((hasDerivAt_pow 2 z).const_mul (2 * t)).const_sub (tdB a b t)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · push_cast
    ring
  · rw [tdX_eq]

theorem tdmu_hasDerivAt (z : ℝ) : HasDerivAt (tdmu a b) (-0.07) z := by
  have h := ((((hasDerivAt_id' z).const_sub 2.52).const_mul 0.07).const_add 0.012).add_const (tdc a b)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · ring
  · unfold tdmu
    ring

theorem tdf_hasDerivAt {z : ℝ} (hD : 0 < tdD a b t z) :
    HasDerivAt (tdf a b t) (tdN1 a b t z / √(tdD a b t z)) z := by
  have hs : 0 < √(tdD a b t z) := Real.sqrt_pos.mpr hD
  have hs0 : √(tdD a b t z) ≠ 0 := hs.ne'
  have hsq : √(tdD a b t z) * √(tdD a b t z) = tdD a b t z := Real.mul_self_sqrt hD.le
  have h1 : HasDerivAt (fun z => Ineq.sol0 * (z - 2.52) / 0.52) (Ineq.sol0 * 1 / 0.52) z :=
    (((hasDerivAt_id' z).sub_const 2.52).const_mul Ineq.sol0).div_const 0.52
  have h2 : HasDerivAt (fun z => √(tdD a b t z)) (2 * z * tdX a b t z / (2 * √(tdD a b t z))) z :=
    (tdD_hasDerivAt a b t z).sqrt hD.ne'
  have h := h1.add (h2.mul (tdmu_hasDerivAt a b z))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · rw [eq_div_iff hs0]
    have e1 : 2 * z * tdX a b t z / (2 * √(tdD a b t z)) * √(tdD a b t z) = z * tdX a b t z := by
      field_simp
    unfold tdN1
    linear_combination (tdmu a b z) * e1 + (-0.07 : ℝ) * hsq
  · unfold tdf
    simp only [Pi.add_apply, Pi.mul_apply]

theorem tdN1_hasDerivAt {z : ℝ} (hD : 0 < tdD a b t z) : HasDerivAt (tdN1 a b t) (tdN1' a b t z) z := by
  have h2 : HasDerivAt (fun z => √(tdD a b t z)) (2 * z * tdX a b t z / (2 * √(tdD a b t z))) z :=
    (tdD_hasDerivAt a b t z).sqrt hD.ne'
  have hm := ((tdmu_hasDerivAt a b z).mul (tdX_hasDerivAt a b t z)).mul (hasDerivAt_id' z)
  have h := (((tdD_hasDerivAt a b t z).const_mul (-0.07)).add hm).add (h2.const_mul (Ineq.sol0 / 0.52))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · unfold tdN1'
    simp only [Pi.mul_apply]
    ring
  · unfold tdN1
    simp only [Pi.add_apply, Pi.mul_apply]

theorem tdN1_deriv_mul {z : ℝ} (hD : 0 < tdD a b t z) :
    tdN1' a b t z * tdD a b t z = tdN2 a b t z + tdN1 a b t z * z * tdX a b t z := by
  have hs : 0 < √(tdD a b t z) := Real.sqrt_pos.mpr hD
  have hsq : √(tdD a b t z) * √(tdD a b t z) = tdD a b t z := Real.mul_self_sqrt hD.le
  have hs0 : √(tdD a b t z) ≠ 0 := hs.ne'
  have e1 : 2 * z * tdX a b t z / (2 * √(tdD a b t z)) * tdD a b t z = z * tdX a b t z * √(tdD a b t z) := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    linear_combination (-(2 * z * tdX a b t z)) * hsq
  unfold tdN1' tdN2 tdN1
  linear_combination (Ineq.sol0 / 0.52) * e1

/-- At an interior local minimum of `τ_d` with `Δ > 0`, `N₂ ≥ 0`: a point with `N₁ = 0`, `N₂ < 0` is no local
minimum. -/
theorem td_not_min {z1 : ℝ} (hD : 0 < tdD a b t z1) (hN1 : tdN1 a b t z1 = 0) (hN2 : tdN2 a b t z1 < 0) :
    ¬ IsLocalMin (tdf a b t) z1 := by
  intro hmin
  have hd' : tdN1' a b t z1 < 0 := by
    have e := tdN1_deriv_mul a b t hD
    rw [hN1, zero_mul, zero_mul, add_zero] at e
    by_contra hc
    push Not at hc
    have := mul_nonneg hc hD.le
    linarith
  -- `N₁ < 0` just to the right of `z1`
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (tdN1_hasDerivAt a b t hD)).eventually (gt_mem_nhds hd')
  have hR : ∀ᶠ z in 𝓝[>] z1, tdN1 a b t z < 0 := by
    have h' := hslope.filter_mono (nhdsWithin_mono _ fun z (hz : z1 < z) => ne_of_gt hz)
    filter_upwards [h', self_mem_nhdsWithin] with z hz hz1
    have hz1' : z1 < z := hz1
    rw [slope_def_field, hN1, sub_zero] at hz
    have hpos : 0 < z - z1 := by linarith
    by_contra hc
    push Not at hc
    have := div_nonneg hc hpos.le
    linarith
  have hDpos : ∀ᶠ z in 𝓝[>] z1, 0 < tdD a b t z :=
    ((tdD_continuous a b t).continuousAt.eventually (lt_mem_nhds hD)).filter_mono nhdsWithin_le_nhds
  have hmin' : ∀ᶠ z in 𝓝[>] z1, tdf a b t z1 ≤ tdf a b t z := hmin.filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hR.and hDpos)
  obtain ⟨z2, hz2, hz2u⟩ := (hmin'.and (Ioo_mem_nhdsGT hu)).exists
  have hz12 : z1 < z2 := hz2u.1
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (tdf a b t) (fun z => tdN1 a b t z / √(tdD a b t z)) hz12
    (tdf_continuous a b t).continuousOn fun z hz => by
      have hz' : z ∈ Ioo z1 u := ⟨hz.1, lt_trans hz.2 hz2u.2⟩
      exact tdf_hasDerivAt a b t (hsub hz').2
  have hcu : c ∈ Ioo z1 u := ⟨hc.1, lt_trans hc.2 hz2u.2⟩
  have hneg : tdN1 a b t c / √(tdD a b t c) < 0 :=
    div_neg_of_neg_of_pos (hsub hcu).1 (Real.sqrt_pos.mpr (hsub hcu).2)
  rw [hcd] at hneg
  have hpos : 0 < z2 - z1 := by linarith
  have := (div_neg_iff.mp hneg)
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · linarith
  · linarith

end TD

/-- `Δ > 20` at the apex norm `2` (on the box of `5T1`). -/
theorem tdD_two_gt {a b t : ℝ} (ha : 4 ≤ a ∧ a ≤ 6.3504) (hb : 4 ≤ b ∧ b ≤ 6.3504)
    (ht : 3.01 * 3.01 ≤ t ∧ t ≤ 3.237 * 3.237) : 20 < tdD a b t 2 := by
  have e : tdD a b t 2 = 8 * a * b + 8 * t * (a + b) - 4 * a ^ 2 - 4 * b ^ 2 - 4 * t ^ 2 - a * b * t := by
    unfold tdD Ineq.delta_x
    ring
  rw [e]
  have hα := sub_nonneg.mpr ha.1
  have hβ := sub_nonneg.mpr hb.1
  have hα' : 0 ≤ 2.3504 - (a - 4) := by linarith [ha.2]
  have hβ' : 0 ≤ 2.3504 - (b - 4) := by linarith [hb.2]
  have ht1 : 0 ≤ t - 9.0601 := by linarith [ht.1]
  have ht2 : 0 ≤ 10.478169 - t := by linarith [ht.2]
  nlinarith [mul_nonneg ht1 ht2, mul_nonneg hα ht1, mul_nonneg hβ ht1, mul_nonneg hα hα', mul_nonneg hβ hβ',
    mul_nonneg hβ hα', mul_nonneg hα hβ', mul_nonneg (mul_nonneg hα hβ) ht2, mul_nonneg hα hβ]

/-- **Lemma `taud-min`**. -/
theorem taud_min (h005 : Ineq.Entry0005) (h126 : Ineq.Entry0126) {a b t d z : ℝ}
    (ha : 4 ≤ a ∧ a ≤ 6.3504) (hb : 4 ≤ b ∧ b ≤ 6.3504) (ht : 3.01 * 3.01 ≤ t ∧ t ≤ 3.237 * 3.237)
    (hd : 0 ≤ d) (hz : 2 ≤ z ∧ z ≤ 2.52) (hzd : d ≤ tdD a b t z) :
    ∃ z1, (2 ≤ z1 ∧ z1 ≤ 2.52) ∧ d ≤ tdD a b t z1 ∧ tdf a b t z1 ≤ tdf a b t z ∧
      (z1 = 2 ∨ z1 = 2.52 ∨ tdD a b t z1 = d ∨ 0.12 < tdf a b t z1) := by
  set Z : Set ℝ := Icc 2 2.52 ∩ (tdD a b t) ⁻¹' Ici d with hZ
  have hZc : IsCompact Z :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage (tdD_continuous a b t))
  have hzZ : z ∈ Z := ⟨hz, hzd⟩
  obtain ⟨z1, hz1, hmin⟩ := hZc.exists_isMinOn ⟨z, hzZ⟩ (tdf_continuous a b t).continuousOn
  refine ⟨z1, hz1.1, hz1.2, hmin hzZ, ?_⟩
  by_cases e2 : z1 = 2
  · exact Or.inl e2
  by_cases e3 : z1 = 2.52
  · exact Or.inr (Or.inl e3)
  by_cases e4 : tdD a b t z1 = d
  · exact Or.inr (Or.inr (Or.inl e4))
  right; right; right
  have h1 : 2 < z1 := lt_of_le_of_ne hz1.1.1 (Ne.symm e2)
  have h2 : z1 < 2.52 := lt_of_le_of_ne hz1.1.2 e3
  have h3 : d < tdD a b t z1 := lt_of_le_of_ne hz1.2 (Ne.symm e4)
  have hD : 0 < tdD a b t z1 := by linarith
  -- `z1` is a local minimum
  have hnhds : Z ∈ 𝓝 z1 := by
    have hopen : IsOpen (Ioo 2 2.52 ∩ (tdD a b t) ⁻¹' Ioi d) :=
      isOpen_Ioo.inter (isOpen_Ioi.preimage (tdD_continuous a b t))
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨⟨h1, h2⟩, h3⟩) ?_
    intro y hy
    exact ⟨⟨hy.1.1.le, hy.1.2.le⟩, show d ≤ tdD a b t y from le_of_lt hy.2⟩
  have hlm : IsLocalMin (tdf a b t) z1 := hmin.isLocalMin hnhds
  have hz0 : 0 < z1 := by linarith
  have hs : 0 < √(tdD a b t z1) := Real.sqrt_pos.mpr hD
  have hN1 : tdN1 a b t z1 = 0 := by
    have h := hlm.hasDerivAt_eq_zero (tdf_hasDerivAt a b t hD)
    rcases div_eq_zero_iff.mp h with h | h
    · exact h
    · linarith
  have hN2 : 0 ≤ tdN2 a b t z1 := by
    by_contra hc
    push Not at hc
    exact td_not_min a b t hD hN1 hc hlm
  -- the entries `6601228004` and `1347067436`
  have bx : 4 ≤ z1 ^ 2 ∧ z1 ^ 2 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have e4' : (4 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 4 := ⟨le_rfl, le_rfl⟩
  have E1 := h126 (z1 ^ 2) a b t 4 4 bx ha hb ht e4' e4'
  have E2 := h005 (z1 ^ 2) a b t 4 4 bx ha hb ht e4' e4'
  rw [D2_eq_tdN2 a b t hz0] at E1 E2
  rw [D1_eq_tdN1 a b t hz0, taud_eq_tdf a b t hz0] at E2
  simp only [Ineq.unit6] at E1 E2
  have hDe : Ineq.delta_x (z1 ^ 2) a b t 4 4 = tdD a b t z1 := rfl
  rw [hDe] at E1 E2
  rcases E1 with E1 | E1 | E1
  · linarith
  · rcases E2 with E2 | E2 | E2 | E2 | E2
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · linarith

/-- **The point with `Δ = d`** is the larger root of `Δ(z²) = d` (the point of `edge2_flatD_x1`), and `Δ < d` at
`z = 2h₀` if this point is `< 2h₀`. -/
theorem td_root {a b t d z : ℝ} (ht : 0 < t) (h2 : d < tdD a b t 2) (hz : 2 ≤ z) (hzd : tdD a b t z = d) :
    z ^ 2 = Ineq.edge2_flatD_x1 d a b t 4 4 ∧ (z < 2.52 → tdD a b t 2.52 < d) := by
  have eD : tdD a b t z = -t * (z ^ 2) ^ 2 + tdB a b t * z ^ 2 + tdC a b t := by rw [tdD_eq]; ring
  have eD2 : tdD a b t 2 = -t * 16 + tdB a b t * 4 + tdC a b t := by rw [tdD_eq]; norm_num
  have hX4 : 4 ≤ z ^ 2 := by nlinarith
  have hX4' : 4 < z ^ 2 := by
    rcases eq_or_lt_of_le hX4 with h | h
    · exfalso
      have e : tdD a b t z = tdD a b t 2 := by rw [eD, eD2, ← h]; norm_num
      linarith
    · exact h
  have hfac : tdD a b t z - tdD a b t 2 = (z ^ 2 - 4) * (tdB a b t - t * (z ^ 2 + 4)) := by
    rw [eD, eD2]
    ring
  have hneg : tdB a b t - t * (z ^ 2 + 4) < 0 := by
    have h' : tdD a b t z - tdD a b t 2 < 0 := by linarith
    rw [hfac] at h'
    by_contra hc
    push Not at hc
    have := mul_nonneg (show 0 ≤ z ^ 2 - 4 by linarith) hc
    linarith
  have hpos : 0 ≤ 2 * t * z ^ 2 - tdB a b t := by nlinarith [mul_pos ht (show 0 < z ^ 2 - 4 by linarith)]
  have hB : tdB a b t = Ineq.delta_x1 0 a b t 4 4 := rfl
  have hC : tdC a b t = Ineq.delta_x 0 a b t 4 4 := rfl
  have hsq : (2 * t * z ^ 2 - tdB a b t) ^ 2 =
      Ineq.delta_x1 0 a b t 4 4 ^ 2 - 4 * t * (d - Ineq.delta_x 0 a b t 4 4) := by
    rw [← hB, ← hC, ← hzd, eD]
    ring
  refine ⟨?_, fun hz2 => ?_⟩
  · unfold Ineq.edge2_flatD_x1
    rw [← hsq, Real.sqrt_sq hpos, ← hB]
    field_simp
    ring
  · have hX6 : z ^ 2 < 6.3504 := by nlinarith
    have eD6 : tdD a b t 2.52 = -t * 6.3504 ^ 2 + tdB a b t * 6.3504 + tdC a b t := by rw [tdD_eq]; norm_num
    have hf : tdD a b t 2.52 - d = (6.3504 - z ^ 2) * (tdB a b t - t * (6.3504 + z ^ 2)) := by
      rw [eD6, ← hzd, eD]
      ring
    have h' : tdB a b t - t * (6.3504 + z ^ 2) < 0 := by nlinarith
    have := mul_neg_of_pos_of_neg (show 0 < 6.3504 - z ^ 2 by linarith) h'
    linarith

end Kepler

#print axioms Kepler.outer_taud_lt
#print axioms Kepler.taud_min
#print axioms Kepler.td_root
