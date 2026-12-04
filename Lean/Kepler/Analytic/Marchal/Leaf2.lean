import Kepler.Analytic.Marchal.Leaf

/-!
# Leaves: `leaf_wedge`
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

set_option maxHeartbeats 2000000 in
/-- **The cells on the side of a small triangle.** A point `c ∈ Ω(u)` equidistant from `u, w, v ∈ V` at distance
`< √2` lies in the wedge along `u w` of a 3-cell `tetra u w v ξ` or of a 4-cell `tetra u w v z`. -/
theorem leaf_wedge {V : Set R3} (hV : IsPacking V) {u w v c : R3} (hu : u ∈ V) (hw : w ∈ V) (hv : v ∈ V)
    (huw : u ≠ w) (huv : u ≠ v) (hwv : w ≠ v)
    (hcV : c ∈ voronoi V u) (hcw : dist c w = dist c u) (hcv : dist c v = dist c u)
    (hcr : dist c u < Real.sqrt 2) :
    (∃ ξ, IsApex V u w v ξ ∧ c ∈ wedge u w v ξ) ∨ (∃ z, IsSmall4 V u w v z ∧ c ∈ wedge u w v z) := by
  classical
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc := cross_ne_of_equidist huw huv hwv hcw hcv
  set n := cross (w - u) (v - u) with hn
  have hG : gram (w - u) (v - u) ≠ 0 := (gram_ne_zero_iff _ _).mpr hc
  have duw := hV u hu w hw huw
  have duv := hV u hu v hv huv
  have dwv := hV w hw v hv hwv
  set q := cc3 u w v with hq
  set r := r3 u w v with hr
  have hrc : r ≤ dist c u := r3_le_of_equidist hc hcw hcv
  have hr2 : r < Real.sqrt 2 := lt_of_le_of_lt hrc hcr
  have hr0 : 0 ≤ r := dist_nonneg
  have hrr : r ^ 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hnn : 0 < ‖n‖ := norm_pos_iff.mpr hc
  -- `c = q + κ n`
  have hfoot := foot_eq_cc3' hc hcw hcv
  set κ := ⟪c - u, n⟫ / ‖n‖ ^ 2 with hκ
  have hcq : c = q + κ • n := by
    rw [hq, ← hfoot]; unfold foot; rw [← hn]; abel
  -- the unit normal towards `c`
  set σ : ℝ := if 0 ≤ κ then 1 else -1 with hσ
  have hσ2 : σ ^ 2 = 1 := by rw [hσ]; split_ifs <;> norm_num
  have hσκ : σ * κ = |κ| := by
    rw [hσ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [abs_of_neg h]; ring
  set ν := (σ / ‖n‖) • n with hν
  have hνn : ⟪ν, n⟫ = σ * ‖n‖ := by
    rw [hν, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
  have hνν : ⟪ν, ν⟫ = 1 := by
    rw [hν, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    exact hσ2
  set τ := |κ| * ‖n‖ with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hcν : c = q + τ • ν := by
    rw [hcq, hν, smul_smul, hτ, ← hσκ]
    congr 1
    rw [show σ * κ * ‖n‖ * (σ / ‖n‖) = σ ^ 2 * κ by field_simp, hσ2, one_mul]
  -- the triangle's points are orthogonal to `ν` from `q`
  have hqn : ⟪q - u, n⟫ = 0 := inner_cc3_cross u w v
  have hxν : ∀ x, (x = u ∨ x = w ∨ x = v) → ⟪q - x, ν⟫ = 0 := by
    intro x hx
    have hxn : ⟪x - u, n⟫ = 0 := by
      rcases hx with rfl | rfl | rfl
      · simp
      · rw [hn]; exact inner_cross_left _ _
      · rw [hn]; exact inner_cross_right _ _
    rw [show q - x = (q - u) - (x - u) by abel, hν, inner_smul_right, inner_sub_left, hqn, hxn]
    ring
  have hqx : ∀ x, (x = u ∨ x = w ∨ x = v) → ‖q - x‖ ^ 2 = r ^ 2 := by
    intro x hx
    rw [← dist_eq_norm]
    rcases hx with rfl | rfl | rfl
    · rfl
    · rw [hq, dist_cc3_v hG]
    · rw [hq, dist_cc3_w hG]
  -- points on the Voronoi edge
  have hline : ∀ (s : ℝ) x, (x = u ∨ x = w ∨ x = v) → ‖q + s • ν - x‖ ^ 2 = r ^ 2 + s ^ 2 := by
    intro s x hx
    rw [show q + s • ν - x = (q - x) + s • ν by abel, norm_add_sq_real, inner_smul_right, hxν x hx, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq ν, hνν, hqx x hx]
    ring
  have hlinez : ∀ (s : ℝ) z, ‖q + s • ν - z‖ ^ 2 - ‖q + s • ν - u‖ ^ 2 = (‖q - z‖ ^ 2 - r ^ 2) +
      s * (2 * ⟪ν, u - z⟫) := by
    intro s z
    rw [hline s u (Or.inl rfl), show q + s • ν - z = (q - z) + s • ν by abel, norm_add_sq_real, inner_smul_right,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq ν, hνν,
      show ⟪q - z, ν⟫ = ⟪q - u, ν⟫ + ⟪ν, u - z⟫ by
        rw [show q - z = (q - u) + (u - z) by abel, inner_add_left, real_inner_comm ν (u - z)],
      hxν u (Or.inl rfl)]
    ring
  -- `ξ`
  set tξ := Real.sqrt (2 - r ^ 2) with htξ
  have htξ2 : tξ ^ 2 = 2 - r ^ 2 := Real.sq_sqrt (by linarith)
  have htξ0 : 0 < tξ := Real.sqrt_pos.mpr (by linarith)
  have hτξ : τ < tξ := by
    have h1 : dist c u ^ 2 = r ^ 2 + τ ^ 2 := by
      rw [dist_eq_norm, hcν]; exact hline τ u (Or.inl rfl)
    have h2 : dist c u ^ 2 < 2 := by nlinarith [Real.sqrt_nonneg 2, dist_nonneg (x := c) (y := u)]
    nlinarith
  set ξ := q + tξ • ν with hξ
  have dξ : ∀ x, (x = u ∨ x = w ∨ x = v) → dist ξ x = Real.sqrt 2 := by
    intro x hx
    have h2 : dist ξ x ^ 2 = 2 := by rw [dist_eq_norm, hξ, hline tξ x hx, htξ2]; ring
    rw [← Real.sqrt_sq (dist_nonneg (x := ξ) (y := x)), h2]
  have hσ0 : σ ≠ 0 := by rw [hσ]; split_ifs <;> norm_num
  have hdet : det3 (w - u) (v - u) (ξ - u) ≠ 0 := by
    rw [det3_eq_inner_cross, ← hn, hξ, show q + tξ • ν - u = (q - u) + tξ • ν by abel, inner_add_left, hqn,
      real_inner_smul_left, hνn, zero_add]
    exact mul_ne_zero htξ0.ne' (mul_ne_zero hσ0 hnn.ne')
  -- `q` lies in every wedge over the triangle
  obtain ⟨co1, co2, co3⟩ := cc3_coeffs hG hr2 duw duv dwv
  set β := ‖w - u‖ ^ 2 * (‖v - u‖ ^ 2 - ⟪w - u, v - u⟫) / (2 * gram (w - u) (v - u)) with hβ
  have hG0 : 0 < gram (w - u) (v - u) := lt_of_le_of_ne (gram_nonneg' _ _) (Ne.symm hG)
  have hβ0 : 0 ≤ β := by rw [hβ]; exact div_nonneg (mul_nonneg (by positivity) co2.le) (by positivity)
  have hqW : ∀ p, q ∈ wedge u w v p := fun p => plane_mem_wedge hβ0 (by rw [hq, add_assoc, ← cc3_sub]; abel)
  by_cases hA : ∀ z ∈ V, Real.sqrt 2 ≤ dist z ξ
  · left
    refine ⟨ξ, ⟨hu, hw, hv, dξ u (Or.inl rfl), dξ w (Or.inr (Or.inl rfl)), dξ v (Or.inr (Or.inr rfl)), hdet,
      hA⟩, ?_⟩
    have h1 : 0 ≤ 1 - τ / tξ := by rw [sub_nonneg, div_le_one htξ0]; exact hτξ.le
    have h2 : 0 ≤ τ / tξ := by positivity
    set μ := τ / tξ with hμdef
    have hμ : μ * tξ = τ := by rw [hμdef]; field_simp
    have e : c = (1 - μ) • q + μ • ξ := by
      rw [hcν, hξ, ← hμ]; module
    rw [e]
    exact wedge_convex u w v ξ (hqW ξ) (q_mem_wedge u w v ξ) h1 h2 (by ring)
  · right
    push Not at hA
    obtain ⟨z0, hz0V, hz0⟩ := hA
    have hfin := finite_inter_closedBall hV u 4
    set S := hfin.toFinset.filter (fun z => z ≠ u ∧ z ≠ w ∧ z ≠ v) with hS
    have memS : ∀ z, z ∈ S ↔ (z ∈ V ∧ dist z u ≤ 4) ∧ z ≠ u ∧ z ≠ w ∧ z ≠ v := by
      intro z
      rw [hS, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_closedBall]
    set A : R3 → ℝ := fun z => ‖q - z‖ ^ 2 - r ^ 2 with hAdef
    set B : R3 → ℝ := fun z => tξ * (2 * ⟪ν, u - z⟫) with hBdef
    have hAp : ∀ z ∈ S, 0 < A z := by
      intro z hz
      obtain ⟨⟨hzV, -⟩, zu, zw, zv⟩ := (memS z).mp hz
      have := sqrt2_tri hG hr2 duw duv dwv (hV z hzV u hu zu) (hV z hzV w hw zw) (hV z hzV v hv zv)
      simp only [hAdef]
      rw [← dist_eq_norm, dist_comm]
      nlinarith [dist_nonneg (x := z) (y := q)]
    have h22 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hz0S : z0 ∈ S := by
      rw [memS]
      refine ⟨⟨hz0V, ?_⟩, ?_, ?_, ?_⟩
      · have := dist_triangle z0 ξ u
        rw [dξ u (Or.inl rfl)] at this
        linarith
      · rintro rfl; rw [dist_comm, dξ z0 (Or.inl rfl)] at hz0; exact lt_irrefl _ hz0
      · rintro rfl; rw [dist_comm, dξ z0 (Or.inr (Or.inl rfl))] at hz0; exact lt_irrefl _ hz0
      · rintro rfl; rw [dist_comm, dξ z0 (Or.inr (Or.inr rfl))] at hz0; exact lt_irrefl _ hz0
    have hz01 : A z0 + B z0 < 0 := by
      have e := hlinez tξ z0
      have e2 : ‖q + tξ • ν - u‖ ^ 2 = 2 := by rw [hline tξ u (Or.inl rfl), htξ2]; ring
      have e3 : ‖q + tξ • ν - z0‖ ^ 2 < 2 := by
        rw [← hξ, ← dist_eq_norm, dist_comm]
        have h0 := dist_nonneg (x := z0) (y := ξ)
        have := pow_lt_pow_left₀ hz0 h0 (by norm_num : (2 : ℕ) ≠ 0)
        rwa [hs2] at this
      show ‖q - z0‖ ^ 2 - r ^ 2 + tξ * (2 * ⟪ν, u - z0⟫) < 0
      linarith only [e, e2, e3]
    obtain ⟨t, ht0, ht1, z, hzS, hroot, hall⟩ := first_hit A B hAp hz0S hz01
    obtain ⟨⟨hzV, -⟩, zu, zw, zv⟩ := (memS z).mp hzS
    set p := q + (t * tξ) • ν with hp
    have hpz : ∀ z', ‖p - z'‖ ^ 2 - ‖p - u‖ ^ 2 = A z' + t * B z' := by
      intro z'; rw [hp, hlinez]; simp only [hAdef, hBdef]; ring
    have hpu : ‖p - u‖ ^ 2 = r ^ 2 + (t * tξ) ^ 2 := hline _ u (Or.inl rfl)
    have hpu2 : ‖p - u‖ ^ 2 < 2 := by
      rw [hpu]
      have h1 : t * tξ < tξ := mul_lt_of_lt_one_left htξ0 ht1
      have : (t * tξ) ^ 2 < tξ ^ 2 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      linarith only [this, htξ2]
    have hBz : B z < 0 := by
      have hAz := hAp z hzS
      by_contra hc'
      push Not at hc'
      have := mul_nonneg ht0.le hc'
      linarith only [this, hroot, hAz]
    have hzn : det3 (w - u) (v - u) (z - u) ≠ 0 := by
      intro h0
      have h1 : ⟪z - u, n⟫ = 0 := by rw [hn, ← det3_eq_inner_cross]; exact h0
      have h2 : ⟪ν, u - z⟫ = 0 := by
        have : ⟪ν, u - z⟫ = -((σ / ‖n‖) * ⟪z - u, n⟫) := by
          rw [hν, real_inner_smul_left, show u - z = -(z - u) by abel, inner_neg_right,
            real_inner_comm (z - u) n]
          ring
        rw [this, h1, mul_zero, neg_zero]
      have : B z = 0 := by simp only [hBdef]; rw [h2]; ring
      linarith
    -- the circumcentre of the new tetrahedron is `p`
    have dpw : dist p w = dist p u := by
      apply dist_eq_of_sq_eq'; rw [dist_eq_norm, dist_eq_norm, hp, hline _ w (Or.inr (Or.inl rfl)),
        hline _ u (Or.inl rfl)]
    have dpv : dist p v = dist p u := by
      apply dist_eq_of_sq_eq'; rw [dist_eq_norm, dist_eq_norm, hp, hline _ v (Or.inr (Or.inr rfl)),
        hline _ u (Or.inl rfl)]
    have dpz : dist p z = dist p u := by
      apply dist_eq_of_sq_eq'
      rw [dist_eq_norm, dist_eq_norm]
      have := hpz z
      linarith only [this, hroot]
    have hpc : cc4 u w v z = p := (cc4_unique hzn dpw dpv dpz).symm
    have hpu' : ‖p - u‖ < Real.sqrt 2 := by
      have h3 : ‖p - u‖ ^ 2 < Real.sqrt 2 ^ 2 := by rw [hs2]; exact hpu2
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) h3
    have hr4 : r4 u w v z < Real.sqrt 2 := by
      show dist (cc4 u w v z) u < Real.sqrt 2
      rw [hpc, dist_eq_norm]
      exact hpu'
    have hS4 : IsSmall4 V u w v z := ⟨hu, hw, hv, hzV, hzn, hr4⟩
    refine ⟨z, hS4, ?_⟩
    -- `c` lies between `q` and `p`
    have hcz : 0 ≤ A z + (τ / tξ) * B z := by
      have h1 := hcV z hzV
      have h2 : dist c u ^ 2 ≤ dist c z ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
      rw [dist_eq_norm, dist_eq_norm, hcν] at h2
      have := hlinez τ z
      show 0 ≤ ‖q - z‖ ^ 2 - r ^ 2 + τ / tξ * (tξ * (2 * ⟪ν, u - z⟫))
      rw [show τ / tξ * (tξ * (2 * ⟪ν, u - z⟫)) = τ * (2 * ⟪ν, u - z⟫) by
        rw [← mul_assoc, div_mul_cancel₀ τ htξ0.ne']]
      linarith only [this, h2]
    have hτt : τ / tξ ≤ t := by
      by_contra hc'
      push Not at hc'
      have := mul_lt_mul_of_neg_right hc' hBz
      linarith only [this, hcz, hroot]
    have hτt' : τ ≤ t * tξ := by rwa [div_le_iff₀ htξ0] at hτt
    have hpT : p ∈ wedge u w v z := by
      have := cc4_mem_tetra hzn hr4 duw duv (hV u hu z hzV (Ne.symm zu)) dwv (hV w hw z hzV (Ne.symm zw))
        (hV v hv z hzV (Ne.symm zv))
      rw [hpc] at this
      exact tetra_sub_wedge u w v z this
    have htt : 0 < t * tξ := mul_pos ht0 htξ0
    have h1 : 0 ≤ 1 - τ / (t * tξ) := by rw [sub_nonneg, div_le_one htt]; exact hτt'
    have h2 : 0 ≤ τ / (t * tξ) := by positivity
    set μ := τ / (t * tξ) with hμdef
    have hμ : μ * (t * tξ) = τ := by rw [hμdef]; field_simp
    have e : c = (1 - μ) • q + μ • p := by
      rw [hcν, hp, ← hμ]; module
    rw [e]
    exact wedge_convex u w v z (hqW z) hpT h1 h2 (by ring)

end Kepler.Marchal
