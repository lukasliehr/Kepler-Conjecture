import Kepler.Analytic.Marchal.Sym

/-!
# Containments in Voronoi cells and facet cones

* `C1_sub_voronoi`: the 1-cell of `u` lies in `Ω(u)`.
* `dcone_half_sub_facetCone`: the part of the 2-cell of `u w` closer to `u` lies in the facet cone `facetCone V u w`;
  `C2_sub_voronoi`: the 2-cell lies in `Ω(u) ∪ Ω(w)`.
* `facetCone_inter_null`: the facet cones of two different neighbours meet in a plane.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

theorem sqrt8_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem inner_le_of_voronoi {V : Set R3} {u w y : R3} (hy : y ∈ voronoi V u) (hw : w ∈ V) :
    ⟪y - u, w - u⟫ ≤ ‖w - u‖ ^ 2 / 2 := by
  have h := hy w hw
  have h2 : dist y u ^ 2 ≤ dist y w ^ 2 := pow_le_pow_left₀ dist_nonneg h 2
  rw [dist_eq_norm, dist_eq_norm, show y - w = (y - u) - (w - u) by abel, norm_sub_sq_real (y - u) (w - u)] at h2
  linarith

/-- **The 1-cell of `u` lies in `Ω(u)`.** -/
theorem C1_sub_voronoi {V : Set R3} {u : R3} (hu : u ∈ V) : C1 V u ⊆ voronoi V u := by
  rintro x (⟨hK, hx⟩ | hx)
  · intro z hz
    by_cases zu : z = u
    · rw [zu]
    have hs8 := sqrt8_eq
    by_cases hd : dist u z < Real.sqrt 8
    · have hnot := hK.1 z hz zu hd
      simp only [rcone, Set.mem_setOf_eq, not_le] at hnot
      -- `|x - z|² - |x - u|² = |z - u|² - 2 ⟨x - u, z - u⟩ > 0`
      have hzu : ‖z - u‖ = dist u z := by rw [dist_comm, dist_eq_norm]
      have h1 : ⟪x - u, z - u⟫ < dist u z / Real.sqrt 8 * (‖x - u‖ * dist u z) := by rwa [hzu] at hnot
      have h2 : dist u z / Real.sqrt 8 * (‖x - u‖ * dist u z) ≤ dist u z ^ 2 / 2 := by
        rw [hs8]
        have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have : ‖x - u‖ * dist u z ^ 2 * 2 ≤ Real.sqrt 2 * dist u z ^ 2 * 2 := by
          have := dist_nonneg (x := u) (y := z)
          nlinarith [sq_nonneg (dist u z)]
        nlinarith [sq_nonneg (dist u z)]
      have h3 : dist x u ^ 2 < dist x z ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, show x - z = (x - u) - (z - u) by abel,
          norm_sub_sq_real (x - u) (z - u), hzu]
        linarith
      exact (pow_lt_pow_iff_left₀ dist_nonneg dist_nonneg (by norm_num)).mp h3 |>.le
    · push Not at hd
      have h1 : dist x u ≤ Real.sqrt 2 := by rw [dist_eq_norm]; exact hx
      have := dist_triangle u x z
      rw [dist_comm u x] at this
      have : Real.sqrt 8 ≤ dist x u + dist x z := by linarith
      rw [hs8] at this
      linarith
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact self_mem_voronoi V u hu

/-- **The half of the 2-cell on the side of `u` lies in the facet cone of `u w`.** -/
theorem dcone_half_sub_facetCone {V : Set R3} (hV : IsPacking V) {u w x : R3} (hu : u ∈ V) (hw : w ∈ V)
    (huw : u ≠ w) (hd : dist u w < Real.sqrt 8) (hx : x ∈ dcone u w) (hxu : dist x u ≤ dist x w)
    (hxF : x ∉ Forb V u w) : x ∈ facetCone V u w := by
  by_cases hxu0 : x = u
  · refine ⟨mid u w, mid_mem_voronoi hV hu hw hd, dist_mid_left u w, 0, le_rfl, by norm_num, ?_⟩
    rw [hxu0, zero_smul, add_zero]
  have hE : 0 < ‖w - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huw.symm)
  have hX : 0 < ‖x - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxu0)
  have hs8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hduw : dist u w = ‖w - u‖ := by rw [dist_comm, dist_eq_norm]
  have hcone := hx.1
  simp only [rcone, Set.mem_setOf_eq] at hcone
  set g := ⟪x - u, w - u⟫ with hg
  have ha : 0 < dist u w / Real.sqrt 8 := by rw [hduw]; positivity
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) hcone
  set s := ‖w - u‖ ^ 2 / (2 * g) with hs
  have hs0 : 0 < s := by positivity
  set y := u + s • (x - u) with hy
  have hyb : ⟪y - u, w - u⟫ = ‖w - u‖ ^ 2 / 2 := by
    rw [hy, add_sub_cancel_left, real_inner_smul_left, ← hg, hs]; field_simp
  have hyw : dist y w = dist y u := dist_eq_of_inner hyb
  have hyu : dist y u ≤ Real.sqrt 2 := by
    rw [hy, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le, hs]
    rw [hduw] at hcone
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h2 : Real.sqrt 2 * Real.sqrt 8 = 4 := by
      rw [← Real.sqrt_mul (by norm_num)]; rw [show (2 : ℝ) * 8 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have : ‖w - u‖ * (‖x - u‖ * ‖w - u‖) ≤ Real.sqrt 8 * g := by
      have := mul_le_mul_of_nonneg_left hcone hs8.le
      rw [show Real.sqrt 8 * (‖w - u‖ / Real.sqrt 8 * (‖x - u‖ * ‖w - u‖)) =
        ‖w - u‖ * (‖x - u‖ * ‖w - u‖) by field_simp] at this
      exact this
    calc ‖w - u‖ ^ 2 * ‖x - u‖ = ‖w - u‖ * (‖x - u‖ * ‖w - u‖) := by ring
      _ ≤ Real.sqrt 8 * g := this
      _ = Real.sqrt 2 * (2 * g) := by rw [sqrt8_eq]; ring
  have hyF : y ∉ Forb V u w := by
    rintro ⟨p, q, hpq, hyW⟩
    apply hxF
    refine ⟨p, q, hpq, ?_⟩
    have := wedge_homothety (u := u) (w := w) (p := p) (q := q) 0 s⁻¹ (inv_pos.mpr hs0) hyW
    rw [zero_smul, add_zero, hy, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul,
      add_sub_cancel] at this
    exact this
  have hyV := disk_sub_voronoi hV hu hw huw hd hyw hyu hyF
  refine ⟨y, hyV, hyw.symm, s⁻¹, (inv_pos.mpr hs0).le, ?_, ?_⟩
  · -- `s ≥ 1` since `x` is closer to `u`
    have hle : g ≤ ‖w - u‖ ^ 2 / 2 := by
      have h2 : dist x u ^ 2 ≤ dist x w ^ 2 := pow_le_pow_left₀ dist_nonneg hxu 2
      rw [dist_eq_norm, dist_eq_norm, show x - w = (x - u) - (w - u) by abel,
        norm_sub_sq_real (x - u) (w - u)] at h2
      rw [hg]; linarith
    rw [inv_le_one₀ hs0, hs, le_div_iff₀ (by positivity)]
    linarith
  · rw [hy, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul, add_sub_cancel]

/-- **The 2-cell lies in `Ω(u) ∪ Ω(w)`**, and its part in `Ω(u)` lies in the facet cone of `u w`. -/
theorem C2_inter_voronoi {V : Set R3} (hV : IsPacking V) {u w : R3} (hu : u ∈ V) (hw : w ∈ V) (huw : u ≠ w)
    (hd : dist u w < Real.sqrt 8) : C2 V u w ∩ voronoi V u ⊆ facetCone V u w := by
  rintro x ⟨hx | hx, hxV⟩
  · exact dcone_half_sub_facetCone hV hu hw huw hd hx.1 (hxV w hw) hx.2
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine ⟨mid x w, mid_mem_voronoi hV hu hw hd, dist_mid_left x w, 0, le_rfl, by norm_num, ?_⟩
      rw [zero_smul, add_zero]
    · exfalso
      have := hxV x hw
      rw [dist_self] at this
      exact huw (dist_le_zero.mp this).symm

theorem C2_sub_voronoi {V : Set R3} (hV : IsPacking V) {u w : R3} (hu : u ∈ V) (hw : w ∈ V) (huw : u ≠ w)
    (hd : dist u w < Real.sqrt 8) : C2 V u w ⊆ voronoi V u ∪ voronoi V w := by
  intro x hx
  rcases le_total (dist x u) (dist x w) with h | h
  · rcases hx with hx | hx
    · left
      exact facetCone_sub hu (dcone_half_sub_facetCone hV hu hw huw hd hx.1 h hx.2)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inl (self_mem_voronoi V x hu)
      · exact Or.inr (self_mem_voronoi V x hw)
  · rw [← C2_swap] at hx
    rcases hx with hx | hx
    · right
      rw [dist_comm] at hd
      exact facetCone_sub hw (dcone_half_sub_facetCone hV hw hu (Ne.symm huw) hd hx.1 h hx.2)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inr (self_mem_voronoi V x hw)
      · exact Or.inl (self_mem_voronoi V x hu)

/-- **The facet cones of two different neighbours meet in a null set.** -/
theorem facetCone_inter_null {V : Set R3} {u w w' : R3} (hu : u ∈ V) (hw : w ∈ V) (hw' : w' ∈ V)
    (huw : u ≠ w) (huw' : u ≠ w') (hww : w ≠ w') : volume (facetCone V u w ∩ facetCone V u w') = 0 := by
  set N := ‖w' - u‖ ^ 2 • (w - u) - ‖w - u‖ ^ 2 • (w' - u) with hN
  have hE : 0 < ‖w - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huw.symm)
  have hE' : 0 < ‖w' - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huw'.symm)
  have hN0 : N ≠ 0 := by
    intro h0
    have e : ‖w' - u‖ ^ 2 • (w - u) = ‖w - u‖ ^ 2 • (w' - u) := sub_eq_zero.mp h0
    have n1 := congrArg norm e
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at n1
    have hnn : ‖w' - u‖ = ‖w - u‖ := by
      have : ‖w' - u‖ * ‖w - u‖ * (‖w' - u‖ - ‖w - u‖) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (by positivity)
      · linarith
    rw [hnn] at e
    have := smul_right_injective R3 (by positivity : ‖w - u‖ ^ 2 ≠ 0) e
    exact hww (sub_left_inj.mp this)
  have hsub : facetCone V u w ∩ facetCone V u w' ⊆ {x : R3 | ⟪x, N⟫ = ⟪u, N⟫} := by
    rintro x ⟨⟨y, hyV, hyd, t, ht0, ht1, rfl⟩, ⟨y', hyV', hyd', t', ht0', ht1', hx'⟩⟩
    simp only [Set.mem_setOf_eq]
    rw [← sub_eq_zero, ← inner_sub_left, add_sub_cancel_left]
    have hb : ⟪y - u, w - u⟫ = ‖w - u‖ ^ 2 / 2 := inner_of_dist_eq hyd.symm
    have hb' : ⟪y' - u, w' - u⟫ = ‖w' - u‖ ^ 2 / 2 := inner_of_dist_eq hyd'.symm
    have hle : ⟪y' - u, w - u⟫ ≤ ‖w - u‖ ^ 2 / 2 := inner_le_of_voronoi hyV' hw
    have hle' : ⟪y - u, w' - u⟫ ≤ ‖w' - u‖ ^ 2 / 2 := inner_le_of_voronoi hyV hw'
    have hxx : t • (y - u) = t' • (y' - u) := by
      have := congrArg (· - u) hx'
      simp only [add_sub_cancel_left] at this
      exact this
    have i1 : t * ⟪y - u, w - u⟫ = t' * ⟪y' - u, w - u⟫ := by
      rw [← real_inner_smul_left, ← real_inner_smul_left, hxx]
    have i2 : t * ⟪y - u, w' - u⟫ = t' * ⟪y' - u, w' - u⟫ := by
      rw [← real_inner_smul_left, ← real_inner_smul_left, hxx]
    rw [hb] at i1
    rw [hb'] at i2
    -- `t = t'`
    have htt : t = t' := by
      have a1 : t * (‖w - u‖ ^ 2 / 2) ≤ t' * (‖w - u‖ ^ 2 / 2) := by
        rw [i1]; exact mul_le_mul_of_nonneg_left hle ht0'
      have a2 : t' * (‖w' - u‖ ^ 2 / 2) ≤ t * (‖w' - u‖ ^ 2 / 2) := by
        rw [← i2]; exact mul_le_mul_of_nonneg_left hle' ht0
      have p1 : 0 < ‖w - u‖ ^ 2 / 2 := by positivity
      have p2 : 0 < ‖w' - u‖ ^ 2 / 2 := by positivity
      exact le_antisymm (le_of_mul_le_mul_right a1 p1) (le_of_mul_le_mul_right a2 p2)
    rw [hN, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_left, hb]
    have : t * ⟪y - u, w' - u⟫ = t * (‖w' - u‖ ^ 2 / 2) := by rw [i2, ← htt]
    rw [this]
    ring
  exact measure_mono_null hsub (volume_plane hN0 _)

end Kepler.Marchal
