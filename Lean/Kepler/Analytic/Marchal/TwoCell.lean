import Kepler.Analytic.Marchal.Leaf2

/-!
# The 2-cells lie in the Voronoi cells of their ends

`disk_sub_voronoi`: a point `y` of the bisector disk of a short edge `u w` (`|y - u| = |y - w| ≤ √2`) outside the
wedges of the 3- and 4-cells with edge `u w` lies in `Ω(u)`. Proof: otherwise walk from the midpoint `m` (which is
in `Ω(u)`) towards `y`; the first point `c` where the segment leaves `Ω(u)` is equidistant from `u, w` and a third
point `v ∈ V`, at distance `< √2`, so by `leaf_wedge` it lies in the wedge of a 3- or 4-cell over `u w v`, and so does
`y` (homothety from `m`).

`dcone_half_sub_voronoi`: the same for the half of the double cone on the side of `u`.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

theorem mid_eq (u w : R3) : mid u w = u + (1 / 2 : ℝ) • (w - u) := by
  rw [mid]; module

set_option maxHeartbeats 1000000 in
/-- **The allowed part of the bisector disk of a short edge lies in `Ω(u)`.** -/
theorem disk_sub_voronoi {V : Set R3} (hV : IsPacking V) {u w y : R3} (hu : u ∈ V) (hw : w ∈ V) (huw : u ≠ w)
    (hd : dist u w < Real.sqrt 8) (hyw : dist y w = dist y u) (hyu : dist y u ≤ Real.sqrt 2)
    (hyF : y ∉ Forb V u w) : y ∈ voronoi V u := by
  classical
  by_contra hyV
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h22 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  set m := mid u w with hm
  have hmV : m ∈ voronoi V u := mid_mem_voronoi hV hu hw hd
  have hmu' : m - u = (1 / 2 : ℝ) • (w - u) := by rw [hm, mid_eq]; abel
  -- a point of `V` closer to `y` than `u`
  obtain ⟨z0, hz0V, hz0⟩ : ∃ z ∈ V, dist y z < dist y u := by
    by_contra hc
    push Not at hc
    exact hyV hc
  have hfin := finite_inter_closedBall hV u 4
  set S := hfin.toFinset.filter (fun z => z ≠ u ∧ z ≠ w) with hS
  have memS : ∀ z, z ∈ S ↔ (z ∈ V ∧ dist z u ≤ 4) ∧ z ≠ u ∧ z ≠ w := by
    intro z
    rw [hS, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_closedBall]
  set A : R3 → ℝ := fun z => ‖m - z‖ ^ 2 - ‖m - u‖ ^ 2 with hA
  set B : R3 → ℝ := fun z => 2 * ⟪y - m, u - z⟫ with hB
  have hseg : ∀ (t : ℝ) z, ‖m + t • (y - m) - z‖ ^ 2 - ‖m + t • (y - m) - u‖ ^ 2 = A z + t * B z := by
    intro t z
    rw [show m + t • (y - m) - z = (m - z) + t • (y - m) by abel,
      show m + t • (y - m) - u = (m - u) + t • (y - m) by abel, norm_add_sq_real, norm_add_sq_real,
      inner_smul_right, inner_smul_right]
    simp only [hA, hB]
    have hi : ⟪m - z, y - m⟫ = ⟪m - u, y - m⟫ + ⟪y - m, u - z⟫ := by
      rw [real_inner_comm (u - z) (y - m), ← inner_add_left]; congr 1; abel
    rw [hi]
    ring
  have hmu : ‖m - u‖ = dist u w / 2 := by
    rw [hmu', norm_smul, dist_comm, dist_eq_norm]
    norm_num
    ring
  have hAp : ∀ z ∈ S, 0 < A z := by
    intro z hz
    obtain ⟨⟨hzV, -⟩, zu, zw⟩ := (memS z).mp hz
    have := sqrt2_edge (u := u) (w := w) (z := z) (by rw [← hs8]; exact hd) (hV z hzV u hu zu)
      (hV z hzV w hw zw)
    show 0 < ‖m - z‖ ^ 2 - ‖m - u‖ ^ 2
    rw [hmu, ← dist_eq_norm, dist_comm, hm, mid]
    have h0 : 0 ≤ dist u w / 2 := by positivity
    nlinarith [pow_lt_pow_left₀ this h0 (by norm_num : (2 : ℕ) ≠ 0)]
  have hz0S : z0 ∈ S := by
    rw [memS]
    refine ⟨⟨hz0V, ?_⟩, ?_, ?_⟩
    · have := dist_triangle z0 y u
      rw [dist_comm z0 y] at this
      have : dist y u ≤ Real.sqrt 2 := hyu
      linarith
    · rintro rfl; exact lt_irrefl _ hz0
    · rintro rfl; rw [hyw] at hz0; exact lt_irrefl _ hz0
  have hz01 : A z0 + B z0 < 0 := by
    have e := hseg 1 z0
    simp only [one_smul, show m + (y - m) = y by abel, one_mul] at e
    have : ‖y - z0‖ ^ 2 < ‖y - u‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact pow_lt_pow_left₀ hz0 dist_nonneg (by norm_num)
    linarith only [e, this]
  obtain ⟨t, ht0, ht1, v, hvS, hroot, hall⟩ := first_hit A B hAp hz0S hz01
  obtain ⟨⟨hvV, -⟩, vu, vw⟩ := (memS v).mp hvS
  set c := m + t • (y - m) with hc
  -- `c` is in the bisector plane
  have hbis : ∀ x : R3, (dist x w = dist x u ↔ ⟪x - u, w - u⟫ = ‖w - u‖ ^ 2 / 2) := by
    intro x
    exact ⟨inner_of_dist_eq, dist_eq_of_inner⟩
  have hmb : ⟪m - u, w - u⟫ = ‖w - u‖ ^ 2 / 2 := by
    rw [hmu', real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hyb := (hbis y).mp hyw
  have hcw : dist c w = dist c u := by
    rw [hbis, hc, show m + t • (y - m) - u = (m - u) + t • ((y - u) - (m - u)) by abel, inner_add_left,
      real_inner_smul_left, inner_sub_left (y - u) (m - u) (w - u), hmb, hyb]
    ring
  have hcv : dist c v = dist c u := by
    apply dist_eq_of_sq_eq'
    rw [dist_eq_norm, dist_eq_norm]
    have := hseg t v
    linarith only [this, hroot]
  -- `|c - u| < √2`
  have hym : y ≠ m := by
    rintro rfl
    exact hyV hmV
  have horth : ⟪y - m, m - u⟫ = 0 := by
    rw [show y - m = (y - u) - (m - u) by abel, inner_sub_left, hmu', real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, hyb, real_inner_self_eq_norm_sq]
    ring
  have hcu2 : ‖c - u‖ ^ 2 = ‖m - u‖ ^ 2 + t ^ 2 * ‖y - m‖ ^ 2 := by
    rw [hc, show m + t • (y - m) - u = (m - u) + t • (y - m) by abel, norm_add_sq_real, inner_smul_right,
      real_inner_comm, horth, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hyu2 : ‖y - u‖ ^ 2 = ‖m - u‖ ^ 2 + ‖y - m‖ ^ 2 := by
    rw [show y - u = (m - u) + (y - m) by abel, norm_add_sq_real, real_inner_comm, horth]
    ring
  have hcu : dist c u < Real.sqrt 2 := by
    have h1 : 0 < ‖y - m‖ ^ 2 := by
      have : y - m ≠ 0 := sub_ne_zero.mpr hym
      positivity
    have h2 : t ^ 2 < 1 := by nlinarith
    have h3 : ‖y - u‖ ^ 2 ≤ 2 := by
      rw [← dist_eq_norm, ← hs2]
      exact pow_le_pow_left₀ dist_nonneg hyu 2
    have h4 : ‖c - u‖ ^ 2 < Real.sqrt 2 ^ 2 := by
      rw [hs2]
      have : t ^ 2 * ‖y - m‖ ^ 2 < ‖y - m‖ ^ 2 := by nlinarith
      linarith only [hcu2, hyu2, h3, this]
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) h4
  have hcV : c ∈ voronoi V u := by
    intro z hz
    by_cases zu : z = u
    · rw [zu]
    by_cases zw : z = w
    · rw [zw, hcw]
    by_cases hz4 : dist z u ≤ 4
    · have hzS : z ∈ S := (memS z).mpr ⟨⟨hz, hz4⟩, zu, zw⟩
      have := hall z hzS
      have e := hseg t z
      have h2 : ‖c - u‖ ^ 2 ≤ ‖c - z‖ ^ 2 := by linarith only [this, e]
      rw [dist_eq_norm, dist_eq_norm]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h2
    · push Not at hz4
      exact (far_ok hcu hz4).le
  -- the leaf
  have key := leaf_wedge hV hu hw hvV huw (Ne.symm vu) (Ne.symm vw) hcV hcw hcv hcu
  apply hyF
  have hy : y = u + (1 / 2 : ℝ) • (w - u) + t⁻¹ • (c - (u + (1 / 2 : ℝ) • (w - u))) := by
    rw [hc, ← mid_eq, ← hm, show m + t • (y - m) - m = t • (y - m) by abel, smul_smul,
      inv_mul_cancel₀ ht0.ne', one_smul]
    abel
  rcases key with ⟨ξ, hξ, hcW⟩ | ⟨z, hz, hcW⟩
  · exact ⟨v, ξ, Or.inl hξ, by rw [hy]; exact wedge_homothety _ _ (inv_pos.mpr ht0) hcW⟩
  · exact ⟨v, z, Or.inr hz, by rw [hy]; exact wedge_homothety _ _ (inv_pos.mpr ht0) hcW⟩

end Kepler.Marchal
