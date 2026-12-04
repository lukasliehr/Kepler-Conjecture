import Kepler.Analytic.Marchal.ClArc

/-!
# Every leaf has a cell on each side

For a leaf `w` of the edge `u₀ u₁` (circumradius `R < √2`), the circumcentre `c₀` of the triangle `u₀ u₁ w` is closer
to `u₀, u₁, w` than to the other points of `V`, by a margin `δ > 0` (`sep_cc3`, from Lemma `sqrt2`). A point
`c = c₀ + η m` (`m` the unit normal of the triangle on the side `s`, `η` small) is equidistant from `u₀, u₁, w`, at
distance `< √2`, and lies in the Voronoi cell of `u₀`; so by `leaf_wedge` it lies in the wedge of a 3-cell
`tetra u₀ u₁ w ξ` or of a 4-cell `tetra u₀ u₁ w z`, which therefore lies on the side `s` of the triangle
(`side_cell`). In a frame along the edge: `side_plus` (the arc `[t, t + d]`) and `side_minus` (the arc `[t - d, t]`).
-/

namespace Kepler.Marchal

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

variable {V : Set R3}

theorem leafPt_ne {u0 u1 w : R3} (hw : IsLeafPt V u0 u1 w) : u0 ≠ u1 ∧ u0 ≠ w ∧ u1 ≠ w := by
  have hG : gram (u1 - u0) (w - u0) ≠ 0 := (gram_ne_zero_iff _ _).mpr hw.2.1
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; apply hG; simp [gram]
  · rintro rfl; apply hG; simp [gram]
  · rintro rfl; apply hG; simp only [gram, real_inner_self_eq_norm_sq]; ring

/-- **The circumcentre of a leaf triangle is closer to its vertices than to the other points of `V`, uniformly.** -/
theorem sep_cc3 (hV : IsPacking V) {u0 u1 w : R3} (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hw : IsLeafPt V u0 u1 w) :
    ∃ δ > 0, ∀ z ∈ V, z ≠ u0 → z ≠ u1 → z ≠ w → r3 u0 u1 w + δ ≤ dist z (cc3 u0 u1 w) := by
  classical
  obtain ⟨h01, h0w, h1w⟩ := leafPt_ne hw
  set cc := cc3 u0 u1 w with hcc
  set R := r3 u0 u1 w with hR
  have hG : gram (u1 - u0) (w - u0) ≠ 0 := (gram_ne_zero_iff _ _).mpr hw.2.1
  have hR2 : R < 2 := lt_trans hw.2.2 (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)
  have hfin := finite_inter_closedBall hV cc 2
  set K := hfin.toFinset.filter (fun z => z ≠ u0 ∧ z ≠ u1 ∧ z ≠ w) with hK
  set T : Finset ℝ := insert (2 - R) (K.image fun z => dist z cc - R) with hT
  have hTne : T.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  have hsep : ∀ z ∈ V, z ≠ u0 → z ≠ u1 → z ≠ w → R < dist z cc := by
    intro z hz h0 h1 h2
    have d := fun {x y : R3} (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) => two_le_dist hV hx hy hxy
    exact sqrt2_tri hG hw.2.2 (d hu0 hu1 h01) (d hu0 hw.1 h0w) (d hu1 hw.1 h1w) (d hz hu0 h0) (d hz hu1 h1)
      (d hz hw.1 h2)
  refine ⟨T.min' hTne, ?_, ?_⟩
  · show 0 < T.min' hTne
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · linarith
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hz
      linarith [hsep z hz.1.1 hz.2.1 hz.2.2.1 hz.2.2.2]
  · intro z hz h0 h1 h2
    by_cases hzb : dist z cc ≤ 2
    · have hzK : z ∈ K := by
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨⟨hz, by rw [mem_closedBall]; exact hzb⟩, h0, h1, h2⟩
      have := Finset.min'_le T (dist z cc - R) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hzK))
      linarith
    · push Not at hzb
      have := Finset.min'_le T (2 - R) (Finset.mem_insert_self _ _)
      linarith

/-- **A leaf has a cell on each side of its triangle.** -/
theorem side_cell (hV : IsPacking V) {u0 u1 w : R3} (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hw : IsLeafPt V u0 u1 w)
    {s : ℝ} (hs : s ≠ 0) :
    ∃ p, (IsApex V u0 u1 w p ∨ IsSmall4 V u0 u1 w p) ∧ 0 < s * det3 (u1 - u0) (w - u0) (p - u0) := by
  obtain ⟨h01, h0w, h1w⟩ := leafPt_ne hw
  set n := cross (u1 - u0) (w - u0) with hn
  have hn0 : n ≠ 0 := hw.2.1
  have hnn : 0 < ‖n‖ := norm_pos_iff.mpr hn0
  have hG : gram (u1 - u0) (w - u0) ≠ 0 := (gram_ne_zero_iff _ _).mpr hn0
  obtain ⟨δ, hδ, hsep⟩ := sep_cc3 hV hu0 hu1 hw
  set cc := cc3 u0 u1 w with hcc
  set R := r3 u0 u1 w with hR
  have hR2 : R < Real.sqrt 2 := hw.2.2
  have hR0 : 0 ≤ R := dist_nonneg
  set η := min (δ / 2) ((Real.sqrt 2 - R) / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hη1 : η ≤ δ / 2 := min_le_left _ _
  have hη2 : η ≤ (Real.sqrt 2 - R) / 2 := min_le_right _ _
  have hsa : 0 < |s| := abs_pos.mpr hs
  set κ := s / (|s| * ‖n‖) with hκ
  set m := κ • n with hm
  have hmn : ‖m‖ = 1 := by
    rw [hm, norm_smul, Real.norm_eq_abs, hκ, abs_div, abs_mul, abs_abs, abs_norm]
    field_simp
  set c := cc + η • m with hc
  -- the triangle is orthogonal to `m` at `cc`
  have hin : ∀ x, (x = u0 ∨ x = u1 ∨ x = w) → ⟪cc - x, n⟫ = 0 := by
    intro x hx
    have h0 : ⟪cc - u0, n⟫ = 0 := inner_cc3_cross u0 u1 w
    have hx0 : ⟪x - u0, n⟫ = 0 := by
      rcases hx with rfl | rfl | rfl
      · simp
      · exact inner_cross_left _ _
      · exact inner_cross_right _ _
    rw [show cc - x = (cc - u0) - (x - u0) by abel, inner_sub_left, h0, hx0, sub_zero]
  have hdist : ∀ x, (x = u0 ∨ x = u1 ∨ x = w) → dist c x = Real.sqrt (R ^ 2 + η ^ 2) := by
    intro x hx
    have hR' : ‖cc - x‖ = R := by
      rw [← dist_eq_norm]
      rcases hx with rfl | rfl | rfl
      · rfl
      · exact dist_cc3_v hG
      · exact dist_cc3_w hG
    have e : dist c x ^ 2 = R ^ 2 + η ^ 2 := by
      rw [dist_eq_norm, hc, show cc + η • m - x = (cc - x) + η • m by abel, norm_add_sq_real, hR',
        real_inner_smul_right, hm, real_inner_smul_right, hin x hx, norm_smul, hmn, Real.norm_of_nonneg hη0.le]
      ring
    rw [← e, Real.sqrt_sq dist_nonneg]
  have hroot : Real.sqrt (R ^ 2 + η ^ 2) ≤ R + η := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hcu0 := hdist u0 (Or.inl rfl)
  have hcV : c ∈ voronoi V u0 := by
    intro z hz
    by_cases hzt : z = u0 ∨ z = u1 ∨ z = w
    · rw [hcu0, hdist z hzt]
    · push Not at hzt
      have h1 := hsep z hz hzt.1 hzt.2.1 hzt.2.2
      have h2 : dist c cc = η := by
        rw [dist_eq_norm, hc, add_sub_cancel_left, norm_smul, hmn, Real.norm_of_nonneg hη0.le, mul_one]
      have h3 := dist_triangle z c cc
      rw [hcu0, dist_comm c z]
      linarith
  have hcr : dist c u0 < Real.sqrt 2 := by
    rw [hcu0]
    calc Real.sqrt (R ^ 2 + η ^ 2) ≤ R + η := hroot
      _ < Real.sqrt 2 := by linarith
  have hcw : dist c u1 = dist c u0 := by rw [hcu0, hdist u1 (Or.inr (Or.inl rfl))]
  have hcv : dist c w = dist c u0 := by rw [hcu0, hdist w (Or.inr (Or.inr rfl))]
  -- the side of `c`
  have hdc : det3 (u1 - u0) (w - u0) (c - u0) = η * (s * ‖n‖ / |s|) := by
    rw [det3_eq_inner_cross, ← hn, show c - u0 = (cc - u0) + η • m by rw [hc]; abel, inner_add_left,
      hin u0 (Or.inl rfl), zero_add, real_inner_smul_left, hm, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hκ]
    field_simp
  have key : ∀ D : ℝ, D ≠ 0 → 0 ≤ D * det3 (u1 - u0) (w - u0) (c - u0) → 0 < s * D := by
    intro D hD h
    rw [hdc, show D * (η * (s * ‖n‖ / |s|)) = (s * D) * (η * ‖n‖ / |s|) by ring] at h
    have h' := nonneg_of_mul_nonneg_left h (by positivity)
    exact lt_of_le_of_ne h' (Ne.symm (mul_ne_zero hs hD))
  rcases leaf_wedge hV hu0 hu1 hw.1 h01 h0w h1w hcV hcw hcv hcr with ⟨ξ, hξ, hcW⟩ | ⟨z, hz, hcW⟩
  · exact ⟨ξ, Or.inl hξ, key _ hξ.2.2.2.2.2.2.1 hcW.2⟩
  · exact ⟨z, Or.inr hz, key _ hz.2.2.2.2.1 hcW.2⟩

section

variable {u0 u1 : R3} {F : Frame} {L : ℝ}

/-- **The cell on the positive side of a leaf**: the arc `[t, t + d]`. -/
theorem side_plus (hV : IsPacking V) (hL : 0 < L) (hwu : u1 - u0 = L • F.e) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    {w : R3} (hw : IsLeafPt V u0 u1 w) {r z t : ℝ} (hr : 0 < r) (hwt : w - u0 = r • F.nu t + z • F.e) :
    ∃ p d, (IsApex V u0 u1 w p ∨ IsSmall4 V u0 u1 w p) ∧ Arc V u0 u1 F w p t d := by
  obtain ⟨p, hc, hpos⟩ := side_cell hV hu0 hu1 hw (Frame.sg_ne F)
  rcases arc_of_tet hL hwu hr hwt hc with ⟨-, d, hA⟩ | ⟨hneg, -⟩
  · exact ⟨p, d, hc, hA⟩
  · linarith

/-- **The cell on the negative side of a leaf**: the arc `[t - d, t]`. -/
theorem side_minus (hV : IsPacking V) (hL : 0 < L) (hwu : u1 - u0 = L • F.e) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    {w : R3} (hw : IsLeafPt V u0 u1 w) {r z t : ℝ} (hr : 0 < r) (hwt : w - u0 = r • F.nu t + z • F.e) :
    ∃ p d, (IsApex V u0 u1 w p ∨ IsSmall4 V u0 u1 w p) ∧ Arc V u0 u1 F p w (t - d) d := by
  obtain ⟨p, hc, hpos⟩ := side_cell hV hu0 hu1 hw (neg_ne_zero.mpr (Frame.sg_ne F))
  rcases arc_of_tet hL hwu hr hwt hc with ⟨hpos', -⟩ | ⟨-, d, hA⟩
  · have := neg_mul F.sg (det3 (u1 - u0) (w - u0) (p - u0))
    linarith
  · exact ⟨p, d, hc, hA⟩

end

end Kepler.Marchal
