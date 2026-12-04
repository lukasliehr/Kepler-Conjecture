import Kepler.Analytic.Annulus.Caps
import Kepler.Analytic.Geom.Polar

/-!
# Lemma `face-size` of the text

**Every face of the plane graph of a contravening packing has at most six vertices** (`face_size`).

Proof as in the text: the sides of a face are at least `g(h_i) + g(h_{i+1})` (Lemma `disks`) and add up to at most
`2π` (Lemma `girard`); `g` is concave, so `g(h) ≥ L(h) g(1) + (1 - L(h)) g(h0)`; and `Σ L(h_i) > k - 3` because
`𝓛(W) > 12` and `W` has at most `15` points. Hence `2π ≥ 6 g(h0) + (k - 3) π/3`, and `g(h0) > π/9`
(`arccos 0.63 > 5π/18`).
-/

namespace Kepler

open Set Classical GGraph
open scoped Real RealInnerProductSpace

theorem gdisk_one : gdisk 1 = π / 6 := by
  unfold gdisk; rw [arccos_half]; ring

/-- `g(h0) > π/9`, i.e. `arccos 0.63 > 5π/18`. -/
theorem gdisk_h0 : π / 9 < gdisk h0 := by
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  set y := π / 18 with hy
  have hy1 : 0.174527 < y := by rw [hy]; linarith
  have hy2 : y < 0.174534 := by rw [hy]; linarith
  have hc : 1 - y ^ 2 / 2 ≤ Real.cos y := Real.one_sub_sq_div_two_le_cos
  have hs : y - y ^ 3 / 6 < Real.sin y := Real.sin_gt_sub_cube (by linarith)
  have h3 : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hcos : (0.63 : ℝ) < Real.cos (5 * π / 18) := by
    have e : 5 * π / 18 = π / 3 - y := by rw [hy]; ring
    rw [e, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hsy : 0 < Real.sin y := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right h3 hsy]
  have := Real.arccos_lt_arccos (x := 0.63) (y := Real.cos (5 * π / 18)) (by norm_num) hcos (Real.cos_le_one _)
  rw [Real.arccos_cos (by positivity) (by linarith)] at this
  unfold gdisk
  rw [show h0 / 2 = 0.63 by norm_num [h0]]
  linarith

/-- `g` is concave on `[1, h0]`. -/
theorem gdisk_concave : ConcaveOn ℝ (Icc 1 h0) gdisk := by
  have hh0 : h0 = 1.26 := rfl
  have hd : ∀ h ∈ Ioo (1 : ℝ) h0, HasDerivAt gdisk (-(1 / √(1 - (h / 2) ^ 2)) * (1 / 2)) h := by
    intro h hh
    have h1 : h / 2 ≠ -1 := by intro e; linarith [hh.1]
    have h2 : h / 2 ≠ 1 := by intro e; linarith [hh.2, hh0]
    have := ((Real.hasDerivAt_arccos h1 h2).comp h ((hasDerivAt_id h).div_const 2)).sub_const (π / 6)
    exact this
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
  · exact ((Real.continuous_arccos.comp (continuous_id.div_const 2)).sub continuous_const).continuousOn
  · rw [interior_Icc]
    exact fun h hh => (hd h hh).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro a ha b hb hab
    rw [(hd a ha).deriv, (hd b hb).deriv]
    have hb2 : 0 < 1 - (b / 2) ^ 2 := by nlinarith [hb.2, hh0, hb.1]
    have hle : 1 - (b / 2) ^ 2 ≤ 1 - (a / 2) ^ 2 := by nlinarith [ha.1]
    have := Real.sqrt_le_sqrt hle
    have hsb := Real.sqrt_pos.mpr hb2
    have : 1 / √(1 - (a / 2) ^ 2) ≤ 1 / √(1 - (b / 2) ^ 2) := one_div_le_one_div_of_le hsb this
    linarith

/-- The chord below `g`. -/
theorem gdisk_chord {h : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ h0) :
    Lfun h * (π / 6) + (1 - Lfun h) * gdisk h0 ≤ gdisk h := by
  have hh0 : h0 = 1.26 := rfl
  have hL : Lfun h = (h0 - h) / (h0 - 1) := Lfun_of_le h2
  have hL0 : 0 ≤ Lfun h := Lfun_nonneg h
  have hL1 : Lfun h ≤ 1 := Lfun_le_one h1
  have := gdisk_concave.2 (x := 1) (y := h0) ⟨le_rfl, by norm_num [hh0]⟩ ⟨by norm_num [hh0], le_rfl⟩ hL0
    (by linarith : 0 ≤ 1 - Lfun h) (by ring)
  simp only [smul_eq_mul, mul_one] at this
  have e : Lfun h + (1 - Lfun h) * h0 = h := by
    have h01 : h0 - 1 ≠ 0 := by norm_num [hh0]
    rw [hL]; field_simp; ring
  rw [e, gdisk_one] at this
  exact this

/-- **Lemma `face-size`.** -/
theorem face_size {W : Finset R3} (hC : Contravening W) {d : R3 × R3} (hd : (pgraph W).E d.1 d.2) :
    (pgraph W).per d ≤ 6 := by
  have hA := hC.adm
  have hW := hC.pack
  have hw := walk_of_dart hA hd
  set x := (pgraph W).vtx d with hx
  set k := (pgraph W).per d with hk
  have h3 := hw.three
  by_contra hk7
  push Not at hk7
  have hmem : ∀ j, x j ∈ W := fun j => hw.mem hA j
  have hdist := (hw.fan hA).1
  -- the vertices of the face
  set F := (Finset.range k).image x with hF
  have hinj : Set.InjOn x (Finset.range k : Set ℕ) := fun i hi j hj h =>
    hdist i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
  have hFcard : F.card = k := by rw [hF, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hFW : F ⊆ W := by
    intro v hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    exact hmem j
  -- `Σ_F L > k - 3`
  have hLF : (k : ℝ) - 3 < ∑ j ∈ Finset.range k, Lfun (‖x j‖ / 2) := by
    have e1 : calLW W = ∑ v ∈ F, Lfun (‖v‖ / 2) + ∑ v ∈ W \ F, Lfun (‖v‖ / 2) := by
      rw [calLW, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hFW]
    have e2 : ∑ v ∈ F, Lfun (‖v‖ / 2) = ∑ j ∈ Finset.range k, Lfun (‖x j‖ / 2) := by
      rw [hF, Finset.sum_image hinj]
    have e3 : ∑ v ∈ W \ F, Lfun (‖v‖ / 2) ≤ ((W \ F).card : ℝ) := by
      calc ∑ v ∈ W \ F, Lfun (‖v‖ / 2) ≤ ∑ _v ∈ W \ F, (1 : ℝ) :=
            Finset.sum_le_sum fun v hv => Lfun_le_one (by linarith [hW.norm_ge v (Finset.mem_sdiff.mp hv).1])
        _ = ((W \ F).card : ℝ) := by simp
    have e4 : ((W \ F).card : ℝ) = W.card - k := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFW, hFcard,
        Nat.cast_sub (hFcard ▸ Finset.card_le_card hFW)]
    have h15 : (W.card : ℝ) ≤ 15 := by exact_mod_cast hC.card15
    have := hC.big
    rw [e1, e2] at this
    linarith
  -- the perimeter
  have hper := (ConvPoly.of_walk hA hw).perimeter_le
  have hside : ∀ j, gdisk (‖x j‖ / 2) + gdisk (‖x (j + 1)‖ / 2) ≤ InnerProductGeometry.angle (x j) (x (j + 1)) := by
    intro j
    have hE := hw.edge j
    exact angle_ge_gdisk (hW.norm_ge _ (hmem j)) (hW.norm_le _ (hmem j)) (hW.norm_ge _ (hmem (j + 1)))
      (hW.norm_le _ (hmem (j + 1))) (hW.sep _ (hmem j) _ (hmem (j + 1)) hE.2.2.1)
  have hshift : ∑ j ∈ Finset.range k, gdisk (‖x (j + 1)‖ / 2) = ∑ j ∈ Finset.range k, gdisk (‖x j‖ / 2) := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk', Finset.sum_range_succ, Finset.sum_range_succ' (fun j => gdisk (‖x j‖ / 2))]
    have : x (k' + 1) = x 0 := by rw [← hk']; exact hw.x_k
    rw [this]
  have hsum : 2 * ∑ j ∈ Finset.range k, gdisk (‖x j‖ / 2) ≤ 2 * π := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.range k) => hside j
    rw [Finset.sum_add_distrib, hshift] at this
    linarith
  -- the chord bound
  have hchord : ∑ j ∈ Finset.range k, (Lfun (‖x j‖ / 2) * (π / 6) + (1 - Lfun (‖x j‖ / 2)) * gdisk h0) ≤
      ∑ j ∈ Finset.range k, gdisk (‖x j‖ / 2) :=
    Finset.sum_le_sum fun j _ => gdisk_chord (by linarith [hW.norm_ge _ (hmem j)]) (by linarith [hW.norm_le _ (hmem j)])
  have e5 : ∑ j ∈ Finset.range k, (Lfun (‖x j‖ / 2) * (π / 6) + (1 - Lfun (‖x j‖ / 2)) * gdisk h0) =
      k * gdisk h0 + (π / 6 - gdisk h0) * ∑ j ∈ Finset.range k, Lfun (‖x j‖ / 2) := by
    have : ∀ j ∈ Finset.range k, Lfun (‖x j‖ / 2) * (π / 6) + (1 - Lfun (‖x j‖ / 2)) * gdisk h0 =
        gdisk h0 + (π / 6 - gdisk h0) * Lfun (‖x j‖ / 2) := fun j _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.mul_sum]
  have hg0 := gdisk_h0
  have hg1 : gdisk h0 ≤ π / 6 := (gdisk_bounds (by norm_num [h0]) le_rfl).2
  have hk7' : (7 : ℝ) ≤ k := by exact_mod_cast hk7
  have hmul : (π / 6 - gdisk h0) * ((k : ℝ) - 3) ≤ (π / 6 - gdisk h0) * ∑ j ∈ Finset.range k, Lfun (‖x j‖ / 2) :=
    mul_le_mul_of_nonneg_left hLF.le (by linarith)
  rw [e5] at hchord
  nlinarith [Real.pi_pos]

end Kepler

#print axioms Kepler.face_size
