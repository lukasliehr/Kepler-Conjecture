import Kepler.Analytic.Marchal.LocTet

/-!
# 1-cells and 2-cells are locally conic at their vertices (and 2-cells at the midpoint of their edge)

* `tcone_C1`, `locCone_C1`: the tangent cone of `C1 V u` at `u` is `K1 V u ∪ {0}`;
* `tcone_C2`, `locCone_C2`: the tangent cone of `C2 V u w` at `u` is `K2 V u w`, the directions of the closed cone
  of the edge whose rays avoid the wedges of the 3- and 4-cells along the edge (and `0`);
* `tcone_C2_mid`, `locCone_C2_mid`: at the midpoint of the edge the tangent cone is `K2m V u w`, the complement of
  the wedges.

The wedges are cones with apex at every point of the line `u w` (`wedge_cone`, `wedge_cone_mid`), and near `u`
(near the midpoint) the double cone is the cone of `u` (all of space).
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

theorem rcone_smul {e x : R3} {a k : ℝ} (hx : x ∈ rcone e a) (hk : 0 ≤ k) : k • x ∈ rcone e a := by
  simp only [rcone, Set.mem_setOf_eq] at hx ⊢
  rw [norm_smul, Real.norm_of_nonneg hk, real_inner_smul_left]
  have := mul_le_mul_of_nonneg_left hx hk
  calc a * (k * ‖x‖ * ‖e‖) = k * (a * (‖x‖ * ‖e‖)) := by ring
    _ ≤ k * ⟪x, e⟫ := this

/-- A point near `k e` (`k > 0`) lies in the circular cone of axis `e` and cosine `a < 1`. -/
theorem rcone_near {e x : R3} {a k : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hk : 0 < k)
    (hx : ‖x‖ * 2 < k * ‖e‖ * (1 - a)) : k • e + x ∈ rcone e a := by
  simp only [rcone, Set.mem_setOf_eq]
  have he : 0 ≤ ‖e‖ := norm_nonneg _
  have hxn : 0 ≤ ‖x‖ := norm_nonneg _
  have h1 : ‖k • e + x‖ ≤ k * ‖e‖ + ‖x‖ := by
    calc ‖k • e + x‖ ≤ ‖k • e‖ + ‖x‖ := norm_add_le _ _
      _ = k * ‖e‖ + ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hk.le]
  have h2 : ⟪k • e + x, e⟫ = k * ‖e‖ ^ 2 + ⟪x, e⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h3 : -(‖x‖ * ‖e‖) ≤ ⟪x, e⟫ := by
    have := abs_real_inner_le_norm x e
    linarith [neg_abs_le ⟪x, e⟫]
  rw [h2]
  have h4 : a * (‖k • e + x‖ * ‖e‖) ≤ a * ((k * ‖e‖ + ‖x‖) * ‖e‖) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 he) ha0
  have h5 : a * (k * ‖e‖ + ‖x‖) ≤ k * ‖e‖ - ‖x‖ := by
    nlinarith [mul_nonneg hxn (by linarith : (0 : ℝ) ≤ 1 - a)]
  have h6 := mul_le_mul_of_nonneg_right h5 he
  nlinarith

/-! ## 1-cells -/

theorem isCone_K1 (V : Set R3) (u : R3) : IsCone (K1 V u) := by
  rintro t ht x ⟨h1, h2⟩
  refine ⟨fun w hw hwu hd hx => h1 w hw hwu hd ?_, fun p q r hpqr hx => h2 p q r hpqr ?_⟩
  · exact mem_of_smul_mem (fun k hk y hy => rcone_smul hy hk) ht hx
  · exact mem_of_smul_mem (fun k hk y hy => triCone_smul hy hk) ht hx

theorem C1_local {V : Set R3} (u : R3) {x : R3} (hx : ‖x‖ < Real.sqrt 2) :
    u + x ∈ C1 V u ↔ x ∈ K1 V u ∪ {0} := by
  constructor
  · rintro (⟨h, -⟩ | h)
    · rw [add_sub_cancel_left] at h
      exact Or.inl h
    · exact Or.inr (add_eq_left.mp h)
  · rintro (h | h)
    · refine Or.inl ⟨?_, ?_⟩
      · rw [add_sub_cancel_left]; exact h
      · rw [add_sub_cancel_left]; exact hx.le
    · rw [Set.mem_singleton_iff] at h
      rw [h, add_zero]
      exact Or.inr rfl

/-- **The tangent cone of a 1-cell at its vertex.** -/
theorem tcone_C1 (V : Set R3) (u : R3) : tcone (C1 V u) u = K1 V u ∪ {0} :=
  tcone_eq_of_local (isCone_union_zero (isCone_K1 V u)) (Real.sqrt_pos.mpr two_pos) fun _ hx => C1_local u hx

theorem locCone_C1 {V : Set R3} (hV : IsPacking V) (u : R3) : LocCone (C1 V u) u :=
  locCone_of_local (isCone_union_zero (isCone_K1 V u)) ((measurableSet_K1 hV u).union (measurableSet_singleton 0))
    (Real.sqrt_pos.mpr two_pos) fun _ hx => C1_local u hx

/-! ## Wedges and `Forb` -/

theorem wedge_cone {u w p q x : R3} {t : ℝ} (ht : 0 < t) (h : u + x ∈ wedge u w p q) :
    u + t • x ∈ wedge u w p q := by
  have := wedge_homothety (u := u) (w := w) (p := p) (q := q) 0 t ht h
  simpa using this

theorem wedge_cone_mid {u w p q x : R3} {t : ℝ} (ht : 0 < t) (h : (1 / 2 : ℝ) • (u + w) + x ∈ wedge u w p q) :
    (1 / 2 : ℝ) • (u + w) + t • x ∈ wedge u w p q := by
  have e : (1 / 2 : ℝ) • (u + w) = u + (1 / 2 : ℝ) • (w - u) := by module
  rw [e] at h ⊢
  have := wedge_homothety (u := u) (w := w) (p := p) (q := q) (1 / 2) t ht h
  rwa [add_sub_cancel_left] at this

theorem Forb_cone {V : Set R3} {u w x : R3} {t : ℝ} (ht : 0 < t) (h : u + x ∈ Forb V u w) :
    u + t • x ∈ Forb V u w := by
  obtain ⟨p, q, hpq, hx⟩ := h
  exact ⟨p, q, hpq, wedge_cone ht hx⟩

theorem Forb_cone_mid {V : Set R3} {u w x : R3} {t : ℝ} (ht : 0 < t)
    (h : (1 / 2 : ℝ) • (u + w) + x ∈ Forb V u w) : (1 / 2 : ℝ) • (u + w) + t • x ∈ Forb V u w := by
  obtain ⟨p, q, hpq, hx⟩ := h
  exact ⟨p, q, hpq, wedge_cone_mid ht hx⟩

theorem measurableSet_Forb {V : Set R3} (hV : IsPacking V) (u w : R3) : MeasurableSet (Forb V u w) := by
  have hF : Forb V u w = ⋃ t ∈ {t : R3 × R3 | IsApex V u w t.1 t.2 ∨ IsSmall4 V u w t.1 t.2},
      wedge u w t.1 t.2 := by
    ext x
    simp only [Forb, Set.mem_setOf_eq, Set.mem_iUnion, Prod.exists, exists_prop]
  rw [hF]
  exact MeasurableSet.biUnion (countable_pairs hV u w) fun t _ => (isClosed_wedge _ _ _ _).measurableSet

/-! ## 2-cells -/

/-- The tangent cone of the 2-cell `C2 V u w` at `u`. -/
def K2 (V : Set R3) (u w : R3) : Set R3 :=
  {x | x ∈ rcone (w - u) (dist u w / Real.sqrt 8) ∧ u + x ∉ Forb V u w} ∪ {0}

/-- The tangent cone of the 2-cell `C2 V u w` at the midpoint of `u w`. -/
def K2m (V : Set R3) (u w : R3) : Set R3 := {x | (1 / 2 : ℝ) • (u + w) + x ∉ Forb V u w}

theorem isCone_K2 (V : Set R3) (u w : R3) : IsCone (K2 V u w) := by
  refine isCone_union_zero ?_
  rintro t ht x ⟨h1, h2⟩
  refine ⟨rcone_smul h1 ht.le, fun h => h2 ?_⟩
  have := Forb_cone (inv_pos.mpr ht) h
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

theorem isCone_K2m (V : Set R3) (u w : R3) : IsCone (K2m V u w) := by
  rintro t ht x hx h
  apply hx
  have := Forb_cone_mid (inv_pos.mpr ht) h
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

theorem measurableSet_K2 {V : Set R3} (hV : IsPacking V) (u w : R3) : MeasurableSet (K2 V u w) :=
  (((isClosed_rcone _ _).measurableSet).inter
    ((measurableSet_Forb hV u w).compl.preimage (measurable_const.add measurable_id))).union
    (measurableSet_singleton 0)

theorem measurableSet_K2m {V : Set R3} (hV : IsPacking V) (u w : R3) : MeasurableSet (K2m V u w) :=
  (measurableSet_Forb hV u w).compl.preimage (measurable_const.add measurable_id)

theorem cos_bounds {u w : R3} (hd : dist u w < Real.sqrt 8) :
    0 ≤ dist u w / Real.sqrt 8 ∧ dist u w / Real.sqrt 8 < 1 := by
  have hs8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨div_nonneg dist_nonneg hs8.le, (div_lt_one hs8).mpr hd⟩

theorem C2_rad_pos {u w : R3} (huw : u ≠ w) (hd : dist u w < Real.sqrt 8) {k : ℝ} (hk : 0 < k) :
    0 < dist u w * (1 - dist u w / Real.sqrt 8) / k := by
  have hL : 0 < dist u w := dist_pos.mpr huw
  have := (cos_bounds hd).2
  have : 0 < 1 - dist u w / Real.sqrt 8 := by linarith
  positivity

/-- Near its vertex `u`, the 2-cell is `u + K2`. -/
theorem C2_local {V : Set R3} {u w : R3} (huw : u ≠ w) (hd : dist u w < Real.sqrt 8) {x : R3}
    (hx : ‖x‖ < dist u w * (1 - dist u w / Real.sqrt 8) / 2) : u + x ∈ C2 V u w ↔ x ∈ K2 V u w := by
  obtain ⟨ha0, ha1⟩ := cos_bounds hd
  set a := dist u w / Real.sqrt 8 with ha
  have hL : 0 < dist u w := dist_pos.mpr huw
  have hxL : ‖x‖ < dist u w := by nlinarith
  have hw : u + x ≠ w := by
    intro h
    have hx' : x = w - u := by rw [← h]; abel
    rw [hx', ← dist_eq_norm, dist_comm] at hxL
    exact lt_irrefl _ hxL
  have h2 : u + x - w ∈ rcone (u - w) a := by
    have e : u + x - w = (1 : ℝ) • (u - w) + x := by rw [one_smul]; abel
    rw [e]
    refine rcone_near ha0 ha1 one_pos ?_
    rw [← dist_eq_norm]
    linarith
  constructor
  · rintro (⟨⟨h1, -⟩, hF⟩ | h)
    · rw [add_sub_cancel_left] at h1
      exact Or.inl ⟨h1, hF⟩
    · rcases h with h | h
      · exact Or.inr (add_eq_left.mp h)
      · exact absurd h hw
  · rintro (⟨h1, hF⟩ | h)
    · refine Or.inl ⟨⟨?_, h2⟩, hF⟩
      rw [add_sub_cancel_left]
      exact h1
    · rw [Set.mem_singleton_iff] at h
      rw [h, add_zero]
      exact Or.inr (Or.inl rfl)

/-- **The tangent cone of a 2-cell at its vertex `u`.** -/
theorem tcone_C2 {V : Set R3} {u w : R3} (huw : u ≠ w) (hd : dist u w < Real.sqrt 8) :
    tcone (C2 V u w) u = K2 V u w :=
  tcone_eq_of_local (isCone_K2 V u w) (C2_rad_pos huw hd two_pos) fun _ hx => C2_local huw hd hx

theorem locCone_C2 {V : Set R3} (hV : IsPacking V) {u w : R3} (huw : u ≠ w) (hd : dist u w < Real.sqrt 8) :
    LocCone (C2 V u w) u :=
  locCone_of_local (isCone_K2 V u w) (measurableSet_K2 hV u w) (C2_rad_pos huw hd two_pos)
    fun _ hx => C2_local huw hd hx

/-- Near the midpoint of its edge, the 2-cell is the complement of the wedges. -/
theorem C2_local_mid {V : Set R3} {u w : R3} (huw : u ≠ w) (hd : dist u w < Real.sqrt 8) {x : R3}
    (hx : ‖x‖ < dist u w * (1 - dist u w / Real.sqrt 8) / 4) :
    (1 / 2 : ℝ) • (u + w) + x ∈ C2 V u w ↔ x ∈ K2m V u w := by
  obtain ⟨ha0, ha1⟩ := cos_bounds hd
  set a := dist u w / Real.sqrt 8 with ha
  have hL : 0 < dist u w := dist_pos.mpr huw
  have hh : ‖(1 / 2 : ℝ)‖ = 1 / 2 := Real.norm_of_nonneg (by norm_num)
  have hu' : (1 / 2 : ℝ) • (u + w) + x ≠ u := by
    intro h
    have hx' : x = (1 / 2 : ℝ) • (u - w) := by rw [eq_sub_of_add_eq' h]; module
    rw [hx', norm_smul, hh, ← dist_eq_norm] at hx
    nlinarith
  have hw' : (1 / 2 : ℝ) • (u + w) + x ≠ w := by
    intro h
    have hx' : x = (1 / 2 : ℝ) • (w - u) := by rw [eq_sub_of_add_eq' h]; module
    rw [hx', norm_smul, hh, ← dist_eq_norm, dist_comm] at hx
    nlinarith
  have hdc : (1 / 2 : ℝ) • (u + w) + x ∈ dcone u w := by
    refine ⟨?_, ?_⟩
    · have e : (1 / 2 : ℝ) • (u + w) + x - u = (1 / 2 : ℝ) • (w - u) + x := by module
      rw [e]
      refine rcone_near ha0 ha1 (by norm_num) ?_
      rw [← dist_eq_norm, dist_comm]
      linarith
    · have e : (1 / 2 : ℝ) • (u + w) + x - w = (1 / 2 : ℝ) • (u - w) + x := by module
      rw [e]
      refine rcone_near ha0 ha1 (by norm_num) ?_
      rw [← dist_eq_norm]
      linarith
  constructor
  · rintro (⟨-, hF⟩ | h)
    · exact hF
    · rcases h with h | h
      · exact absurd h hu'
      · exact absurd h hw'
  · intro hF
    exact Or.inl ⟨hdc, hF⟩

/-- **The tangent cone of a 2-cell at the midpoint of its edge.** -/
theorem tcone_C2_mid {V : Set R3} {u w : R3} (huw : u ≠ w) (hd : dist u w < Real.sqrt 8) :
    tcone (C2 V u w) ((1 / 2 : ℝ) • (u + w)) = K2m V u w :=
  tcone_eq_of_local (isCone_K2m V u w) (C2_rad_pos huw hd four_pos) fun _ hx => C2_local_mid huw hd hx

theorem locCone_C2_mid {V : Set R3} (hV : IsPacking V) {u w : R3} (huw : u ≠ w) (hd : dist u w < Real.sqrt 8) :
    LocCone (C2 V u w) ((1 / 2 : ℝ) • (u + w)) :=
  locCone_of_local (isCone_K2m V u w) (measurableSet_K2m hV u w) (C2_rad_pos huw hd four_pos)
    fun _ hx => C2_local_mid huw hd hx

end Kepler.Marchal
