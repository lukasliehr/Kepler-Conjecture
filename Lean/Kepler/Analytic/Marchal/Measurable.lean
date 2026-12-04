import Kepler.Analytic.Marchal.Cap4b

/-!
# Measurability of the cells

* `apex_two`: the apexes over a triangle are the two points `cc3 ± c n`.
* `countable_V`, `countable_apex`: a packing and the set of all apexes are countable.
* `measurableSet_C1`, `measurableSet_C2`, `measurableSet_cells`.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

theorem apex_two {V : Set R3} {u v w ξ : R3} (h : IsApex V u v w ξ) :
    ξ = cc3 u v w + (Real.sqrt (2 - r3 u v w ^ 2) / ‖cross (v - u) (w - u)‖) • cross (v - u) (w - u) ∨
    ξ = cc3 u v w + (-(Real.sqrt (2 - r3 u v w ^ 2) / ‖cross (v - u) (w - u)‖)) • cross (v - u) (w - u) := by
  have hc := h.cross_ne
  have e1 := h.eq_cc3_add
  have e2 := h.r3_sq
  set n := cross (v - u) (w - u)
  set κ := ⟪ξ - u, n⟫ / ‖n‖ ^ 2 with hκ
  have hn : 0 < ‖n‖ := norm_pos_iff.mpr hc
  have h0 : 0 ≤ 2 - r3 u v w ^ 2 := by
    have : 0 ≤ ⟪ξ - u, n⟫ ^ 2 / ‖n‖ ^ 2 := by positivity
    linarith
  have r1 : (Real.sqrt (2 - r3 u v w ^ 2) / ‖n‖) ^ 2 = (2 - r3 u v w ^ 2) / ‖n‖ ^ 2 := by
    rw [div_pow, Real.sq_sqrt h0]
  have hκ2 : κ ^ 2 = (Real.sqrt (2 - r3 u v w ^ 2) / ‖n‖) ^ 2 := by
    rw [r1, hκ, e2]
    field_simp
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hκ2 with h1 | h1
  · left; rw [e1, h1]
  · right; rw [e1, h1]

theorem countable_V {V : Set R3} (hV : IsPacking V) : V.Countable := by
  have e : V = ⋃ n : ℕ, V ∩ closedBall 0 n := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_closedBall, dist_zero_right]
    exact ⟨fun hx => ⟨⌈‖x‖⌉₊, hx, Nat.le_ceil _⟩, fun ⟨_, hx, _⟩ => hx⟩
  rw [e]
  exact Set.countable_iUnion fun n => (finite_inter_closedBall hV 0 n).countable

/-- The set of all apexes of 3-cells. -/
def apexSet (V : Set R3) : Set R3 := {ξ | ∃ u v w, IsApex V u v w ξ}

theorem countable_apex {V : Set R3} (hV : IsPacking V) : (apexSet V).Countable := by
  have hV3 : (V ×ˢ V ×ˢ V).Countable := (countable_V hV).prod ((countable_V hV).prod (countable_V hV))
  set f : R3 × R3 × R3 → R3 := fun t => cc3 t.1 t.2.1 t.2.2 +
    (Real.sqrt (2 - r3 t.1 t.2.1 t.2.2 ^ 2) / ‖cross (t.2.1 - t.1) (t.2.2 - t.1)‖) •
      cross (t.2.1 - t.1) (t.2.2 - t.1)
  set g : R3 × R3 × R3 → R3 := fun t => cc3 t.1 t.2.1 t.2.2 +
    (-(Real.sqrt (2 - r3 t.1 t.2.1 t.2.2 ^ 2) / ‖cross (t.2.1 - t.1) (t.2.2 - t.1)‖)) •
      cross (t.2.1 - t.1) (t.2.2 - t.1)
  refine ((hV3.image f).union (hV3.image g)).mono ?_
  rintro ξ ⟨u, v, w, h⟩
  have hm : (u, v, w) ∈ V ×ˢ V ×ˢ V := ⟨h.1, h.2.1, h.2.2.1⟩
  rcases apex_two h with e | e
  · exact Or.inl ⟨(u, v, w), hm, e.symm⟩
  · exact Or.inr ⟨(u, v, w), hm, e.symm⟩

theorem isClosed_rcone (e : R3) (a : ℝ) : IsClosed (rcone e a) :=
  isClosed_le (by fun_prop) (by fun_prop)

theorem isClosed_triCone (A B C : R3) : IsClosed (triCone A B C) := by
  unfold triCone
  refine IsClosed.inter (isClosed_le continuous_const (continuous_const.mul (continuous_det3_1 B C)))
    (IsClosed.inter (isClosed_le continuous_const (continuous_const.mul (continuous_det3_2 A C)))
      (isClosed_le continuous_const (continuous_const.mul (continuous_det3_3 A B))))

theorem isClosed_wedge (u w p q : R3) : IsClosed (wedge u w p q) := by
  unfold wedge
  have c2 : Continuous fun x : R3 => det3 (w - u) (x - u) (q - u) :=
    (continuous_det3_2 (w - u) (q - u)).comp (continuous_id.sub continuous_const)
  have c3 : Continuous fun x : R3 => det3 (w - u) (p - u) (x - u) :=
    (continuous_det3_3 (w - u) (p - u)).comp (continuous_id.sub continuous_const)
  exact IsClosed.inter (isClosed_le continuous_const (continuous_const.mul c2))
    (isClosed_le continuous_const (continuous_const.mul c3))

/-- The triples of the second condition of `K1` lie in a countable set. -/
theorem countable_triples {V : Set R3} (hV : IsPacking V) (u : R3) :
    {t : R3 × R3 × R3 | IsApex V u t.1 t.2.1 t.2.2 ∨ IsSmall4 V u t.1 t.2.1 t.2.2}.Countable := by
  refine ((countable_V hV).prod ((countable_V hV).prod ((countable_V hV).union (countable_apex hV)))).mono ?_
  rintro ⟨p, q, r⟩ (h | h)
  · exact ⟨h.2.1, h.2.2.1, Or.inr ⟨u, p, q, h⟩⟩
  · exact ⟨h.2.1, h.2.2.1, Or.inl h.2.2.2.1⟩

theorem measurableSet_K1 {V : Set R3} (hV : IsPacking V) (u : R3) : MeasurableSet (K1 V u) := by
  have e : K1 V u = (⋂ w ∈ V, {d : R3 | w ≠ u → dist u w < Real.sqrt 8 → d ∉ rcone (w - u) (dist u w / Real.sqrt 8)})
      ∩ ⋂ t ∈ {t : R3 × R3 × R3 | IsApex V u t.1 t.2.1 t.2.2 ∨ IsSmall4 V u t.1 t.2.1 t.2.2},
        {d : R3 | d ∉ triCone (t.1 - u) (t.2.1 - u) (t.2.2 - u)} := by
    ext d
    simp only [K1, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, Prod.forall]
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.biInter (countable_V hV) fun w _ => ?_)
    (MeasurableSet.biInter (countable_triples hV u) fun t _ => (isClosed_triCone _ _ _).measurableSet.compl)
  by_cases hw : w ≠ u ∧ dist u w < Real.sqrt 8
  · have : {d : R3 | w ≠ u → dist u w < Real.sqrt 8 → d ∉ rcone (w - u) (dist u w / Real.sqrt 8)} =
        (rcone (w - u) (dist u w / Real.sqrt 8))ᶜ := by
      ext d; simp only [Set.mem_setOf_eq, Set.mem_compl_iff]; exact ⟨fun h => h hw.1 hw.2, fun h _ _ => h⟩
    rw [this]; exact (isClosed_rcone _ _).measurableSet.compl
  · have : {d : R3 | w ≠ u → dist u w < Real.sqrt 8 → d ∉ rcone (w - u) (dist u w / Real.sqrt 8)} =
        Set.univ := by
      ext d
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro h1 h2
      exact absurd ⟨h1, h2⟩ hw
    rw [this]; exact MeasurableSet.univ

theorem measurableSet_C1 {V : Set R3} (hV : IsPacking V) (u : R3) : MeasurableSet (C1 V u) := by
  show MeasurableSet ({x | x - u ∈ K1 V u} ∩ {x | ‖x - u‖ ≤ Real.sqrt 2} ∪ {u})
  exact (((measurableSet_K1 hV u).preimage (measurable_id.sub_const u)).inter
    (measurableSet_le (by fun_prop) measurable_const)).union (measurableSet_singleton u)

theorem countable_pairs {V : Set R3} (hV : IsPacking V) (u w : R3) :
    {t : R3 × R3 | IsApex V u w t.1 t.2 ∨ IsSmall4 V u w t.1 t.2}.Countable := by
  refine ((countable_V hV).prod ((countable_V hV).union (countable_apex hV))).mono ?_
  rintro ⟨p, q⟩ (h | h)
  · exact ⟨h.2.2.1, Or.inr ⟨u, w, p, h⟩⟩
  · exact ⟨h.2.2.1, Or.inl h.2.2.2.1⟩

theorem measurableSet_C2 {V : Set R3} (hV : IsPacking V) (u w : R3) : MeasurableSet (C2 V u w) := by
  have hd : IsClosed (dcone u w) := by
    show IsClosed ((fun x => x - u) ⁻¹' rcone (w - u) (dist u w / Real.sqrt 8) ∩
      (fun x => x - w) ⁻¹' rcone (u - w) (dist u w / Real.sqrt 8))
    exact IsClosed.inter ((isClosed_rcone _ _).preimage (continuous_id.sub continuous_const))
      ((isClosed_rcone _ _).preimage (continuous_id.sub continuous_const))
  have hF : Forb V u w = ⋃ t ∈ {t : R3 × R3 | IsApex V u w t.1 t.2 ∨ IsSmall4 V u w t.1 t.2},
      wedge u w t.1 t.2 := by
    ext x
    simp only [Forb, Set.mem_setOf_eq, Set.mem_iUnion, Prod.exists, exists_prop]
  have hFm : MeasurableSet (Forb V u w) := by
    rw [hF]
    exact MeasurableSet.biUnion (countable_pairs hV u w) fun t _ => (isClosed_wedge _ _ _ _).measurableSet
  show MeasurableSet ((dcone u w \ Forb V u w) ∪ {u, w})
  exact (hd.measurableSet.diff hFm).union (Set.toFinite ({u, w} : Set R3)).measurableSet

/-- **The cells are measurable.** -/
theorem measurableSet_cells {V : Set R3} (hV : IsPacking V) {X : Set R3} (hX : X ∈ cells V) : MeasurableSet X := by
  rcases hX with ⟨u, -, rfl⟩ | ⟨u, -, w, -, -, -, rfl⟩ | ⟨a, b, c, ξ, -, rfl⟩ | ⟨a, b, c, d, -, rfl⟩
  · exact measurableSet_C1 hV u
  · exact measurableSet_C2 hV u w
  · exact measurableSet_tetra _ _ _ _
  · exact measurableSet_tetra _ _ _ _

end Kepler.Marchal
