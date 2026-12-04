import Kepler.Statement
import Mathlib.Order.Zorn
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Section 3 of the text: reduction to a local inequality

* `IsSaturated`, `exists_saturated`: every packing lies in a saturated packing (Zorn's lemma), and
  `density_mono`: enlarging a packing does not decrease the density.
* `card_le_of_packing`, `finite_inter_closedBall`: Lemma `count` (1) of the text.
* `voronoi`: the Voronoi cell `Ω(V, v)`; for a saturated packing it lies in `B(v, 2)`, the cells cover
  space, and two cells meet in a null set (Lemma `voronoi` of the text, the parts that are used).
* `Negligible`, `FccCompatible` (Definition `negligible`), and `density_bound_of_G` (Lemma `reduction`).
* `kepler_of_G`: the Kepler conjecture follows if every saturated packing admits a negligible
  fcc-compatible function.
-/

namespace Kepler

open MeasureTheory Metric
open scoped Real

/-! ## Saturated packings -/

/-- A packing is *saturated* if every point of space is at distance less than `2` from a point of the
packing: no ball of radius `1` can be added. -/
def IsSaturated (V : Set R3) : Prop := ∀ p : R3, ∃ v ∈ V, dist p v < 2

/-- The union of a chain of packings is a packing. -/
theorem isPacking_sUnion {c : Set (Set R3)} (hc : ∀ W ∈ c, IsPacking W) (hch : IsChain (· ⊆ ·) c) :
    IsPacking (⋃₀ c) := by
  intro u hu v hv huv
  obtain ⟨A, hA, huA⟩ := hu
  obtain ⟨B, hB, hvB⟩ := hv
  rcases hch.total hA hB with h | h
  · exact hc B hB u (h huA) v hvB huv
  · exact hc A hA u huA v (h hvB) huv

/-- **Every packing lies in a saturated packing.** -/
theorem exists_saturated {V : Set R3} (hV : IsPacking V) :
    ∃ W : Set R3, V ⊆ W ∧ IsPacking W ∧ IsSaturated W := by
  obtain ⟨m, hVm, hm⟩ := zorn_subset_nonempty {W : Set R3 | IsPacking W}
    (fun c hc hch _ => ⟨⋃₀ c, isPacking_sUnion hc hch, fun s hs => Set.subset_sUnion_of_mem hs⟩) V hV
  refine ⟨m, hVm, hm.prop, fun p => ?_⟩
  by_contra hp
  push Not at hp
  have hpm : p ∉ m := fun h => by
    have := hp p h
    rw [dist_self] at this
    linarith
  have hins : IsPacking (insert p m) := by
    intro u hu v hv huv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact absurd rfl huv
    · exact hp v hv
    · rw [dist_comm]
      exact hp u hu
    · exact hm.prop u hu v hv huv
  have heq := hm.eq_of_subset hins (Set.subset_insert p m)
  exact hpm (heq ▸ Set.mem_insert p m)

/-- **Enlarging a packing does not decrease its density.** -/
theorem density_mono {V W : Set R3} (h : V ⊆ W) (r : ℝ) : density V r ≤ density W r := by
  unfold density
  apply div_le_div_of_nonneg_right _ ENNReal.toReal_nonneg
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_left))
  apply measure_mono
  apply Set.inter_subset_inter_right
  intro x hx
  simp only [Set.mem_iUnion] at hx ⊢
  obtain ⟨v, hv, hxv⟩ := hx
  exact ⟨v, h hv, hxv⟩

/-! ## Counting (Lemma `count` (1)) -/

theorem disjoint_ball_of_packing {V : Set R3} (hV : IsPacking V) {u v : R3} (hu : u ∈ V) (hv : v ∈ V)
    (huv : u ≠ v) : Disjoint (ball u 1) (ball v 1) :=
  ball_disjoint_ball (by have := hV u hu v hv huv; linarith)

/-- The volume of a ball of radius `1`. -/
theorem volume_ball_one (v : R3) : volume (ball v 1) = ENNReal.ofReal (π * 4 / 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul]

/-- **A packing has at most `(r + 1)³` points in a closed ball of radius `r`.** -/
theorem card_le_of_packing {V : Set R3} (hV : IsPacking V) (p : R3) {r : ℝ} (hr : 0 ≤ r) (F : Finset R3)
    (hF : (F : Set R3) ⊆ V ∩ closedBall p r) : (F.card : ℝ) ≤ (r + 1) ^ 3 := by
  have hsub : (⋃ v ∈ F, ball v 1) ⊆ ball p (r + 1) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨v, hvF, hx⟩ := hx
    have hv := (hF hvF).2
    rw [mem_ball] at hx ⊢
    rw [mem_closedBall] at hv
    calc dist x p ≤ dist x v + dist v p := dist_triangle _ _ _
      _ < r + 1 := by linarith
  have hdisj : Set.PairwiseDisjoint (F : Set R3) (fun v => ball v 1) := fun u hu v hv huv =>
    disjoint_ball_of_packing hV (hF hu).1 (hF hv).1 huv
  have h1 : ∑ v ∈ F, volume (ball v 1) ≤ volume (ball p (r + 1)) := by
    rw [← measure_biUnion_finset hdisj (fun b _ => measurableSet_ball)]
    exact measure_mono hsub
  rw [Finset.sum_congr rfl (fun v _ => volume_ball_one v), Finset.sum_const, nsmul_eq_mul,
    EuclideanSpace.volume_ball_fin_three] at h1
  have hpos : (0 : ℝ) < π * 4 / 3 := by positivity
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_ofReal (by linarith)] at h2
  exact le_of_mul_le_mul_right h2 hpos

/-- **A packing meets every bounded set in a finite set.** -/
theorem finite_inter_closedBall {V : Set R3} (hV : IsPacking V) (p : R3) (r : ℝ) :
    (V ∩ closedBall p r).Finite := by
  set R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have hsub : V ∩ closedBall p r ⊆ V ∩ closedBall p R :=
    Set.inter_subset_inter_right _ (closedBall_subset_closedBall (le_max_left _ _))
  refine Set.Finite.subset ?_ hsub
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊(R + 1) ^ 3⌋₊ + 1)
  have h1 := card_le_of_packing hV p hR t ht
  rw [hcard] at h1
  have h2 := Nat.lt_floor_add_one ((R + 1) ^ 3)
  push_cast at h1
  linarith

/-! ## Voronoi cells (Lemma `voronoi`) -/

/-- The Voronoi cell of `v`: the points that are at least as close to `v` as to any point of `V`. -/
def voronoi (V : Set R3) (v : R3) : Set R3 := {x | ∀ w ∈ V, dist x v ≤ dist x w}

theorem isClosed_voronoi (V : Set R3) (v : R3) : IsClosed (voronoi V v) := by
  have e : voronoi V v = ⋂ w ∈ V, {x | dist x v ≤ dist x w} := by
    ext x
    simp [voronoi]
  rw [e]
  exact isClosed_biInter fun w _ =>
    isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- **The Voronoi cell of a saturated packing lies in `B(v, 2)`.** -/
theorem voronoi_subset_ball {V : Set R3} (hS : IsSaturated V) (v : R3) : voronoi V v ⊆ ball v 2 := by
  intro x hx
  rw [mem_ball]
  by_contra h
  push Not at h
  obtain ⟨w, hw, hxw⟩ := hS x
  have := hx w hw
  linarith

/-- **The Voronoi cells cover space.** -/
theorem exists_mem_voronoi {V : Set R3} (hV : IsPacking V) (hS : IsSaturated V) (x : R3) :
    ∃ v ∈ V, x ∈ voronoi V v := by
  have hfin := finite_inter_closedBall hV x 2
  obtain ⟨w0, hw0, hxw0⟩ := hS x
  have hw0F : w0 ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_closedBall, dist_comm]
    exact ⟨hw0, hxw0.le⟩
  obtain ⟨v, hv, hmin⟩ := hfin.toFinset.exists_min_image (fun w => dist x w) ⟨w0, hw0F⟩
  refine ⟨v, (hfin.mem_toFinset.mp hv).1, fun w hw => ?_⟩
  by_cases hwb : dist x w ≤ 2
  · refine hmin w ?_
    rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_closedBall, dist_comm]
    exact ⟨hw, hwb⟩
  · push Not at hwb
    have := hmin w0 hw0F
    linarith

/-- **Two Voronoi cells meet in a null set** (the intersection lies in the bisecting plane). -/
theorem voronoi_aedisjoint {V : Set R3} {u v : R3} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) :
    AEDisjoint volume (voronoi V u) (voronoi V v) := by
  have hsub : voronoi V u ∩ voronoi V v ⊆ (AffineSubspace.perpBisector u v : Set R3) := by
    intro x hx
    rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq]
    exact le_antisymm (hx.1 v hv) (hx.2 u hu)
  have h0 : volume (AffineSubspace.perpBisector u v : Set R3) = 0 :=
    Measure.addHaar_affineSubspace volume _ (by rw [Ne, AffineSubspace.perpBisector_eq_top]; exact huv)
  exact measure_mono_null hsub h0

/-! ## The reduction (Lemma `reduction`) -/

/-- A function `G` on a packing is *negligible* if its sums over the points in `B(0, r)` grow at most like
`r²`. (`F` is the finite set `V ∩ B(0, r)`.) -/
def Negligible (V : Set R3) (G : R3 → ℝ) : Prop :=
  ∃ c₁ : ℝ, ∀ r : ℝ, 1 ≤ r → ∀ F : Finset R3, (F : Set R3) = V ∩ ball 0 r → ∑ v ∈ F, G v ≤ c₁ * r ^ 2

/-- A function `G` is *fcc-compatible* if `4√2 ≤ vol Ω(V, v) + G(v)` for every point `v` of the packing
(`4√2` is the volume of the Voronoi cell of the face-centred cubic packing). -/
def FccCompatible (V : Set R3) (G : R3 → ℝ) : Prop :=
  ∀ v ∈ V, 4 * Real.sqrt 2 ≤ (volume (voronoi V v)).toReal + G v

theorem sqrt_eighteen : Real.sqrt 18 = 3 * Real.sqrt 2 := by
  rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 ^ 2),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]

/-- **Lemma `reduction`.** A saturated packing with a negligible fcc-compatible function has density at
most `π / √18 + c / r`. -/
theorem density_bound_of_G {V : Set R3} (hV : IsPacking V) (hS : IsSaturated V) {G : R3 → ℝ}
    (hG : Negligible V G) (hF : FccCompatible V G) :
    ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r → density V r ≤ π / Real.sqrt 18 + c / r := by
  obtain ⟨c₁, hc₁⟩ := hG
  set A : ℝ := π / Real.sqrt 18 with hA
  have hs2 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hK : π * 4 / 3 = 4 * Real.sqrt 2 * A := by
    rw [hA, sqrt_eighteen]
    field_simp
  have hApos : 0 < A := by positivity
  refine ⟨63 * A + |c₁|, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hfin : (V ∩ ball (0 : R3) (r + 1)).Finite :=
    (finite_inter_closedBall hV 0 (r + 1)).subset (Set.inter_subset_inter_right _ ball_subset_closedBall)
  set F := hfin.toFinset with hFdef
  have hFcoe : (F : Set R3) = V ∩ ball 0 (r + 1) := hfin.coe_toFinset
  have hmemF : ∀ v, v ∈ F ↔ v ∈ V ∧ ‖v‖ < r + 1 := by
    intro v
    rw [hFdef, Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_ball, dist_zero_right]
  set N : ℝ := (F.card : ℝ) with hN
  -- the balls that meet `B(0, r)` have their centres in `B(0, r + 1)`
  have hnum : (volume (ball (0 : R3) r ∩ ⋃ v ∈ V, ball v 1)).toReal ≤ N * (π * 4 / 3) := by
    have hsub : ball (0 : R3) r ∩ ⋃ v ∈ V, ball v 1 ⊆ ⋃ v ∈ F, ball v 1 := by
      intro x hx
      obtain ⟨hx0, hx1⟩ := hx
      simp only [Set.mem_iUnion] at hx1 ⊢
      obtain ⟨v, hv, hxv⟩ := hx1
      refine ⟨v, (hmemF v).mpr ⟨hv, ?_⟩, hxv⟩
      rw [mem_ball, dist_zero_right] at hx0
      rw [mem_ball] at hxv
      calc ‖v‖ ≤ ‖x‖ + dist x v := by
            rw [← dist_zero_right v, ← dist_zero_right x]
            linarith [dist_triangle v x 0, dist_comm x v]
        _ < r + 1 := by linarith
    have h2 : volume (ball (0 : R3) r ∩ ⋃ v ∈ V, ball v 1) ≤ ∑ v ∈ F, volume (ball v 1) :=
      (measure_mono hsub).trans (measure_biUnion_finset_le F _)
    simp only [volume_ball_one, Finset.sum_const, nsmul_eq_mul] at h2
    have h3 := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h3
    exact h3
  -- the Voronoi cells of these points lie in `B(0, r + 3)` and overlap in null sets
  have hvor : ∑ v ∈ F, (volume (voronoi V v)).toReal ≤ (r + 3) ^ 3 * (π * 4 / 3) := by
    have hsub : (⋃ v ∈ F, voronoi V v) ⊆ ball (0 : R3) (r + 3) := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨v, hvF, hxv⟩ := hx
      have h1 := voronoi_subset_ball hS v hxv
      have h2 := ((hmemF v).mp hvF).2
      rw [mem_ball] at h1 ⊢
      rw [dist_zero_right]
      calc ‖x‖ ≤ ‖v‖ + dist x v := by
            rw [← dist_zero_right x, ← dist_zero_right v]
            linarith [dist_triangle x v 0]
        _ < r + 3 := by linarith
    have hd : Set.Pairwise (F : Set R3) (Function.onFun (AEDisjoint volume) fun v => voronoi V v) := by
      intro u hu v hv huv
      exact voronoi_aedisjoint ((hmemF u).mp hu).1 ((hmemF v).mp hv).1 huv
    have hU := measure_biUnion_finset₀ hd (fun b _ => (isClosed_voronoi V b).measurableSet.nullMeasurableSet)
    have hfinv : ∀ v ∈ F, volume (voronoi V v) ≠ ⊤ := fun v _ =>
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (voronoi_subset_ball hS v))
    rw [← ENNReal.toReal_sum hfinv, ← hU]
    have hb := measure_mono (μ := volume) hsub
    rw [EuclideanSpace.volume_ball_fin_three] at hb
    have := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top, ENNReal.pow_eq_top_iff]) hb
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by positivity)] at this
    exact this
  have hGs : ∑ v ∈ F, G v ≤ c₁ * (r + 1) ^ 2 := hc₁ (r + 1) (by linarith) F hFcoe
  have h4 : 4 * Real.sqrt 2 * N ≤ (r + 3) ^ 3 * (π * 4 / 3) + c₁ * (r + 1) ^ 2 := by
    have h5 : ∑ v ∈ F, (4 * Real.sqrt 2) ≤ ∑ v ∈ F, ((volume (voronoi V v)).toReal + G v) :=
      Finset.sum_le_sum fun v hv => hF v ((hmemF v).mp hv).1
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at h5
    rw [hN]
    linarith
  -- the arithmetic
  have hden : (volume (ball (0 : R3) r)).toReal = r ^ 3 * (π * 4 / 3) := by
    rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_ofReal (by positivity)]
  have hpoly : (r + 3) ^ 3 ≤ r ^ 3 + 63 * r ^ 2 := by nlinarith
  have hpoly2 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
  -- `N ≤ A r³ + (63 A + |c₁|) r²`
  have hNb : N ≤ A * r ^ 3 + (63 * A + |c₁|) * r ^ 2 := by
    rw [hK] at h4
    have h6 : c₁ * (r + 1) ^ 2 ≤ 4 * Real.sqrt 2 * (|c₁| * r ^ 2) := by
      have h7 : c₁ * (r + 1) ^ 2 ≤ |c₁| * (r + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self c₁) (by positivity)
      have h8 : |c₁| * (r + 1) ^ 2 ≤ |c₁| * (4 * r ^ 2) := mul_le_mul_of_nonneg_left hpoly2 (abs_nonneg _)
      have h9 : |c₁| * (4 * r ^ 2) ≤ 4 * Real.sqrt 2 * (|c₁| * r ^ 2) := by
        have : 0 ≤ |c₁| * r ^ 2 := by positivity
        nlinarith
      linarith
    have h10 : 4 * Real.sqrt 2 * N ≤ 4 * Real.sqrt 2 * (A * r ^ 3 + (63 * A + |c₁|) * r ^ 2) := by
      have : (r + 3) ^ 3 * (4 * Real.sqrt 2 * A) ≤ 4 * Real.sqrt 2 * (A * (r ^ 3 + 63 * r ^ 2)) := by
        have hc : 0 ≤ 4 * Real.sqrt 2 * A := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hpoly hc]
      nlinarith
    exact le_of_mul_le_mul_left h10 (by positivity)
  unfold density
  rw [hden, div_le_iff₀ (by positivity)]
  calc (volume (ball (0 : R3) r ∩ ⋃ v ∈ V, ball v 1)).toReal ≤ N * (π * 4 / 3) := hnum
    _ ≤ (A * r ^ 3 + (63 * A + |c₁|) * r ^ 2) * (π * 4 / 3) :=
        mul_le_mul_of_nonneg_right hNb (by positivity)
    _ = (A + (63 * A + |c₁|) / r) * (r ^ 3 * (π * 4 / 3)) := by
        field_simp

/-- **Section 3: the Kepler conjecture follows from a negligible fcc-compatible function for every saturated
packing.** -/
theorem kepler_of_G
    (h : ∀ V : Set R3, IsPacking V → IsSaturated V → ∃ G : R3 → ℝ, Negligible V G ∧ FccCompatible V G) :
    KeplerConjecture := by
  intro V hV
  obtain ⟨W, hVW, hW, hWs⟩ := exists_saturated hV
  obtain ⟨G, hG, hF⟩ := h W hW hWs
  obtain ⟨c, hc⟩ := density_bound_of_G hW hWs hG hF
  exact ⟨c, fun r hr => (density_mono hVW r).trans (hc r hr)⟩

end Kepler
