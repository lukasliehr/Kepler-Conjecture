import Kepler.Analytic.Cells.Basic

/-!
# Lemma `accounting` (2) (Section 5.1)

For a saturated packing `V` with a `CellSystem`, and `𝒳_r` the cells contained in `B(0, r)` (`cellsIn r`):
`Σ_{v ∈ V ∩ B(0,r)} G(v) ≤ -Σ_{X ∈ 𝒳_r} γ(X, L) + C r²` for all `r ≥ 1` (`accounting`).

The three estimates of the text:
* volume: `Σ_{X ∈ 𝒳_r} vol X ≤ vol B(0, r)` (the cells overlap in null sets) and `Σ_{v ∈ V_r} vol Ω(V, v) ≥
  vol B(0, r - 2)` (the Voronoi cells of `V_r` cover `B(0, r - 2)`);
* solid angles: `Σ_{X ∈ 𝒳_r} tsol(X) ≥ 4π card V_{r-3}` (Lemma `angle-sums`), and `card (V_r \ V_{r-3}) ≤ 125 r²`
  (Lemma `count` (2));
* edges: `Σ_{X ∈ 𝒳_r} Σ_e dih(X, e) L(h(e)) ≤ π Σ_{v ∈ V_r} 𝓛(V, v)`.
-/

namespace Kepler

open MeasureTheory Metric
open scoped Real
open Cells

theorem mm1_pos : 0 < Ineq.mm1 := by
  have h1 := sol0_bounds
  have h2 := tau0_pos'
  unfold Ineq.mm1
  have : 0 < Ineq.sqrt8 := Real.sqrt_pos.mpr (by norm_num)
  have : 0 < Ineq.sol0 := by linarith [h1.1]
  positivity

namespace CellSystem

variable {V : Set R3} (S : CellSystem V)

/-- The cells contained in `B(0, r)`: the set `𝒳_r` of the text. -/
noncomputable def cellsIn (r : ℝ) : Finset (Set R3) := (S.finite_sub r).toFinset

theorem mem_cellsIn {r : ℝ} {X : Set R3} : X ∈ S.cellsIn r ↔ X ∈ S.cells ∧ X ⊆ ball 0 r := by
  unfold cellsIn
  rw [Set.Finite.mem_toFinset]
  rfl

/-! ## Volume -/

theorem sum_vol_cellsIn_le {r : ℝ} (hr : 0 ≤ r) :
    ∑ X ∈ S.cellsIn r, (volume X).toReal ≤ r ^ 3 * (π * 4 / 3) := by
  have hd : Set.Pairwise (↑(S.cellsIn r)) (Function.onFun (AEDisjoint volume) fun X : Set R3 => X) := by
    intro X hX Y hY hXY
    exact S.aedisjoint X ((S.mem_cellsIn).mp hX).1 Y ((S.mem_cellsIn).mp hY).1 hXY
  have hU := measure_biUnion_finset₀ hd
    (fun X hX => (S.measurableSet X ((S.mem_cellsIn).mp hX).1).nullMeasurableSet)
  have hsub : (⋃ X ∈ S.cellsIn r, X) ⊆ ball (0 : R3) r :=
    Set.iUnion₂_subset fun X hX => ((S.mem_cellsIn).mp hX).2
  have hfin : ∀ X ∈ S.cellsIn r, volume X ≠ ⊤ := fun X hX =>
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono ((S.mem_cellsIn).mp hX).2)
  rw [← ENNReal.toReal_sum hfin, ← hU, ← vol_ball_toReal 0 hr]
  exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hsub)

/-- The Voronoi cells of the points of `V ∩ B(0, r)` cover `B(0, r - 2)`. -/
theorem vol_le_sum_voronoi (hV : IsPacking V) (hS : IsSaturated V) {r : ℝ} (hr : 2 ≤ r) (F : Finset R3)
    (hF : (F : Set R3) = V ∩ ball 0 r) :
    (r - 2) ^ 3 * (π * 4 / 3) ≤ ∑ v ∈ F, (volume (voronoi V v)).toReal := by
  have hsub : ball (0 : R3) (r - 2) ⊆ ⋃ v ∈ F, voronoi V v := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := exists_mem_voronoi hV hS x
    have h1 := voronoi_subset_ball hS v hxv
    rw [mem_ball] at h1 hx
    rw [dist_zero_right] at hx
    have hvF : v ∈ F := by
      rw [← Finset.mem_coe, hF]
      refine ⟨hv, ?_⟩
      rw [mem_ball, dist_zero_right]
      have := norm_le_norm_add_norm_sub' v x
      rw [← dist_eq_norm, dist_comm] at this
      linarith
    exact Set.mem_iUnion₂.mpr ⟨v, hvF, hxv⟩
  have hfin : ∀ v ∈ F, volume (voronoi V v) ≠ ⊤ := fun v _ =>
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (voronoi_subset_ball hS v))
  rw [← vol_ball_toReal 0 (by linarith : (0 : ℝ) ≤ r - 2), ← ENNReal.toReal_sum hfin]
  refine ENNReal.toReal_mono ?_ ((measure_mono hsub).trans (measure_biUnion_finset_le F _))
  exact ENNReal.sum_ne_top.mpr hfin

/-! ## Solid angles -/

theorem sum_tsol_ge {r : ℝ} (F' : Finset R3) (hF' : ∀ v ∈ F', v ∈ V ∧ ‖v‖ < r - 3) :
    4 * π * F'.card ≤ ∑ X ∈ S.cellsIn r, S.tsol X := by
  have h1 : ∑ X ∈ S.cellsIn r, ∑ v ∈ (S.verts X).filter (· ∈ F'), S.sol X v ≤ ∑ X ∈ S.cellsIn r, S.tsol X := by
    refine Finset.sum_le_sum fun X hX => ?_
    have hXc := ((S.mem_cellsIn).mp hX).1
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v hv _ =>
      S.sol_nonneg X hXc v ((S.mem_verts hXc).mp hv)
  have h2 : ∑ X ∈ S.cellsIn r, ∑ v ∈ (S.verts X).filter (· ∈ F'), S.sol X v =
      ∑ v ∈ F', ∑ X ∈ (S.cellsIn r).filter (fun X => v ∈ S.verts X), S.sol X v := by
    refine Finset.sum_comm' fun X v => ?_
    simp only [Finset.mem_filter]
    tauto
  have h3 : ∀ v ∈ F', ∑ X ∈ (S.cellsIn r).filter (fun X => v ∈ S.verts X), S.sol X v = 4 * π := by
    intro v hv
    obtain ⟨hvV, hvr⟩ := hF' v hv
    refine S.sol_sum v hvV _ ?_
    ext X
    simp only [Finset.coe_filter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hX, hvX⟩
      have hXc := ((S.mem_cellsIn).mp hX).1
      exact ⟨hXc, ((S.mem_verts hXc).mp hvX).2⟩
    · rintro ⟨hXc, hvX⟩
      refine ⟨(S.mem_cellsIn).mpr ⟨hXc, fun x hx => ?_⟩, (S.mem_verts hXc).mpr ⟨hvV, hvX⟩⟩
      have h := S.sub_closedBall X hXc v ⟨hvV, hvX⟩ hx
      rw [mem_closedBall] at h
      rw [mem_ball, dist_zero_right]
      have := norm_le_norm_add_norm_sub' x v
      rw [← dist_eq_norm] at this
      linarith
  rw [h2, Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul] at h1
  linarith

/-! ## Edges -/

theorem sum_edgeSum_le {r : ℝ} (F : Finset R3) (hF : (F : Set R3) = V ∩ ball 0 r) :
    ∑ X ∈ S.cellsIn r, S.edgeSum X ≤ 2 * π * ∑ q ∈ F.offDiag, Lfun (dist q.1 q.2 / 2) := by
  have hvF : ∀ X ∈ S.cellsIn r, ∀ w ∈ S.verts X, w ∈ F := by
    intro X hX w hw
    have hXc := ((S.mem_cellsIn).mp hX)
    have hw' := (S.mem_verts hXc.1).mp hw
    rw [← Finset.mem_coe, hF]
    exact ⟨hw'.1, hXc.2 hw'.2⟩
  have h1 : ∑ X ∈ S.cellsIn r, S.edgeSum X = ∑ q ∈ F.offDiag,
      ∑ X ∈ (S.cellsIn r).filter (fun X => q ∈ (S.verts X).offDiag), S.dih X q.1 q.2 * Lfun (dist q.1 q.2 / 2) := by
    unfold edgeSum
    refine Finset.sum_comm' fun X q => ?_
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨hX, h1, h2, h3⟩
      exact ⟨⟨hX, h1, h2, h3⟩, hvF X hX _ h1, hvF X hX _ h2, h3⟩
    · rintro ⟨⟨hX, h1, h2, h3⟩, -⟩
      exact ⟨hX, h1, h2, h3⟩
  rw [h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [← Finset.sum_mul]
  rw [Finset.mem_offDiag] at hq
  obtain ⟨hq1, hq2, hq3⟩ := hq
  have hq1V : q.1 ∈ V := by
    have := (Finset.mem_coe.mpr hq1)
    rw [hF] at this
    exact this.1
  have hq2V : q.2 ∈ V := by
    have := (Finset.mem_coe.mpr hq2)
    rw [hF] at this
    exact this.1
  have hfin := (S.finite_cells_mem hq1V).subset (fun X (hX : X ∈ {X ∈ S.cells | q.1 ∈ X ∧ q.2 ∈ X}) =>
    (⟨hX.1, hX.2.1⟩ : X ∈ {X ∈ S.cells | q.1 ∈ X}))
  have hsum := S.dih_sum q.1 hq1V q.2 hq2V hq3 hfin.toFinset hfin.coe_toFinset
  have hle : ∑ X ∈ (S.cellsIn r).filter (fun X => q ∈ (S.verts X).offDiag), S.dih X q.1 q.2 ≤
      ∑ X ∈ hfin.toFinset, S.dih X q.1 q.2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro X hX
      rw [Finset.mem_filter, Finset.mem_offDiag] at hX
      have hXc := ((S.mem_cellsIn).mp hX.1).1
      rw [Set.Finite.mem_toFinset]
      exact ⟨hXc, ((S.mem_verts hXc).mp hX.2.1).2, ((S.mem_verts hXc).mp hX.2.2.1).2⟩
    · intro X hX _
      rw [Set.Finite.mem_toFinset] at hX
      exact S.dih_nonneg X hX.1 q.1 ⟨hq1V, hX.2.1⟩ q.2 ⟨hq2V, hX.2.2⟩ hq3
  exact mul_le_mul_of_nonneg_right (hle.trans hsum) (Lfun_nonneg _)

end CellSystem

/-- A finite sum of `L(|w - v| / 2)` over points of `V \ {v}` is at most `𝓛(V, v)`. -/
theorem sum_le_calL {V : Set R3} (hV : IsPacking V) {v : R3} (T : Finset R3) (hT : (T : Set R3) ⊆ V \ {v}) :
    ∑ w ∈ T, Lfun (dist w v / 2) ≤ calL V v := by
  have hA := finite_inter_closedBall hV v 3
  set T' := T ∪ (hA.toFinset.erase v) with hT'
  have h1 : calL V v = ∑ w ∈ T', Lfun (dist w v / 2) := by
    unfold calL
    refine finsum_mem_eq_sum_of_subset _ ?_ ?_
    · rintro w ⟨hw, hsupp⟩
      rw [Function.mem_support] at hsupp
      rw [Finset.coe_union, Set.mem_union]
      right
      rw [Finset.mem_coe, Finset.mem_erase, Set.Finite.mem_toFinset]
      refine ⟨hw.2, hw.1, ?_⟩
      rw [mem_closedBall]
      by_contra h
      push Not at h
      apply hsupp
      apply Lfun_of_ge
      unfold h0
      linarith
    · intro w hw
      rw [Finset.coe_union, Set.mem_union] at hw
      rcases hw with hw | hw
      · exact hT hw
      · rw [Finset.mem_coe, Finset.mem_erase, Set.Finite.mem_toFinset] at hw
        exact ⟨hw.2.1, hw.1⟩
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => Lfun_nonneg _

theorem sum_offDiag_le_calL {V : Set R3} (hV : IsPacking V) (F : Finset R3) (hF : (F : Set R3) ⊆ V) :
    ∑ q ∈ F.offDiag, Lfun (dist q.1 q.2 / 2) ≤ ∑ v ∈ F, calL V v := by
  rw [Finset.sum_finset_product F.offDiag F (fun v => F.erase v) (fun p => by
    simp only [Finset.mem_offDiag, Finset.mem_erase]
    tauto)]
  refine Finset.sum_le_sum fun v hv => ?_
  have : ∑ w ∈ F.erase v, Lfun (dist v w / 2) = ∑ w ∈ F.erase v, Lfun (dist w v / 2) :=
    Finset.sum_congr rfl fun w _ => by rw [dist_comm]
  rw [this]
  refine sum_le_calL hV _ fun w hw => ?_
  rw [Finset.mem_coe, Finset.mem_erase] at hw
  exact ⟨hF hw.2, hw.1⟩

namespace CellSystem

variable {V : Set R3} (S : CellSystem V)

/-- **Lemma `accounting` (2).** -/
theorem accounting (hV : IsPacking V) (hS : IsSaturated V) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → ∀ F : Finset R3, (F : Set R3) = V ∩ ball 0 r →
      ∑ v ∈ F, Gfun V v ≤ -∑ X ∈ S.cellsIn r, S.gam X + C * r ^ 2 := by
  refine ⟨8 * π + 1000 * Ineq.mm1, fun r hr F hF => ?_⟩
  have hm1 := mm1_pos
  have hm2 := mm2_pos
  have hpi := Real.pi_pos
  -- volume
  have hvolX := S.sum_vol_cellsIn_le (r := r) (by linarith)
  have hvolV : ∑ v ∈ F, (volume (voronoi V v)).toReal ≥ r ^ 3 * (π * 4 / 3) - 8 * π * r ^ 2 := by
    rcases le_or_gt 2 r with h2 | h2
    · have := vol_le_sum_voronoi hV hS h2 F hF
      nlinarith
    · have : 0 ≤ ∑ v ∈ F, (volume (voronoi V v)).toReal := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      have h3 : r ^ 3 ≤ 2 * r ^ 2 := by
        have : r ^ 3 = r * r ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right h2.le (by positivity)
      nlinarith
  -- solid angles
  set F' := F.filter (fun v => ‖v‖ < r - 3) with hF'def
  have hF'V : ∀ v ∈ F', v ∈ V ∧ ‖v‖ < r - 3 := by
    intro v hv
    rw [hF'def, Finset.mem_filter] at hv
    have := Finset.mem_coe.mpr hv.1
    rw [hF] at this
    exact ⟨this.1, hv.2⟩
  have htsol := S.sum_tsol_ge F' hF'V
  have hcard : (F.card : ℝ) ≤ F'.card + 125 * r ^ 2 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := F) (fun v => ‖v‖ < r - 3)
    have h2 := card_shell_le hV hr (F.filter (fun v => ¬ ‖v‖ < r - 3)) (fun v hv => by
      rw [Finset.mem_filter] at hv
      have := Finset.mem_coe.mpr hv.1
      rw [hF] at this
      obtain ⟨hvV, hvb⟩ := this
      rw [mem_ball, dist_zero_right] at hvb
      exact ⟨hvV, by push Not at hv; linarith [hv.2], hvb⟩)
    rw [← hF'def] at h1
    have h3 : ((F'.card : ℕ) : ℝ) + ((F.filter (fun v => ¬ ‖v‖ < r - 3)).card : ℝ) = F.card := by
      exact_mod_cast h1
    linarith
  -- edges
  have hedge := S.sum_edgeSum_le F hF
  have hcalL := sum_offDiag_le_calL hV F (by rw [hF]; exact Set.inter_subset_left)
  -- assembling
  have hG : ∑ v ∈ F, Gfun V v = -∑ v ∈ F, (volume (voronoi V v)).toReal + 8 * Ineq.mm1 * F.card -
      8 * Ineq.mm2 * ∑ v ∈ F, calL V v := by
    unfold Gfun
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have hgam : ∑ X ∈ S.cellsIn r, S.gam X = ∑ X ∈ S.cellsIn r, (volume X).toReal -
      2 * Ineq.mm1 / π * ∑ X ∈ S.cellsIn r, S.tsol X + 4 * Ineq.mm2 / π * ∑ X ∈ S.cellsIn r, S.edgeSum X := by
    unfold gam
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hG, hgam]
  -- the three estimates, multiplied by their factors
  have e2 : 2 * Ineq.mm1 / π * (4 * π * F'.card) ≤ 2 * Ineq.mm1 / π * ∑ X ∈ S.cellsIn r, S.tsol X :=
    mul_le_mul_of_nonneg_left htsol (by positivity)
  have e2' : 2 * Ineq.mm1 / π * (4 * π * F'.card) = 8 * Ineq.mm1 * F'.card := by
    field_simp
    ring
  have e3 : 4 * Ineq.mm2 / π * ∑ X ∈ S.cellsIn r, S.edgeSum X ≤
      4 * Ineq.mm2 / π * (2 * π * ∑ v ∈ F, calL V v) :=
    mul_le_mul_of_nonneg_left (hedge.trans (by nlinarith)) (by positivity)
  have e3' : 4 * Ineq.mm2 / π * (2 * π * ∑ v ∈ F, calL V v) = 8 * Ineq.mm2 * ∑ v ∈ F, calL V v := by
    field_simp
    ring
  have e4 : 8 * Ineq.mm1 * F.card ≤ 8 * Ineq.mm1 * F'.card + 1000 * Ineq.mm1 * r ^ 2 := by nlinarith
  nlinarith

end CellSystem

end Kepler
