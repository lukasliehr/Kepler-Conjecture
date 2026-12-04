import Kepler.Analytic.Cells.Accounting

/-!
# Theorem `G` (Section 5.3) from Theorem `cluster`

For a saturated packing with a `CellSystem`: if `γ(X, L) ≥ 0` for every cell without critical edges (Theorem
`cluster` (1), `ClusterIneq1`) and `Γ(e) ≥ 0` for every critical edge (Theorem `cluster` (2), `ClusterIneq2`),
then `G` is negligible (`negligible_of_cluster`).

Proof as in the text: `γ(X, L) = Σ_{e ∈ EC(X)} (γ(X, L) wt(X) + β(e, X))` for a cell with critical edges; regroup
the sum over `𝒳_r` by the critical edges; an edge whose cluster lies in `𝒳_r` contributes `Γ(e) ≥ 0`, and the
other edges have an end in the shell `r - 3 ≤ |v| < r` (at most `125 r²` points, Lemma `count` (2)), at most `64`
edges at a point, and a contribution bounded below.
-/

namespace Kepler

open MeasureTheory Metric
open scoped Real
open Cells

namespace CellSystem

variable {V : Set R3} (S : CellSystem V)

/-- **Theorem `cluster` (1)**: `γ(X, L) ≥ 0` for every cell without critical edges. -/
def ClusterIneq1 : Prop := ∀ X ∈ S.cells, S.ECo X = ∅ → 0 ≤ S.gam X

/-- **Theorem `cluster` (2)**: `Γ(e) ≥ 0` for every critical edge. -/
def ClusterIneq2 : Prop := ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Crit u v → 0 ≤ S.Gam u v

/-- `γ(X, L) = [EC(X) = ∅] γ(X, L) + Σ_{e ∈ EC(X)} (γ(X, L) wt(X) + β(e, X))` (the sum over ordered pairs counts
every edge twice). -/
theorem gam_decomp (X : Set R3) :
    S.gam X = (if S.ECo X = ∅ then S.gam X else 0) +
      (1 / 2) * ∑ q ∈ S.ECo X, (S.gam X * S.wt X + S.beta X q.1 q.2) := by
  by_cases h : S.ECo X = ∅
  · rw [if_pos h, h, Finset.sum_empty]
    ring
  · rw [if_neg h, Finset.sum_add_distrib, S.sum_ECo_beta, ← Finset.mul_sum,
      S.sum_ECo_wt (Finset.nonempty_iff_ne_empty.mpr h)]
    ring

/-- The contribution of a cell to a cluster sum is bounded below. -/
theorem phi_ge (hV : IsPacking V) {X : Set R3} (hX : X ∈ S.cells) {q : R3 × R3} (hq : q ∈ S.ECo X) :
    -(512 * Ineq.mm1 + 11) ≤ S.gam X * S.wt X + S.beta X q.1 q.2 := by
  have hm1 := mm1_pos
  have hpi := Real.pi_pos
  have h1 := S.gam_ge hX
  have h2 := S.tsol_le hV hX
  have h3 : 2 * Ineq.mm1 / π * S.tsol X ≤ 512 * Ineq.mm1 := by
    have : 2 * Ineq.mm1 / π * S.tsol X ≤ 2 * Ineq.mm1 / π * (256 * π) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have e : 2 * Ineq.mm1 / π * (256 * π) = 512 * Ineq.mm1 := by field_simp; ring
    linarith
  have hw0 := S.wt_nonneg X
  have hw1 := S.wt_le_one ⟨q, hq⟩
  have h4 : -(512 * Ineq.mm1) ≤ S.gam X * S.wt X := by
    rcases le_or_gt 0 (S.gam X) with hg | hg
    · nlinarith
    · nlinarith
  have h5 := S.beta_ge' hV hX (u := q.1) (v := q.2)
  linarith

/-- **Theorem `G` from Theorem `cluster`**: the function `G` is negligible. -/
theorem negligible_of_cluster (hV : IsPacking V) (hS : IsSaturated V) (h1 : S.ClusterIneq1)
    (h2 : S.ClusterIneq2) : Negligible V (Gfun V) := by
  obtain ⟨C, hC⟩ := S.accounting hV hS
  obtain ⟨N, hN⟩ := S.card_le
  set K : ℝ := N * (512 * Ineq.mm1 + 11) with hK
  have hm1 := mm1_pos
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C + 4000 * K, fun r hr F hF => ?_⟩
  have hacc := hC r hr F hF
  set Xr := S.cellsIn r with hXr
  set P := F.offDiag.filter (fun q => Crit q.1 q.2) with hP
  set φ : Set R3 → R3 × R3 → ℝ := fun X q => S.gam X * S.wt X + S.beta X q.1 q.2 with hφ
  have hFV : ∀ v ∈ F, v ∈ V ∧ ‖v‖ < r := by
    intro v hv
    have := Finset.mem_coe.mpr hv
    rw [hF] at this
    obtain ⟨h1, h2⟩ := this
    rw [mem_ball, dist_zero_right] at h2
    exact ⟨h1, h2⟩
  -- the decomposition of `γ`
  have hsplit : ∑ X ∈ Xr, S.gam X = ∑ X ∈ Xr, (if S.ECo X = ∅ then S.gam X else 0) +
      (1 / 2) * ∑ X ∈ Xr, ∑ q ∈ S.ECo X, φ X q := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun X _ => S.gam_decomp X
  have hfirst : 0 ≤ ∑ X ∈ Xr, (if S.ECo X = ∅ then S.gam X else 0) := by
    refine Finset.sum_nonneg fun X hX => ?_
    split_ifs with h
    · exact h1 X ((S.mem_cellsIn).mp hX).1 h
    · exact le_rfl
  -- regrouping by the critical edges
  have hswap : ∑ X ∈ Xr, ∑ q ∈ S.ECo X, φ X q = ∑ q ∈ P, ∑ X ∈ Xr.filter (fun X => q ∈ S.ECo X), φ X q := by
    refine Finset.sum_comm' fun X q => ?_
    simp only [Finset.mem_filter, hP, Finset.mem_offDiag]
    constructor
    · rintro ⟨hX, hq⟩
      refine ⟨⟨hX, hq⟩, ?_⟩
      have hXc := (S.mem_cellsIn).mp hX
      rw [mem_ECo] at hq
      have hF1 : q.1 ∈ F := by
        have := (S.mem_verts hXc.1).mp hq.1
        rw [← Finset.mem_coe, hF]
        exact ⟨this.1, hXc.2 this.2⟩
      have hF2 : q.2 ∈ F := by
        have := (S.mem_verts hXc.1).mp hq.2.1
        rw [← Finset.mem_coe, hF]
        exact ⟨this.1, hXc.2 this.2⟩
      exact ⟨⟨hF1, hF2, hq.2.2.1⟩, hq.2.2.2⟩
    · rintro ⟨h, -⟩
      exact h
  -- every critical edge contributes at least `-K`, and `0` if its cluster lies in `B(0, r)`
  have hedge : ∀ q ∈ P, -(K * if r - 3 ≤ ‖q.1‖ then 1 else 0) ≤
      ∑ X ∈ Xr.filter (fun X => q ∈ S.ECo X), φ X q := by
    intro q hq
    simp only [hP, Finset.mem_filter, Finset.mem_offDiag] at hq
    obtain ⟨⟨hq1, hq2, hq12⟩, hqc⟩ := hq
    have hq1V := (hFV q.1 hq1).1
    have hq2V := (hFV q.2 hq2).1
    split_ifs with hsh
    · -- a lower bound for every cluster
      have hcard : ((Xr.filter (fun X => q ∈ S.ECo X)).card : ℝ) ≤ N := by
        have := hN q.1 hq1V (Xr.filter (fun X => q ∈ S.ECo X)) (fun X hX => by
          rw [Finset.mem_filter] at hX
          have hXc := ((S.mem_cellsIn).mp hX.1).1
          exact ⟨hXc, ((S.mem_verts hXc).mp ((S.mem_ECo).mp hX.2).1).2⟩)
        exact_mod_cast this
      have hlow : ∑ _X ∈ Xr.filter (fun X => q ∈ S.ECo X), (-(512 * Ineq.mm1 + 11)) ≤
          ∑ X ∈ Xr.filter (fun X => q ∈ S.ECo X), φ X q := by
        refine Finset.sum_le_sum fun X hX => ?_
        rw [Finset.mem_filter] at hX
        exact S.phi_ge hV ((S.mem_cellsIn).mp hX.1).1 hX.2
      rw [Finset.sum_const, nsmul_eq_mul] at hlow
      have : (0 : ℝ) ≤ 512 * Ineq.mm1 + 11 := by positivity
      nlinarith
    · -- the whole cluster lies in `B(0, r)`: the sum is `Γ(e) ≥ 0`
      push Not at hsh
      have hset : {X ∈ S.cells | q.1 ∈ X ∧ q.2 ∈ X} = ↑(Xr.filter (fun X => q ∈ S.ECo X)) := by
        ext X
        simp only [Set.mem_setOf_eq, Finset.coe_filter]
        constructor
        · rintro ⟨hXc, hX1, hX2⟩
          refine ⟨(S.mem_cellsIn).mpr ⟨hXc, fun x hx => ?_⟩, ?_⟩
          · have h := S.sub_closedBall X hXc q.1 ⟨hq1V, hX1⟩ hx
            rw [mem_closedBall] at h
            rw [mem_ball, dist_zero_right]
            have := norm_le_norm_add_norm_sub' x q.1
            rw [← dist_eq_norm] at this
            linarith
          · rw [mem_ECo, S.mem_verts hXc, S.mem_verts hXc]
            exact ⟨⟨hq1V, hX1⟩, ⟨hq2V, hX2⟩, hq12, hqc⟩
        · rintro ⟨hX, hq⟩
          have hXc := ((S.mem_cellsIn).mp hX).1
          rw [mem_ECo, S.mem_verts hXc, S.mem_verts hXc] at hq
          exact ⟨hXc, hq.1.2, hq.2.1.2⟩
      have hG := h2 q.1 hq1V q.2 hq2V hq12 hqc
      unfold Gam at hG
      rw [hset, finsum_mem_coe_finset] at hG
      simpa using hG
  have hsecond : -(K * (P.filter (fun q => r - 3 ≤ ‖q.1‖)).card) ≤ ∑ X ∈ Xr, ∑ q ∈ S.ECo X, φ X q := by
    rw [hswap]
    refine le_trans ?_ (Finset.sum_le_sum hedge)
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  -- the number of edges with an end in the shell
  have hcount : ((P.filter (fun q => r - 3 ≤ ‖q.1‖)).card : ℝ) ≤ 64 * (125 * r ^ 2) := by
    set P' := P.filter (fun q => r - 3 ≤ ‖q.1‖) with hP'
    have hfib : ∀ u ∈ P'.image Prod.fst, (P'.filter (fun q => q.1 = u)).card ≤ 64 := by
      intro u _
      have hinj : Set.InjOn Prod.snd ((P'.filter (fun q => q.1 = u) : Finset (R3 × R3)) : Set (R3 × R3)) := by
        intro a ha b hb hab
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
        exact Prod.ext (ha.2.trans hb.2.symm) hab
      rw [← Finset.card_image_of_injOn hinj]
      by_cases huV : u ∈ V
      · have := card_le_of_packing hV u (by norm_num : (0 : ℝ) ≤ 3)
          ((P'.filter (fun q => q.1 = u)).image Prod.snd) (fun w hw => by
            simp only [Finset.coe_image, Set.mem_image, Finset.coe_filter, Set.mem_setOf_eq, hP', hP,
              Finset.mem_filter, Finset.mem_offDiag] at hw
            obtain ⟨q, ⟨⟨⟨⟨-, hq2, -⟩, hqc⟩, -⟩, rfl⟩, rfl⟩ := hw
            refine ⟨(hFV q.2 hq2).1, ?_⟩
            rw [mem_closedBall, dist_comm]
            have : dist q.1 q.2 / 2 ≤ hp := hqc.2
            rw [hp_eq] at this
            linarith)
        norm_num at this
        exact_mod_cast this
      · have : (P'.filter (fun q => q.1 = u)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro q hq hqu
          simp only [hP', hP, Finset.mem_filter, Finset.mem_offDiag] at hq
          exact huV (hqu ▸ (hFV q.1 hq.1.1.1).1)
        rw [this]
        simp
    have h1 := Finset.card_le_mul_card_image P' 64 hfib
    have h2 : ((P'.image Prod.fst).card : ℝ) ≤ 125 * r ^ 2 := by
      refine card_shell_le hV hr _ fun u hu => ?_
      rw [Finset.mem_image] at hu
      obtain ⟨q, hq, rfl⟩ := hu
      simp only [hP', hP, Finset.mem_filter, Finset.mem_offDiag] at hq
      exact ⟨(hFV q.1 hq.1.1.1).1, hq.2, (hFV q.1 hq.1.1.1).2⟩
    have h3 : (P'.card : ℝ) ≤ 64 * ((P'.image Prod.fst).card : ℝ) := by exact_mod_cast h1
    nlinarith
  have hlow : -(4000 * K * r ^ 2) ≤ ∑ X ∈ Xr, S.gam X := by
    rw [hsplit]
    have : -(K * (P.filter (fun q => r - 3 ≤ ‖q.1‖)).card) ≥ -(K * (64 * (125 * r ^ 2))) := by
      have := mul_le_mul_of_nonneg_left hcount hK0
      linarith
    linarith
  linarith

end CellSystem

end Kepler
