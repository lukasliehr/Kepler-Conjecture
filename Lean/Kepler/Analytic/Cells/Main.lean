import Kepler.Analytic.Cells.TheoremG
import Kepler.Analytic.Cells.ClusterProof

/-!
# Sections 4 and 5: `NegligibleG` from the Marchal cells and the cell inequalities

* `CellSystem.Shapes`: Lemma `gamma-formulas` for the cells (a cell has at most four vertices; the volume and solid
  angles of 1- and 2-cells; `γ` of 3- and 4-cells is `γ₃`, `γ₄` of their edge lengths, with the bounds on the
  edges, `Δ > 0` and the circumradius).
* `CellSystem.Clusters`: Lemma `wedges` (with Lemma `23cell` and "Cells of a cluster" of Section 5.7): the cells
  around a critical edge are 2-cells only, or they are described by valid `ClusterData` whose contributions add up to
  `Γ(e)`.
* `cluster1`, `cluster2`: **Theorem `cluster`** from these and the claims `CellClaims` (Computations `TSKAJXY` and
  `cluster`).
* **`negligibleG_of`**: `MarchalCells → CellClaims → NegligibleG`, where `MarchalCells` says that every saturated
  packing has a `CellSystem` with `Shapes` and `Clusters` (the content of Section 4 and of Lemmas `gamma-formulas`,
  `wedges`, `23cell`).
-/

namespace Kepler

open MeasureTheory Metric
open scoped Real
open Cells

namespace CellSystem

variable {V : Set R3} (S : CellSystem V)

/-- **Lemma `gamma-formulas`** for the cells of a `CellSystem`. -/
structure Shapes : Prop where
  /-- a cell has at most four vertices -/
  card_le : ∀ X ∈ S.cells, (S.verts X).card ≤ 4
  /-- (2) a 1-cell is a cone truncated by the sphere of radius `√2` about its vertex -/
  one : ∀ X ∈ S.cells, ∀ v : R3, S.verts X = {v} → (volume X).toReal = 2 * Real.sqrt 2 / 3 * S.sol X v
  /-- (3) a 2-cell with edge `y` and angle `α`: the part `α / 2π` of the double cone over the rim circle -/
  two : ∀ X ∈ S.cells, ∀ u v : R3, u ≠ v → S.verts X = {u, v} →
    2 ≤ dist u v ∧ dist u v < Ineq.sqrt8 ∧
      (volume X).toReal = S.dih X u v * ((8 - dist u v ^ 2) * dist u v / 24) ∧
      S.sol X u = S.dih X u v * (1 - dist u v / Ineq.sqrt8) ∧
      S.sol X v = S.dih X u v * (1 - dist u v / Ineq.sqrt8)
  /-- (4) a 3-cell: `γ = γ₃` of its triangle, whose sides lie in `[2, √8)` and whose circumradius is `< √2` -/
  three : ∀ X ∈ S.cells, (S.verts X).card = 3 → ∃ u0 u1 u2 : R3, S.verts X = {u0, u1, u2} ∧
    2 ≤ dist u1 u2 ∧ dist u1 u2 < Ineq.sqrt8 ∧ 2 ≤ dist u0 u2 ∧ dist u0 u2 < Ineq.sqrt8 ∧
    2 ≤ dist u0 u1 ∧ dist u0 u1 < Ineq.sqrt8 ∧ eta (dist u1 u2) (dist u0 u2) (dist u0 u1) < Real.sqrt 2 ∧
    S.gam X = gamma3 (dist u1 u2) (dist u0 u2) (dist u0 u1)
  /-- (5) a 4-cell: `γ = γ₄` of its edge lengths (numbered as in Section 2), which lie in `[2, √8)`, with `Δ > 0` and
  circumradius `< √2` -/
  four : ∀ X ∈ S.cells, (S.verts X).card = 4 → ∃ v0 v1 v2 v3 : R3, S.verts X = {v0, v1, v2, v3} ∧
    2 ≤ dist v1 v0 ∧ dist v1 v0 < Ineq.sqrt8 ∧ 2 ≤ dist v2 v0 ∧ dist v2 v0 < Ineq.sqrt8 ∧
    2 ≤ dist v3 v0 ∧ dist v3 v0 < Ineq.sqrt8 ∧ 2 ≤ dist v3 v2 ∧ dist v3 v2 < Ineq.sqrt8 ∧
    2 ≤ dist v3 v1 ∧ dist v3 v1 < Ineq.sqrt8 ∧ 2 ≤ dist v2 v1 ∧ dist v2 v1 < Ineq.sqrt8 ∧
    0 < delta (dist v1 v0) (dist v2 v0) (dist v3 v0) (dist v3 v2) (dist v3 v1) (dist v2 v1) ∧
    rad2 (dist v1 v0) (dist v2 v0) (dist v3 v0) (dist v3 v2) (dist v3 v1) (dist v2 v1) < 2 ∧
    S.gam X = gamma4 (dist v1 v0) (dist v2 v0) (dist v3 v0) (dist v3 v2) (dist v3 v1) (dist v2 v1)

/-- **Lemma `wedges`** (with Lemma `23cell` and the paragraph "Cells of a cluster" of Section 5.7): around a
critical edge `u₀u₁` the cells are all 2-cells, or they are described by valid data of a cluster whose
contributions add up to `Γ(e)`. -/
def Clusters : Prop :=
  ∀ u0 ∈ V, ∀ u1 ∈ V, u0 ≠ u1 → Crit u0 u1 →
    (∀ X ∈ S.cells, u0 ∈ X → u1 ∈ X → (S.verts X).card = 2) ∨
      ∃ D : ClusterData, D.Valid ∧ D.y1 = dist u0 u1 ∧ S.Gam u0 u1 = ∑ i ∈ Finset.range D.n, D.g i

/-! ## Theorem `cluster` -/

theorem crit_iff (u v : R3) : Crit u v ↔ CritY (dist u v) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

theorem not_crit_of_ECo_empty {X : Set R3} (h : S.ECo X = ∅) {u v : R3} (hu : u ∈ S.verts X)
    (hv : v ∈ S.verts X) (huv : u ≠ v) : ¬ CritY (dist u v) := by
  intro hc
  have : (u, v) ∈ S.ECo X := (S.mem_ECo).mpr ⟨hu, hv, huv, (crit_iff u v).mpr hc⟩
  rw [h] at this
  exact Finset.notMem_empty _ this

/-- `γ` of a 2-cell is `α t(y)`. -/
theorem gam_two {X : Set R3} (hX : X ∈ S.cells) {u v : R3} (huv : u ≠ v) (hV : S.verts X = {u, v})
    (hsh : S.Shapes) : S.gam X = S.dih X u v * tfun (dist u v) := by
  obtain ⟨-, -, hvol, hsu, hsv⟩ := hsh.two X hX u v huv hV
  have hu : u ∈ V ∩ X := (S.mem_verts hX).mp (by rw [hV]; simp)
  have hv : v ∈ V ∩ X := (S.mem_verts hX).mp (by rw [hV]; simp)
  have hsym := S.dih_symm X hX u hu v hv
  have htsol : S.tsol X = S.sol X u + S.sol X v := by
    unfold tsol
    rw [hV, Finset.sum_pair huv]
  have hoff : (S.verts X).offDiag = {(u, v), (v, u)} := by
    rw [hV]
    ext q
    simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) h3
      · left; exact Prod.ext h1 h2
      · right; exact Prod.ext h1 h2
      · exact absurd (h1.trans h2.symm) h3
    · rintro (h | h) <;> rw [h]
      · exact ⟨Or.inl rfl, Or.inr rfl, huv⟩
      · exact ⟨Or.inr rfl, Or.inl rfl, huv.symm⟩
  have hne : (u, v) ≠ (v, u) := fun h => huv (congrArg Prod.fst h)
  have hedge : S.edgeSum X = 2 * (S.dih X u v * Lfun (dist u v / 2)) := by
    unfold edgeSum
    rw [hoff, Finset.sum_pair hne]
    simp only
    rw [← hsym, dist_comm v u]
    ring
  unfold gam
  rw [htsol, hedge, hvol, hsu, hsv]
  unfold tfun
  ring

/-- **Theorem `cluster` (1)**: `γ(X, L) ≥ 0` for every cell without critical edges. -/
theorem cluster1 (hsh : S.Shapes) (h3 : ClaimTSK3) (h4 : ClaimTSK4) : S.ClusterIneq1 := by
  intro X hX hE
  have hcard := hsh.card_le X hX
  have hm1 := mm1_pos
  have hpi := Real.pi_pos
  interval_cases hc : (S.verts X).card
  · -- no vertex
    rw [Finset.card_eq_zero] at hc
    unfold gam tsol edgeSum
    rw [hc]
    simp only [Finset.sum_empty, Finset.offDiag_empty, mul_zero, sub_zero, add_zero]
    exact ENNReal.toReal_nonneg
  · -- a 1-cell
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
    have hvX : v ∈ V ∩ X := (S.mem_verts hX).mp (by rw [hv]; simp)
    have hsol := S.sol_nonneg X hX v hvX
    have hvol := hsh.one X hX v hv
    have h2 := two_mm1_div_pi_lt
    unfold gam tsol edgeSum
    rw [hv, hvol]
    simp only [Finset.sum_singleton, Finset.offDiag_singleton, Finset.sum_empty, mul_zero, add_zero]
    nlinarith
  · -- a 2-cell
    obtain ⟨u, v, huv, hV⟩ := Finset.card_eq_two.mp hc
    obtain ⟨hy1, hy2, -⟩ := hsh.two X hX u v huv hV
    rw [S.gam_two hX huv hV hsh]
    have hu : u ∈ V ∩ X := (S.mem_verts hX).mp (by rw [hV]; simp)
    have hv : v ∈ V ∩ X := (S.mem_verts hX).mp (by rw [hV]; simp)
    exact mul_nonneg (S.dih_nonneg X hX u hu v hv huv) (tfun_nonneg' hy1 hy2.le)
  · -- a 3-cell
    obtain ⟨u0, u1, u2, hV, a1, a2, b1, b2, c1, c2, heta, hgam⟩ := hsh.three X hX hc
    have hmem : ∀ w, w ∈ ({u0, u1, u2} : Finset R3) → w ∈ S.verts X := fun w hw => by rw [hV]; exact hw
    have hd : ∀ p q : R3, 2 ≤ dist p q → p ≠ q := by
      intro p q hpq h
      rw [h, dist_self] at hpq
      norm_num at hpq
    have hne : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 := ⟨hd _ _ c1, hd _ _ b1, hd _ _ a1⟩
    rw [hgam]
    exact h3 _ _ _ a1 a2 b1 b2 c1 c2 heta
      (S.not_crit_of_ECo_empty hE (hmem _ (by simp)) (hmem _ (by simp)) hne.2.2)
      (S.not_crit_of_ECo_empty hE (hmem _ (by simp)) (hmem _ (by simp)) hne.2.1)
      (S.not_crit_of_ECo_empty hE (hmem _ (by simp)) (hmem _ (by simp)) hne.1)
  · -- a 4-cell
    obtain ⟨v0, v1, v2, v3, hV, a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, f1, f2, hΔ, hR, hgam⟩ :=
      hsh.four X hX hc
    have hmem : ∀ w, w ∈ ({v0, v1, v2, v3} : Finset R3) → w ∈ S.verts X := fun w hw => by rw [hV]; exact hw
    have hne : ∀ p q : R3, p ∈ S.verts X → q ∈ S.verts X → 2 ≤ dist p q → p ≠ q := by
      intro p q _ _ hd hpq
      rw [hpq, dist_self] at hd
      norm_num at hd
    rw [hgam]
    refine h4 _ _ _ _ _ _ a1 a2.le b1 b2.le c1 c2.le d1 d2.le e1 e2.le f1 f2.le ?_ ?_ ?_ ?_ ?_ ?_ hΔ hR
    · exact S.not_crit_of_ECo_empty hE (hmem _ (by simp)) (hmem _ (by simp))
        (hne _ _ (hmem _ (by simp)) (hmem _ (by simp)) a1)
    · exact S.not_crit_of_ECo_empty hE (hmem _ (by simp)) (hmem _ (by simp))
        (hne _ _ (hmem _ (by simp)) (hmem _ (by simp)) b1)
    · exact S.not_crit_of_ECo_empty hE (hmem _ (by simp)) (hmem _ (by simp))
        (hne _ _ (hmem _ (by simp)) (hmem _ (by simp)) c1)
    · exact S.not_crit_of_ECo_empty hE (hmem _ (by simp)) (hmem _ (by simp))
        (hne _ _ (hmem _ (by simp)) (hmem _ (by simp)) d1)
    · exact S.not_crit_of_ECo_empty hE (hmem _ (by simp)) (hmem _ (by simp))
        (hne _ _ (hmem _ (by simp)) (hmem _ (by simp)) e1)
    · exact S.not_crit_of_ECo_empty hE (hmem _ (by simp)) (hmem _ (by simp))
        (hne _ _ (hmem _ (by simp)) (hmem _ (by simp)) f1)

/-- `β = 0` for a cell with fewer than four vertices. -/
theorem beta_eq_zero_of_card {X : Set R3} (h : (S.verts X).card ≠ 4) (u v : R3) : S.beta X u v = 0 := by
  unfold beta
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [if_neg]
  rintro ⟨hV, h1, h2, h3, h4, h5, h6, -⟩
  apply h
  rw [hV, Finset.card_insert_of_notMem (by simp [h1, h2, h3]), Finset.card_insert_of_notMem (by simp [h4, h5]),
    Finset.card_pair h6]

/-- **Theorem `cluster` (2)**: `Γ(e) ≥ 0` for every critical edge. -/
theorem cluster2 (hcl : S.Clusters) (hsh : S.Shapes) (hC : ClusterClaims) : S.ClusterIneq2 := by
  intro u0 hu0 u1 hu1 hne hcrit
  rcases hcl u0 hu0 u1 hu1 hne hcrit with h2 | ⟨D, hD, -, hG⟩
  · -- only 2-cells: every term is `α t(y) wt ≥ 0`
    unfold Gam
    refine finsum_nonneg fun X => finsum_nonneg fun hX => ?_
    obtain ⟨hXc, hX0, hX1⟩ := hX
    have hc := h2 X hXc hX0 hX1
    have h0v : u0 ∈ S.verts X := (S.mem_verts hXc).mpr ⟨hu0, hX0⟩
    have h1v : u1 ∈ S.verts X := (S.mem_verts hXc).mpr ⟨hu1, hX1⟩
    have hV : S.verts X = {u0, u1} := by
      symm
      refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact h0v
        · exact h1v
      · rw [hc, Finset.card_pair hne]
    rw [S.beta_eq_zero_of_card (by rw [hc]; norm_num), add_zero]
    obtain ⟨hy1, hy2, -⟩ := hsh.two X hXc u0 u1 hne hV
    rw [S.gam_two hXc hne hV hsh]
    exact mul_nonneg (mul_nonneg (S.dih_nonneg X hXc u0 ⟨hu0, hX0⟩ u1 ⟨hu1, hX1⟩ hne)
      (tfun_nonneg' hy1 hy2.le)) (S.wt_nonneg X)
  · rw [hG]
    exact ClusterData.sum_g_nonneg hD hC

end CellSystem

/-! ## The reduction -/

/-- **The cell inequalities**: Computation `TSKAJXY` (3- and 4-cells without critical edges) and Computation
`cluster` (Q1)-(Q13), as statements about functions of the edge lengths. -/
structure CellClaims : Prop where
  tsk3 : ClaimTSK3
  tsk4 : ClaimTSK4
  cluster : ClusterClaims

/-- **Section 4** (with Lemmas `gamma-formulas`, `wedges`, `23cell`): every saturated packing has a decomposition
of space into cells with the properties of `CellSystem`, `Shapes` and `Clusters` (the Marchal cells). -/
def MarchalCells : Prop :=
  ∀ V : Set R3, IsPacking V → IsSaturated V → ∃ S : CellSystem V, S.Shapes ∧ S.Clusters

/-- **Theorem `G`**: the Marchal cells and the cell inequalities give `NegligibleG`. -/
theorem negligibleG_of (h4 : MarchalCells) (hC : CellClaims) : NegligibleG := by
  intro V hV hS
  obtain ⟨S, hsh, hcl⟩ := h4 V hV hS
  exact S.negligible_of_cluster hV hS (S.cluster1 hsh hC.tsk3 hC.tsk4) (S.cluster2 hcl hsh hC.cluster)

/-- The Kepler conjecture from the main estimate, the Marchal cells and the cell inequalities. -/
theorem kepler_of_cells (hM : MainEstimate) (h4 : MarchalCells) (hC : CellClaims) : KeplerConjecture :=
  kepler_of_main hM (negligibleG_of h4 hC)

end Kepler
