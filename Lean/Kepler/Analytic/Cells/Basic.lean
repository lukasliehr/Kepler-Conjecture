import Kepler.Analytic.Main

/-!
# Sections 4 and 5: the cells, in the form used by the accounting

The text cuts space into Marchal cells (Section 4). Theorem `G` (Section 5) uses only the following data of the
cells of a saturated packing `V`, collected in `CellSystem V`:

* the cells, measurable sets that overlap in null sets (Lemma `cell-partition` (3)), finitely many in a bounded
  set;
* the vertex set of a cell `X` is `V ∩ X` (Lemma `cell-partition` (4)), and `X ⊆ B̄(v, 3)` for every vertex `v`;
* the solid angle `sol X v ≥ 0` of `X` at a vertex and the dihedral angle `dih X u v ≥ 0` along an edge, with the
  angle sums of Lemma `angle-sums`: `Σ_{X ∋ v} sol X v = 4π`, `Σ_{X ∋ u, v} dih X u v ≤ 2π`;
* a bound on the number of cells at a vertex (the cells at `v` are given by lists of points of `V` near `v`).

Definitions: `γ(X, L)` (`gam`, equation `gamma` of the text; the sum over the edges is written as a sum over the
ordered pairs, which counts every edge twice), the critical pairs (`Crit`, `ECo`), `wt`, `β` (`beta`) and the
cluster sum `Γ(e)` (`Gam`) of Section 5.2.

`β` is defined with the condition that the four edges other than `e` and its opposite edge `e'` are subcritical
(`BetaPair`): this is the form in which Section 5.7 uses it (the text's Section 5.2 does not state this
condition); Theorem `G` needs only `Σ_{e ∈ EC(X)} β(e, X) = 0` (`sum_ECo_beta`).

Also here: Lemma `count` (2) for the shell `r - 3 ≤ |v| < r` (`card_shell_le`).
-/

namespace Kepler

open MeasureTheory Metric
open scoped Real

namespace Cells

/-- `h₋ = 1.2317544…` (Section 1). -/
noncomputable abbrev hm : ℝ := Kepler.Nonlinear.hminus

/-- `h₊ = 1.3254` (Section 1). -/
noncomputable def hp : ℝ := 1.3254

theorem hm_eq : hm = 1.2317544220903043901 := rfl

theorem hp_eq : hp = 1.3254 := rfl

/-- A pair of points at a *critical* distance: `h = |u - v| / 2 ∈ [h₋, h₊]`. -/
abbrev Crit (u v : R3) : Prop := hm ≤ dist u v / 2 ∧ dist u v / 2 ≤ hp

/-- A pair of points at a *subcritical* distance: `|u - v| / 2 < h₋`. -/
abbrev Sub (u v : R3) : Prop := dist u v / 2 < hm

theorem crit_comm {u v : R3} : Crit u v ↔ Crit v u := by
  simp only [Crit, dist_comm]

theorem sub_comm {u v : R3} : Sub u v ↔ Sub v u := by
  simp only [Sub, dist_comm]

end Cells

open Cells

/-- **The cells of a saturated packing**, with the properties of Section 4 that the accounting of Section 5 uses.
`verts X` is the vertex set `V(X)`, `sol X v` the solid angle of `X` at the vertex `v`, `dih X u v` the dihedral
angle of `X` along the edge `uv`. -/
structure CellSystem (V : Set R3) where
  /-- the cells (the Marchal cells of positive measure) -/
  cells : Set (Set R3)
  /-- the vertex set of a cell -/
  verts : Set R3 → Finset R3
  /-- the solid angle of a cell at a vertex -/
  sol : Set R3 → R3 → ℝ
  /-- the dihedral angle of a cell along an edge -/
  dih : Set R3 → R3 → R3 → ℝ
  /-- Lemma `cell-partition` (4): `V ∩ X = V(X)` -/
  verts_eq : ∀ X ∈ cells, (verts X : Set R3) = V ∩ X
  measurableSet : ∀ X ∈ cells, MeasurableSet X
  /-- Lemma `cell-partition` (3): different cells overlap in a null set -/
  aedisjoint : ∀ X ∈ cells, ∀ Y ∈ cells, X ≠ Y → volume (X ∩ Y) = 0
  /-- only finitely many cells lie in a ball -/
  finite_sub : ∀ r : ℝ, {X ∈ cells | X ⊆ ball (0 : R3) r}.Finite
  /-- Lemma `cell-partition` (4): `X ⊆ B̄(v, 3)` for every vertex `v` of `X` -/
  sub_closedBall : ∀ X ∈ cells, ∀ v ∈ V ∩ X, X ⊆ closedBall v 3
  /-- a bound on the number of cells at a vertex -/
  card_le : ∃ N : ℕ, ∀ v ∈ V, ∀ F : Finset (Set R3), (∀ X ∈ F, X ∈ cells ∧ v ∈ X) → F.card ≤ N
  sol_nonneg : ∀ X ∈ cells, ∀ v ∈ V ∩ X, 0 ≤ sol X v
  dih_nonneg : ∀ X ∈ cells, ∀ u ∈ V ∩ X, ∀ v ∈ V ∩ X, u ≠ v → 0 ≤ dih X u v
  dih_symm : ∀ X ∈ cells, ∀ u ∈ V ∩ X, ∀ v ∈ V ∩ X, dih X u v = dih X v u
  /-- Lemma `angle-sums`: the solid angles at a point of `V` add up to `4π` -/
  sol_sum : ∀ v ∈ V, ∀ F : Finset (Set R3), (F : Set (Set R3)) = {X ∈ cells | v ∈ X} →
    ∑ X ∈ F, sol X v = 4 * π
  /-- Lemma `angle-sums`: the dihedral angles along an edge add up to (at most) `2π` -/
  dih_sum : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ F : Finset (Set R3), (F : Set (Set R3)) = {X ∈ cells | u ∈ X ∧ v ∈ X} →
    ∑ X ∈ F, dih X u v ≤ 2 * π

namespace CellSystem

variable {V : Set R3} (S : CellSystem V)

/-! ## The functional `γ` and the cluster sums -/

/-- The total solid angle `tsol(X) = Σ_{v ∈ V(X)} sol(X, v)`. -/
noncomputable def tsol (X : Set R3) : ℝ := ∑ v ∈ S.verts X, S.sol X v

/-- `Σ` over the ordered pairs of distinct vertices of `dih · L(h)` (twice the sum over the edges). -/
noncomputable def edgeSum (X : Set R3) : ℝ :=
  ∑ q ∈ (S.verts X).offDiag, S.dih X q.1 q.2 * Lfun (dist q.1 q.2 / 2)

/-- **`γ(X, L) = vol X - (2 m₁/π) tsol(X) + (8 m₂/π) Σ_{e ∈ E(X)} dih(X, e) L(h(e))`** (equation `gamma`). -/
noncomputable def gam (X : Set R3) : ℝ :=
  (volume X).toReal - 2 * Ineq.mm1 / π * S.tsol X + 4 * Ineq.mm2 / π * S.edgeSum X

/-- The critical edges of `X`, as ordered pairs (every edge twice). -/
noncomputable def ECo (X : Set R3) : Finset (R3 × R3) := (S.verts X).offDiag.filter fun q => Crit q.1 q.2

/-- `wt(X) = 1 / card EC(X)`. -/
noncomputable def wt (X : Set R3) : ℝ := 2 / ((S.ECo X).card : ℝ)

/-- `(u, v)` and `(c, d)` are the two critical edges of a `β`-cell `X`: they are opposite, and the other four edges
are subcritical. -/
abbrev BetaPair (X : Set R3) (u v c d : R3) : Prop :=
  S.verts X = {u, v, c, d} ∧ u ≠ v ∧ u ≠ c ∧ u ≠ d ∧ v ≠ c ∧ v ≠ d ∧ c ≠ d ∧
    Crit u v ∧ Crit c d ∧ Sub u c ∧ Sub u d ∧ Sub v c ∧ Sub v d

/-- `β(e, X) = β₀(h(e)) - β₀(h(e'))` for a `β`-cell with critical edges `e = uv` and `e'`, and `0` otherwise
(`β₀` is the function `bump` of the list). The sum runs over the two orderings of `e'`. -/
noncomputable def beta (X : Set R3) (u v : R3) : ℝ :=
  ∑ q ∈ (S.verts X).offDiag,
    if S.BetaPair X u v q.1 q.2 then (Ineq.bump (dist u v / 2) - Ineq.bump (dist q.1 q.2 / 2)) / 2 else 0

/-- The cluster sum `Γ(e) = Σ_{X ∈ CL(e)} (γ(X, L) wt(X) + β(e, X))` of the edge `e = uv`. -/
noncomputable def Gam (u v : R3) : ℝ :=
  ∑ᶠ X ∈ {X ∈ S.cells | u ∈ X ∧ v ∈ X}, (S.gam X * S.wt X + S.beta X u v)

/-! ## Elementary properties -/

theorem mem_verts {X : Set R3} (hX : X ∈ S.cells) {v : R3} : v ∈ S.verts X ↔ v ∈ V ∧ v ∈ X := by
  rw [← Finset.mem_coe, S.verts_eq X hX]
  rfl

theorem finite_cells_mem {v : R3} (hv : v ∈ V) : {X ∈ S.cells | v ∈ X}.Finite := by
  refine (S.finite_sub (‖v‖ + 4)).subset ?_
  rintro X ⟨hX, hvX⟩
  refine ⟨hX, fun x hx => ?_⟩
  have h := S.sub_closedBall X hX v ⟨hv, hvX⟩ hx
  rw [mem_closedBall] at h
  rw [mem_ball, dist_zero_right]
  have := norm_le_norm_add_norm_sub' x v
  rw [← dist_eq_norm] at this
  linarith

theorem sol_le {X : Set R3} (hX : X ∈ S.cells) {v : R3} (hv : v ∈ S.verts X) : S.sol X v ≤ 4 * π := by
  rw [S.mem_verts hX] at hv
  have hfin := S.finite_cells_mem hv.1
  have h := S.sol_sum v hv.1 hfin.toFinset hfin.coe_toFinset
  rw [← h]
  refine Finset.single_le_sum (f := fun Y => S.sol Y v) (fun Y hY => ?_) ?_
  · rw [Set.Finite.mem_toFinset] at hY
    exact S.sol_nonneg Y hY.1 v ⟨hv.1, hY.2⟩
  · rw [Set.Finite.mem_toFinset]
    exact ⟨hX, hv.2⟩

theorem tsol_nonneg {X : Set R3} (hX : X ∈ S.cells) : 0 ≤ S.tsol X :=
  Finset.sum_nonneg fun v hv => S.sol_nonneg X hX v ((S.mem_verts hX).mp hv)

theorem edgeSum_nonneg {X : Set R3} (hX : X ∈ S.cells) : 0 ≤ S.edgeSum X := by
  refine Finset.sum_nonneg fun q hq => ?_
  rw [Finset.mem_offDiag] at hq
  exact mul_nonneg (S.dih_nonneg X hX q.1 ((S.mem_verts hX).mp hq.1) q.2 ((S.mem_verts hX).mp hq.2.1) hq.2.2)
    (Lfun_nonneg _)

/-- `γ(X, L) ≥ -(2 m₁/π) tsol(X)`. -/
theorem gam_ge {X : Set R3} (hX : X ∈ S.cells) : -(2 * Ineq.mm1 / π * S.tsol X) ≤ S.gam X := by
  have h1 := S.edgeSum_nonneg hX
  have h2 : 0 ≤ 4 * Ineq.mm2 / π := by have := mm2_pos; positivity
  have h3 : (0 : ℝ) ≤ (volume X).toReal := ENNReal.toReal_nonneg
  unfold gam
  nlinarith [mul_nonneg h2 h1]

theorem card_verts_le (hV : IsPacking V) {X : Set R3} (hX : X ∈ S.cells) : ((S.verts X).card : ℝ) ≤ 64 := by
  rcases (S.verts X).eq_empty_or_nonempty with h | ⟨v, hv⟩
  · rw [h, Finset.card_empty, Nat.cast_zero]
    norm_num
  have hv' := (S.mem_verts hX).mp hv
  have h := card_le_of_packing hV v (by norm_num : (0 : ℝ) ≤ 3) (S.verts X) (fun w hw => by
    have hw' := (S.mem_verts hX).mp hw
    exact ⟨hw'.1, S.sub_closedBall X hX v hv' hw'.2⟩)
  norm_num at h
  exact_mod_cast h

/-- `tsol(X) ≤ 256 π`. -/
theorem tsol_le (hV : IsPacking V) {X : Set R3} (hX : X ∈ S.cells) : S.tsol X ≤ 256 * π := by
  have h1 : S.tsol X ≤ ∑ _v ∈ S.verts X, 4 * π := Finset.sum_le_sum fun v hv => S.sol_le hX hv
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have h2 := S.card_verts_le hV hX
  have := Real.pi_pos
  nlinarith

theorem mem_ECo {X : Set R3} {q : R3 × R3} :
    q ∈ S.ECo X ↔ q.1 ∈ S.verts X ∧ q.2 ∈ S.verts X ∧ q.1 ≠ q.2 ∧ Crit q.1 q.2 := by
  unfold ECo
  rw [Finset.mem_filter, Finset.mem_offDiag]
  tauto

theorem swap_mem_ECo {X : Set R3} {q : R3 × R3} (h : q ∈ S.ECo X) : q.swap ∈ S.ECo X := by
  rw [mem_ECo] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.1.symm, crit_comm.mp h.2.2.2⟩

theorem two_le_card_ECo {X : Set R3} (h : (S.ECo X).Nonempty) : 2 ≤ (S.ECo X).card := by
  obtain ⟨q, hq⟩ := h
  have hne : q ≠ q.swap := by
    intro h
    have := ((S.mem_ECo).mp hq).2.2.1
    exact this (congrArg Prod.fst h)
  have hsub : ({q, q.swap} : Finset (R3 × R3)) ⊆ S.ECo X := by
    intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hq
    · exact S.swap_mem_ECo hq
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hne] at this

theorem wt_nonneg (X : Set R3) : 0 ≤ S.wt X := by
  unfold wt
  positivity

theorem wt_le_one {X : Set R3} (h : (S.ECo X).Nonempty) : S.wt X ≤ 1 := by
  unfold wt
  have h2 : (2 : ℝ) ≤ (S.ECo X).card := by exact_mod_cast S.two_le_card_ECo h
  rw [div_le_one (by linarith)]
  exact h2

theorem sum_ECo_wt {X : Set R3} (h : (S.ECo X).Nonempty) : ∑ _q ∈ S.ECo X, S.wt X = 2 := by
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold wt
  have h2 : (0 : ℝ) < (S.ECo X).card := by exact_mod_cast Finset.card_pos.mpr h
  field_simp

/-! ## `β` -/

theorem betaPair_symm {X : Set R3} {u v c d : R3} (h : S.BetaPair X u v c d) : S.BetaPair X c d u v := by
  obtain ⟨hV, h1, h2, h3, h4, h5, h6, hc1, hc2, s1, s2, s3, s4⟩ := h
  refine ⟨?_, h6, h2.symm, h4.symm, h3.symm, h5.symm, h1, hc2, hc1, sub_comm.mp s1, sub_comm.mp s3,
    sub_comm.mp s2, sub_comm.mp s4⟩
  rw [hV]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem beta_eq_zero_of_not_crit {X : Set R3} {u v : R3} (h : ¬ Crit u v) : S.beta X u v = 0 := by
  unfold beta
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [if_neg]
  intro hb
  exact h hb.2.2.2.2.2.2.2.1

/-- **`Σ_{e ∈ E(X)} β(e, X) = 0`.** -/
theorem sum_offDiag_beta (X : Set R3) : ∑ p ∈ (S.verts X).offDiag, S.beta X p.1 p.2 = 0 := by
  set s := (S.verts X).offDiag
  set f : R3 × R3 → ℝ := fun p => Ineq.bump (dist p.1 p.2 / 2)
  set A : ℝ := ∑ p ∈ s, ∑ q ∈ s, if S.BetaPair X p.1 p.2 q.1 q.2 then (f p - f q) / 2 else 0 with hA
  have hbeta : ∑ p ∈ s, S.beta X p.1 p.2 = A := rfl
  have hswap : A = ∑ q ∈ s, ∑ p ∈ s, if S.BetaPair X p.1 p.2 q.1 q.2 then (f p - f q) / 2 else 0 :=
    Finset.sum_comm
  have hneg : A = -A := by
    conv_rhs => rw [hswap]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : S.BetaPair X p.1 p.2 q.1 q.2
    · rw [if_pos h, if_pos (S.betaPair_symm h)]
      ring
    · rw [if_neg h, if_neg (fun h' => h (S.betaPair_symm h')), neg_zero]
  rw [hbeta]
  linarith

theorem sum_ECo_beta (X : Set R3) : ∑ p ∈ S.ECo X, S.beta X p.1 p.2 = 0 := by
  rw [← S.sum_offDiag_beta X]
  unfold ECo
  rw [Finset.sum_filter_of_ne]
  intro p _ hp
  by_contra hc
  exact hp (S.beta_eq_zero_of_not_crit hc)

/-- `β₀ ≤ 0.005`, and `β₀(h) ≥ 0` for `h ∈ [h₋, h₊]`. -/
theorem bump_le (h : ℝ) : Ineq.bump h ≤ 0.005 := by
  unfold Ineq.bump
  have : 0 ≤ (h - 1.26) ^ 2 / 0.00427716 := by positivity
  linarith

theorem bump_nonneg {h : ℝ} (h1 : hm ≤ h) (h2 : h ≤ hp) : 0 ≤ Ineq.bump h := by
  unfold Ineq.bump
  rw [hm_eq] at h1
  rw [hp_eq] at h2
  have : (h - 1.26) ^ 2 ≤ 0.00427716 := by nlinarith
  have : (h - 1.26) ^ 2 / 0.00427716 ≤ 1 := by rw [div_le_one (by norm_num)]; exact this
  linarith

theorem beta_ge {X : Set R3} {u v : R3} :
    -(0.0025 * ((S.verts X).offDiag.card : ℝ)) ≤ S.beta X u v := by
  unfold beta
  have : ∑ _q ∈ (S.verts X).offDiag, (-0.0025 : ℝ) = -(0.0025 * ((S.verts X).offDiag.card : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [← this]
  refine Finset.sum_le_sum fun q _ => ?_
  split_ifs with h
  · have h1 := bump_nonneg h.2.2.2.2.2.2.2.1.1 h.2.2.2.2.2.2.2.1.2
    have h2 := bump_le (dist q.1 q.2 / 2)
    linarith
  · norm_num

theorem beta_ge' (hV : IsPacking V) {X : Set R3} (hX : X ∈ S.cells) {u v : R3} : -11 ≤ S.beta X u v := by
  have h1 := S.beta_ge (X := X) (u := u) (v := v)
  have h2 := S.card_verts_le hV hX
  have h3 : ((S.verts X).offDiag.card : ℝ) ≤ ((S.verts X).card : ℝ) ^ 2 := by
    have : (S.verts X).offDiag.card ≤ (S.verts X).card * (S.verts X).card := by
      rw [Finset.offDiag_card]
      exact Nat.sub_le _ _
    calc ((S.verts X).offDiag.card : ℝ) ≤ ((S.verts X).card * (S.verts X).card : ℕ) := by exact_mod_cast this
      _ = ((S.verts X).card : ℝ) ^ 2 := by push_cast; ring
  have h4 : ((S.verts X).card : ℝ) ^ 2 ≤ 64 ^ 2 := by
    have : (0 : ℝ) ≤ (S.verts X).card := Nat.cast_nonneg _
    nlinarith
  nlinarith

end CellSystem

/-! ## Lemma `count` (2) -/

namespace Cells

theorem vol_ball_toReal (x : R3) {R : ℝ} (hR : 0 ≤ R) : (volume (ball x R)).toReal = R ^ 3 * (π * 4 / 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal (by positivity)]

/-- **Lemma `count` (2)**: a packing has at most `125 r²` points in the shell `r - 3 ≤ |v| < r` (`r ≥ 1`). -/
theorem card_shell_le {V : Set R3} (hV : IsPacking V) {r : ℝ} (hr : 1 ≤ r) (F : Finset R3)
    (hF : ∀ v ∈ F, v ∈ V ∧ r - 3 ≤ ‖v‖ ∧ ‖v‖ < r) : (F.card : ℝ) ≤ 125 * r ^ 2 := by
  rcases lt_or_ge r 4 with h4 | h4
  · have h := card_le_of_packing hV 0 (by linarith : (0 : ℝ) ≤ r) F (fun v hv => by
      refine ⟨(hF v hv).1, ?_⟩
      rw [mem_closedBall, dist_zero_right]
      exact (hF v hv).2.2.le)
    have h5 : (r + 1) ^ 3 ≤ 125 := by
      have : r + 1 ≤ 5 := by linarith
      have h0 : 0 ≤ r + 1 := by linarith
      calc (r + 1) ^ 3 ≤ 5 ^ 3 := by gcongr
        _ = 125 := by norm_num
    nlinarith
  -- the unit balls around the points of `F` and the ball `B(0, r - 4)` are disjoint, inside `B(0, r + 1)`
  set U := ⋃ v ∈ F, ball v 1 with hUdef
  have hdisj : Set.PairwiseDisjoint (F : Set R3) (fun v => ball v 1) := fun u hu v hv huv =>
    disjoint_ball_of_packing hV (hF u hu).1 (hF v hv).1 huv
  have hU : volume U = ∑ v ∈ F, volume (ball v 1) :=
    measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
  have hd : Disjoint U (ball (0 : R3) (r - 4)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [hUdef, Set.mem_iUnion₂] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    rw [mem_ball] at hxv hx'
    rw [dist_zero_right] at hx'
    have h1 := (hF v hv).2.1
    have h2 := norm_le_norm_add_norm_sub' v x
    rw [← dist_eq_norm, dist_comm] at h2
    linarith
  have hsub : U ∪ ball (0 : R3) (r - 4) ⊆ ball 0 (r + 1) := by
    intro x hx
    rcases hx with hx | hx
    · rw [hUdef, Set.mem_iUnion₂] at hx
      obtain ⟨v, hv, hxv⟩ := hx
      rw [mem_ball] at hxv ⊢
      rw [dist_zero_right]
      have h1 := (hF v hv).2.2
      have h2 := norm_le_norm_add_norm_sub' x v
      rw [← dist_eq_norm] at h2
      linarith
    · exact ball_subset_ball (by linarith) hx
  have hmeas := measure_union (μ := volume) hd (measurableSet_ball (x := (0 : R3)) (ε := r - 4))
  have hle : volume U + volume (ball (0 : R3) (r - 4)) ≤ volume (ball (0 : R3) (r + 1)) := by
    rw [← hmeas]
    exact measure_mono hsub
  rw [hU] at hle
  simp only [volume_ball_one, Finset.sum_const, nsmul_eq_mul] at hle
  have hfin : volume (ball (0 : R3) (r + 1)) ≠ ⊤ := measure_ball_lt_top.ne
  have h5 := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_add (by simp [ENNReal.mul_eq_top]) measure_ball_lt_top.ne, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), vol_ball_toReal 0 (by linarith : (0 : ℝ) ≤ r - 4),
    vol_ball_toReal 0 (by linarith : (0 : ℝ) ≤ r + 1)] at h5
  have hpos : (0 : ℝ) < π * 4 / 3 := by positivity
  have h6 : (F.card : ℝ) + (r - 4) ^ 3 ≤ (r + 1) ^ 3 := by
    have : ((F.card : ℝ) + (r - 4) ^ 3) * (π * 4 / 3) ≤ (r + 1) ^ 3 * (π * 4 / 3) := by linarith
    exact le_of_mul_le_mul_right this hpos
  nlinarith

end Cells

end Kepler
