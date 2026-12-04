import Kepler.Analytic.Tame.Nodes
import Kepler.Analytic.Tame.QuadTab
import Kepler.Analytic.Tame.Sum
import Kepler.Complete.GeomDict
import Kepler.Complete.FromGeom
import Kepler.Complete.GeomTau

/-!
# Theorem `tame` and the link to (C2) and (C3)

For a contravening packing `W` the plane map of `G(W)` (`Kepler.Complete.Geom.pmapOf`) is tame in the sense of
`Kepler.Complete.PMap.TameH` (**`contravening_tameH`**), with the weights `10⁴ τ` (the constants of the list of
Flyspeck are in units of `10⁻⁴` and are at most those of the text, `bOf_le`): the degrees (Lemma `node-types`), the
types and the node bounds (Computation `table`, `node_bounds`), the face bounds (Theorem `main-local` (1)) and the
total (`sum_tau_lt`; the faces at a node have together at most the total weight, `node_sum_le`).

Then the generation produces a tame final graph isomorphic to `G(W)` (`Kepler.Complete.Geom.tame_final_geom`):
**`contravening_final`**. (With `Kepler.Tame.tame_refuted` this graph is isomorphic to a graph of the list whose
linear programs are refuted; that step is in the final assembly, which is built with the generated modules.)
-/

namespace Kepler

open GGraph Classical
open scoped Real

/-! ## Darts at a node -/

section DartsAt

variable {G : GGraph}

theorem darts_at_image (hG : G.Pre) (v : R3) (P : R3 × R3 → Prop) [DecidablePred P] :
    G.darts.filter (fun e => e.1 = v ∧ P e) =
      ((G.nbrs v).filter (fun b => P (v, b))).image (fun b => (v, b)) := by
  ext e
  rw [Finset.mem_filter, Finset.mem_image, mem_darts hG]
  constructor
  · rintro ⟨hE, hv, hP⟩
    refine ⟨e.2, Finset.mem_filter.mpr ⟨G.mem_nbrs.mpr ⟨(hG.edge_mem _ _ hE).2.1, ?_⟩, ?_⟩, ?_⟩
    · rw [← hv]; exact hE
    · have h : (v, e.2) = e := by rw [← hv]
      rw [h]; exact hP
    · rw [← hv]
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨hbN, hP⟩ := Finset.mem_filter.mp hb
    exact ⟨(G.mem_nbrs.mp hbN).2, rfl, hP⟩

theorem card_darts_at (hG : G.Pre) (v : R3) (P : R3 × R3 → Prop) [DecidablePred P] :
    (G.darts.filter (fun e => e.1 = v ∧ P e)).card = ((G.nbrs v).filter (fun b => P (v, b))).card := by
  rw [darts_at_image hG, Finset.card_image_of_injective _ (fun b b' h => (Prod.mk.inj h).2)]

theorem sum_darts_at (hG : G.Pre) (v : R3) (P : R3 × R3 → Prop) [DecidablePred P] (f : R3 × R3 → ℝ) :
    ∑ e ∈ G.darts.filter (fun e => e.1 = v ∧ P e), f e = ∑ b ∈ (G.nbrs v).filter (fun b => P (v, b)), f (v, b) := by
  rw [darts_at_image hG, Finset.sum_image (fun b _ b' _ h => (Prod.mk.inj h).2)]

theorem filter_at_true (v : R3) :
    G.darts.filter (fun e => e.1 = v) = G.darts.filter (fun e => e.1 = v ∧ True) := by
  apply Finset.filter_congr; intro e _; simp

/-- **The faces at a node have together at most the total weight.** -/
theorem node_sum_le (hG : G.Adm) (τ : R3 × R3 → ℝ) (hτ0 : ∀ e ∈ G.darts, 0 ≤ τ e)
    (hstep : ∀ e, G.E e.1 e.2 → τ (G.step e) = τ e) (v : R3) :
    ∑ e ∈ G.darts.filter (fun e => e.1 = v), τ e ≤ ∑ e ∈ G.darts, τ e / G.per e := by
  have hiter : ∀ e, G.E e.1 e.2 → ∀ i, τ (G.step^[i] e) = τ e := by
    intro e he i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hstep _ (iter_dart hG he i), ih]
  have horb : ∀ e, G.E e.1 e.2 → ∑ d ∈ G.orbit e, τ d / G.per d = τ e := by
    intro e he
    have h1 : ∀ d ∈ G.orbit e, τ d / G.per d = τ e / G.per e := by
      intro d hd
      obtain ⟨i, -, rfl⟩ := mem_orbit.mp hd
      rw [hiter e he i, per_iter hG he i]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_orbit hG he, nsmul_eq_mul]
    have : (0 : ℝ) < G.per e := by exact_mod_cast per_pos hG he
    field_simp
  have hinj : Set.InjOn G.orbit (G.darts.filter (fun e => e.1 = v) : Set (R3 × R3)) := by
    intro e he e' he' h
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at he he'
    have hE := (mem_darts hG.pre).mp he.1
    have hE' := (mem_darts hG.pre).mp he'.1
    have hmem : e' ∈ G.orbit e := h ▸ self_mem_orbit hG hE'
    obtain ⟨i, hi, hie⟩ := mem_orbit.mp hmem
    have hw := walk_of_dart hG hE
    have hv : G.vtx e i = G.vtx e 0 := by
      show (G.step^[i] e).1 = (G.step^[0] e).1
      rw [hie]
      simp only [Function.iterate_zero, id]
      rw [he.2, he'.2]
    have h0 := (hw.fan hG).1 i 0 hi (per_pos hG hE) hv
    subst h0
    simpa using hie
  calc ∑ e ∈ G.darts.filter (fun e => e.1 = v), τ e
      = ∑ e ∈ G.darts.filter (fun e => e.1 = v), ∑ d ∈ G.orbit e, τ d / G.per d := by
        apply Finset.sum_congr rfl
        intro e he
        rw [horb e ((mem_darts hG.pre).mp (Finset.mem_filter.mp he).1)]
    _ = ∑ F ∈ (G.darts.filter (fun e => e.1 = v)).image G.orbit, ∑ d ∈ F, τ d / G.per d :=
        (Finset.sum_image (f := fun F => ∑ d ∈ F, τ d / G.per d) hinj).symm
    _ ≤ ∑ F ∈ G.faces, ∑ d ∈ F, τ d / G.per d := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro F hF
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hF
          exact Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp he).1, rfl⟩
        · intro F hF _
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hF
          apply Finset.sum_nonneg
          intro d hd
          exact div_nonneg (hτ0 d (orbit_sub_darts hG ((mem_darts hG.pre).mp he) hd)) (Nat.cast_nonneg _)
    _ = ∑ e ∈ G.darts, τ e / G.per e := (sum_darts hG _).symm

end DartsAt

/-! ## The constants of the list of Flyspeck -/

theorem bOf_le {p q : ℕ} (hp : p ≤ 7) (hq : q ≤ 7) : (Tame.bOf p q : ℝ) ≤ 10000 * bTab p q := by
  interval_cases p <;> interval_cases q
  · rw [show Tame.bOf 0 0 = 15410 from rfl, show bTab 0 0 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 0 1 = 15410 from rfl, show bTab 0 1 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 0 2 = 15410 from rfl, show bTab 0 2 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 0 3 = 6177 from rfl, show bTab 0 3 = 0.618 from rfl]; norm_num
  · rw [show Tame.bOf 0 4 = 9696 from rfl, show bTab 0 4 = 0.97 from rfl]; norm_num
  · rw [show Tame.bOf 0 5 = 15410 from rfl, show bTab 0 5 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 0 6 = 15410 from rfl, show bTab 0 6 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 0 7 = 15410 from rfl, show bTab 0 7 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 1 0 = 15410 from rfl, show bTab 1 0 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 1 1 = 15410 from rfl, show bTab 1 1 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 1 2 = 6557 from rfl, show bTab 1 2 = 0.656 from rfl]; norm_num
  · rw [show Tame.bOf 1 3 = 6176 from rfl, show bTab 1 3 = 0.618 from rfl]; norm_num
  · rw [show Tame.bOf 1 4 = 15410 from rfl, show bTab 1 4 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 1 5 = 15410 from rfl, show bTab 1 5 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 1 6 = 15410 from rfl, show bTab 1 6 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 1 7 = 15410 from rfl, show bTab 1 7 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 2 0 = 15410 from rfl, show bTab 2 0 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 2 1 = 7967 from rfl, show bTab 2 1 = 0.797 from rfl]; norm_num
  · rw [show Tame.bOf 2 2 = 4116 from rfl, show bTab 2 2 = 0.412 from rfl]; norm_num
  · rw [show Tame.bOf 2 3 = 12846 from rfl, show bTab 2 3 = 1.2851 from rfl]; norm_num
  · rw [show Tame.bOf 2 4 = 15410 from rfl, show bTab 2 4 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 2 5 = 15410 from rfl, show bTab 2 5 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 2 6 = 15410 from rfl, show bTab 2 6 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 2 7 = 15410 from rfl, show bTab 2 7 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 3 0 = 15410 from rfl, show bTab 3 0 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 3 1 = 3106 from rfl, show bTab 3 1 = 0.311 from rfl]; norm_num
  · rw [show Tame.bOf 3 2 = 8165 from rfl, show bTab 3 2 = 0.817 from rfl]; norm_num
  · rw [show Tame.bOf 3 3 = 15410 from rfl, show bTab 3 3 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 3 4 = 15410 from rfl, show bTab 3 4 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 3 5 = 15410 from rfl, show bTab 3 5 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 3 6 = 15410 from rfl, show bTab 3 6 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 3 7 = 15410 from rfl, show bTab 3 7 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 4 0 = 3466 from rfl, show bTab 4 0 = 0.347 from rfl]; norm_num
  · rw [show Tame.bOf 4 1 = 3655 from rfl, show bTab 4 1 = 0.366 from rfl]; norm_num
  · rw [show Tame.bOf 4 2 = 15410 from rfl, show bTab 4 2 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 4 3 = 15410 from rfl, show bTab 4 3 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 4 4 = 15410 from rfl, show bTab 4 4 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 4 5 = 15410 from rfl, show bTab 4 5 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 4 6 = 15410 from rfl, show bTab 4 6 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 4 7 = 15410 from rfl, show bTab 4 7 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 5 0 = 395 from rfl, show bTab 5 0 = 0.04 from rfl]; norm_num
  · rw [show Tame.bOf 5 1 = 11354 from rfl, show bTab 5 1 = 1.136 from rfl]; norm_num
  · rw [show Tame.bOf 5 2 = 15410 from rfl, show bTab 5 2 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 5 3 = 15410 from rfl, show bTab 5 3 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 5 4 = 15410 from rfl, show bTab 5 4 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 5 5 = 15410 from rfl, show bTab 5 5 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 5 6 = 15410 from rfl, show bTab 5 6 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 5 7 = 15410 from rfl, show bTab 5 7 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 6 0 = 6854 from rfl, show bTab 6 0 = 0.686 from rfl]; norm_num
  · rw [show Tame.bOf 6 1 = 15410 from rfl, show bTab 6 1 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 6 2 = 15410 from rfl, show bTab 6 2 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 6 3 = 15410 from rfl, show bTab 6 3 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 6 4 = 15410 from rfl, show bTab 6 4 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 6 5 = 15410 from rfl, show bTab 6 5 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 6 6 = 15410 from rfl, show bTab 6 6 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 6 7 = 15410 from rfl, show bTab 6 7 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 7 0 = 14493 from rfl, show bTab 7 0 = 1.450 from rfl]; norm_num
  · rw [show Tame.bOf 7 1 = 15410 from rfl, show bTab 7 1 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 7 2 = 15410 from rfl, show bTab 7 2 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 7 3 = 15410 from rfl, show bTab 7 3 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 7 4 = 15410 from rfl, show bTab 7 4 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 7 5 = 15410 from rfl, show bTab 7 5 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 7 6 = 15410 from rfl, show bTab 7 6 = 1.541 from rfl]; norm_num
  · rw [show Tame.bOf 7 7 = 15410 from rfl, show bTab 7 7 = 1.541 from rfl]; norm_num

theorem dW_le {k : ℕ} (h3 : 3 ≤ k) (h6 : k ≤ 6) : (Tame.dW k : ℝ) ≤ 10000 * dLoc k := by
  interval_cases k
  · rw [show Tame.dW 3 = 0 from rfl]; simp [dLoc]
  · rw [show Tame.dW 4 = 2058 from rfl]; norm_num [dLoc]
  · rw [show Tame.dW 5 = 4819 from rfl]; norm_num [dLoc]
  · rw [show Tame.dW 6 = 7120 from rfl]; norm_num [dLoc]

/-! ## Theorem `tame` -/

variable {W : Finset R3}

theorem pgraph_nonempty (hC : Contravening W) : (pgraph W).N.Nonempty :=
  Finset.card_pos.mp (by have := hC.card13; show 0 < W.card; omega)

set_option maxHeartbeats 1000000 in
/-- **Theorem `tame`**: the plane map of a contravening packing is tame (with the weights `10⁴ τ`). -/
theorem contravening_tameH (hML : MainLocal) (h120 : Ineq.Entry0120) (h116 : Ineq.Entry0116)
    (h011 : Ineq.Entry0011) (h042 : Ineq.Entry0042) (h199 : Ineq.Entry0199) (h226 : Ineq.Entry0226)
    (h096 : Ineq.Entry0096) (h054 : Ineq.Entry0054) (h062 : Ineq.Entry0062) (h334 : Ineq.Entry0334)
    (h202 : Ineq.Entry0202) (h049 : Ineq.Entry0049) (h128 : Ineq.Entry0128) (h025 : Ineq.Entry0025)
    (h123 : Ineq.Entry0123) (h038 : Ineq.Entry0038) (h197 : Ineq.Entry0197) (h109 : Ineq.Entry0109)
    (h099 : Ineq.Entry0099) (h041 : Ineq.Entry0041) (h084 : Ineq.Entry0084) (h051 : Ineq.Entry0051)
    (h204 : Ineq.Entry0204) (h077 : Ineq.Entry0077) (h075 : Ineq.Entry0075) (h076 : Ineq.Entry0076)
    (hC : Contravening W) : (Complete.Geom.pmapOf hC.adm (pgraph_nonempty hC)).TameH := by
  have hA := hC.adm
  have hQ := quadTab hML h120 h116 h011 h042 h199 h226 h096 h054 h062 h334 h202 h049 h128 h025 h123 h038 h197
  set G := pgraph W with hGdef
  -- the face bounds
  have hloc : ∀ e ∈ G.darts, dLoc (G.per e) ≤ tauF G e := by
    intro e he
    have hE := (mem_darts hA.pre).mp he
    obtain ⟨hL, hS, hD⟩ := face_lfan hC hE
    rw [tauF_eq_tauP hA hE]
    exact hML.1 _ _ hL (face_size hC hE) hS hD
  have hτ0 : ∀ e ∈ G.darts, 0 ≤ tauF G e := by
    intro e he
    have h3 := three_le_per hA ((mem_darts hA.pre).mp he)
    have h6 := face_size hC ((mem_darts hA.pre).mp he)
    have := hloc e he
    interval_cases (G.per e) <;> simp only [dLoc] at this <;> linarith
  have hstep : ∀ e, G.E e.1 e.2 → tauF G (G.step e) = tauF G e := fun e he =>
    Complete.Geom.tauF_step hA e he
  have hsumle : ∀ v, ∑ e ∈ G.darts.filter (fun e => e.1 = v), tauF G e < 1.541 := fun v =>
    lt_of_le_of_lt (node_sum_le hA _ hτ0 hstep v) (sum_tau_lt hC)
  -- the counts at a node
  have hper3 : ∀ v, ∀ b ∈ G.nbrs v, 3 ≤ G.per (v, b) := fun v b hb =>
    three_le_per hA (d := (v, b)) ((G.mem_nbrs).mp hb).2
  have cnt : ∀ v (P : R3 × R3 → Prop) [DecidablePred P], (G.darts.filter (fun e => e.1 = v ∧ P e)).card =
      ((G.nbrs v).filter (fun b => P (v, b))).card := fun v P _ => card_darts_at hA.pre v P
  have cnt0 : ∀ v, (G.darts.filter (fun e => e.1 = v)).card = (G.nbrs v).card := by
    intro v
    rw [filter_at_true, cnt v (fun _ => True)]
    congr 1
    apply Finset.filter_true_of_mem
    intro _ _; trivial
  have tri_eq : ∀ v, ((G.nbrs v).filter (fun b => G.per (v, b) ≤ 3)) =
      ((G.nbrs v).filter (fun b => G.per (v, b) = 3)) := by
    intro v
    apply Finset.filter_congr
    intro b hb
    have := hper3 v b hb
    omega
  have sum0 : ∀ v, ∑ e ∈ G.darts.filter (fun e => e.1 = v), tauF G e = ∑ b ∈ G.nbrs v, tauF G (v, b) := by
    intro v
    rw [filter_at_true, sum_darts_at hA.pre v (fun _ => True)]
    congr 1
    apply Finset.filter_true_of_mem
    intro _ _; trivial
  refine Complete.Geom.tameH_of_geom hA (pgraph_nonempty hC) ?_ ?_ ?_ (fun e => 10000 * tauF G e) ?_ ?_ ?_ ?_ ?_
  · -- at least 13 nodes
    exact hC.card13
  · -- the degrees
    intro v hv
    rw [cnt0]
    exact deg_bounds h109 h099 h041 h084 hC hv
  · -- the types: a node with six faces, one larger, is of the type `(5, 0, 1)`
    intro v hv h6 h1
    rw [cnt0] at h6
    rw [cnt v (fun e => 5 ≤ G.per e)] at h1 ⊢
    rw [cnt v (fun e => G.per e ≤ 3), cnt v (fun e => G.per e = 4)]
    rw [tri_eq v]
    by_contra hno
    have hb := (node_bounds hML hQ h109 h099 h041 h084 h051 h204 h077 h075 h076 hC hv).2.2 h6 h1 hno
    have := hsumle v
    rw [sum0 v] at this
    linarith
  · exact fun e he => by show 10000 * tauF G (G.step e) = 10000 * tauF G e; rw [hstep e he]
  · -- the face bounds
    intro e he
    have h3 := three_le_per hA ((mem_darts hA.pre).mp he)
    have h6 := face_size hC ((mem_darts hA.pre).mp he)
    have := hloc e he
    have hd := dW_le h3 h6
    linarith
  · -- the node bounds
    intro v hv hr
    rw [cnt v (fun e => 5 ≤ G.per e)] at hr
    rw [cnt v (fun e => G.per e ≤ 3), cnt v (fun e => G.per e = 4)]
    rw [tri_eq v, filter_at_true, sum_darts_at hA.pre v (fun _ => True)]
    have hdeg := deg_bounds h109 h099 h041 h084 hC hv
    have hb := (node_bounds hML hQ h109 h099 h041 h084 h051 h204 h077 h075 h076 hC hv).1 hr
    have hp : ((G.nbrs v).filter (fun b => G.per (v, b) = 3)).card ≤ 7 :=
      le_trans (Finset.card_filter_le _ _) hdeg.2
    have hq : ((G.nbrs v).filter (fun b => G.per (v, b) = 4)).card ≤ 7 :=
      le_trans (Finset.card_filter_le _ _) hdeg.2
    have hle := bOf_le hp hq
    have e1 : (G.nbrs v).filter (fun b => True) = G.nbrs v := Finset.filter_true_of_mem fun _ _ => trivial
    rw [e1, ← Finset.mul_sum]
    linarith
  · -- the five triangles at a node of the type `(5, 0, 1)`
    intro v hv h5 h0 h1
    rw [cnt v (fun e => G.per e ≤ 3)] at h5
    rw [cnt v (fun e => G.per e = 4)] at h0
    rw [cnt v (fun e => 5 ≤ G.per e)] at h1
    rw [tri_eq v] at h5
    rw [sum_darts_at hA.pre v (fun e => G.per e ≤ 3)]
    rw [tri_eq v, ← Finset.mul_sum]
    have hb := (node_bounds hML hQ h109 h099 h041 h084 h051 h204 h077 h075 h076 hC hv).2.1 h5 h0 h1
    have : ((Tame.A501 : ℕ) : ℝ) = 6295 := by norm_num [Tame.A501]
    rw [this]
    linarith
  · -- the total
    have h := sum_tau_lt hC
    have e : ∑ e ∈ G.darts, 10000 * tauF G e / G.per e = 10000 * ∑ e ∈ G.darts, tauF G e / G.per e := by
      rw [Finset.mul_sum]; congr 1; ext e; ring
    rw [e, show ((Tame.TGT : ℕ) : ℝ) = 15410 by norm_num [Tame.TGT]]
    linarith

/-- **A contravening packing gives a tame final graph of the generation.** -/
theorem contravening_final (hML : MainLocal) (h120 : Ineq.Entry0120) (h116 : Ineq.Entry0116)
    (h011 : Ineq.Entry0011) (h042 : Ineq.Entry0042) (h199 : Ineq.Entry0199) (h226 : Ineq.Entry0226)
    (h096 : Ineq.Entry0096) (h054 : Ineq.Entry0054) (h062 : Ineq.Entry0062) (h334 : Ineq.Entry0334)
    (h202 : Ineq.Entry0202) (h049 : Ineq.Entry0049) (h128 : Ineq.Entry0128) (h025 : Ineq.Entry0025)
    (h123 : Ineq.Entry0123) (h038 : Ineq.Entry0038) (h197 : Ineq.Entry0197) (h109 : Ineq.Entry0109)
    (h099 : Ineq.Entry0099) (h041 : Ineq.Entry0041) (h084 : Ineq.Entry0084) (h051 : Ineq.Entry0051)
    (h204 : Ineq.Entry0204) (h077 : Ineq.Entry0077) (h075 : Ineq.Entry0075) (h076 : Ineq.Entry0076)
    (hC : Contravening W) :
    ∃ M g φ, 3 ≤ M ∧ M ≤ 6 ∧ Tame.Reach M (Tame.seed M) g ∧ Tame.isFinal g = true ∧ Tame.Tame g ∧
      (Complete.Geom.pmapOf hC.adm (pgraph_nonempty hC)).Corr g φ := by
  have hA := hC.adm
  set G := pgraph W with hGdef
  have hD : G.darts.Nonempty := by
    obtain ⟨v, hv⟩ := pgraph_nonempty hC
    obtain ⟨b, hb⟩ := (hA.surr v hv).1
    exact ⟨(v, b), (mem_darts hA.pre).mpr hb⟩
  set M := (G.darts.image G.per).max' (hD.image _) with hM
  have hle : ∀ d ∈ G.darts, G.per d ≤ M := fun d hd => Finset.le_max' _ _ (Finset.mem_image_of_mem _ hd)
  obtain ⟨d0, hd0, hd0M⟩ := Finset.mem_image.mp (Finset.max'_mem (G.darts.image G.per) (hD.image _))
  have hM3 : 3 ≤ M := le_trans (three_le_per hA ((mem_darts hA.pre).mp hd0)) (hle d0 hd0)
  have hM6 : M ≤ 6 := by rw [hM, ← hd0M]; exact face_size hC ((mem_darts hA.pre).mp hd0)
  have ht := contravening_tameH hML h120 h116 h011 h042 h199 h226 h096 h054 h062 h334 h202 h049 h128 h025 h123
    h038 h197 h109 h099 h041 h084 h051 h204 h077 h075 h076 hC
  obtain ⟨g, φ, h1, h2, h3, h4⟩ := Complete.Geom.tame_final_geom hA (pgraph_nonempty hC) hM3 hM6 hC.card15 hle
    ⟨d0, hd0, hd0M⟩ ht
  exact ⟨M, g, φ, hM3, hM6, h1, h2, h3, h4⟩

end Kepler

#print axioms Kepler.node_sum_le
#print axioms Kepler.bOf_le
#print axioms Kepler.contravening_tameH
#print axioms Kepler.contravening_final
