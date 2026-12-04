import Kepler.Complete.FromGeom
import Kepler.Complete.Dict

/-!
# Completeness of the generation: the tameness of the plane map of an admissible graph, in terms of darts

For the plane map `pmapOf hG hN` of an admissible graph `G`: the counts of faces at a node are counts of darts of
`G` (`nAt_geom`, `pAt_geom`, `qAt_geom`, `rAt_geom`); a weight `τ` on the darts that is constant along the faces
(like `Kepler.tauF`) is a weight on the faces (`tOf`), its sums over the faces at a node are sums over darts, and
its total is `Σ_d τ d / per d` (the left side of Lemma `target`).

`tameH_of_geom`: `TameH` from conditions on `G` and `τ` alone; with `tame_final_geom` this gives the hypotheses of
`Kepler.Tame.classification` for the plane graph of a packing.
-/

set_option linter.unusedSectionVars false

namespace Kepler.Complete.Geom

open Kepler Kepler.GGraph Kepler.Tame Function PMap
open Classical

variable {G : GGraph}

theorem image_toR (hG : G.Adm) : Finset.univ.image (toR (hG := hG.pre)) = G.darts := by
  ext e
  rw [Finset.mem_image, mem_darts hG.pre]
  constructor
  · rintro ⟨d, _, rfl⟩
    exact toR_edge d
  · intro he
    exact ⟨⟨(⟨e.1, (hG.pre.edge_mem _ _ he).1⟩, ⟨e.2, (hG.pre.edge_mem _ _ he).2.1⟩), he⟩,
      Finset.mem_univ _, rfl⟩

theorem filter_toR (hG : G.Adm) (Q : R3 × R3 → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun d : (sg G hG.pre).Dart => Q (toR d)).image toR = G.darts.filter Q := by
  ext e
  rw [Finset.mem_image, Finset.mem_filter, ← image_toR hG, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨⟨d, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hd).2⟩
  · rintro ⟨⟨d, _, rfl⟩, hQ⟩
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩, rfl⟩

theorem sum_toR_univ (hG : G.Adm) (g : R3 × R3 → ℝ) :
    ∑ d : (sg G hG.pre).Dart, g (toR d) = ∑ e ∈ G.darts, g e := by
  rw [← image_toR hG, Finset.sum_image (fun x _ y _ h => toR_inj h)]

theorem sum_toR (hG : G.Adm) (Q : R3 × R3 → Prop) [DecidablePred Q] (g : R3 × R3 → ℝ) :
    ∑ d ∈ Finset.univ.filter (fun d : (sg G hG.pre).Dart => Q (toR d)), g (toR d) = ∑ e ∈ G.darts.filter Q, g e := by
  rw [← filter_toR hG Q, Finset.sum_image (fun x _ y _ h => toR_inj h)]

theorem card_toR (hG : G.Adm) (Q : R3 × R3 → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun d : (sg G hG.pre).Dart => Q (toR d)).card = (G.darts.filter Q).card := by
  rw [← filter_toR hG Q, Finset.card_image_of_injective _ toR_inj]

theorem fst_eq_iff {hG : G.Pre} (d : (sg G hG).Dart) (v : Nd G) : d.fst = v ↔ (toR d).1 = v.1 :=
  Subtype.ext_iff

variable (hG : G.Adm) (hN : G.N.Nonempty)

theorem nAt_geom (v : Nd G) : (pmapOf hG hN).nAt v = (G.darts.filter fun e => e.1 = v.1).card := by
  rw [(pmapOf hG hN).nAt_eq (faceSimple_pmapOf hG hN), ← card_toR hG (fun e => e.1 = v.1)]
  congr 1
  exact Finset.filter_congr fun d _ => fst_eq_iff d v

theorem pAt_geom (v : Nd G) :
    (pmapOf hG hN).pAt v = (G.darts.filter fun e => e.1 = v.1 ∧ G.per e ≤ 3).card := by
  rw [(pmapOf hG hN).pAt_eq (faceSimple_pmapOf hG hN), ← card_toR hG (fun e => e.1 = v.1 ∧ G.per e ≤ 3)]
  congr 1
  exact Finset.filter_congr fun d _ => by rw [fst_eq_iff, flen_pmapOf]

theorem qAt_geom (v : Nd G) :
    (pmapOf hG hN).qAt v = (G.darts.filter fun e => e.1 = v.1 ∧ G.per e = 4).card := by
  rw [(pmapOf hG hN).qAt_eq (faceSimple_pmapOf hG hN), ← card_toR hG (fun e => e.1 = v.1 ∧ G.per e = 4)]
  congr 1
  exact Finset.filter_congr fun d _ => by rw [fst_eq_iff, flen_pmapOf]

theorem rAt_geom (v : Nd G) :
    (pmapOf hG hN).rAt v = (G.darts.filter fun e => e.1 = v.1 ∧ 5 ≤ G.per e).card := by
  rw [(pmapOf hG hN).rAt_eq (faceSimple_pmapOf hG hN), ← card_toR hG (fun e => e.1 = v.1 ∧ 5 ≤ G.per e)]
  congr 1
  exact Finset.filter_congr fun d _ => by rw [fst_eq_iff, flen_pmapOf]

theorem fl_geom (d : (sg G hG.pre).Dart) : (pmapOf hG hN).fl ((pmapOf hG hN).face d) = G.per (toR d) := by
  rw [(pmapOf hG hN).fl_eq, flen_pmapOf]

include hG in
theorem tau_iter (τ : R3 × R3 → ℝ) (hτ : ∀ e, G.E e.1 e.2 → τ (G.step e) = τ e) :
    ∀ (k : ℕ) (e : R3 × R3), G.E e.1 e.2 → τ (G.step^[k] e) = τ e := by
  intro k
  induction k with
  | zero => intro e _; rfl
  | succ k ih =>
    intro e he
    rw [iterate_succ_apply', hτ _ (iter_dart hG he k), ih e he]

/-- A weight on the darts that is constant along the faces is a weight on the faces. -/
noncomputable def tOf (τ : R3 × R3 → ℝ) (hτ : ∀ e, G.E e.1 e.2 → τ (G.step e) = τ e) :
    (pmapOf hG hN).Fc → ℝ :=
  Quotient.lift (fun d => τ (toR d)) (by
    intro d d' h
    obtain ⟨k, hk⟩ := (show Equiv.Perm.SameCycle (phiG hG) d d' from h).exists_nat_pow_eq
    show τ (toR d) = τ (toR d')
    rw [← hk, toR_pow, tau_iter hG τ hτ k _ (toR_edge d)])

theorem tOf_face (τ : R3 × R3 → ℝ) (hτ : ∀ e, G.E e.1 e.2 → τ (G.step e) = τ e) (d : (sg G hG.pre).Dart) :
    tOf hG hN τ hτ ((pmapOf hG hN).face d) = τ (toR d) := rfl

theorem sum_tOf (τ : R3 × R3 → ℝ) (hτ : ∀ e, G.E e.1 e.2 → τ (G.step e) = τ e) :
    ∑ F, tOf hG hN τ hτ F = ∑ e ∈ G.darts, τ e / G.per e := by
  rw [(pmapOf hG hN).sum_faces]
  simp only [tOf_face, flen_pmapOf]
  exact sum_toR_univ hG (fun e => τ e / G.per e)

theorem sum_tOf_facesAt (τ : R3 × R3 → ℝ) (hτ : ∀ e, G.E e.1 e.2 → τ (G.step e) = τ e) (v : Nd G) :
    ∑ F ∈ (pmapOf hG hN).facesAt v, tOf hG hN τ hτ F = ∑ e ∈ G.darts.filter (fun e => e.1 = v.1), τ e := by
  rw [(pmapOf hG hN).sum_facesAt (faceSimple_pmapOf hG hN), ← sum_toR hG (fun e => e.1 = v.1) τ]
  apply Finset.sum_congr (Finset.filter_congr fun d _ => fst_eq_iff d v)
  intro d _
  rfl

theorem sum_tOf_trisAt (τ : R3 × R3 → ℝ) (hτ : ∀ e, G.E e.1 e.2 → τ (G.step e) = τ e) (v : Nd G) :
    ∑ F ∈ (pmapOf hG hN).trisAt v, tOf hG hN τ hτ F =
      ∑ e ∈ G.darts.filter (fun e => e.1 = v.1 ∧ G.per e ≤ 3), τ e := by
  rw [(pmapOf hG hN).sum_trisAt (faceSimple_pmapOf hG hN), ← sum_toR hG (fun e => e.1 = v.1 ∧ G.per e ≤ 3) τ]
  apply Finset.sum_congr (Finset.filter_congr fun d _ => by rw [fst_eq_iff, flen_pmapOf])
  intro d _
  rfl

/-- **The plane map of an admissible graph is tame** if, at every node `v` (with `deg v`, `p v`, `q v`, `r v` the
numbers of darts out of `v`, and of those on faces with `≤ 3`, `4`, `≥ 5` vertices), the conditions (2) to (4) of
Definition `tame` hold, with a weight `τ` on the darts that is constant along the faces. -/
theorem tameH_of_geom (h13 : 13 ≤ G.N.card)
    (hdeg : ∀ v ∈ G.N, 3 ≤ (G.darts.filter fun e => e.1 = v).card ∧ (G.darts.filter fun e => e.1 = v).card ≤ 7)
    (htyp : ∀ v ∈ G.N, 6 ≤ (G.darts.filter fun e => e.1 = v).card →
      1 ≤ (G.darts.filter fun e => e.1 = v ∧ 5 ≤ G.per e).card →
      (G.darts.filter fun e => e.1 = v ∧ G.per e ≤ 3).card = 5 ∧
      (G.darts.filter fun e => e.1 = v ∧ G.per e = 4).card = 0 ∧
      (G.darts.filter fun e => e.1 = v ∧ 5 ≤ G.per e).card = 1)
    (τ : R3 × R3 → ℝ) (hτ : ∀ e, G.E e.1 e.2 → τ (G.step e) = τ e)
    (hd : ∀ e ∈ G.darts, (dW (G.per e) : ℝ) ≤ τ e)
    (hb : ∀ v ∈ G.N, (G.darts.filter fun e => e.1 = v ∧ 5 ≤ G.per e).card = 0 →
      (bOf (G.darts.filter fun e => e.1 = v ∧ G.per e ≤ 3).card
        (G.darts.filter fun e => e.1 = v ∧ G.per e = 4).card : ℝ) ≤
        ∑ e ∈ G.darts.filter (fun e => e.1 = v), τ e)
    (h501 : ∀ v ∈ G.N, (G.darts.filter fun e => e.1 = v ∧ G.per e ≤ 3).card = 5 →
      (G.darts.filter fun e => e.1 = v ∧ G.per e = 4).card = 0 →
      (G.darts.filter fun e => e.1 = v ∧ 5 ≤ G.per e).card = 1 →
      (A501 : ℝ) ≤ ∑ e ∈ G.darts.filter (fun e => e.1 = v ∧ G.per e ≤ 3), τ e)
    (htgt : ∑ e ∈ G.darts, τ e / G.per e < (TGT : ℝ)) :
    (pmapOf hG hN).TameH := by
  refine ⟨by rw [Fintype.card_coe]; exact h13, ?_, ?_, ?_⟩
  · intro v
    rw [nAt_geom]
    exact hdeg v.1 v.2
  · intro v h6 h1
    rw [nAt_geom] at h6
    rw [rAt_geom] at h1 ⊢
    rw [pAt_geom, qAt_geom]
    exact htyp v.1 v.2 h6 h1
  · refine ⟨tOf hG hN τ hτ, ?_, ?_, ?_, ?_⟩
    · intro F
      obtain ⟨d, rfl⟩ := (pmapOf hG hN).face_surj F
      rw [fl_geom, tOf_face]
      exact hd _ ((mem_darts hG.pre).mpr (toR_edge d))
    · intro v hr
      rw [rAt_geom] at hr
      rw [pAt_geom, qAt_geom, sum_tOf_facesAt]
      exact hb v.1 v.2 hr
    · intro v hp hq hr
      rw [pAt_geom] at hp
      rw [qAt_geom] at hq
      rw [rAt_geom] at hr
      rw [sum_tOf_trisAt]
      exact h501 v.1 v.2 hp hq hr
    · rw [sum_tOf]
      exact htgt

end Kepler.Complete.Geom

#print axioms Kepler.Complete.Geom.tameH_of_geom
