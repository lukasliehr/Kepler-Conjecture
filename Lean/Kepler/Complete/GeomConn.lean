import Kepler.Analytic.Graph.Cover

/-!
# Completeness of the generation: an admissible graph is connected

`conn_of_adm`: the nodes of an admissible graph (`Kepler.GGraph.Adm`) are connected by paths of edges.

The proof follows `Kepler.GGraph.cover`: for the component of a node `u`, the union `S` of the cones of the faces
of its darts is closed, and a neighbourhood of each of its nonzero points (`local_cover_comp`: the faces in the
local covering of `local_cover` belong to the same component); so `S` contains `ℝ³ \ {0}`. An interior point of a
face at a node `w` lies in the cone of a face of the component of `u`: in its interior, then the two faces are equal
(`fint_disjoint`) and `w` is on it, or on an edge of it, which is impossible since no edge meets the interior of a
face (`Walk.wint_misses`).
-/

namespace Kepler.Complete.Geom

open Kepler Kepler.GGraph Set Filter Topology

variable {G : GGraph}

theorem vtx_reach (hG : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) (j : ℕ) :
    Relation.ReflTransGen G.E d.1 (G.vtx d j) := by
  induction j with
  | zero => exact Relation.ReflTransGen.refl
  | succ j ih => exact ih.tail (edge_vtx hG hd j)

/-- `local_cover`, with the faces of the covering in the component of the face. -/
theorem local_cover_comp (hG : G.Adm) {u : R3} {d : R3 × R3} (hd : G.E d.1 d.2)
    (hdu : Relation.ReflTransGen G.E u d.1) {p : R3} (hp : p ∈ G.fcone d) (hp0 : p ≠ 0) :
    ∀ᶠ q in 𝓝 p, ∃ d' ∈ G.darts, Relation.ReflTransGen G.E u d'.1 ∧ q ∈ G.fcone d' := by
  have hw := walk_of_dart hG hd
  have hreach : ∀ j, Relation.ReflTransGen G.E u (G.vtx d j) := fun j => hdu.trans (vtx_reach hG hd j)
  by_cases hint : p ∈ G.fint d
  · filter_upwards [fint_nhds hint] with q hq
    exact ⟨d, (mem_darts hG.pre).mpr hd, hdu, hq⟩
  · simp only [fint, wint, Set.mem_setOf_eq] at hint
    push Not at hint
    obtain ⟨j, hj, hle⟩ := hint
    have h0 : det3 (G.vtx d j) (G.vtx d (j + 1)) p = 0 := le_antisymm hle (hp j hj)
    obtain ⟨s, t, hs, ht, rfl⟩ := hw.face_edge hG hp h0
    have hE := hw.edge j
    rcases hs.lt_or_eq with hs' | hs'
    · rcases ht.lt_or_eq with ht' | ht'
      · filter_upwards [edge_nhds hG hE hs' ht'] with q hq
        rcases hq with hq | hq
        · exact ⟨(G.vtx d j, G.vtx d (j + 1)), (mem_darts hG.pre).mpr hE, hreach j, hq⟩
        · exact ⟨(G.vtx d (j + 1), G.vtx d j), (mem_darts hG.pre).mpr (hG.pre.symm _ _ hE), hreach (j + 1), hq⟩
      · rw [← ht', zero_smul, add_zero]
        filter_upwards [vertex_nhds hG (hw.mem hG j) hs'] with q ⟨b, hb, hq⟩
        exact ⟨(G.vtx d j, b), (mem_darts hG.pre).mpr hb, hreach j, hq⟩
    · rcases ht.lt_or_eq with ht' | ht'
      · rw [← hs', zero_smul, zero_add]
        filter_upwards [vertex_nhds hG (hw.mem hG (j + 1)) ht'] with q ⟨b, hb, hq⟩
        exact ⟨(G.vtx d (j + 1), b), (mem_darts hG.pre).mpr hb, hreach (j + 1), hq⟩
      · exact absurd (by rw [← hs', ← ht']; simp) hp0

/-- A nonzero point of the interior of the cone of a face. -/
theorem fint_point (hG : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) : ∃ p, p ≠ 0 ∧ p ∈ G.fint d := by
  have hw := walk_of_dart hG hd
  have h3 := hw.three
  set p0 := G.vtx d 0 + G.vtx d 1 + G.vtx d 2 with hp0def
  have hp0 : p0 ∈ G.fint d := by
    intro j hj
    have e : det3 (G.vtx d j) (G.vtx d (j + 1)) p0 =
        det3 (G.vtx d j) (G.vtx d (j + 1)) (G.vtx d 0) +
        det3 (G.vtx d j) (G.vtx d (j + 1)) (G.vtx d 1) +
        det3 (G.vtx d j) (G.vtx d (j + 1)) (G.vtx d 2) := by
      rw [hp0def]; simp only [det3, PiLp.add_apply]; ring
    rw [e]
    have n0 := hw.det_nonneg hG j 0
    have n1 := hw.det_nonneg hG j 1
    have n2 := hw.det_nonneg hG j 2
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
    · have := hw.det_pos hG (i := 0) (l := 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      linarith
    · have := hw.det_pos hG (i := 1) (l := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
      linarith
    · have := hw.det_pos hG (i := j) (l := 1) hj (by omega) (by omega) (by omega) (by omega)
      linarith
  have hp0ne : p0 ≠ 0 := by
    intro h
    have := hp0 0 (by omega)
    rw [h] at this
    simp [det3] at this
  exact ⟨p0, hp0ne, hp0⟩

/-- **An admissible graph is connected.** -/
theorem conn_of_adm (hG : G.Adm) : ∀ a ∈ G.N, ∀ b ∈ G.N, Relation.ReflTransGen G.E a b := by
  classical
  intro u hu w hw'
  by_contra hno
  set D := G.darts.filter (fun d => Relation.ReflTransGen G.E u d.1) with hD
  set S := ⋃ d ∈ D, G.fcone d with hSdef
  have hS : ∀ q, q ∈ S ↔ ∃ d ∈ G.darts, Relation.ReflTransGen G.E u d.1 ∧ q ∈ G.fcone d := by
    intro q
    simp only [hSdef, hD, Set.mem_iUnion, Finset.mem_filter, exists_prop, and_assoc]
  have hclosed : IsClosed S :=
    Set.Finite.isClosed_biUnion D.finite_toSet fun d _ => wcone_closed _ _
  have hconn : IsPreconnected ({0}ᶜ : Set R3) :=
    (isConnected_compl_singleton_of_one_lt_rank one_lt_rank 0).isPreconnected
  obtain ⟨b, hb⟩ := (hG.surr u hu).1
  obtain ⟨p0, hp0ne, hp0⟩ := fint_point hG (d := (u, b)) hb
  have hp0int : p0 ∈ interior S := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [fint_nhds hp0] with q hq
    exact (hS q).mpr ⟨(u, b), (mem_darts hG.pre).mpr hb, Relation.ReflTransGen.refl, hq⟩
  have hsub := hconn.subset_of_closure_inter_subset isOpen_interior ⟨p0, hp0ne, hp0int⟩ (by
    rintro q ⟨hq1, hq2⟩
    have hqS : q ∈ S := hclosed.closure_subset (closure_mono interior_subset hq1)
    obtain ⟨d, hd, hud, hqd⟩ := (hS q).mp hqS
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [local_cover_comp hG ((mem_darts hG.pre).mp hd) hud hqd hq2] with q' hq'
    exact (hS q').mpr hq')
  obtain ⟨c, hc⟩ := (hG.surr w hw').1
  obtain ⟨pw, hpwne, hpw⟩ := fint_point hG (d := (w, c)) hc
  obtain ⟨d, hd, hud, hpwd⟩ := (hS pw).mp (interior_subset (hsub hpwne))
  have hdE := (mem_darts hG.pre).mp hd
  by_cases hint : pw ∈ G.fint d
  · have e := fint_disjoint hG hdE hc hint hpw
    have hm : (w, c) ∈ G.orbit d := by rw [e]; exact self_mem_orbit hG hc
    obtain ⟨i, _, hi⟩ := mem_orbit.mp hm
    have hvi : G.vtx d i = w := congrArg Prod.fst hi
    exact hno (hvi ▸ hud.trans (vtx_reach hG hdE i))
  · simp only [fint, wint, Set.mem_setOf_eq] at hint
    push Not at hint
    obtain ⟨j, hj, hle⟩ := hint
    have h0 : det3 (G.vtx d j) (G.vtx d (j + 1)) pw = 0 := le_antisymm hle (hpwd j hj)
    have hcone := (walk_of_dart hG hdE).face_edge hG hpwd h0
    exact (walk_of_dart hG hc).wint_misses hG _ _ ((walk_of_dart hG hdE).edge j) pw hcone hpw

end Kepler.Complete.Geom

#print axioms Kepler.Complete.Geom.conn_of_adm
