import Kepler.Analytic.Final.GlueReal
import Kepler.Analytic.Final.GlueKey
import Kepler.Analytic.Final.TameLink

/-!
# Glue of (C2) and Section 9: a contravening packing realizes a graph of the list

`Kepler.contravening_final` gives a final graph `g` of the generation with an isomorphism `φ` (`Corr`) onto the
plane map of `G(W)`; `Kepler.Tame.tame_refuted` gives a graph `a` of the list with `isoOK g k ph` and
`archNum a = arch k`. **`realizes_of_final`**: some contravening packing realizes `a` (`Realizes`): `W` itself if
the isomorphism `ph` keeps the orientation, its mirror image `-W` if it reverses it (the bit `60` of `ph`).

The map of the nodes is `σ = φ ∘ ψ`, `ψ` the inverse of the map `pm ph` of the vertices (`iso_arch`). A face of `a`
has the key of the image of a final face `fg` of `g`, so it is a rotation of that image (`rotated_of_faceKey`),
and `σ` maps it onto a rotation of the vertex cycle of the face of the plane map that `fg` represents
(`face_data_direct`, `face_data_mirror`); `realize_generic` collects the darts.

The hypotheses `ha6` and `ha256` on `a` (at most `6` nodes below `16` in every face, fewer than `256` faces) are
needed: `archNum a` packs the number of nodes, the number of faces and the `28`-bit keys of the faces into one
number by addition, and without bounds on `a` the fields overlap (there are lists `a` with `archNum a = arch k`
whose faces are not faces of any plane graph). For the graphs of the list they are an evaluation.
-/

namespace Kepler.Glue

open GGraph Classical Function
open Kepler.Complete Kepler.Complete.Geom Kepler.Complete.PMap Kepler.Tame

variable {W : Finset R3}

/-- Faces whose images have rotated keys are rotations of each other. -/
theorem imL_rot {ph : ℕ} {ψ : ℕ → ℕ} (refl : Bool) {l1 l2 : List ℕ} (h1 : ∀ v ∈ l1, ψ (pm ph v) = v)
    (h2 : ∀ v ∈ l2, ψ (pm ph v) = v) (h : imL ph refl l2 ~r imL ph refl l1) : l2 ~r l1 := by
  have e1 := map_inv h1
  have e2 := map_inv h2
  cases refl
  · simp only [imL, Bool.false_eq_true, ↓reduceIte] at h
    have := h.map ψ
    rwa [e1, e2] at this
  · simp only [imL, ↓reduceIte] at h
    rw [List.isRotated_reverse_iff] at h
    have := h.map ψ
    rwa [e1, e2] at this

/-- **The realization**, for a map `pm ph` of the vertices onto `{0, …, g.nv - 1}` and the keys of the faces. -/
theorem realizes_core (hC : Contravening W) (hN : (pgraph W).N.Nonempty) {g : PG}
    {φ : ℕ → Nd (pgraph W)} (hcorr : (pmapOf hC.adm hN).Corr g φ) {a : List (List ℕ)} {ph : ℕ}
    (refl : Bool) (hbij : ∀ i, (∃ v < g.nv, pm ph v = i) ↔ i < g.nv) (hnodes : ∀ f ∈ a, ∀ v ∈ f, v < g.nv)
    (hlenK : (a.map faceKey).length = (g.fin.map fun f => faceKey (imL ph refl f.vs)).length)
    (hmemK : ∀ x, x ∈ a.map faceKey ↔ x ∈ g.fin.map fun f => faceKey (imL ph refl f.vs))
    (ha6 : ∀ f ∈ a, f.length ≤ 6 ∧ ∀ v ∈ f, v < 16) :
    ∃ (W' : Finset R3) (n : ℕ) (σ : ℕ → R3), Contravening W' ∧ Realizes W' a n σ := by
  -- the number of vertices
  have hnv : g.nv ≤ 15 := by
    have hinj : Injective (fun i : Fin g.nv => φ i) := fun i j h => Fin.ext (hcorr.inj i j i.2 j.2 h)
    have h1 := Fintype.card_le_of_injective _ hinj
    have h2 : Fintype.card (Nd (pgraph W)) = W.card := Fintype.card_coe _
    rw [Fintype.card_fin, h2] at h1
    exact h1.trans hC.card15
  -- the final faces
  have hfs : ∀ fg ∈ g.fin, (∀ v ∈ fg.vs, v < g.nv) ∧ fg.vs.length < 16 := by
    intro fg hfg
    refine ⟨hcorr.vs fg hfg, ?_⟩
    obtain ⟨d0, hd0⟩ := hcorr.face fg hfg
    have hnd : fg.vs.Nodup := by
      have := (faceSimple_pmapOf hC.adm hN d0).2
      rw [hd0] at this
      exact this.of_map φ
    have hsub : fg.vs.toFinset ⊆ Finset.range g.nv := fun v hv =>
      Finset.mem_range.mpr (hcorr.vs fg hfg v (List.mem_toFinset.mp hv))
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at this
    omega
  -- the inverse of the map of the vertices
  have hpm : ∀ v < g.nv, pm ph v < g.nv := fun v hv => (hbij _).mp ⟨v, hv, rfl⟩
  have hex : ∀ i, ∃ v, i < g.nv → v < g.nv ∧ pm ph v = i := by
    intro i
    by_cases hi : i < g.nv
    · obtain ⟨v, hv, e⟩ := (hbij i).mpr hi
      exact ⟨v, fun _ => ⟨hv, e⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose ψ hψ using hex
  have hψpm : ∀ v < g.nv, ψ (pm ph v) = v := fun v hv =>
    pm_inj hbij (hψ _ (hpm v hv)).1 hv (hψ _ (hpm v hv)).2
  have hψfs : ∀ fg ∈ g.fin, ∀ v ∈ fg.vs, ψ (pm ph v) = v := fun fg hfg v hv =>
    hψpm v ((hfs fg hfg).1 v hv)
  -- the keys
  have hrot : ∀ f ∈ a, ∀ fg ∈ g.fin, faceKey (imL ph refl fg.vs) = faceKey f → imL ph refl fg.vs ~r f := by
    intro f hf fg hfg h
    exact rotated_of_faceKey (ha6 f hf).2 (imL_lt ph refl fg.vs) (by have := (ha6 f hf).1; omega)
      (by rw [length_imL]; exact (hfs fg hfg).2) h.symm
  have hmsnd : (g.fin.map fun f => faceKey (imL ph refl f.vs)).Nodup := by
    apply nodup_keys (fun f F => (pmapOf hC.adm hN).FinRep (f.vs.map φ) F) _ g.fin
      (fun F => (hcorr.uniq F).le)
    intro x hx y hy hxy
    have hr : imL ph refl y.vs ~r imL ph refl x.vs :=
      rotated_of_faceKey (imL_lt ph refl x.vs) (imL_lt ph refl y.vs)
        (by rw [length_imL]; exact (hfs x hx).2) (by rw [length_imL]; exact (hfs y hy).2) hxy
    have hr' : y.vs ~r x.vs := imL_rot refl (hψfs x hx) (hψfs y hy) hr
    obtain ⟨d, hd⟩ := hcorr.face y hy
    exact ⟨(pmapOf hC.adm hN).face d, finRep_rot _ hd hr', d, rfl, hd⟩
  have hknd : (a.map faceKey).Nodup := nodup_of_same hlenK hmemK hmsnd
  have hk1 : ∀ f ∈ a, ∃ fg ∈ g.fin, faceKey (imL ph refl fg.vs) = faceKey f := by
    intro f hf
    obtain ⟨fg, hfg, e⟩ := List.mem_map.mp ((hmemK _).mp (List.mem_map_of_mem hf))
    exact ⟨fg, hfg, e⟩
  have hk2 : ∀ fg ∈ g.fin, ∃ f ∈ a, faceKey f = faceKey (imL ph refl fg.vs) := by
    intro fg hfg
    obtain ⟨f, hf, e⟩ := List.mem_map.mp ((hmemK _).mpr (List.mem_map_of_mem hfg))
    exact ⟨f, hf, e⟩
  cases refl
  · -- the isomorphism keeps the orientation: `W` itself
    refine ⟨W, g.nv, fun i => (φ (ψ i)).1, hC, realize_generic hC.adm hN hcorr id injective_id
      (fun e he => he) ?_ ?_ ?_ hnodes faceKey _ hknd hk1 hk2 ?_⟩
    · intro i _
      exact (φ (ψ i)).2
    · intro i hi j hj h
      have h1 := hcorr.inj _ _ (hψ i hi).1 (hψ j hj).1 (Subtype.ext h)
      rw [← (hψ i hi).2, ← (hψ j hj).2, h1]
    · intro w hw
      obtain ⟨v, hv, e⟩ := hcorr.surj ⟨w, hw⟩
      refine ⟨pm ph v, hpm v hv, ?_⟩
      show (φ (ψ (pm ph v))).1 = w
      rw [hψpm v hv, e]
    · intro f hf fg hfg hk d0 hd0
      obtain ⟨s, hs⟩ := hrot f hf fg hfg hk
      have hf' : f.map ψ = fg.vs.rotate s := by
        rw [← hs]
        simp only [imL, Bool.false_eq_true, ↓reduceIte]
        rw [List.map_rotate, map_inv (hψfs fg hfg)]
      exact face_data_direct hC.adm hN hd0 hf'
  · -- the isomorphism reverses the orientation: the mirror image `-W`
    refine ⟨negW W, g.nv, fun i => -(φ (ψ i)).1, contravening_negW hC,
      realize_generic hC.adm hN hcorr (fun e => (-e.2, -e.1)) ?_ ?_ ?_ ?_ ?_ hnodes faceKey _ hknd hk1 hk2 ?_⟩
    · intro e e' h
      simp only [Prod.mk.injEq, neg_inj] at h
      exact Prod.ext h.2 h.1
    · intro e he
      exact hC.adm.pre.symm _ _ (negW_E'.mp he)
    · intro i _
      show -(φ (ψ i)).1 ∈ negW W
      rw [mem_negW, neg_neg]
      exact (φ (ψ i)).2
    · intro i hi j hj h
      have h1 := hcorr.inj _ _ (hψ i hi).1 (hψ j hj).1 (Subtype.ext (neg_injective h))
      rw [← (hψ i hi).2, ← (hψ j hj).2, h1]
    · intro w hw
      obtain ⟨v, hv, e⟩ := hcorr.surj ⟨-w, mem_negW.mp hw⟩
      refine ⟨pm ph v, hpm v hv, ?_⟩
      show -(φ (ψ (pm ph v))).1 = w
      rw [hψpm v hv, e]
      exact neg_neg w
    · intro f hf fg hfg hk d0 hd0
      obtain ⟨s, hs⟩ := hrot f hf fg hfg hk
      have hf' : f.map ψ = fg.vs.reverse.rotate s := by
        rw [← hs]
        simp only [imL, ↓reduceIte]
        rw [List.map_rotate, List.map_reverse, map_inv (hψfs fg hfg)]
      exact face_data_mirror hC hN hd0 hf'

end Kepler.Glue

namespace Kepler

set_option linter.unusedVariables false in
/-- **A contravening packing realizes a graph of the list.** The final graph `g` of the generation that is
isomorphic (`Corr`) to the plane map of `G(W)` is isomorphic (`isoOK`) to the graph `k` of the list, which is the
list graph `a` (`archNum a = arch k`); then `W` or its mirror image realizes `a`. (`hr` and `hfin` are not used:
`Corr` carries the faces. `ha6` and `ha256` follow from `Glue.listOK a = true`, `Glue.listOK_spec`.) -/
theorem realizes_of_final {W : Finset R3} (hC : Contravening W) {g : Kepler.Tame.PG} {φ : ℕ → _}
    (hcorr : (Complete.Geom.pmapOf hC.adm (pgraph_nonempty hC)).Corr g φ)
    {M : ℕ} (hr : Kepler.Tame.Reach M (Kepler.Tame.seed M) g) (hfin : Kepler.Tame.isFinal g = true)
    {k ph : ℕ} {a : List (List ℕ)} (hiso : Kepler.Tame.isoOK g k ph = true)
    (ha : Kepler.Tame.archNum a = Kepler.Tame.arch k)
    (ha6 : ∀ f ∈ a, f.length ≤ 6 ∧ ∀ v ∈ f, v < 16) (ha256 : a.length < 256) :
    ∃ (W' : Finset R3) (n : ℕ) (σ : ℕ → R3), Contravening W' ∧ Realizes W' a n σ := by
  obtain ⟨hbij, hnodes, hlenK, hmemK⟩ := Glue.iso_arch hiso ha ha6 ha256
  exact Glue.realizes_core hC (pgraph_nonempty hC) hcorr (Kepler.LP.nb ph 60) hbij hnodes hlenK hmemK ha6

end Kepler

#print axioms Kepler.realizes_of_final
