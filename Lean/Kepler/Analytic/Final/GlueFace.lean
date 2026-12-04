import Kepler.Analytic.Final.GlueMirror
import Kepler.Complete.FromGeom

/-!
# Glue of (C2) and Section 9: a face of the plane map as a facial walk

For the plane map `H = pmapOf hA hN` of the plane graph `G` and a final face of the classification with the
vertex cycle `H.fcyc d0 = l.map φ`:

* `phi_fnode`: `φ (l[v mod |l|]) = vtx (toR d0) v`: the cycle of nodes is the facial walk of the dart `d0`.
* `fcyc_pow`, `finRep_rot`: a rotation of the vertex cycle of a face is the vertex cycle of another dart of the
  face.
* `face_data_direct`: if a list `f` of nodes is mapped by `ψ` onto a rotation of `l`, then
  `t ↦ φ (ψ f[t])` is a facial walk of `G`, and its darts are the darts `φ^{t+s} d0` of the face.
* `face_data_mirror`: if `f` is mapped onto a rotation of the reversed list, then `t ↦ -φ (ψ f[t])` is a facial
  walk of the mirror image, and its darts, reversed and negated, are darts of the face.
-/

namespace Kepler.Glue

open GGraph Classical Function
open Kepler.Complete Kepler.Complete.Geom Kepler.Complete.PMap

/-! ## Nodes of a face -/

theorem fnode_eq {f : List ℕ} (hf : f ≠ []) (t : ℕ) :
    fnode f t = f[t % f.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hf)) := by
  unfold fnode
  rw [List.getD_eq_getElem]

theorem fnode_map (h : ℕ → ℕ) {f : List ℕ} (hf : f ≠ []) (t : ℕ) : fnode (f.map h) t = h (fnode f t) := by
  have hf' : f.map h ≠ [] := by simpa using hf
  rw [fnode_eq hf', fnode_eq hf]
  simp

theorem fnode_rotate {l : List ℕ} (hl : l ≠ []) (s t : ℕ) : fnode (l.rotate s) t = fnode l (t + s) := by
  have hl' : l.rotate s ≠ [] := fun h => hl (List.rotate_eq_nil_iff.mp h)
  rw [fnode_eq hl', fnode_eq hl]
  simp only [List.getElem_rotate, List.length_rotate, Nat.mod_add_mod]

theorem rev_mod {k u : ℕ} (hk : 0 < k) : k - 1 - u % k = ((k - 1) * (u + 1)) % k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hr : u % (m + 1) < m + 1 := Nat.mod_lt _ hk
  have hu := Nat.div_add_mod u (m + 1)
  generalize u % (m + 1) = r at hr hu ⊢
  generalize u / (m + 1) = q at hu
  obtain ⟨d, rfl⟩ : ∃ d, m = r + d := ⟨m - r, by omega⟩
  have e : (r + d) * (u + 1) = d + (r + d + 1) * ((r + d) * q + r) := by
    rw [← hu]
    ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

theorem fnode_reverse {l : List ℕ} (hl : l ≠ []) (u : ℕ) :
    fnode l.reverse u = fnode l ((l.length - 1) * (u + 1)) := by
  have hl' : l.reverse ≠ [] := by simpa using hl
  have hpos : 0 < l.length := List.length_pos_iff.mpr hl
  rw [fnode_eq hl', fnode_eq hl, List.getElem_reverse]
  congr 1
  rw [List.length_reverse, rev_mod hpos]

theorem map_inv {ψ π : ℕ → ℕ} {l : List ℕ} (hψ : ∀ v ∈ l, ψ (π v) = v) : (l.map π).map ψ = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left (fun v hv => hψ v hv)

/-! ## Faces of a plane map -/

section PMapLemmas

variable {V : Type} [Fintype V] [DecidableEq V] {Gs : SimpleGraph V} [DecidableRel Gs.Adj]

theorem flen_pow (H : PMap Gs) (d : Gs.Dart) (s : ℕ) : H.flen ((H.φ ^ s) d) = H.flen d := by
  induction s with
  | zero => rfl
  | succ s ih => rw [pow_succ', Equiv.Perm.mul_apply, H.flen_φ, ih]

theorem fcyc_pow (H : PMap Gs) (d : Gs.Dart) (s : ℕ) : H.fcyc ((H.φ ^ s) d) = (H.fcyc d).rotate s := by
  apply List.ext_getElem
  · rw [List.length_rotate, H.length_fcyc, H.length_fcyc, flen_pow]
  · intro i h1 h2
    rw [List.getElem_rotate, H.getElem_fcyc, H.getElem_fcyc, ← Equiv.Perm.mul_apply, ← pow_add,
      H.length_fcyc, H.pow_mod_flen]

/-- A rotation of the vertex cycle of a face is the vertex cycle of the face from another dart. -/
theorem finRep_rot (H : PMap Gs) {φ : ℕ → V} {l1 l2 : List ℕ} {d : Gs.Dart} (hd : H.fcyc d = l2.map φ)
    (hr : l2 ~r l1) : H.FinRep (l1.map φ) (H.face d) := by
  obtain ⟨s, rfl⟩ := hr
  exact ⟨(H.φ ^ s) d, H.face_φ_pow d s, by rw [fcyc_pow, hd, List.map_rotate]⟩

end PMapLemmas

/-! ## The faces of the plane map of a plane graph -/

variable {G : GGraph}

theorem toR_pmap_pow (hA : G.Adm) (hN : G.N.Nonempty) (d : (sg G hA.pre).Dart) (i : ℕ) :
    toR (((pmapOf hA hN).φ ^ i) d) = G.step^[i] (toR d) := toR_pow hA d i

theorem length_of_fcyc (hA : G.Adm) (hN : G.N.Nonempty) {φ : ℕ → Nd G} {l : List ℕ}
    {d0 : (sg G hA.pre).Dart} (hd0 : (pmapOf hA hN).fcyc d0 = l.map φ) : l.length = G.per (toR d0) := by
  have := (pmapOf hA hN).length_fcyc d0
  rw [hd0, List.length_map, flen_pmapOf] at this
  exact this

/-- **The cycle of nodes of a face is a facial walk.** -/
theorem phi_fnode (hA : G.Adm) (hN : G.N.Nonempty) {φ : ℕ → Nd G} {l : List ℕ} {d0 : (sg G hA.pre).Dart}
    (hd0 : (pmapOf hA hN).fcyc d0 = l.map φ) (v : ℕ) : (φ (fnode l v)).1 = G.vtx (toR d0) v := by
  have hlen := length_of_fcyc hA hN hd0
  have hpos : 0 < l.length := by rw [hlen]; exact per_pos hA (toR_edge d0)
  have hl : l ≠ [] := List.ne_nil_of_length_pos hpos
  have hi : v % l.length < ((pmapOf hA hN).fcyc d0).length := by
    rw [hd0, List.length_map]
    exact Nat.mod_lt _ hpos
  have e1 : φ (l[v % l.length]'(Nat.mod_lt _ hpos)) = ((pmapOf hA hN).fcyc d0)[v % l.length]'hi := by
    simp only [hd0, List.getElem_map]
  have e2 : (((pmapOf hA hN).fcyc d0)[v % l.length]'hi).1 = G.vtx (toR d0) (v % l.length) := by
    rw [(pmapOf hA hN).getElem_fcyc d0 _ hi]
    show (toR ((phiG hA ^ (v % l.length)) d0)).1 = _
    rw [toR_pow]
    rfl
  rw [fnode_eq hl, e1, e2, hlen, ← (walk_of_dart hA (toR_edge d0)).mod v]

/-- **A face as a facial walk of the plane graph.** -/
theorem face_data_direct (hA : G.Adm) (hN : G.N.Nonempty) {φ : ℕ → Nd G} {l : List ℕ}
    {d0 : (sg G hA.pre).Dart} (hd0 : (pmapOf hA hN).fcyc d0 = l.map φ) {ψ : ℕ → ℕ} {f : List ℕ} {s : ℕ}
    (hf : f.map ψ = l.rotate s) :
    ∃ pos : ℕ → ℕ, Walk G (fun t => (φ (ψ (fnode f t))).1) f.length ∧ f.length = (pmapOf hA hN).flen d0 ∧
      (∀ t, ((φ (ψ (fnode f t))).1, (φ (ψ (fnode f (t + 1)))).1) = toR (((pmapOf hA hN).φ ^ pos t) d0)) ∧
      ∀ i j, i < f.length → j < f.length → pos i % f.length = pos j % f.length → i = j := by
  have hlen := length_of_fcyc hA hN hd0
  have hfl : f.length = l.length := by
    have := congrArg List.length hf
    simpa using this
  have hpos : 0 < l.length := by rw [hlen]; exact per_pos hA (toR_edge d0)
  have hl : l ≠ [] := List.ne_nil_of_length_pos hpos
  have hf0 : f ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hx : ∀ t, (φ (ψ (fnode f t))).1 = G.vtx (toR d0) (t + s) := fun t => by
    rw [← fnode_map ψ hf0, hf, fnode_rotate hl, phi_fnode hA hN hd0]
  refine ⟨fun t => t + s, ?_, ?_, fun t => ?_, fun i j hi hj h => ?_⟩
  · have e : (fun t => (φ (ψ (fnode f t))).1) = fun t => G.vtx (toR d0) (t + s) := funext hx
    rw [e, hfl, hlen]
    exact (walk_of_dart hA (toR_edge d0)).shift s
  · rw [flen_pmapOf, hfl, hlen]
  · rw [hx, hx, toR_pmap_pow, iter_eq, show t + 1 + s = t + s + 1 by ring]
  · have h' : i ≡ j [MOD f.length] := Nat.ModEq.add_right_cancel' s h
    unfold Nat.ModEq at h'
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h'

/-- **A reversed face as a facial walk of the mirror image.** -/
theorem face_data_mirror {W : Finset R3} (hC : Contravening W) (hN : (pgraph W).N.Nonempty)
    {φ : ℕ → Nd (pgraph W)} {l : List ℕ} {d0 : (sg (pgraph W) hC.adm.pre).Dart}
    (hd0 : (pmapOf hC.adm hN).fcyc d0 = l.map φ) {ψ : ℕ → ℕ} {f : List ℕ} {s : ℕ}
    (hf : f.map ψ = l.reverse.rotate s) :
    ∃ pos : ℕ → ℕ, Walk (pgraph (negW W)) (fun t => -(φ (ψ (fnode f t))).1) f.length ∧
      f.length = (pmapOf hC.adm hN).flen d0 ∧
      (∀ t, (-(-(φ (ψ (fnode f (t + 1)))).1), -(-(φ (ψ (fnode f t))).1)) =
        toR (((pmapOf hC.adm hN).φ ^ pos t) d0)) ∧
      ∀ i j, i < f.length → j < f.length → pos i % f.length = pos j % f.length → i = j := by
  have hA := hC.adm
  have hlen := length_of_fcyc hA hN hd0
  have hfl : f.length = l.length := by
    have := congrArg List.length hf
    simpa using this
  have hk3 := three_le_per hA (toR_edge d0)
  have hpos : 0 < l.length := by omega
  have hl : l ≠ [] := List.ne_nil_of_length_pos hpos
  have hlr : l.reverse ≠ [] := by simpa using hl
  have hf0 : f ≠ [] := List.ne_nil_of_length_pos (by omega)
  set k := (pgraph W).per (toR d0) with hk
  have hx : ∀ t, (φ (ψ (fnode f t))).1 = (pgraph W).vtx (toR d0) ((k - 1) * (t + s + 1)) := fun t => by
    rw [← fnode_map ψ hf0, hf, fnode_rotate hlr, fnode_reverse hl, phi_fnode hA hN hd0, hlen]
  refine ⟨fun t => (k - 1) * (t + s + 1) + (k - 1), ?_, ?_, fun t => ?_, fun i j hi hj h => ?_⟩
  · have e : (fun t => -(φ (ψ (fnode f t))).1) =
        fun t => -(pgraph W).vtx (toR d0) ((k - 1) * (s + 1) + (k - 1) * t) := by
      funext t
      rw [hx, show (k - 1) * (t + s + 1) = (k - 1) * (s + 1) + (k - 1) * t by ring]
    rw [e, hfl, hlen]
    exact walk_negW hC (walk_of_dart hA (toR_edge d0)) _
  · rw [flen_pmapOf, hfl, hlen]
  · rw [neg_neg, neg_neg, hx, hx, toR_pmap_pow, iter_eq]
    have e1 : (k - 1) * (t + 1 + s + 1) = (k - 1) * (t + s + 1) + (k - 1) := by ring
    have e2 : (k - 1) * (t + s + 1) + (k - 1) + 1 = (k - 1) * (t + s + 1) + k := by omega
    rw [e1, e2, hk, vtx_add_per]
  · obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [hfl, hlen, hm] at hi hj
    rw [hfl, hlen, hm, Nat.add_sub_cancel] at h
    have e : ∀ t, m * (t + s + 1) + m = (m * (s + 1) + m) + m * t := fun t => by ring
    beta_reduce at h
    rw [e, e] at h
    exact mod_cancel hi hj h

end Kepler.Glue

#print axioms Kepler.Glue.face_data_direct
#print axioms Kepler.Glue.face_data_mirror
