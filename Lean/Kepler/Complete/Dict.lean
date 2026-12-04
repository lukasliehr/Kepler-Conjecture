import Kepler.Complete.TameH

/-!
# Completeness of the generation: faces and darts

For a plane map with simple faces, the faces at a vertex correspond to the darts out of it (`facesAt_eq_image`,
`face_injOn_out`); so counts and sums over the faces at a vertex are counts and sums over its darts (`nAt_eq`,
`pAt_eq`, `qAt_eq`, `rAt_eq`, `sum_facesAt`, `sum_trisAt`). A sum over the faces is a sum over the darts weighted by
`1 / length` (`sum_faces`).
-/

set_option linter.unusedSectionVars false

namespace Kepler.Complete

open Kepler.Tame PMap

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace PMap

variable (H : PMap G)

open Classical

theorem face_injOn_out (hsimp : ∀ d, H.FaceSimple d) (v : V) (P : G.Dart → Prop) [DecidablePred P] :
    Set.InjOn H.face (Finset.univ.filter fun d : G.Dart => d.fst = v ∧ P d : Finset G.Dart) := by
  intro d hd d' hd' h
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hd hd'
  obtain ⟨k, rfl⟩ := (H.face_eq_iff).mp h
  have hpos := H.flen_pos d
  have hlen := H.length_fcyc d
  have e1 : (H.fcyc d)[k % H.flen d]'(by rw [hlen]; exact Nat.mod_lt _ hpos) =
      (H.fcyc d)[0]'(by rw [hlen]; exact hpos) := by
    rw [H.getElem_fcyc, H.getElem_fcyc, H.pow_mod_flen, pow_zero, Equiv.Perm.one_apply]
    exact hd'.1.trans hd.1.symm
  have e2 := ((hsimp d).2.getElem_inj_iff).mp e1
  rw [← H.pow_mod_flen, e2, pow_zero, Equiv.Perm.one_apply]

theorem filter_face_eq_image (v : V) (Q : H.Fc → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun F => H.onF v F ∧ Q F) =
      (Finset.univ.filter fun d : G.Dart => d.fst = v ∧ Q (H.face d)).image H.face := by
  ext F
  rw [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨_, ⟨d, hdF, hdv⟩, hQ⟩
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv, by rw [hdF]; exact hQ⟩, hdF⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨_, hdv, hQ⟩ := Finset.mem_filter.mp hd
    exact ⟨Finset.mem_univ _, ⟨d, rfl, hdv⟩, hQ⟩

theorem card_filter_face (hsimp : ∀ d, H.FaceSimple d) (v : V) (Q : H.Fc → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun F => H.onF v F ∧ Q F).card =
      (Finset.univ.filter fun d : G.Dart => d.fst = v ∧ Q (H.face d)).card := by
  rw [H.filter_face_eq_image v Q, Finset.card_image_of_injOn (H.face_injOn_out hsimp v _)]

theorem sum_filter_face (hsimp : ∀ d, H.FaceSimple d) (v : V) (Q : H.Fc → Prop) [DecidablePred Q]
    (t : H.Fc → ℝ) :
    ∑ F ∈ Finset.univ.filter (fun F => H.onF v F ∧ Q F), t F =
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ Q (H.face d)), t (H.face d) := by
  rw [H.filter_face_eq_image v Q, Finset.sum_image (H.face_injOn_out hsimp v _)]

theorem fl_eq (d : G.Dart) : H.fl (H.face d) = H.flen d := H.fl_face d

/-- The number of faces at a vertex, in terms of its darts. -/
theorem nAt_eq (hsimp : ∀ d, H.FaceSimple d) (v : V) :
    H.nAt v = (Finset.univ.filter fun d : G.Dart => d.fst = v).card := by
  classical
  have := H.card_filter_face hsimp v (fun _ => True)
  simp only [and_true] at this
  unfold nAt facesAt
  convert this using 2

theorem pAt_eq (hsimp : ∀ d, H.FaceSimple d) (v : V) :
    H.pAt v = (Finset.univ.filter fun d : G.Dart => d.fst = v ∧ H.flen d ≤ 3).card := by
  classical
  have := H.card_filter_face hsimp v (fun F => H.fl F ≤ 3)
  simp only [H.fl_eq] at this
  unfold pAt trisAt
  convert this using 2

theorem qAt_eq (hsimp : ∀ d, H.FaceSimple d) (v : V) :
    H.qAt v = (Finset.univ.filter fun d : G.Dart => d.fst = v ∧ H.flen d = 4).card := by
  classical
  have := H.card_filter_face hsimp v (fun F => H.fl F = 4)
  simp only [H.fl_eq] at this
  unfold qAt
  convert this using 2

theorem rAt_eq (hsimp : ∀ d, H.FaceSimple d) (v : V) :
    H.rAt v = (Finset.univ.filter fun d : G.Dart => d.fst = v ∧ 5 ≤ H.flen d).card := by
  classical
  have := H.card_filter_face hsimp v (fun F => 5 ≤ H.fl F)
  simp only [H.fl_eq] at this
  unfold rAt
  convert this using 2

/-- A sum over the faces at a vertex is a sum over its darts. -/
theorem sum_facesAt (hsimp : ∀ d, H.FaceSimple d) (v : V) (t : H.Fc → ℝ) :
    ∑ F ∈ H.facesAt v, t F = ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), t (H.face d) := by
  classical
  have := H.sum_filter_face hsimp v (fun _ => True) t
  simp only [and_true] at this
  unfold facesAt
  convert this using 2

/-- A sum over the triangles at a vertex is a sum over its darts. -/
theorem sum_trisAt (hsimp : ∀ d, H.FaceSimple d) (v : V) (t : H.Fc → ℝ) :
    ∑ F ∈ H.trisAt v, t F =
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ H.flen d ≤ 3), t (H.face d) := by
  classical
  have := H.sum_filter_face hsimp v (fun F => H.fl F ≤ 3) t
  simp only [H.fl_eq] at this
  unfold trisAt
  convert this using 2

/-- The darts of a face are `flen` many. -/
theorem card_fiber (d₀ : G.Dart) :
    (Finset.univ.filter fun d : G.Dart => H.face d = H.face d₀).card = H.flen d₀ := by
  classical
  have e : (Finset.univ.filter fun d : G.Dart => H.face d = H.face d₀) =
      (Finset.range (H.flen d₀)).image fun i => (H.φ ^ i) d₀ := by
    ext d
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, h⟩
      obtain ⟨k, rfl⟩ := (H.face_eq_iff).mp h.symm
      exact ⟨k % H.flen d₀, Finset.mem_range.mpr (Nat.mod_lt _ (H.flen_pos d₀)), H.pow_mod_flen d₀ k⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨Finset.mem_univ _, H.face_φ_pow d₀ i⟩
  rw [e, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact H.pow_inj_flen d₀ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h

/-- **A sum over the faces is a sum over the darts, weighted by `1 / length`.** -/
theorem sum_faces (t : H.Fc → ℝ) : ∑ F, t F = ∑ d : G.Dart, t (H.face d) / H.flen d := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ H.face (fun d => t (H.face d) / H.flen d)]
  apply Finset.sum_congr rfl
  intro F _
  obtain ⟨d₀, rfl⟩ := H.face_surj F
  have e : ∀ d ∈ Finset.univ.filter (fun d : G.Dart => H.face d = H.face d₀),
      t (H.face d) / H.flen d = t (H.face d₀) / H.flen d₀ := by
    intro d hd
    have h := (Finset.mem_filter.mp hd).2
    rw [h, H.flen_eq_of_face h]
  rw [Finset.sum_congr rfl e, Finset.sum_const, H.card_fiber d₀, nsmul_eq_mul]
  have := H.flen_pos d₀
  field_simp

end PMap

end Kepler.Complete
