import Kepler.Complete.Split

/-!
# Completeness of the generation: faces as cycles

* `mem_cycPairs_fcyc`: the darts of the vertex cycle of a face are the darts of the face.
* `SCyc_fcyc`: the vertex cycle of a simple face is a simple cycle.
* `face_symm_ne`: a simple face does not contain a dart and its reverse.
* `reg_fcyc`: the region bounded by the vertex cycle of a simple face is that face.
-/

set_option linter.unusedSectionVars false

namespace Kepler.Complete

open PMap Function

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace PMap

variable (H : PMap G)

theorem getElem_fcyc (d : G.Dart) (i : ℕ) (hi : i < (H.fcyc d).length) :
    (H.fcyc d)[i] = ((H.φ ^ i) d).fst := by
  simp [fcyc]

theorem mem_cycPairs_fcyc (d d' : G.Dart) : d'.toProd ∈ cycPairs (H.fcyc d) ↔ H.face d' = H.face d := by
  rw [mem_cycPairs]
  have hlen := H.length_fcyc d
  have hpos := H.flen_pos d
  constructor
  · rintro ⟨i, hi, hd⟩
    have hi' : i < H.flen d := by omega
    have e : d' = (H.φ ^ i) d := by
      apply SimpleGraph.Dart.ext
      rw [hd]
      apply Prod.ext
      · exact H.getElem_fcyc d i hi
      · show (H.fcyc d)[(i + 1) % (H.fcyc d).length]'(Nat.mod_lt _ (by omega)) = ((H.φ ^ i) d).snd
        rw [H.getElem_fcyc, hlen, H.pow_mod_flen, H.pow_snd]
    rw [e, H.face_φ_pow]
  · intro h
    obtain ⟨k, hk⟩ := (H.face_eq_iff).mp h.symm
    refine ⟨k % H.flen d, by rw [hlen]; exact Nat.mod_lt _ hpos, ?_⟩
    have e1 : (H.φ ^ (k % H.flen d)) d = d' := by rw [H.pow_mod_flen]; exact hk
    apply Prod.ext
    · show d'.fst = (H.fcyc d)[k % H.flen d]'(by rw [hlen]; exact Nat.mod_lt _ hpos)
      rw [H.getElem_fcyc, e1]
    · show d'.snd = (H.fcyc d)[(k % H.flen d + 1) % (H.fcyc d).length]'(Nat.mod_lt _ (by rw [hlen]; exact hpos))
      rw [H.getElem_fcyc, hlen, H.pow_mod_flen, ← H.pow_snd, H.pow_mod_flen, hk]

theorem cycD_fcyc (d d' : G.Dart) : cycD (H.fcyc d) d' ↔ H.face d' = H.face d := H.mem_cycPairs_fcyc d d'

theorem SCyc_fcyc {d : G.Dart} (hs : H.FaceSimple d) : SCyc G (H.fcyc d) := by
  refine ⟨hs.2, by rw [H.length_fcyc]; exact hs.1, ?_⟩
  intro p hp
  rw [mem_cycPairs] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  have hlen := H.length_fcyc d
  have e : ((H.fcyc d)[i], (H.fcyc d)[(i + 1) % (H.fcyc d).length]'(Nat.mod_lt _ (by omega))) =
      ((H.φ ^ i) d).toProd := by
    apply Prod.ext
    · exact H.getElem_fcyc d i hi
    · show (H.fcyc d)[(i + 1) % (H.fcyc d).length]'(Nat.mod_lt _ (by omega)) = ((H.φ ^ i) d).snd
      rw [H.getElem_fcyc, hlen, H.pow_mod_flen, H.pow_snd]
  rw [e]
  exact ((H.φ ^ i) d).adj

theorem face_symm_ne {d : G.Dart} (hs : H.FaceSimple d) {d' : G.Dart} (h : H.face d' = H.face d) :
    H.face d'.symm ≠ H.face d := by
  intro h'
  have h1 := (H.mem_cycPairs_fcyc d d').mpr h
  have h2 := (H.mem_cycPairs_fcyc d d'.symm).mpr h'
  have := cyc_edge_unique (H.SCyc_fcyc hs) h1 h2 (by
    show s(d'.fst, d'.snd) = s(d'.snd, d'.fst)
    exact Sym2.eq_swap)
  exact d'.fst_ne_snd (congrArg Prod.fst this)

/-- The region bounded by the vertex cycle of a simple face is the face. -/
theorem reg_fcyc {d : G.Dart} (hs : H.FaceSimple d) : H.reg (H.fcyc d) = {H.face d} := by
  apply H.reg_eq (H.SCyc_fcyc hs)
  intro d'
  rw [H.cycD_fcyc]
  constructor
  · rintro ⟨h1, _⟩
    exact h1
  · intro h
    exact ⟨h, H.face_symm_ne hs h⟩

theorem fcyc_head (d : G.Dart) : (H.fcyc d)[0]'(by rw [H.length_fcyc]; exact H.flen_pos d) = d.fst := by
  rw [H.getElem_fcyc]
  rfl

theorem fcyc_last (d : G.Dart) :
    (H.fcyc (H.φ d))[H.flen d - 1]'(by rw [H.length_fcyc, H.flen_φ]; have := H.flen_pos d; omega) = d.fst := by
  rw [H.getElem_fcyc, ← Equiv.Perm.mul_apply, ← pow_succ, show H.flen d - 1 + 1 = H.flen d by
    have := H.flen_pos d; omega, H.pow_flen]

end PMap

end Kepler.Complete
