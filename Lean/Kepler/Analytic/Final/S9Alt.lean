import Kepler.Analytic.Final.S9AltP2
import Kepler.Analytic.Final.S9R

/-!
# Section 9: the pieces of a realized branch

* `piecesOK_PF`: the pieces of a realized alternative of a face satisfy `PF`, and their angles at a node add up to
  the angle of the face;
* `RB.pf`: every face of a realized branch satisfies `PF`;
* `RB.angSum`: the sum over the faces of the branch of the angles at a node is the sum over the faces of `a`.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

theorem single_ang (σ : ℕ → R3) (F : List ℕ) (k : FKind) (v : ℕ) :
    ([piece F k].map fun P => angAt σ P.nodes v).sum = angAt σ F v := by simp [piece]

/-- **The pieces of a realized alternative.** -/
theorem piecesOK_PF (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
    (hR : Realizes W a n σ) (hC : Contravening W) {F : List ℕ} (hF : F ∈ a) {ps : List Face}
    (h : PiecesOK σ F ps) :
    (∀ P ∈ ps, PF W n σ P) ∧ (∀ v, (ps.map fun P => angAt σ P.nodes v).sum = angAt σ F v) := by
  have hlt : ∀ v ∈ F, v < n := fun v hv => RealizesF.mem_lt hR hF hv
  have hnd := RealizesF.nodup hR hC hF
  rcases h with rfl | h
  · refine ⟨fun P hP => ?_, single_ang σ F _⟩
    simp only [List.mem_singleton] at hP; subst hP
    exact face_PF hML hR hC hF rfl (fun h => by simp at h) (fun h => by simp at h)
  rcases h with ⟨hl, r, hr, rfl, c1, -⟩ | ⟨hl, r, hr, rfl, c1, c2, -⟩ | ⟨hl, rfl, c1, c2⟩ | ⟨hl, rfl, c1⟩ |
    ⟨hl, r, hr, rfl, c1, c2, c3⟩ | ⟨hl, r, hr, rfl, c1, c2⟩ | ⟨hl, rfl⟩ | ⟨hl, r, hr, rfl, c1⟩
  · -- (Qa)
    have hrl : r < F.length := by omega
    have hw := walk_rotl hR hF hrl
    have hlt' : ∀ v ∈ rotl F r, v < n := fun v hv => hlt v (mem_rotl.mp hv)
    have hnd' := nodup_rotl hnd r
    have hang := angAt_rotl σ hrl
    obtain ⟨g0, g1, g2, g3, hG⟩ := list4 (show (rotl F r).length = 4 by rw [rotl_length F hrl.le]; exact hl)
    rw [hG] at hw hlt' hnd' c1 hang
    simp only [List.length_cons, List.length_nil] at hw
    have q := quad_alt hML h138 h088 hR hC hw hlt' hnd' (k := .ff) (Or.inl ⟨rfl, by simpa [D, fnode] using c1⟩)
    rw [hG]
    exact ⟨q.1, fun v => (q.2 v).trans (hang v)⟩
  · -- (Qb)
    have hrl : r < F.length := by omega
    have hw := walk_rotl hR hF hrl
    have hlt' : ∀ v ∈ rotl F r, v < n := fun v hv => hlt v (mem_rotl.mp hv)
    have hnd' := nodup_rotl hnd r
    have hang := angAt_rotl σ hrl
    obtain ⟨g0, g1, g2, g3, hG⟩ := list4 (show (rotl F r).length = 4 by rw [rotl_length F hrl.le]; exact hl)
    rw [hG] at hw hlt' hnd' c1 c2 hang
    simp only [List.length_cons, List.length_nil] at hw
    have q := quad_alt hML h138 h088 hR hC hw hlt' hnd' (k := .sf)
      (Or.inr ⟨rfl, by simpa [D, fnode] using c1, by simpa [D, fnode] using c2⟩)
    rw [hG]
    exact ⟨q.1, fun v => (q.2 v).trans (hang v)⟩
  · -- (Qc)
    refine ⟨fun P hP => ?_, single_ang σ F _⟩
    simp only [List.mem_singleton] at hP; subst hP
    exact face_PF hML hR hC hF rfl (fun h => by simp at h) (fun _ => ⟨hl, c1, c2⟩)
  · -- (Pa)
    refine ⟨fun P hP => ?_, single_ang σ F _⟩
    simp only [List.mem_singleton] at hP; subst hP
    exact face_PF hML hR hC hF rfl (fun _ _ => c1) (fun h => by simp at h)
  · -- (Pb)
    have hrl : r < F.length := by omega
    have hw := walk_rotl hR hF hrl
    have hlt' : ∀ v ∈ rotl F r, v < n := fun v hv => hlt v (mem_rotl.mp hv)
    have hnd' := nodup_rotl hnd r
    have hang := angAt_rotl σ hrl
    obtain ⟨g0, g1, g2, g3, g4, hG⟩ := list5 (show (rotl F r).length = 5 by rw [rotl_length F hrl.le]; exact hl)
    rw [hG] at hw hlt' hnd' c1 c2 c3 hang
    simp only [List.length_cons, List.length_nil] at hw
    have q := pent1_alt hML h138 hR hC hw hlt' hnd' (by simpa [D, fnode] using c1) (by simpa [D, fnode] using c2)
      (by simpa [D, fnode] using c3)
    rw [hG]
    exact ⟨q.1, fun v => (q.2 v).trans (hang v)⟩
  · -- (Pc)
    have hrl : r < F.length := by omega
    have hw := walk_rotl hR hF hrl
    have hlt' : ∀ v ∈ rotl F r, v < n := fun v hv => hlt v (mem_rotl.mp hv)
    have hnd' := nodup_rotl hnd r
    have hang := angAt_rotl σ hrl
    obtain ⟨g0, g1, g2, g3, g4, hG⟩ := list5 (show (rotl F r).length = 5 by rw [rotl_length F hrl.le]; exact hl)
    rw [hG] at hw hlt' hnd' c1 c2 hang
    simp only [List.length_cons, List.length_nil] at hw
    have q := pent2_alt hML h138 h194 hR hC hw hlt' hnd' (by simpa [D, fnode] using c1)
      (by simpa [D, fnode] using c2)
    rw [hG]
    exact ⟨q.1, fun v => (q.2 v).trans (hang v)⟩
  · -- (Hb)
    refine ⟨fun P hP => ?_, single_ang σ F _⟩
    simp only [List.mem_singleton] at hP; subst hP
    exact face_PF hML hR hC hF rfl (fun _ h5 => by omega) (fun h => by simp at h)
  · -- (Ha)
    have hrl : r < F.length := by omega
    have hw := walk_rotl hR hF hrl
    have hlt' : ∀ v ∈ rotl F r, v < n := fun v hv => hlt v (mem_rotl.mp hv)
    have hnd' := nodup_rotl hnd r
    have hang := angAt_rotl σ hrl
    obtain ⟨g0, g1, g2, g3, g4, g5, hG⟩ :=
      list6 (show (rotl F r).length = 6 by rw [rotl_length F hrl.le]; exact hl)
    rw [hG] at hw hlt' hnd' c1 hang
    simp only [List.length_cons, List.length_nil] at hw
    have q := hex1_alt hML h138 hR hC hw hlt' hnd' (by simpa [D, fnode] using c1)
    rw [hG]
    exact ⟨q.1, fun v => (q.2 v).trans (hang v)⟩

theorem PF.of_unflag {P : Face} (h : PF W n σ (unflag P)) : PF W n σ P :=
  ⟨h.k3, h.k6, h.lt, h.nodup, h.conv, h.lfan, h.edge3, h.tau0, h.tau1, h.face, h.ffree, h.diag3, h.ff, h.sf, h.af,
    h.apex4, h.apex5, h.tau4, h.tau5⟩

/-- **Every face of a realized branch satisfies `PF`.** -/
theorem RB.pf (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
    (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br) {P : Face}
    (hP : P ∈ br.faces) : PF W n σ P := by
  obtain ⟨F, hF, ps, hps, hm⟩ := h.cut.mem (mem_map_unflag hP)
  exact PF.of_unflag ((piecesOK_PF hML h138 h088 h194 hR hC hF hps).1 (unflag P) hm)

/-- The angle sums of the pieces are the angle sums of the faces. -/
theorem CutL.angSum (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
    (hR : Realizes W a n σ) (hC : Contravening W) :
    ∀ {a' : List (List ℕ)} {gs : List Face}, CutL σ a' gs → (∀ F ∈ a', F ∈ a) →
      ∀ v, (gs.map fun P => angAt σ P.nodes v).sum = (a'.map fun F => angAt σ F v).sum := by
  intro a' gs h ha v
  induction h with
  | nil => rfl
  | @cons F ps a'' fs hp _ ih =>
    rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      (piecesOK_PF hML h138 h088 h194 hR hC (ha F List.mem_cons_self) hp).2 v,
      ih (fun G hG => ha G (List.mem_cons_of_mem _ hG))]

theorem RB.angSum (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
    (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br) (v : ℕ) :
    (br.faces.map fun P => angAt σ P.nodes v).sum = (a.map fun F => angAt σ F v).sum := by
  have := CutL.angSum hML h138 h088 h194 hR hC h.cut (fun F hF => hF) v
  rw [List.map_map] at this
  exact this

end Kepler.S9

#print axioms Kepler.S9.RB.pf
#print axioms Kepler.S9.RB.angSum
