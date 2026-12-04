import Kepler.Analytic.Tame.Corner
import Kepler.Analytic.Tame.NodeLP

/-!
# The nodes of the plane graph (Section 8: Lemma `node-types`, the node bounds of Computation `table`)

Let `W` be a contravening packing and `v ∈ W`. The faces at `v` are the faces of the darts `(v, b)`, `b` a
neighbour of `v`; the interior angle of the face of `(v, b)` at `v` is `azim v b (nxt v b)` (`walk_corner0`), and
these angles add up to `2π` (`angle_sum`).

* `node_corner`: Computation `azim` at the corners at `v`.
* `deg_bounds` (Lemma `node-types`): every node has `3` to `7` neighbours.
* `QuadTab`: the statement of Lemma `quadtab` (the two inequalities `eqn:quadtab`).
* **`node_bounds`**: the node bounds of Computation `table` for the faces at `v`, with `t = τ` (from
  `node_lp`, given Theorem `main-local` and Lemma `quadtab`).
-/

namespace Kepler

open Set Classical GGraph
open scoped Real RealInnerProductSpace

/-- **Lemma `quadtab`** (the statement): the two inequalities `eqn:quadtab` at the corners of a quadrilateral with
standard edges and diagonals `≥ 2h0`. -/
def QuadTab : Prop :=
  ∀ x : ℕ → R3, LFan x 4 → EdgesStd x → DiagGe x 4 (2 * h0) → ∀ j : ℕ,
    1.433 < tauP x 4 + 0.7573 * azim (x (j + 1)) (x (j + 2)) (x j) ∧
      -0.777 < tauP x 4 - 0.453 * azim (x (j + 1)) (x (j + 2)) (x j)

/-- The corner of a face at its first vertex. -/
theorem walk_corner0 {G : GGraph} (hA : G.Adm) {d : R3 × R3} (hd : G.E d.1 d.2) :
    azim (G.vtx d (G.per d - 1 + 1)) (G.vtx d (G.per d - 1 + 2)) (G.vtx d (G.per d - 1)) =
      azim d.1 d.2 (G.nxt d.1 d.2) := by
  have hw := walk_of_dart hA hd
  have h3 := hw.three
  have e0 : G.vtx d 0 = d.1 := rfl
  have e1 : G.vtx d 1 = d.2 := rfl
  rw [show G.per d - 1 + 1 = G.per d by omega, show G.per d - 1 + 2 = G.per d + 1 by omega, hw.x_k, hw.x_k1,
    ← hw.nxt0, e0, e1]

variable {W : Finset R3}

/-- **Computation `azim` at the corners at a node.** -/
theorem node_corner (h109 : Ineq.Entry0109) (h099 : Ineq.Entry0099) (h041 : Ineq.Entry0041)
    (h084 : Ineq.Entry0084) (hC : Contravening W) {v b : R3} (hvb : (pgraph W).E v b) :
    ((pgraph W).per (v, b) = 3 →
        0.852 < azim v b ((pgraph W).nxt v b) ∧ azim v b ((pgraph W).nxt v b) < 1.893) ∧
      (4 ≤ (pgraph W).per (v, b) → 1.15 < azim v b ((pgraph W).nxt v b)) ∧
      azim v b ((pgraph W).nxt v b) < π := by
  have hA := hC.adm
  have hw := walk_of_dart (d := (v, b)) hA hvb
  have e := walk_corner0 (d := (v, b)) hA hvb
  simp only at e
  refine ⟨fun h3 => ?_, fun h4 => ?_, ?_⟩
  · rw [← e]
    rw [h3] at hw ⊢
    exact tri_corner h109 h099 hC hw 2
  · rw [← e]
    exact big_corner h041 h084 hC hw h4 _
  · rw [← e]
    exact corner_lt_pi hC hw _

/-- **Lemma `node-types`**: every node has `3` to `7` neighbours. -/
theorem deg_bounds (h109 : Ineq.Entry0109) (h099 : Ineq.Entry0099) (h041 : Ineq.Entry0041)
    (h084 : Ineq.Entry0084) (hC : Contravening W) {v : R3} (hv : v ∈ W) :
    3 ≤ ((pgraph W).nbrs v).card ∧ ((pgraph W).nbrs v).card ≤ 7 := by
  have hA := hC.adm
  have hsum := angle_sum hA (a := v) hv
  have hlo : ∀ b ∈ (pgraph W).nbrs v, 0.852 < azim v b ((pgraph W).nxt v b) := by
    intro b hb
    have hvb := (((pgraph W).mem_nbrs).mp hb).2
    obtain ⟨c3, c4, -⟩ := node_corner h109 h099 h041 h084 hC hvb
    rcases (show (pgraph W).per (v, b) = 3 ∨ 4 ≤ (pgraph W).per (v, b) by
      have := three_le_per hA (d := (v, b)) hvb; omega) with h | h
    · exact (c3 h).1
    · linarith [c4 h]
  have hhi : ∀ b ∈ (pgraph W).nbrs v, azim v b ((pgraph W).nxt v b) < π := fun b hb =>
    (node_corner h109 h099 h041 h084 hC (((pgraph W).mem_nbrs).mp hb).2).2.2
  have hπ := Real.pi_gt_d4
  have hπ' := Real.pi_lt_d4
  constructor
  · by_contra h
    push Not at h
    have hne : ((pgraph W).nbrs v).Nonempty := by
      obtain ⟨b, hb⟩ := (hA.surr v hv).1
      exact ⟨b, ((pgraph W).mem_nbrs).mpr ⟨(hA.pre.edge_mem _ _ hb).2.1, hb⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne hhi
    rw [hsum, Finset.sum_const, nsmul_eq_mul] at hlt
    have : (((pgraph W).nbrs v).card : ℝ) ≤ 2 := by exact_mod_cast (by omega : ((pgraph W).nbrs v).card ≤ 2)
    nlinarith
  · by_contra h
    push Not at h
    have hne : ((pgraph W).nbrs v).Nonempty := Finset.card_pos.mp (by omega)
    have hlt := Finset.sum_lt_sum_of_nonempty hne hlo
    rw [hsum, Finset.sum_const, nsmul_eq_mul] at hlt
    have : (8 : ℝ) ≤ ((pgraph W).nbrs v).card := by exact_mod_cast h
    nlinarith

/-- **The node bounds of Computation `table`** at a node `v`, for the weights `τ` of the faces at `v`. -/
theorem node_bounds (hML : MainLocal) (hQ : QuadTab) (h109 : Ineq.Entry0109) (h099 : Ineq.Entry0099)
    (h041 : Ineq.Entry0041) (h084 : Ineq.Entry0084) (h051 : Ineq.Entry0051) (h204 : Ineq.Entry0204)
    (h077 : Ineq.Entry0077) (h075 : Ineq.Entry0075) (h076 : Ineq.Entry0076) (hC : Contravening W) {v : R3}
    (hv : v ∈ W) :
    let s := (pgraph W).nbrs v
    let k := fun b => (pgraph W).per (v, b)
    let t := fun b => tauF (pgraph W) (v, b)
    ((s.filter (fun i => 5 ≤ k i)).card = 0 →
        bTab (s.filter (fun i => k i = 3)).card (s.filter (fun i => k i = 4)).card ≤ ∑ i ∈ s, t i) ∧
    ((s.filter (fun i => k i = 3)).card = 5 → (s.filter (fun i => k i = 4)).card = 0 →
        (s.filter (fun i => 5 ≤ k i)).card = 1 → 0.63 ≤ ∑ i ∈ s.filter (fun i => k i = 3), t i) ∧
    (6 ≤ s.card → 1 ≤ (s.filter (fun i => 5 ≤ k i)).card →
        ¬ ((s.filter (fun i => k i = 3)).card = 5 ∧ (s.filter (fun i => k i = 4)).card = 0 ∧
          (s.filter (fun i => 5 ≤ k i)).card = 1) → 1.541 < ∑ i ∈ s, t i) := by
  intro s k t
  have hA := hC.adm
  have hE : ∀ b ∈ s, (pgraph W).E v b := fun b hb => (((pgraph W).mem_nbrs).mp hb).2
  -- the corner at `v` of the face of `(v, b)` is the corner of its walk at the index `k - 1`
  have hcorner : ∀ b ∈ s, azim v b ((pgraph W).nxt v b) =
      azim ((pgraph W).vtx (v, b) (k b - 1 + 1)) ((pgraph W).vtx (v, b) (k b - 1 + 2))
        ((pgraph W).vtx (v, b) (k b - 1)) := fun b hb => (walk_corner0 (d := (v, b)) hA (hE b hb)).symm
  have htau : ∀ b ∈ s, t b = tauP ((pgraph W).vtx (v, b)) (k b) := fun b hb => tauF_eq_tauP hA (hE b hb)
  have hloc : ∀ b ∈ s, dLoc (k b) ≤ t b := by
    intro b hb
    obtain ⟨hL, hS, hD⟩ := face_lfan hC (d := (v, b)) (hE b hb)
    rw [htau b hb]
    exact hML.1 _ _ hL (face_size hC (d := (v, b)) (hE b hb)) hS hD
  apply node_lp s k t (fun b => azim v b ((pgraph W).nxt v b))
  · exact fun b hb => three_le_per hA (hE b hb)
  · exact (deg_bounds h109 h099 h041 h084 hC hv).1
  · -- triangles
    intro b hb h3
    obtain ⟨c3, -, -⟩ := node_corner h109 h099 h041 h084 hC (hE b hb)
    have hw := walk_of_dart (d := (v, b)) hA (hE b hb)
    have hk : (pgraph W).per (v, b) = 3 := h3
    have ht0 := hloc b hb
    simp only [k] at ht0
    rw [hk] at ht0
    simp only [dLoc] at ht0
    rw [hk] at hw
    have hT := tri_table h051 h204 h077 h075 h076 hC hw 2
    have e := hcorner b hb
    simp only [k] at e
    rw [hk] at e
    have ht := htau b hb
    simp only [k] at ht
    rw [hk] at ht
    rw [← e, ← ht] at hT
    obtain ⟨z1, z2⟩ := c3 h3
    exact ⟨z1.le, z2.le, ht0, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2⟩
  · -- quadrilaterals
    intro b hb h4
    obtain ⟨-, c4, cπ⟩ := node_corner h109 h099 h041 h084 hC (hE b hb)
    obtain ⟨hL, hS, hD⟩ := face_lfan hC (d := (v, b)) (hE b hb)
    have hk : (pgraph W).per (v, b) = 4 := h4
    have ht0 := hloc b hb
    simp only [k] at ht0
    rw [hk] at ht0
    simp only [dLoc] at ht0
    rw [hk] at hL hD
    have hq := hQ _ hL hS hD 3
    have e := hcorner b hb
    simp only [k] at e
    rw [hk] at e
    have ht := htau b hb
    simp only [k] at ht
    rw [hk] at ht
    rw [← e, ← ht] at hq
    exact ⟨(c4 (by omega)).le, cπ.le, ht0, by linarith [hq.1], by linarith [hq.2]⟩
  · -- the other faces
    intro b hb h5
    obtain ⟨-, c4, cπ⟩ := node_corner h109 h099 h041 h084 hC (hE b hb)
    have ht0 := hloc b hb
    simp only [k] at ht0
    have h5' : 5 ≤ (pgraph W).per (v, b) := h5
    have h6 := face_size hC (d := (v, b)) (hE b hb)
    refine ⟨(c4 (by omega)).le, cπ.le, ?_⟩
    rcases (show (pgraph W).per (v, b) = 5 ∨ (pgraph W).per (v, b) = 6 by omega) with h | h
    · rw [h] at ht0; simpa [dLoc] using ht0
    · rw [h] at ht0; simp only [dLoc] at ht0; linarith
  · exact angle_sum hA hv

end Kepler

#print axioms Kepler.deg_bounds
#print axioms Kepler.node_bounds
