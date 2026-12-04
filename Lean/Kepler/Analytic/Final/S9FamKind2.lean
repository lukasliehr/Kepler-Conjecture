import Kepler.Analytic.Final.S9FamKind

/-!
# Section 9: the boxes of the darts of the pieces

The squared lengths `x₄, x₅, x₆` of the simplex of a dart of a flat, super-flat or A-triangle, of a quadrilateral of
(Pb), a pentagon of (Ha), a quadrilateral of (Qc) and a face of the graph with more than three vertices.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

theorem sq2h0 : (2 * h0) ^ 2 = 6.3504 := by rw [h0_val]; norm_num

theorem sqbox {d lo hi : ℝ} (h0 : 0 ≤ lo) (h1 : lo ≤ d) (h2 : d ≤ hi) : lo ^ 2 ≤ d ^ 2 ∧ d ^ 2 ≤ hi ^ 2 :=
  ⟨by nlinarith, by nlinarith⟩

section Boxes

variable (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
  (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br)
  {j t : ℕ} {P : Face} (hP : br.faces[j]? = some P) (ht : t < P.nodes.length)
include hML h138 h088 h194 hR hC h hP ht

/-- The three edges of a triangle piece, by the position of the dart. -/
theorem tri_edges (hl : P.nodes.length = 3) :
    (dsx σ P.nodes t).x4 = D σ P.nodes ((t + 1) % 3) ((t + 1) % 3 + 1) ^ 2 ∧
    (dsx σ P.nodes t).x5 = D σ P.nodes ((t + 2) % 3) ((t + 2) % 3 + 1) ^ 2 ∧
    (dsx σ P.nodes t).x6 = D σ P.nodes (t % 3) (t % 3 + 1) ^ 2 := by
  obtain ⟨-, e4, -⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  obtain ⟨-, e5, -⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨-, e6, -⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  have hpos : 0 < P.nodes.length := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [e4, D_succ_mod σ P.nodes (t + 1) hpos, hl]
  · rw [e5, D_succ_mod σ P.nodes _ hpos, hl]
  · rw [e6, D_succ_mod σ P.nodes t hpos, hl]

/-- The edges `D i (i+1)` of a triangle with the cut edge at `1 2`. -/
theorem tri3 (hl : P.nodes.length = 3) (i : ℕ) (hi : i < 3) :
    (i = 0 → D σ P.nodes i (i + 1) = D σ P.nodes 0 1) ∧ (i = 1 → D σ P.nodes i (i + 1) = D σ P.nodes 1 2) ∧
    (i = 2 → D σ P.nodes i (i + 1) = D σ P.nodes 2 0) := by
  refine ⟨fun e => by subst e; rfl, fun e => by subst e; rfl, fun e => by subst e; exact D_mod3' σ hl 2 0⟩

end Boxes


theorem e2 {d : ℝ} (h : 2 ≤ d) : (4 : ℝ) ≤ d ^ 2 := by nlinarith
theorem eh {d : ℝ} (hd : 0 ≤ d) (h : d ≤ 2 * h0) : d ^ 2 ≤ (6.3504 : ℝ) := by
  rw [← sq2h0]; have : (0 : ℝ) ≤ 2 * h0 := by rw [h0_val]; norm_num
  nlinarith
theorem ehl {d : ℝ} (h : 2 * h0 ≤ d) : (6.3504 : ℝ) ≤ d ^ 2 := by
  rw [← sq2h0]; have : (0 : ℝ) ≤ 2 * h0 := by rw [h0_val]; norm_num
  nlinarith
theorem e8 {d : ℝ} (h0 : 0 ≤ d) (h : d ≤ √8) : d ^ 2 ≤ (8 : ℝ) := by rw [← sqrt8_sq]; nlinarith
theorem e8l {d : ℝ} (h : √8 ≤ d) : (8 : ℝ) ≤ d ^ 2 := by rw [← sqrt8_sq]; have := Real.sqrt_nonneg 8; nlinarith
theorem e9 {d : ℝ} (h0 : 0 ≤ d) (h : d ≤ 3) : d ^ 2 ≤ (9 : ℝ) := by nlinarith
theorem e9l {d : ℝ} (h : 3 ≤ d) : (9 : ℝ) ≤ d ^ 2 := by nlinarith
theorem Dnn (σ : ℕ → R3) (l : List ℕ) (i j : ℕ) : 0 ≤ D σ l i j := dist_nonneg

section PieceBoxes

variable (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
  (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br)
  {j t : ℕ} {P : Face} (hP : br.faces[j]? = some P) (ht : t < P.nodes.length)
include hML h138 h088 h194 hR hC h hP ht

/-- The edges at a corner and the diagonal opposite to it, as squared lengths. -/
theorem kd456 : (dsx σ P.nodes t).x4 = D σ P.nodes (t + 1) (t + (P.nodes.length - 1)) ^ 2 ∧
    (dsx σ P.nodes t).x5 = D σ P.nodes (t + (P.nodes.length - 1)) (t + (P.nodes.length - 1) + 1) ^ 2 ∧
    (dsx σ P.nodes t).x6 = D σ P.nodes t (t + 1) ^ 2 :=
  ⟨dsx_x4 σ P.nodes t, (kx5 hML h138 h088 h194 hR hC h hP ht).2.1, (kx6 hML h138 h088 h194 hR hC h hP ht).2.1⟩

theorem box_ff (hk : P.kind = .ff) (ht0 : t = 0) :
    ((6.3504 : ℝ) ≤ (dsx σ P.nodes t).x4 ∧ (dsx σ P.nodes t).x4 ≤ 8) ∧
    ((4 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 6.3504) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  obtain ⟨hl, c1, c2, c3, c4⟩ := hp.ff hk
  obtain ⟨T4, T5, T6⟩ := tri_edges hML h138 h088 h194 hR hC h hP ht hl
  subst ht0
  norm_num at T4 T5 T6
  rw [D_mod3' σ hl 2 0] at T5
  have g0 := (hp.edge 0).1; have g2 := (hp.edge 2).1
  rw [D_mod3' σ hl 2 0] at g2
  rw [T4, T5, T6]
  exact ⟨⟨ehl c1, e8 (Dnn _ _ _ _) c2⟩, ⟨e2 g2, eh (Dnn _ _ _ _) c4⟩, ⟨e2 g0, eh (Dnn _ _ _ _) c3⟩⟩

theorem box_sf (hk : P.kind = .sf) (ht0 : t = 0) :
    ((8 : ℝ) ≤ (dsx σ P.nodes t).x4 ∧ (dsx σ P.nodes t).x4 ≤ 9) ∧
    ((4 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 6.3504) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  obtain ⟨hl, c1, c2, c3, c4⟩ := hp.sf hk
  obtain ⟨T4, T5, T6⟩ := tri_edges hML h138 h088 h194 hR hC h hP ht hl
  subst ht0
  norm_num at T4 T5 T6
  rw [D_mod3' σ hl 2 0] at T5
  have g0 := (hp.edge 0).1; have g2 := (hp.edge 2).1
  rw [D_mod3' σ hl 2 0] at g2
  rw [T4, T5, T6]
  exact ⟨⟨e8l c1, e9 (Dnn _ _ _ _) c2⟩, ⟨e2 g2, eh (Dnn _ _ _ _) c4⟩, ⟨e2 g0, eh (Dnn _ _ _ _) c3⟩⟩

theorem box_af (hk : P.kind = .af) :
    (t = 0 → ((4 : ℝ) ≤ (dsx σ P.nodes t).x4 ∧ (dsx σ P.nodes t).x4 ≤ 6.3504) ∧
      ((6.3504 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 8) ∧
      ((6.3504 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 8)) ∧
    (t = 1 → ((6.3504 : ℝ) ≤ (dsx σ P.nodes t).x4 ∧ (dsx σ P.nodes t).x4 ≤ 8) ∧
      ((6.3504 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 8) ∧
      ((4 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 6.3504)) ∧
    (t = 2 → ((6.3504 : ℝ) ≤ (dsx σ P.nodes t).x4 ∧ (dsx σ P.nodes t).x4 ≤ 8) ∧
      ((4 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 6.3504) ∧
      ((6.3504 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 8)) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  obtain ⟨hl, c12, c01a, c01b, c20a, c20b⟩ := hp.af hk
  obtain ⟨T4, T5, T6⟩ := tri_edges hML h138 h088 h194 hR hC h hP ht hl
  have g1 := (hp.edge 1).1
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;> norm_num at T4 T5 T6 <;>
    simp only [D_mod3' σ hl 2 0] at T4 T5 T6 <;> rw [T4, T5, T6]
  · exact ⟨⟨e2 g1, eh (Dnn _ _ _ _) c12⟩, ⟨ehl c20a, e8 (Dnn _ _ _ _) c20b⟩, ⟨ehl c01a, e8 (Dnn _ _ _ _) c01b⟩⟩
  · exact ⟨⟨ehl c20a, e8 (Dnn _ _ _ _) c20b⟩, ⟨ehl c01a, e8 (Dnn _ _ _ _) c01b⟩, ⟨e2 g1, eh (Dnn _ _ _ _) c12⟩⟩
  · exact ⟨⟨ehl c01a, e8 (Dnn _ _ _ _) c01b⟩, ⟨e2 g1, eh (Dnn _ _ _ _) c12⟩, ⟨ehl c20a, e8 (Dnn _ _ _ _) c20b⟩⟩

end PieceBoxes

theorem D_addl (σ : ℕ → R3) (l : List ℕ) (i j : ℕ) : D σ l (i + l.length) j = D σ l i j := by
  unfold D; rw [fnode_add_len]
theorem D_addr (σ : ℕ → R3) (l : List ℕ) (i j : ℕ) : D σ l i (j + l.length) = D σ l i j := by
  unfold D; rw [fnode_add_len]

section NTBoxes

variable (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
  (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br)
  {j t : ℕ} {P : Face} (hP : br.faces[j]? = some P) (ht : t < P.nodes.length)
include hML h138 h088 h194 hR hC h hP ht

/-- The squared lengths at a corner with the positions reduced modulo the length. -/
theorem kd456m : (dsx σ P.nodes t).x4 = D σ P.nodes ((t + 1) % P.nodes.length)
      ((t + (P.nodes.length - 1)) % P.nodes.length) ^ 2 ∧
    (dsx σ P.nodes t).x5 = D σ P.nodes ((t + (P.nodes.length - 1)) % P.nodes.length)
      ((t + (P.nodes.length - 1) + 1) % P.nodes.length) ^ 2 ∧
    (dsx σ P.nodes t).x6 = D σ P.nodes (t % P.nodes.length) ((t + 1) % P.nodes.length) ^ 2 := by
  obtain ⟨T4, T5, T6⟩ := kd456 hML h138 h088 h194 hR hC h hP ht
  rw [D_mod, D_mod, D_mod]
  exact ⟨T4, T5, T6⟩

theorem box_apex4 (hk : P.kind = .apex4) :
    (8 : ℝ) ≤ (dsx σ P.nodes t).x4 ∧
    (t = 0 ∨ t = 3 → ((4 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 6.3504) ∧
      ((4 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 6.3504)) ∧
    (t = 1 → ((4 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 6.3504) ∧
      ((6.3504 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 8)) ∧
    (t = 2 → ((6.3504 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 8) ∧
      ((4 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 6.3504)) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  obtain ⟨hl, c12a, c12b, c01, c23, c30, d02, d13⟩ := hp.apex4 hk
  obtain ⟨T4, T5, T6⟩ := kd456m hML h138 h088 h194 hR hC h hP ht
  rw [hl] at T4 T5 T6 ht
  have g0 := (hp.edge 0).1; have g1 := (hp.edge 1).1; have g2 := (hp.edge 2).1; have g3 := (hp.edge 3).1
  have r30 : D σ P.nodes 3 (3 + 1) = D σ P.nodes 3 0 := by
    rw [← D_mod σ P.nodes 3 (3 + 1), hl]
  rw [r30] at g3
  interval_cases t <;> norm_num at T4 T5 T6
  · rw [T4, T5, T6]
    exact ⟨e8l d13, fun _ => ⟨⟨e2 g3, eh (Dnn _ _ _ _) c30⟩, ⟨e2 g0, eh (Dnn _ _ _ _) c01⟩⟩, by simp, by simp⟩
  · rw [T4, T5, T6, D_comm σ P.nodes 2 0]
    exact ⟨e8l d02, by simp, fun _ => ⟨⟨e2 g0, eh (Dnn _ _ _ _) c01⟩, ⟨ehl c12a, e8 (Dnn _ _ _ _) c12b⟩⟩, by simp⟩
  · rw [T4, T5, T6, D_comm σ P.nodes 3 1]
    exact ⟨e8l d13, by simp, by simp, fun _ => ⟨⟨ehl c12a, e8 (Dnn _ _ _ _) c12b⟩, ⟨e2 g2, eh (Dnn _ _ _ _) c23⟩⟩⟩
  · rw [T4, T5, T6]
    exact ⟨e8l d02, fun _ => ⟨⟨e2 g2, eh (Dnn _ _ _ _) c23⟩, ⟨e2 g3, eh (Dnn _ _ _ _) c30⟩⟩, by simp, by simp⟩

theorem box_apex5 (hk : P.kind = .apex5) :
    (6.3504 : ℝ) ≤ (dsx σ P.nodes t).x4 ∧
    (t = 0 ∨ t = 3 ∨ t = 4 → ((4 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 6.3504) ∧
      ((4 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 6.3504)) ∧
    (t = 1 → ((4 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 6.3504) ∧
      ((6.3504 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 8)) ∧
    (t = 2 → ((6.3504 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 8) ∧
      ((4 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 6.3504)) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  obtain ⟨hl, c12a, c12b, c01, c23, c34, c40, hdg⟩ := hp.apex5 hk
  have hx4 : (6.3504 : ℝ) ≤ (dsx σ P.nodes t).x4 := by
    rw [dsx_x4]
    have := diag_corner (by omega) (fun m => pp_add_len σ P.nodes m) (hl ▸ hdg) t
    exact ehl this
  obtain ⟨T4, T5, T6⟩ := kd456m hML h138 h088 h194 hR hC h hP ht
  rw [hl] at T4 T5 T6 ht
  have g0 := (hp.edge 0).1; have g1 := (hp.edge 1).1; have g2 := (hp.edge 2).1; have g3 := (hp.edge 3).1
  have g4 := (hp.edge 4).1
  have r40 : D σ P.nodes 4 (4 + 1) = D σ P.nodes 4 0 := by
    rw [← D_mod σ P.nodes 4 (4 + 1), hl]
  rw [r40] at g4
  refine ⟨hx4, ?_⟩
  interval_cases t <;> norm_num at T5 T6 <;> rw [T5, T6]
  · exact ⟨fun _ => ⟨⟨e2 g4, eh (Dnn _ _ _ _) c40⟩, ⟨e2 g0, eh (Dnn _ _ _ _) c01⟩⟩, by simp, by simp⟩
  · exact ⟨by simp, fun _ => ⟨⟨e2 g0, eh (Dnn _ _ _ _) c01⟩, ⟨ehl c12a, e8 (Dnn _ _ _ _) c12b⟩⟩, by simp⟩
  · exact ⟨by simp, by simp, fun _ => ⟨⟨ehl c12a, e8 (Dnn _ _ _ _) c12b⟩, ⟨e2 g2, eh (Dnn _ _ _ _) c23⟩⟩⟩
  · exact ⟨fun _ => ⟨⟨e2 g2, eh (Dnn _ _ _ _) c23⟩, ⟨e2 g3, eh (Dnn _ _ _ _) c34⟩⟩, by simp, by simp⟩
  · exact ⟨fun _ => ⟨⟨e2 g3, eh (Dnn _ _ _ _) c34⟩, ⟨e2 g4, eh (Dnn _ _ _ _) c40⟩⟩, by simp, by simp⟩

theorem box_face (hf : P.kind.isFace = true) (hk : 4 ≤ P.nodes.length) :
    (6.3504 : ℝ) ≤ (dsx σ P.nodes t).x4 ∧
    ((4 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 6.3504) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  obtain ⟨-, hD, -⟩ := hp.face hf
  have Fe := kface hML h138 h088 h194 hR hC h hP ht hf
  obtain ⟨F5a, F5e, -⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨F6a, F6e, -⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  refine ⟨?_, ⟨F5a, by rw [F5e]; exact Fe _⟩, ⟨F6a, by rw [F6e]; exact Fe _⟩⟩
  rw [dsx_x4]
  exact ehl (diag_corner hk (fun m => pp_add_len σ P.nodes m) hD t)

theorem box_diag3 (hk : P.kind = .diag3) :
    (9 : ℝ) ≤ (dsx σ P.nodes t).x4 ∧
    ((4 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 6.3504) ∧
    ((4 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 6.3504) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  obtain ⟨hl, hD, -⟩ := hp.diag3 hk
  have hf : P.kind.isFace = true := by rw [hk]; rfl
  obtain ⟨-, h5, h6⟩ := box_face hML h138 h088 h194 hR hC h hP ht hf (by omega)
  refine ⟨?_, h5, h6⟩
  rw [dsx_x4]
  exact e9l (diag_corner (by omega) (fun m => pp_add_len σ P.nodes m) (hl ▸ hD) t)

end NTBoxes

end Kepler.S9
