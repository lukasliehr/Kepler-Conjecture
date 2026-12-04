import Kepler.Analytic.Final.S9Hard1

/-!
# Section 9: the row `perimZ`

The row `perimZ` of a quadrilateral of the kind `diag3` ((Qc): both diagonals at least `3`) at the dart at the
position `b`: the four edges of the quadrilateral add up to at least `8.472`. The edges are in `[2, 2h0]` (a face of
the graph), the diagonals are at least `3` (`DiagGe 3`), and `perim_quad` gives the bound.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

theorem fnode_congr4 {l : List ℕ} (hl : l.length = 4) {i j : ℕ} (h : i % 4 = j % 4) : fnode l i = fnode l j := by
  rw [← fnode_mod l i, ← fnode_mod l j, hl, h]

theorem isDiag3_eq {q : FKind} (h : q.isDiag3 = true) : q = .diag3 := by
  cases q <;> first | rfl | exact absurd h (by decide)

section Rows

variable (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
  (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br)
include hML h138 h088 h194 hR hC h

/-- **The row `perimZ`** ((L4), the quadrilaterals of (Qc)). -/
theorem row_perimZ (h107 : Ineq.Entry0107) {x b : ℕ} {r : Row} (hr : headRow .perimZ br x b = some r) :
    r.holds (zz σ br.faces) := by
  have hc := cD_pos
  simp only [headRow] at hr
  rw [withDart_eq] at hr
  cases hP : br.faces[x]? with
  | none => rw [hP] at hr; simp at hr
  | some P =>
    rw [hP] at hr
    simp only [Option.elim] at hr
    split_ifs at hr with ht
    rw [sel_eq] at hr
    split_ifs at hr with hk
    rw [withDart_eq, hP] at hr
    simp only [Option.elim] at hr
    generalize hT : Nat.mod (Nat.add b 2) (dartOf x b P P.nodes.length).k = T at hr
    split_ifs at hr with ht2
    have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
    have hkd : P.kind = .diag3 := isDiag3_eq hk
    obtain ⟨hl4, hD, -⟩ := hp.diag3 hkd
    obtain ⟨hE, -, -⟩ := hp.face (by simp [hkd, FKind.isFace])
    have hT' : T = (b + 2) % 4 := by
      rw [← hT]; show (b + 2) % P.nodes.length = _; rw [hl4]
    have e3 : P.nodes.length - 1 = 3 := by omega
    have fc : ∀ i j, i % 4 = j % 4 → fnode P.nodes i = fnode P.nodes j := fun i j hij => fnode_congr4 hl4 hij
    simp only [Option.some.injEq] at hr
    subst hr
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero]
    simp only [dartOf_i3, dartOf_i2, dartOf_i x b P ht, dartOf_i x T P ht2]
    rw [zz_yE (hp.edge_prev b).1 (hp.edge_prev b).2, zz_yE (hp.edge b).1 (hp.edge b).2,
      zz_yE (hp.edge_prev T).1 (hp.edge_prev T).2, zz_yE (hp.edge T).1 (hp.edge T).2]
    rw [e3, fc (T + 3) (b + 1) (by omega), fc (T + 1) (b + 3) (by omega), fc T (b + 2) (by omega)]
    -- the edges
    have g0 := hp.edge b
    have g1 := hp.edge (b + 1)
    have g2 := hp.edge (b + 2)
    have g3 := hp.edge (b + 3)
    have u0 := hE b
    have u1 := hE (b + 1)
    have u2 := hE (b + 2)
    have u3 := hE (b + 3)
    unfold D at g0 g1 g2 g3
    unfold pp at u0 u1 u2 u3
    rw [h0_val] at u0 u1 u2 u3
    rw [show b + 1 + 1 = b + 2 by ring] at g1 u1
    rw [show b + 2 + 1 = b + 3 by ring] at g2 u2
    rw [fc (b + 3 + 1) b (by omega)] at g3 u3
    -- the diagonals
    have hper : ∀ m, pp σ P.nodes (m + 4) = pp σ P.nodes m := by
      intro m; have := hp.conv.per m; rwa [hl4] at this
    have d13 := diag_corner (le_refl 4) hper hD b
    have d02 := diag_corner (le_refl 4) hper hD (b + 1)
    unfold pp at d13 d02
    rw [fc (b + (4 - 1)) (b + 3) (by omega)] at d13
    rw [fc (b + 1 + 1) (b + 2) (by omega), fc (b + 1 + (4 - 1)) b (by omega), dist_comm] at d02
    have hq := perim_quad h107 (σ (fnode P.nodes b)) (σ (fnode P.nodes (b + 1))) (σ (fnode P.nodes (b + 2)))
      (σ (fnode P.nodes (b + 3))) ⟨g0.1, by linarith⟩ ⟨g1.1, by linarith⟩ ⟨g2.1, by linarith⟩
      ⟨g3.1, by linarith⟩ d02 d13
    norm_num [c8472, cD]
    linarith

end Rows

end Kepler.S9

#print axioms Kepler.S9.row_perimZ
