import Kepler.Analytic.Final.S9Alt

/-!
# Section 9: the angles at a node add up to `2π` ((L1))

The corners of the faces of `a` at the node `v` correspond to the darts `(σ v, b)` of `G(W)` (`Realizes.darts`),
and the corner of the face of the dart `(σ v, b)` at `σ v` is `azim (σ v) b (nxt (σ v) b)`; these add up to `2π`
(`GGraph.angle_sum`).
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

theorem list_sum_range {α : Type} (l : List α) (f : α → ℝ) (d : α) :
    (l.map f).sum = ∑ j ∈ Finset.range l.length, f (l.getD j d) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem getD_mem' {l : List (List ℕ)} {j : ℕ} (h : j < l.length) : l.getD j [] ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem _

/-- **The angles of the faces of `a` at a node add up to `2π`.** -/
theorem angle_total (hR : Realizes W a n σ) (hC : Contravening W) {v : ℕ} (hv : v < n) :
    (a.map fun F => angAt σ F v).sum = 2 * π := by
  have hA := hC.adm
  set G := pgraph W with hG
  have hsum := angle_sum hA (a := σ v) (hR.mem v hv)
  -- the corners as a sum over pairs `(j, t)`
  set S := ((Finset.range a.length) ×ˢ (Finset.range 7)).filter
    (fun x => x.2 < (a.getD x.1 []).length ∧ (a.getD x.1 []).getD x.2 0 = v) with hS
  set g : ℕ × ℕ → ℝ := fun x => corner (pp σ (a.getD x.1 [])) (a.getD x.1 []).length x.2 with hg
  have e1 : (a.map fun F => angAt σ F v).sum = ∑ x ∈ S, g x := by
    rw [list_sum_range a _ [], hS, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm := getD_mem' (Finset.mem_range.mp hj)
    have h6 := walk_le6 hC (RealizesF.walk hR hjm)
    unfold angAt
    rw [← Finset.sum_range_add_sum_Ico _ (show (a.getD j []).length ≤ 7 by omega)]
    have e0 : ∑ t ∈ Finset.Ico (a.getD j []).length 7,
        (if t < (a.getD j []).length ∧ (a.getD j []).getD t 0 = v then g (j, t) else 0) = 0 :=
      Finset.sum_eq_zero (fun t ht => by rw [if_neg (by have := (Finset.mem_Ico.mp ht).1; omega)])
    rw [e0, add_zero]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    simp only [hg, ht', true_and]
  -- the bijection with the neighbours of `σ v`
  have e2 : ∑ x ∈ S, g x = ∑ b ∈ G.nbrs (σ v), azim (σ v) b (G.nxt (σ v) b) := by
    apply Finset.sum_bij (fun x _ => σ (fnode (a.getD x.1 []) (x.2 + 1)))
    · intro x hx
      simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      obtain ⟨⟨hj, -⟩, ht, hvx⟩ := hx
      have hw := RealizesF.walk hR (getD_mem' hj)
      have hE := hw.edge x.2
      have e : pp σ (a.getD x.1 []) x.2 = σ v := by
        show σ (fnode _ x.2) = σ v; rw [fnode_lt ht, hvx]
      rw [e] at hE
      exact G.mem_nbrs.mpr ⟨(hA.pre.edge_mem _ _ hE).2.1, hE⟩
    · intro x hx y hy hxy
      simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hy
      obtain ⟨⟨hxj, -⟩, hxt, hxv⟩ := hx
      obtain ⟨⟨hyj, -⟩, hyt, hyv⟩ := hy
      have hwx := RealizesF.walk hR (getD_mem' hxj)
      have hEx := hwx.edge x.2
      have ex : σ (fnode (a.getD x.1 []) x.2) = σ v := by rw [fnode_lt hxt, hxv]
      have ey : σ (fnode (a.getD y.1 []) y.2) = σ v := by rw [fnode_lt hyt, hyv]
      have hd : G.E (σ v, σ (fnode (a.getD x.1 []) (x.2 + 1))).1 (σ v, σ (fnode (a.getD x.1 []) (x.2 + 1))).2 := by
        show G.E (σ v) _
        rw [← ex]; exact hEx
      obtain ⟨jt, -, huniq⟩ := hR.darts _ hd
      have h1 := huniq x ⟨hxj, hxt, by rw [ex]⟩
      have h2 := huniq y ⟨hyj, hyt, by rw [ey, hxy]⟩
      rw [h1, h2]
    · intro b hb
      have hE := (G.mem_nbrs.mp hb).2
      obtain ⟨⟨j, t⟩, ⟨hj, ht, e⟩, -⟩ := hR.darts (σ v, b) hE
      simp only at hj ht e
      have e1 : σ v = σ (fnode (a.getD j []) t) := congrArg Prod.fst e
      have e2 : b = σ (fnode (a.getD j []) (t + 1)) := congrArg Prod.snd e
      have hlt := RealizesF.fnode_lt' hR (getD_mem' hj) t
      have hvt : fnode (a.getD j []) t = v := (hR.inj v hv _ hlt e1).symm
      have h6 := walk_le6 hC (RealizesF.walk hR (getD_mem' hj))
      refine ⟨(j, t), ?_, e2.symm⟩
      simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨hj, by omega⟩, ht, ?_⟩
      rw [← fnode_lt ht, hvt]
    · intro x hx
      simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      obtain ⟨⟨hj, -⟩, ht, hvx⟩ := hx
      have hw := RealizesF.walk hR (getD_mem' hj)
      have hk := hw.three
      set F := a.getD x.1 [] with hF
      have hnx := hw.nxt (x.2 + (F.length - 1))
      rw [show x.2 + (F.length - 1) + 1 = x.2 + F.length by omega,
        show x.2 + (F.length - 1) + 2 = (x.2 + 1) + F.length by omega, hw.per, hw.per] at hnx
      have e : pp σ F x.2 = σ v := by show σ (fnode F x.2) = σ v; rw [fnode_lt ht, hvx]
      rw [e] at hnx
      simp only [hg, corner]
      rw [show G.nxt (σ v) (σ (fnode F (x.2 + 1))) = pp σ F (x.2 + (F.length - 1)) from hnx]
      rw [e]
      rfl
  rw [e1, e2, hsum]

end Kepler.S9

#print axioms Kepler.S9.angle_total
