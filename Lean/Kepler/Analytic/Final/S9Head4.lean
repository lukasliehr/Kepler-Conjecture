import Kepler.Analytic.Final.S9Head3

/-!
# Section 9: the rows of `head.mod` (fourth part)

`yy1`–`yy16`, `tauStd`, `tauB5h`, `tauB4h`, `tau5h`, `main`.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

theorem D_wrap3 (σ : ℕ → R3) {l : List ℕ} (hl : l.length = 3) (i : ℕ) :
    dist (σ (fnode l (i + (l.length - 1)))) (σ (fnode l i)) = D σ l (i + 2) (i + 3) := by
  have e1 : fnode l (i + 3) = fnode l i := by rw [show i + 3 = i + l.length by rw [hl], fnode_add_len]
  unfold D; rw [hl, e1]

theorem D_mod3 (σ : ℕ → R3) {l : List ℕ} (hl : l.length = 3) (i j : ℕ) : D σ l (i + 3) j = D σ l i j := by
  unfold D; rw [show i + 3 = i + l.length by rw [hl], fnode_add_len]

theorem D_mod3' (σ : ℕ → R3) {l : List ℕ} (hl : l.length = 3) (i j : ℕ) : D σ l i (j + 3) = D σ l i j := by
  unfold D; rw [show j + 3 = j + l.length by rw [hl], fnode_add_len]

section Rows

variable (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
  (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br)
include hML h138 h088 h194 hR hC h

theorem row_yy12 {x b : ℕ} {r : Row} (hr : headRow .yy1 br x b = some r ∨ headRow .yy2 br x b = some r) :
    r.holds (zz σ br.faces) := by
  have hc := cD_pos
  rcases hr with hr | hr
  · obtain ⟨P, hP, ht, hcd, rfl⟩ := dartRow_some hr
    have hPm := getElem_mem' hP
    have hp := h.pf hML h138 h088 h194 hR hC hPm
    simp only [DSet.mem, band_eq, Bool.and_eq_true, dbig] at hcd
    obtain ⟨-, hl, hper⟩ := h.big P hPm hcd.2
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero]
    rw [dv_y4 hp, dv_y5 ht hp, dv_y6 ht hp, D_wrap3 σ hl, ← perim_cyc σ hl b] at *
    norm_num [c625, cD] at hper ⊢
    nlinarith
  · obtain ⟨P, hP, ht, hcd, rfl⟩ := dartRow_some hr
    have hPm := getElem_mem' hP
    have hp := h.pf hML h138 h088 h194 hR hC hPm
    simp only [DSet.mem, band_eq, Bool.and_eq_true, dsmall] at hcd
    obtain ⟨-, hl, hper⟩ := h.small P hPm hcd.2
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, zero_sub]
    rw [dv_y4 hp, dv_y5 ht hp, dv_y6 ht hp, D_wrap3 σ hl, ← perim_cyc σ hl b] at *
    norm_num [c625, cD] at hper ⊢
    nlinarith

theorem row_node {h' : Head} {x b : ℕ} {r : Row}
    (hh : h' = .yy3 ∨ h' = .yy4 ∨ h' = .yy5 ∨ h' = .yy6 ∨ h' = .yy7) (hr : headRow h' br x b = some r) :
    r.holds (zz σ br.faces) := by
  have hc := cD_pos
  rcases hh with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hcd, rfl⟩ := rowIf_some hr
    rw [band_eq, Bool.and_eq_true] at hcd
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero, zero_sub]
    obtain ⟨hxn, hx⟩ := h.hi x hcd.2
    rw [zz_yn (RealizesF.norm_ge hR hC hxn) (RealizesF.norm_le hR hC hxn)]
    norm_num [c218, cD]; nlinarith
  · obtain ⟨hcd, rfl⟩ := rowIf_some hr
    rw [band_eq, Bool.and_eq_true] at hcd
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero, zero_sub]
    obtain ⟨hxn, hx⟩ := h.lo x hcd.2
    rw [zz_yn (RealizesF.norm_ge hR hC hxn) (RealizesF.norm_le hR hC hxn)]
    norm_num [c218, cD]; nlinarith
  · obtain ⟨hcd, rfl⟩ := rowIf_some hr
    rw [band_eq, Bool.and_eq_true] at hcd
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero, zero_sub]
    obtain ⟨hh, hx⟩ := h.top x hcd.2
    obtain ⟨hxn, -⟩ := h.hi x hh
    rw [zz_yn (RealizesF.norm_ge hR hC hxn) (RealizesF.norm_le hR hC hxn)]
    norm_num [c236, cD]; nlinarith
  · obtain ⟨hcd, rfl⟩ := rowIf_some hr
    rw [band_eq, Bool.and_eq_true] at hcd
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero, zero_sub]
    obtain ⟨hh, hx⟩ := h.mid x hcd.2
    obtain ⟨hxn, -⟩ := h.hi x hh
    rw [zz_yn (RealizesF.norm_ge hR hC hxn) (RealizesF.norm_le hR hC hxn)]
    norm_num [c236, cD]; nlinarith
  · obtain ⟨hcd, rfl⟩ := rowIf_some hr
    rw [band_eq, Bool.and_eq_true] at hcd
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero, zero_sub]
    obtain ⟨hh, -⟩ := h.mid x hcd.2
    obtain ⟨hxn, hx⟩ := h.hi x hh
    rw [zz_yn (RealizesF.norm_ge hR hC hxn) (RealizesF.norm_le hR hC hxn)]
    norm_num [c218, cD]; nlinarith

theorem row_yy89 {x b : ℕ} {r : Row} (hr : headRow .yy8 br x b = some r ∨ headRow .yy9 br x b = some r) :
    r.holds (zz σ br.faces) := by
  have hc := cD_pos
  rcases hr with hr | hr
  · obtain ⟨P, hP, ht, hcd, rfl⟩ := dartRow_some hr
    have hPm := getElem_mem' hP
    have hp := h.pf hML h138 h088 h194 hR hC hPm
    have hne : P.nodes ≠ [] := by intro e; have := hp.k3; rw [e] at this; simp at this
    unfold eb at hcd
    rw [dartOf_i x b P ht, dartOf_i2] at hcd
    have hd := h.long _ _ (hp.lt _ (fnode_mem hne b)) (hp.lt _ (fnode_mem hne (b + 1))) hcd
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero]
    rw [dv_y6 ht hp]
    unfold D
    norm_num [c225, cD]; nlinarith
  · obtain ⟨P, hP, ht, hcd, rfl⟩ := dartRow_some hr
    have hPm := getElem_mem' hP
    have hp := h.pf hML h138 h088 h194 hR hC hPm
    have hne : P.nodes ≠ [] := by intro e; have := hp.k3; rw [e] at this; simp at this
    unfold eb at hcd
    rw [dartOf_i x b P ht, dartOf_i2] at hcd
    have hd := h.short _ _ (hp.lt _ (fnode_mem hne b)) (hp.lt _ (fnode_mem hne (b + 1))) hcd
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, zero_sub]
    rw [dv_y6 ht hp]
    unfold D
    norm_num [c225, cD]; nlinarith

theorem row_yy10 {x b : ℕ} {r : Row} (hr : headRow .yy10 br x b = some r) : r.holds (zz σ br.faces) := by
  have hc := cD_pos
  obtain ⟨P, hP, ht, hcd, rfl⟩ := dartRow_some hr
  have hPm := getElem_mem' hP
  have hp := h.pf hML h138 h088 h194 hR hC hPm
  rw [dkind] at hcd
  obtain ⟨hE, -, -⟩ := hp.face hcd
  have := hE b
  unfold Row.holds
  simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, zero_sub]
  rw [dv_y6 ht hp]
  rw [h0_val] at this
  unfold pp at this
  norm_num [c252, cD]
  unfold D; nlinarith

end Rows

end Kepler.S9
