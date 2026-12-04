import Kepler.Analytic.Final.S9Head4
import Kepler.Analytic.Final.S9Split

/-!
# Section 9: the rows of `head.mod` (fifth part)

`yy11`–`yy16` (the flat, super-flat and A-triangles), `tauStd`, `tauB5h`, `tauB4h`, `tau5h`, `main`.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

theorem s8_ge : (2.52 : ℝ) ≤ √8 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

section Rows

variable (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
  (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br)
include hML h138 h088 h194 hR hC h

theorem row_yy11_12_16 {h' : Head} {x b : ℕ} {r : Row} (hh : h' = .yy11 ∨ h' = .yy12 ∨ h' = .yy16)
    (hr : headRow h' br x b = some r) : r.holds (zz σ br.faces) := by
  have hc := cD_pos
  have h8 := k_cSqrt8L
  rcases hh with rfl | rfl | rfl
  · obtain ⟨P, hP, ht, hcd, rfl⟩ := dartRow_some hr
    have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
    simp only [DSet.mem, apexOf_iff, dkind, dt, isFF_iff] at hcd
    obtain ⟨hk, rfl⟩ := hcd
    obtain ⟨-, h12, -, -, -⟩ := hp.ff hk
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero]
    rw [dv_y4 hp]; rw [h0_val] at h12
    norm_num [c252, cD] at h12 ⊢; nlinarith
  · obtain ⟨P, hP, ht, hcd, rfl⟩ := dartRow_some hr
    have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
    simp only [DSet.mem, apexOf_iff, dkind, dt, isSF_iff] at hcd
    obtain ⟨hk, rfl⟩ := hcd
    obtain ⟨-, h12, -, -, -⟩ := hp.sf hk
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero]
    rw [dv_y4 hp]
    nlinarith
  · obtain ⟨P, hP, ht, hcd, rfl⟩ := dartRow_some hr
    have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
    simp only [DSet.mem, apexOf_iff, dkind, dt, isAF_iff] at hcd
    obtain ⟨hk, rfl⟩ := hcd
    obtain ⟨-, h12, -⟩ := hp.af hk
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, zero_sub]
    rw [dv_y4 hp]; rw [h0_val] at h12
    norm_num [c252, cD] at h12 ⊢; nlinarith

theorem row_yy13_14 {h' : Head} {x b : ℕ} {r : Row} (hh : h' = .yy13 ∨ h' = .yy14)
    (hr : headRow h' br x b = some r) : r.holds (zz σ br.faces) := by
  have hc := cD_pos
  rcases hh with rfl | rfl <;>
  · obtain ⟨P, hP, ht, hcd, rfl⟩ := dartRow_some hr
    have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
    simp only [DSet.mem, bor_eq, Bool.or_eq_true, apexOf_iff, dkind, dt, isFF_iff, isSF_iff] at hcd
    have key : P.nodes.length = 3 ∧ D σ P.nodes 0 1 ≤ 2 * h0 ∧ D σ P.nodes 2 0 ≤ 2 * h0 ∧ b = 0 := by
      rcases hcd with ⟨hk, hb⟩ | ⟨hk, hb⟩
      · obtain ⟨hl, -, -, h01, h20⟩ := hp.ff hk; exact ⟨hl, h01, h20, hb⟩
      · obtain ⟨hl, -, -, h01, h20⟩ := hp.sf hk; exact ⟨hl, h01, h20, hb⟩
    obtain ⟨hl, h01, h20, rfl⟩ := key
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, zero_sub]
    rw [h0_val] at h01 h20
    first
    | (rw [dv_y5 ht hp, D_wrap3 σ hl, D_mod3' σ hl]; norm_num [c252, cD] at h20 ⊢; nlinarith)
    | (rw [dv_y6 ht hp]; norm_num [c252, cD] at h01 ⊢; nlinarith)

theorem row_yy15 {x b : ℕ} {r : Row} (hr : headRow .yy15 br x b = some r) : r.holds (zz σ br.faces) := by
  have hc := cD_pos
  have h8 := k_cSqrt8U
  have s8 := s8_ge
  have hh : (2 : ℝ) * h0 = 2.52 := by rw [h0_val]; norm_num
  obtain ⟨P, hP, ht, hcd, rfl⟩ := dartRow_some hr
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [band_eq, Bool.and_eq_true, nbeq, dk] at hcd
  obtain ⟨hl, hsf⟩ := hcd
  have tri3 : ∀ c, D σ P.nodes 0 1 ≤ c → D σ P.nodes 1 2 ≤ c → D σ P.nodes 2 0 ≤ c →
      D σ P.nodes (b + 1) (b + 2) ≤ c := by
    intro c h1 h2 h3
    rcases D_tri σ hl (b + 1) with e | e | e <;> rw [show b + 1 + 1 = b + 2 by ring] at e <;> rw [e] <;> assumption
  have hb : D σ P.nodes (b + 1) (b + 2) ≤ √8 := by
    cases hk : P.kind with
    | ff => obtain ⟨-, -, h2, h3, h4⟩ := hp.ff hk; exact tri3 _ (by linarith) h2 (by linarith)
    | af => obtain ⟨-, h1, -, h2, -, h3⟩ := hp.af hk; exact tri3 _ h2 (by linarith) h3
    | sf =>
      obtain ⟨-, -, -, h3, h4⟩ := hp.sf hk
      have hb3 : b < 3 := by omega
      interval_cases b
      · exfalso
        have e : DSet.apex_sup_flat.mem br (dartOf x 0 P P.nodes.length) = true :=
          (apexOf_iff _ _ _).mpr ⟨by rw [dkind, hk]; rfl, rfl⟩
        rw [e, sel_true] at hsf
        exact absurd hsf (by simp)
      · show D σ P.nodes 2 3 ≤ √8
        rw [D_mod3' σ hl 2 0]; linarith
      · show D σ P.nodes 3 4 ≤ √8
        rw [D_mod3 σ hl 0 4, show (4 : ℕ) = 1 + 3 by rfl, D_mod3' σ hl 0 1]; linarith
    | apex4 => have := (hp.apex4 hk).1; omega
    | apex5 => have := (hp.apex5 hk).1; omega
    | std => obtain ⟨hE, -, -⟩ := hp.face (by rw [hk]; rfl); have := hE (b + 1); unfold pp at this; unfold D; linarith
    | flatFree => obtain ⟨hE, -, -⟩ := hp.face (by rw [hk]; rfl); have := hE (b + 1); unfold pp at this; unfold D; linarith
    | diag3 => obtain ⟨hE, -, -⟩ := hp.face (by rw [hk]; rfl); have := hE (b + 1); unfold pp at this; unfold D; linarith
  unfold Row.holds
  simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, zero_sub]
  rw [dv_y4 hp]
  nlinarith

theorem row_tauStd {x b : ℕ} {r : Row} (hr : headRow .tauStd br x b = some r) : r.holds (zz σ br.faces) := by
  have hc := cD_pos
  obtain ⟨-, P, hP, hrow⟩ := faceRow_some hr
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [sel_eq, nbeq_eq, decide_eq_true_eq] at hrow
  by_cases hf : P.kind.isFace = true
  · rw [if_pos hf] at hrow
    obtain ⟨-, -, hτ⟩ := hp.face hf
    have hτ' : dLoc P.nodes.length ≤ zz σ br.faces (.tau x) := by rw [zz_tau hP hp]; exact hτ
    have fin : ∀ c : ℕ, (c : ℝ) ≤ cD * zz σ br.faces (.tau x) → r = ⟨[(.tau x, cD)], [], c, 0⟩ → r.holds (zz σ br.faces) := by
      intro c hcz e; subst e; unfold Row.holds; simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero]
      exact hcz
    by_cases h3 : P.nodes.length = 3
    · rw [if_pos h3] at hrow; simp only [Option.some.injEq] at hrow
      rw [h3] at hτ'; simp only [dLoc] at hτ'
      exact fin 0 (by simp; nlinarith) hrow.symm
    rw [if_neg h3] at hrow
    by_cases h4 : P.nodes.length = 4
    · rw [if_pos h4] at hrow; simp only [Option.some.injEq] at hrow
      rw [h4] at hτ'; simp only [dLoc] at hτ'
      exact fin _ (by norm_num [c206, cD]; nlinarith) hrow.symm
    rw [if_neg h4] at hrow
    by_cases h5 : P.nodes.length = 5
    · rw [if_pos h5] at hrow; simp only [Option.some.injEq] at hrow
      rw [h5] at hτ'; simp only [dLoc] at hτ'
      exact fin _ (by norm_num [c4819, cD]; nlinarith) hrow.symm
    rw [if_neg h5] at hrow
    by_cases h6 : P.nodes.length = 6
    · rw [if_pos h6] at hrow; simp only [Option.some.injEq] at hrow
      rw [h6] at hτ'; norm_num [dLoc] at hτ'
      exact fin _ (by norm_num [c712, cD]; nlinarith) hrow.symm
    · rw [if_neg h6] at hrow; simp at hrow
  · rw [if_neg hf] at hrow; simp at hrow

theorem row_tauB {h' : Head} {x b : ℕ} {r : Row} (hh : h' = .tauB5h ∨ h' = .tauB4h ∨ h' = .tau5h)
    (hr : headRow h' br x b = some r) : r.holds (zz σ br.faces) := by
  have hc := cD_pos
  rcases hh with rfl | rfl | rfl
  · obtain ⟨-, P, hP, hrow⟩ := faceRow_some hr
    have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
    obtain ⟨hk, rfl⟩ := rowIf_some hrow
    rw [isApex5_iff] at hk
    have hτ := hp.tau5 hk
    have hl := (hp.apex5 hk).1
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero]
    rw [zz_tau hP hp, hl]
    norm_num [c616, cD]; nlinarith
  · obtain ⟨-, P, hP, hrow⟩ := faceRow_some hr
    have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
    obtain ⟨hk, rfl⟩ := rowIf_some hrow
    rw [isApex4_iff] at hk
    have hτ := hp.tau4 hk
    have hl := (hp.apex4 hk).1
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero]
    rw [zz_tau hP hp, hl]
    norm_num [c477, cD]; nlinarith
  · obtain ⟨-, P, hP, hrow⟩ := faceRow_some hr
    have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
    obtain ⟨hk, rfl⟩ := rowIf_some hrow
    rw [band_eq, Bool.and_eq_true, isFlatFree_iff, nbeq] at hk
    have hτ := hp.ffree hk.1 hk.2
    unfold Row.holds
    simp only [evalT_cons, evalT_nil, add_zero, Nat.cast_zero, sub_zero]
    rw [zz_tau hP hp, hk.2]
    norm_num [c616, cD]; nlinarith

theorem row_main {x b : ℕ} {r : Row} (hr : headRow .main br x b = some r) : r.holds (zz σ br.faces) := by
  have hc := cD_pos
  have hn := RealizesF.n_le hR hC
  have hL3 := RealizesF.L3 hR hC
  have hr' : rowIf (band (Nat.beq x 0) (Nat.beq b 0)) ⟨[], maskTerms cLn (nodeMask br.faces) 16, c12,
      Nat.mul (popc (nodeMask br.faces) 16) c252Ln⟩ = some r := hr
  obtain ⟨-, rfl⟩ := rowIf_some hr'
  unfold Row.holds
  simp only [evalT_nil, zero_sub]
  rw [evalT_maskTerms, nmul, popc_nodeMask hR hC h]
  have e : ∑ i ∈ Finset.range 16, (if nb (nodeMask br.faces) i = true then (cLn : ℝ) * zz σ br.faces (.yn i) else 0) =
      ∑ i ∈ Finset.range n, (cLn : ℝ) * ‖σ i‖ := by
    rw [← Finset.sum_filter]
    have ef : (Finset.range 16).filter (fun i => nb (nodeMask br.faces) i = true) = Finset.range n := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, h.nodeMask_iff hR hC]; omega
    rw [ef]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [zz_yn (RealizesF.norm_ge hR hC hi') (RealizesF.norm_le hR hC hi')]
  rw [e, ← Finset.mul_sum]
  have e2 : ∑ i ∈ Finset.range n, (2.52 - ‖σ i‖) / 0.52 = 63 / 13 * n - 25 / 13 * ∑ i ∈ Finset.range n, ‖σ i‖ := by
    rw [show (fun i => (2.52 - ‖σ i‖) / 0.52) = fun i => 63 / 13 - 25 / 13 * ‖σ i‖ from by
      funext i; ring]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [e2] at hL3
  push_cast
  norm_num [cLn, c12, c252Ln, cD]
  nlinarith

end Rows

end Kepler.S9
