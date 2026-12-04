import Kepler.Analytic.Final.S9FamKind2

/-!
# Section 9: the kinds of darts of the families (written by `certgen/s9/kindgen.py`)

`kind_<s>`: a dart of the kind `s` of a realized branch satisfies `TriV` (or `NTV`) at its simplex, which lies in
the box `KB_s` of the kind.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

section Kinds

variable (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (h194 : Ineq.Entry0194)
  (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br)
  {j t : ℕ} {P : Face} (hP : br.faces[j]? = some P) (ht : t < P.nodes.length)
include hML h138 h088 h194 hR hC h hP ht

theorem kind_apex_A (hmem : DSet.apex_A.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apex_A (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨hk, rfl⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  have hl : P.nodes.length = 3 := (hp.af hk).1
  obtain ⟨q4, q5, q6⟩ := (box_af hML h138 h088 h194 hR hC h hP ht hk).1 rfl
  obtain ⟨q4a, q4b⟩ := q4
  obtain ⟨q5a, q5b⟩ := q5
  obtain ⟨q6a, q6b⟩ := q6
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_apex_A
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_apex_flat (hmem : DSet.apex_flat.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apex_flat (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨hk, rfl⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  have hl : P.nodes.length = 3 := (hp.ff hk).1
  obtain ⟨q4, q5, q6⟩ := box_ff hML h138 h088 h194 hR hC h hP ht hk rfl
  obtain ⟨q4a, q4b⟩ := q4
  obtain ⟨q5a, q5b⟩ := q5
  obtain ⟨q6a, q6b⟩ := q6
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_apex_flat
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_apex_flat_h (hmem : DSet.apex_flat_h.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apex_flat_h (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hk, rfl⟩, hhi1⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  have hl : P.nodes.length = 3 := (hp.ff hk).1
  obtain ⟨q4, q5, q6⟩ := box_ff hML h138 h088 h194 hR hC h hP ht hk rfl
  obtain ⟨q4a, q4b⟩ := q4
  obtain ⟨q5a, q5b⟩ := q5
  obtain ⟨q6a, q6b⟩ := q6
  have := ch1 hhi1
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_apex_flat_h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_apex_flat_hll (hmem : DSet.apex_flat_hll.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apex_flat_hll (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hk, rfl⟩, hlo3, hhi1, hlo2⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  have hl : P.nodes.length = 3 := (hp.ff hk).1
  obtain ⟨q4, q5, q6⟩ := box_ff hML h138 h088 h194 hR hC h hP ht hk rfl
  obtain ⟨q4a, q4b⟩ := q4
  obtain ⟨q5a, q5b⟩ := q5
  obtain ⟨q6a, q6b⟩ := q6
  have := cl3 hlo3
  have := ch1 hhi1
  have := cl2 hlo2
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_apex_flat_hll
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_apex_flat_l (hmem : DSet.apex_flat_l.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apex_flat_l (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hk, rfl⟩, hlo1⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  have hl : P.nodes.length = 3 := (hp.ff hk).1
  obtain ⟨q4, q5, q6⟩ := box_ff hML h138 h088 h194 hR hC h hP ht hk rfl
  obtain ⟨q4a, q4b⟩ := q4
  obtain ⟨q5a, q5b⟩ := q5
  obtain ⟨q6a, q6b⟩ := q6
  have := cl1 hlo1
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_apex_flat_l
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_apex_std3_hll (hmem : DSet.apex_std3_hll.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apex_std3_hll (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hf, hl⟩, hlo3, hhi1, hlo2⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a4, e4, l4, s4⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  have Fe := kface hML h138 h088 h194 hR hC h hP ht hf
  have u4 : (dsx σ P.nodes t).x4 ≤ 6.3504 := by rw [e4]; exact Fe _
  have u5 : (dsx σ P.nodes t).x5 ≤ 6.3504 := by rw [e5]; exact Fe _
  have u6 : (dsx σ P.nodes t).x6 ≤ 6.3504 := by rw [e6]; exact Fe _
  have := cl3 hlo3
  have := ch1 hhi1
  have := cl2 hlo2
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_apex_std3_hll
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_apex_std3_lhh (hmem : DSet.apex_std3_lhh.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apex_std3_lhh (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hf, hl⟩, hhi3, hlo1, hhi2⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a4, e4, l4, s4⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  have Fe := kface hML h138 h088 h194 hR hC h hP ht hf
  have u4 : (dsx σ P.nodes t).x4 ≤ 6.3504 := by rw [e4]; exact Fe _
  have u5 : (dsx σ P.nodes t).x5 ≤ 6.3504 := by rw [e5]; exact Fe _
  have u6 : (dsx σ P.nodes t).x6 ≤ 6.3504 := by rw [e6]; exact Fe _
  have := ch3 hhi3
  have := cl1 hlo1
  have := ch2 hhi2
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_apex_std3_lhh
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_apex_std3_lll_wxx (hmem : DSet.apex_std3_lll_wxx.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apex_std3_lll_wxx (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hf, hl⟩, ⟨hlo3, hlo1, hlo2⟩, hlg4⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a4, e4, l4, s4⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  have Fe := kface hML h138 h088 h194 hR hC h hP ht hf
  have u4 : (dsx σ P.nodes t).x4 ≤ 6.3504 := by rw [e4]; exact Fe _
  have u5 : (dsx σ P.nodes t).x5 ≤ 6.3504 := by rw [e5]; exact Fe _
  have u6 : (dsx σ P.nodes t).x6 ≤ 6.3504 := by rw [e6]; exact Fe _
  have := cl3 hlo3
  have := cl1 hlo1
  have := cl2 hlo2
  have := l4 hlg4
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_apex_std3_lll_wxx
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_apex_std3_lll_xww (hmem : DSet.apex_std3_lll_xww.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apex_std3_lll_xww (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hf, hl⟩, ⟨hlo3, hlo1, hlo2⟩, hlg6, hlg5⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a4, e4, l4, s4⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  have Fe := kface hML h138 h088 h194 hR hC h hP ht hf
  have u4 : (dsx σ P.nodes t).x4 ≤ 6.3504 := by rw [e4]; exact Fe _
  have u5 : (dsx σ P.nodes t).x5 ≤ 6.3504 := by rw [e5]; exact Fe _
  have u6 : (dsx σ P.nodes t).x6 ≤ 6.3504 := by rw [e6]; exact Fe _
  have := cl3 hlo3
  have := cl1 hlo1
  have := cl2 hlo2
  have := l6 hlg6
  have := l5 hlg5
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_apex_std3_lll_xww
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_apex_std3_small_hll (hmem : DSet.apex_std3_small_hll.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apex_std3_small_hll (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hf, hl⟩, ⟨hlo3, hhi1, hlo2⟩, hs⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a4, e4, l4, s4⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  have Fe := kface hML h138 h088 h194 hR hC h hP ht hf
  have u4 : (dsx σ P.nodes t).x4 ≤ 6.3504 := by rw [e4]; exact Fe _
  have u5 : (dsx σ P.nodes t).x5 ≤ 6.3504 := by rw [e5]; exact Fe _
  have u6 : (dsx σ P.nodes t).x6 ≤ 6.3504 := by rw [e6]; exact Fe _
  have Fs := ksmall hML h138 h088 h194 hR hC h hP ht hs
  have v4 : (dsx σ P.nodes t).x4 ≤ 5.0625 := by rw [e4]; exact Fs _
  have v5 : (dsx σ P.nodes t).x5 ≤ 5.0625 := by rw [e5]; exact Fs _
  have v6 : (dsx σ P.nodes t).x6 ≤ 5.0625 := by rw [e6]; exact Fs _
  have := cl3 hlo3
  have := ch1 hhi1
  have := cl2 hlo2
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_apex_std3_small_hll
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_apex_sup_flat (hmem : DSet.apex_sup_flat.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apex_sup_flat (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨hk, rfl⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  have hl : P.nodes.length = 3 := (hp.sf hk).1
  obtain ⟨q4, q5, q6⟩ := box_sf hML h138 h088 h194 hR hC h hP ht hk rfl
  obtain ⟨q4a, q4b⟩ := q4
  obtain ⟨q5a, q5b⟩ := q5
  obtain ⟨q6a, q6b⟩ := q6
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_apex_sup_flat
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_apexf4 (hmem : DSet.apexf4.mem br (dartOf j t P P.nodes.length) = true) :
    NTV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apexf4 (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨hk, rfl⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨q4, -, H, -⟩ := box_apex4 hML h138 h088 h194 hR hC h hP ht hk
  obtain ⟨q5, q6⟩ := H rfl
  obtain ⟨q5a, q5b⟩ := q5
  obtain ⟨q6a, q6b⟩ := q6
  refine ⟨ntDart hR hC hP ht hp, ?_⟩
  unfold KB_apexf4
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_apexf5 (hmem : DSet.apexf5.mem br (dartOf j t P P.nodes.length) = true) :
    NTV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apexf5 (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨hk, rfl⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨q4, -, H, -⟩ := box_apex5 hML h138 h088 h194 hR hC h hP ht hk
  obtain ⟨q5, q6⟩ := H rfl
  obtain ⟨q5a, q5b⟩ := q5
  obtain ⟨q6a, q6b⟩ := q6
  refine ⟨ntDart hR hC hP ht hp, ?_⟩
  unfold KB_apexf5
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_apexfA (hmem : DSet.apexfA.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apexfA (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨hk, rfl⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  have hl : P.nodes.length = 3 := (hp.af hk).1
  obtain ⟨q4, q5, q6⟩ := (box_af hML h138 h088 h194 hR hC h hP ht hk).2.1 rfl
  obtain ⟨q4a, q4b⟩ := q4
  obtain ⟨q5a, q5b⟩ := q5
  obtain ⟨q6a, q6b⟩ := q6
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_apexfA
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_apexff4 (hmem : DSet.apexff4.mem br (dartOf j t P P.nodes.length) = true) :
    NTV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apexff4 (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨hk, rfl⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨q4, -, -, H⟩ := box_apex4 hML h138 h088 h194 hR hC h hP ht hk
  obtain ⟨q5, q6⟩ := H rfl
  obtain ⟨q5a, q5b⟩ := q5
  obtain ⟨q6a, q6b⟩ := q6
  refine ⟨ntDart hR hC hP ht hp, ?_⟩
  unfold KB_apexff4
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_apexff5 (hmem : DSet.apexff5.mem br (dartOf j t P P.nodes.length) = true) :
    NTV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apexff5 (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨hk, rfl⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨q4, -, -, H⟩ := box_apex5 hML h138 h088 h194 hR hC h hP ht hk
  obtain ⟨q5, q6⟩ := H rfl
  obtain ⟨q5a, q5b⟩ := q5
  obtain ⟨q6a, q6b⟩ := q6
  refine ⟨ntDart hR hC hP ht hp, ?_⟩
  unfold KB_apexff5
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_apexffA (hmem : DSet.apexffA.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_apexffA (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨hk, rfl⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  have hl : P.nodes.length = 3 := (hp.af hk).1
  obtain ⟨q4, q5, q6⟩ := (box_af hML h138 h088 h194 hR hC h hP ht hk).2.2 rfl
  obtain ⟨q4a, q4b⟩ := q4
  obtain ⟨q5a, q5b⟩ := q5
  obtain ⟨q6a, q6b⟩ := q6
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_apexffA
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_dart4_diag3 (hmem : DSet.dart4_diag3.mem br (dartOf j t P P.nodes.length) = true) :
    NTV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_dart4_diag3 (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  have hk := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨q4, q5, q6⟩ := box_diag3 hML h138 h088 h194 hR hC h hP ht hk
  obtain ⟨q5a, q5b⟩ := q5
  obtain ⟨q6a, q6b⟩ := q6
  refine ⟨ntDart hR hC hP ht hp, ?_⟩
  unfold KB_dart4_diag3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_dartX (hmem : DSet.dartX.mem br (dartOf j t P P.nodes.length) = true) :
    NTV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_dartX (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  have hm := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  have H : (6.3504 : ℝ) ≤ (dsx σ P.nodes t).x4 ∧ ((4 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 6.3504) ∧
      ((4 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 6.3504) := by
    rcases hm with ⟨hk, hT⟩ | ⟨hf, hk⟩
    · obtain ⟨q4, H, -, -⟩ := box_apex5 hML h138 h088 h194 hR hC h hP ht hk
      have hl := (hp.apex5 hk).1
      exact ⟨q4, H (by omega)⟩
    · exact box_face hML h138 h088 h194 hR hC h hP ht hf (by omega)
  obtain ⟨q4, q5, q6⟩ := H
  obtain ⟨q5a, q5b⟩ := q5
  obtain ⟨q6a, q6b⟩ := q6
  refine ⟨ntDart hR hC hP ht hp, ?_⟩
  unfold KB_dartX
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_dartY (hmem : DSet.dartY.mem br (dartOf j t P P.nodes.length) = true) :
    NTV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_dartY (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  have hm := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  have H : (8 : ℝ) ≤ (dsx σ P.nodes t).x4 ∧ ((4 : ℝ) ≤ (dsx σ P.nodes t).x5 ∧ (dsx σ P.nodes t).x5 ≤ 6.3504) ∧
      ((4 : ℝ) ≤ (dsx σ P.nodes t).x6 ∧ (dsx σ P.nodes t).x6 ≤ 6.3504) := by
    rcases hm with ⟨hk, ht0⟩ | ⟨hk, hT⟩
    · obtain ⟨⟨q4, -⟩, q5, q6⟩ := box_sf hML h138 h088 h194 hR hC h hP ht hk ht0
      exact ⟨q4, q5, q6⟩
    · obtain ⟨q4, H, -, -⟩ := box_apex4 hML h138 h088 h194 hR hC h hP ht hk
      have hl := (hp.apex4 hk).1
      exact ⟨q4, H (by omega)⟩
  obtain ⟨q4, q5, q6⟩ := H
  obtain ⟨q5a, q5b⟩ := q5
  obtain ⟨q6a, q6b⟩ := q6
  refine ⟨ntDart hR hC hP ht hp, ?_⟩
  unfold KB_dartY
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_dart_Hll_n (hmem : DSet.dart_Hll_n.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_dart_Hll_n (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hf, hl⟩, ⟨hlo3, hhi1, hlo2⟩, hsh4, htop1⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a4, e4, l4, s4⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  have Fe := kface hML h138 h088 h194 hR hC h hP ht hf
  have u4 : (dsx σ P.nodes t).x4 ≤ 6.3504 := by rw [e4]; exact Fe _
  have u5 : (dsx σ P.nodes t).x5 ≤ 6.3504 := by rw [e5]; exact Fe _
  have u6 : (dsx σ P.nodes t).x6 ≤ 6.3504 := by rw [e6]; exact Fe _
  have := cl3 hlo3
  have := ch1 hhi1
  have := cl2 hlo2
  have := s4 hsh4
  have := ct1 htop1
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_dart_Hll_n
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_dart_Hll_w (hmem : DSet.dart_Hll_w.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_dart_Hll_w (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hf, hl⟩, ⟨hlo3, hhi1, hlo2⟩, hlg4, htop1⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a4, e4, l4, s4⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  have Fe := kface hML h138 h088 h194 hR hC h hP ht hf
  have u4 : (dsx σ P.nodes t).x4 ≤ 6.3504 := by rw [e4]; exact Fe _
  have u5 : (dsx σ P.nodes t).x5 ≤ 6.3504 := by rw [e5]; exact Fe _
  have u6 : (dsx σ P.nodes t).x6 ≤ 6.3504 := by rw [e6]; exact Fe _
  have := cl3 hlo3
  have := ch1 hhi1
  have := cl2 hlo2
  have := l4 hlg4
  have := ct1 htop1
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_dart_Hll_w
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_dart_mll_n (hmem : DSet.dart_mll_n.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_dart_mll_n (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hf, hl⟩, ⟨hlo3, hhi1, hlo2⟩, hsh4, hmid1⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a4, e4, l4, s4⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  have Fe := kface hML h138 h088 h194 hR hC h hP ht hf
  have u4 : (dsx σ P.nodes t).x4 ≤ 6.3504 := by rw [e4]; exact Fe _
  have u5 : (dsx σ P.nodes t).x5 ≤ 6.3504 := by rw [e5]; exact Fe _
  have u6 : (dsx σ P.nodes t).x6 ≤ 6.3504 := by rw [e6]; exact Fe _
  have := cl3 hlo3
  have := ch1 hhi1
  have := cl2 hlo2
  have := s4 hsh4
  have := cm1 hmid1
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_dart_mll_n
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_dart_mll_w (hmem : DSet.dart_mll_w.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_dart_mll_w (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hf, hl⟩, ⟨hlo3, hhi1, hlo2⟩, hlg4, hmid1⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a4, e4, l4, s4⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  have Fe := kface hML h138 h088 h194 hR hC h hP ht hf
  have u4 : (dsx σ P.nodes t).x4 ≤ 6.3504 := by rw [e4]; exact Fe _
  have u5 : (dsx σ P.nodes t).x5 ≤ 6.3504 := by rw [e5]; exact Fe _
  have u6 : (dsx σ P.nodes t).x6 ≤ 6.3504 := by rw [e6]; exact Fe _
  have := cl3 hlo3
  have := ch1 hhi1
  have := cl2 hlo2
  have := l4 hlg4
  have := cm1 hmid1
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_dart_mll_w
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_dart_std3 (hmem : DSet.dart_std3.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_dart_std3 (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨hf, hl⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a4, e4, l4, s4⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  have Fe := kface hML h138 h088 h194 hR hC h hP ht hf
  have u4 : (dsx σ P.nodes t).x4 ≤ 6.3504 := by rw [e4]; exact Fe _
  have u5 : (dsx σ P.nodes t).x5 ≤ 6.3504 := by rw [e5]; exact Fe _
  have u6 : (dsx σ P.nodes t).x6 ≤ 6.3504 := by rw [e6]; exact Fe _
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_dart_std3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_dart_std3_big (hmem : DSet.dart_std3_big.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_dart_std3_big (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hf, hl⟩, hb⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a4, e4, l4, s4⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  have Fe := kface hML h138 h088 h194 hR hC h hP ht hf
  have u4 : (dsx σ P.nodes t).x4 ≤ 6.3504 := by rw [e4]; exact Fe _
  have u5 : (dsx σ P.nodes t).x5 ≤ 6.3504 := by rw [e5]; exact Fe _
  have u6 : (dsx σ P.nodes t).x6 ≤ 6.3504 := by rw [e6]; exact Fe _
  have B := kbig hML h138 h088 h194 hR hC h hP ht hb hl
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_dart_std3_big
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, B⟩ <;> linarith

theorem kind_dart_std3_big_200_218 (hmem : DSet.dart_std3_big_200_218.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_dart_std3_big_200_218 (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hf, hl⟩, ⟨hlo3, hlo1, hlo2⟩, hb⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a4, e4, l4, s4⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  have Fe := kface hML h138 h088 h194 hR hC h hP ht hf
  have u4 : (dsx σ P.nodes t).x4 ≤ 6.3504 := by rw [e4]; exact Fe _
  have u5 : (dsx σ P.nodes t).x5 ≤ 6.3504 := by rw [e5]; exact Fe _
  have u6 : (dsx σ P.nodes t).x6 ≤ 6.3504 := by rw [e6]; exact Fe _
  have B := kbig hML h138 h088 h194 hR hC h hP ht hb hl
  have := cl3 hlo3
  have := cl1 hlo1
  have := cl2 hlo2
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_dart_std3_big_200_218
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, B⟩ <;> linarith

theorem kind_dart_std3_lw (hmem : DSet.dart_std3_lw.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_dart_std3_lw (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hf, hl⟩, hb, hlg4, hlo1⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a4, e4, l4, s4⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  have Fe := kface hML h138 h088 h194 hR hC h hP ht hf
  have u4 : (dsx σ P.nodes t).x4 ≤ 6.3504 := by rw [e4]; exact Fe _
  have u5 : (dsx σ P.nodes t).x5 ≤ 6.3504 := by rw [e5]; exact Fe _
  have u6 : (dsx σ P.nodes t).x6 ≤ 6.3504 := by rw [e6]; exact Fe _
  have := l4 hlg4
  have := cl1 hlo1
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_dart_std3_lw
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_dart_std3_mini (hmem : DSet.dart_std3_mini.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_dart_std3_mini (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hf, hl⟩, ⟨hlo3, hlo1, hlo2⟩, hsm⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a4, e4, l4, s4⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  have Fe := kface hML h138 h088 h194 hR hC h hP ht hf
  have u4 : (dsx σ P.nodes t).x4 ≤ 6.3504 := by rw [e4]; exact Fe _
  have u5 : (dsx σ P.nodes t).x5 ≤ 6.3504 := by rw [e5]; exact Fe _
  have u6 : (dsx σ P.nodes t).x6 ≤ 6.3504 := by rw [e6]; exact Fe _
  have := cl3 hlo3
  have := cl1 hlo1
  have := cl2 hlo2
  have hv : (dsx σ P.nodes t).x4 ≤ 5.0625 ∧ (dsx σ P.nodes t).x5 ≤ 5.0625 ∧ (dsx σ P.nodes t).x6 ≤ 5.0625 := by
    rcases hsm with hs | ⟨sh6, sh4, sh5⟩
    · have Fs := ksmall hML h138 h088 h194 hR hC h hP ht hs
      exact ⟨by rw [e4]; exact Fs _, by rw [e5]; exact Fs _, by rw [e6]; exact Fs _⟩
    · exact ⟨s4 sh4, s5 sh5, s6 sh6⟩
  obtain ⟨v4, v5, v6⟩ := hv
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_dart_std3_mini
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem kind_dart_std3_small (hmem : DSet.dart_std3_small.mem br (dartOf j t P P.nodes.length) = true) :
    TriV (fun s => zz σ br.faces (s.var (dartOf j t P P.nodes.length))) (dsx σ P.nodes t) ∧
      KB_dart_std3_small (dsx σ P.nodes t) := by
  have hp := h.pf hML h138 h088 h194 hR hC (getElem_mem' hP)
  simp only [DSet.mem, std3, lll, hll, lhh, apexOf, band_eq, bor_eq, Bool.and_eq_true, Bool.or_eq_true, nbeq, dkind, dk, dt, dbig, dsmall, eb, dartOf_i j t P ht, dartOf_i2, dartOf_i3, dartOf_i4, isFF_iff, isSF_iff, isAF_iff, isApex4_iff, isApex5_iff, isDiag3_iff, nadd] at hmem
  obtain ⟨⟨hf, hl⟩, hs⟩ := hmem
  obtain ⟨a1, b1⟩ := kx1 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a2, b2⟩ := kx2 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a3, b3⟩ := kx3 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl1, ch1, cm1, ct1⟩ := kx1c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl2, ch2⟩ := kx2c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨cl3, ch3⟩ := kx3c hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a5, e5, l5, s5⟩ := kx5 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a6, e6, l6, s6⟩ := kx6 hML h138 h088 h194 hR hC h hP ht
  obtain ⟨a4, e4, l4, s4⟩ := kx4 hML h138 h088 h194 hR hC h hP ht hl
  have Fe := kface hML h138 h088 h194 hR hC h hP ht hf
  have u4 : (dsx σ P.nodes t).x4 ≤ 6.3504 := by rw [e4]; exact Fe _
  have u5 : (dsx σ P.nodes t).x5 ≤ 6.3504 := by rw [e5]; exact Fe _
  have u6 : (dsx σ P.nodes t).x6 ≤ 6.3504 := by rw [e6]; exact Fe _
  have Fs := ksmall hML h138 h088 h194 hR hC h hP ht hs
  have v4 : (dsx σ P.nodes t).x4 ≤ 5.0625 := by rw [e4]; exact Fs _
  have v5 : (dsx σ P.nodes t).x5 ≤ 5.0625 := by rw [e5]; exact Fs _
  have v6 : (dsx σ P.nodes t).x6 ≤ 5.0625 := by rw [e6]; exact Fs _
  refine ⟨triDart hR hC hP ht hp hl, ?_⟩
  unfold KB_dart_std3_small
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

end Kinds

end Kepler.S9
