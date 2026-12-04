import Kepler.Analytic.Final.S9R

/-!
# Section 9: the deductions and the splits keep the realization

* `rb_prop`: if the packing realizes `br`, the deductions of `propagate` find no contradiction and the packing
  realizes the result. For `13` nodes: `Σ (|v| - 2) < 0.52` by (L3), so `0.36 · #top + 0.18 · #(mid ∪ highish)`
  is below `0.52`, and if a node is `≥ 2.36` or two are `≥ 2.18` the others are `< 2.18 + ...`.
* `rb_split`: for every split rule that applies, the packing realizes one of the branches.
-/

namespace Kepler.S9

open Kepler.LP GGraph

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-! ## Counting bits -/

theorem popc_filter (m N : ℕ) : popc m N = ((Finset.range N).filter (fun i => nb m i = true)).card := by
  rw [popc_eq, Finset.sum_boole, Nat.cast_id]

theorem popc_pos {m N : ℕ} (h : 0 < popc m N) : ∃ i, nb m i = true := by
  rw [popc_filter] at h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

theorem popc_two {m N : ℕ} (h : 2 ≤ popc m N) : ∃ i j, i ≠ j ∧ nb m i = true ∧ nb m j = true := by
  rw [popc_filter] at h
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp
    (show 1 < ((Finset.range N).filter (fun i => nb m i = true)).card by omega)
  exact ⟨i, j, hij, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩

theorem popc_nodeMask (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br) :
    popc (nodeMask br.faces) 16 = n := by
  have hn := RealizesF.n_le hR hC
  rw [popc_filter]
  have e : (Finset.range 16).filter (fun i => nb (nodeMask br.faces) i = true) = Finset.range n := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, h.nodeMask_iff hR hC]
    omega
  rw [e, Finset.card_range]

/-! ## The sum of `|v| - 2` -/

theorem sub2_nonneg (hR : Realizes W a n σ) (hC : Contravening W) :
    ∀ i ∈ Finset.range n, 0 ≤ ‖σ i‖ - 2 := fun i hi =>
  by have := RealizesF.norm_ge hR hC (Finset.mem_range.mp hi); linarith

theorem pair_le (hR : Realizes W a n σ) (hC : Contravening W) {u v : ℕ} (hu : u < n) (hv : v < n) (huv : u ≠ v) :
    (‖σ u‖ - 2) + (‖σ v‖ - 2) ≤ ∑ i ∈ Finset.range n, (‖σ i‖ - 2) := by
  have hsub : ({u, v} : Finset ℕ) ⊆ Finset.range n := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => sub2_nonneg hR hC i hi)
  rwa [Finset.sum_pair huv] at this

theorem triple_le (hR : Realizes W a n σ) (hC : Contravening W) {u v w : ℕ} (hu : u < n) (hv : v < n) (hw : w < n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (‖σ u‖ - 2) + (‖σ v‖ - 2) + (‖σ w‖ - 2) ≤ ∑ i ∈ Finset.range n, (‖σ i‖ - 2) := by
  have hsub : ({u, v, w} : Finset ℕ) ⊆ Finset.range n := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simpa
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => sub2_nonneg hR hC i hi)
  have hu' : u ∉ ({v, w} : Finset ℕ) := by simp [huv, huw]
  rw [Finset.sum_insert hu', Finset.sum_pair hvw] at this
  linarith

/-- The nodes `≥ 2.18` without further class. -/
def highish (br : Branch) : ℕ := diffM (diffM br.hi br.mid) br.top

theorem nb_highish (br : Branch) (i : ℕ) :
    nb (highish br) i = (nb br.hi i && !nb br.mid i && !nb br.top i) := by
  unfold highish; rw [nb_diffM, nb_diffM]

/-- `0.36 · #top + 0.18 · #(mid ∪ highish) ≤ Σ (|v| - 2)`. -/
theorem count_bound (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br) :
    ((36 * popc br.top 16 + 18 * (popc br.mid 16 + popc (highish br) 16) : ℕ) : ℝ) ≤
      100 * ∑ i ∈ Finset.range n, (‖σ i‖ - 2) := by
  have hn := RealizesF.n_le hR hC
  rw [popc_eq, popc_eq, popc_eq]
  push_cast
  have e : 36 * (∑ i ∈ Finset.range 16, if nb br.top i = true then (1 : ℝ) else 0) +
      18 * ((∑ i ∈ Finset.range 16, if nb br.mid i = true then (1 : ℝ) else 0) +
        ∑ i ∈ Finset.range 16, if nb (highish br) i = true then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.range 16, ((if nb br.top i = true then (36 : ℝ) else 0) +
        (if nb br.mid i = true then (18 : ℝ) else 0) + (if nb (highish br) i = true then (18 : ℝ) else 0)) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  push_cast at e
  rw [e]
  have e2 : 100 * ∑ i ∈ Finset.range n, (‖σ i‖ - 2) =
      ∑ i ∈ Finset.range 16, if i < n then 100 * (‖σ i‖ - 2) else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    congr 1
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [e2]
  apply Finset.sum_le_sum
  intro i _
  rw [nb_highish]
  by_cases ht : nb br.top i = true
  · obtain ⟨hhi, h236⟩ := h.top i ht
    have hin := (h.hi i hhi).1
    have hm := h.midtop i
    have hm' : nb br.mid i = false := by
      cases hmi : nb br.mid i
      · rfl
      · rw [hm hmi] at ht; exact absurd ht (by simp)
    rw [if_pos ht, if_neg (by rw [hm']; simp), if_neg (by simp [ht]), if_pos hin]
    linarith
  · have ht' : nb br.top i = false := by simpa using ht
    by_cases hmi : nb br.mid i = true
    · obtain ⟨hhi, -⟩ := h.mid i hmi
      obtain ⟨hin, h218⟩ := h.hi i hhi
      rw [if_neg ht, if_pos hmi, if_neg (by simp [hmi]), if_pos hin]
      linarith
    · have hmi' : nb br.mid i = false := by simpa using hmi
      by_cases hhi : nb br.hi i = true
      · obtain ⟨hin, h218⟩ := h.hi i hhi
        rw [if_neg ht, if_neg hmi, if_pos (by simp [hhi, hmi', ht']), if_pos hin]
        linarith
      · rw [if_neg ht, if_neg hmi, if_neg (by simp [hhi])]
        split_ifs with hin
        · have := RealizesF.norm_ge hR hC hin; linarith
        · simp

/-! ## The deductions -/

theorem ded_lo (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br) (h13 : n = 13)
    (hcond : 0 < popc br.top 16 ∨ 2 ≤ popc br.mid 16 + popc (highish br) 16) :
    ∀ v, nb (Nat.lor br.lo (diffM (nodeMask br.faces) br.hi)) v = true → v < n ∧ ‖σ v‖ ≤ 2.18 := by
  intro v hv
  rw [nb_lor, Bool.or_eq_true, nb_diffM, Bool.and_eq_true, Bool.not_eq_true'] at hv
  rcases hv with hv | ⟨hv1, hv2⟩
  · exact h.lo v hv
  have hvn := (h.nodeMask_iff hR hC v).mp hv1
  refine ⟨hvn, ?_⟩
  have hs := RealizesF.sum13 hR hC h13
  have hvge := RealizesF.norm_ge hR hC hvn
  rcases hcond with hc | hc
  · obtain ⟨u, hu⟩ := popc_pos hc
    obtain ⟨huh, hu236⟩ := h.top u hu
    have hun := (h.hi u huh).1
    have huv : u ≠ v := by rintro rfl; rw [huh] at hv2; exact absurd hv2 (by simp)
    have := pair_le hR hC hun hvn huv
    linarith
  · -- two nodes `≥ 2.18` other than `v`
    have key : ∀ u, (nb br.mid u = true ∨ nb (highish br) u = true) → u < n ∧ 2.18 ≤ ‖σ u‖ ∧ u ≠ v := by
      intro u hu
      have huh : nb br.hi u = true := by
        rcases hu with hu | hu
        · exact (h.mid u hu).1
        · rw [nb_highish] at hu; simp only [Bool.and_eq_true] at hu; exact hu.1.1
      obtain ⟨hun, h218⟩ := h.hi u huh
      exact ⟨hun, h218, by rintro rfl; rw [huh] at hv2; exact absurd hv2 (by simp)⟩
    have two : ∃ u1 u2, u1 ≠ u2 ∧ (nb br.mid u1 = true ∨ nb (highish br) u1 = true) ∧
        (nb br.mid u2 = true ∨ nb (highish br) u2 = true) := by
      by_cases h1 : 2 ≤ popc br.mid 16
      · obtain ⟨i, j, hij, hi, hj⟩ := popc_two h1; exact ⟨i, j, hij, Or.inl hi, Or.inl hj⟩
      by_cases h2 : 2 ≤ popc (highish br) 16
      · obtain ⟨i, j, hij, hi, hj⟩ := popc_two h2; exact ⟨i, j, hij, Or.inr hi, Or.inr hj⟩
      obtain ⟨i, hi⟩ := popc_pos (show 0 < popc br.mid 16 by omega)
      obtain ⟨j, hj⟩ := popc_pos (show 0 < popc (highish br) 16 by omega)
      refine ⟨i, j, ?_, Or.inl hi, Or.inr hj⟩
      rintro rfl
      rw [nb_highish, hi] at hj
      simp at hj
    obtain ⟨u1, u2, h12, hu1, hu2⟩ := two
    obtain ⟨hn1, h1, hv1'⟩ := key u1 hu1
    obtain ⟨hn2, h2, hv2'⟩ := key u2 hu2
    have := triple_le hR hC hn1 hn2 hvn h12 hv1' hv2'
    linarith

theorem ded_mid (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br) (h13 : n = 13)
    (hcond : 0 < popc br.top 16 ∨ 2 ≤ popc br.mid 16 + popc (highish br) 16) :
    ∀ v, nb (Nat.lor br.mid (highish br)) v = true → nb br.hi v = true ∧ ‖σ v‖ ≤ 2.36 := by
  intro w hw
  rw [nb_lor, Bool.or_eq_true] at hw
  rcases hw with hw | hw
  · exact h.mid w hw
  have hw' := hw
  rw [nb_highish] at hw'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw'
  obtain ⟨⟨hwh, hwm⟩, hwt⟩ := hw'
  refine ⟨hwh, ?_⟩
  obtain ⟨hwn, -⟩ := h.hi w hwh
  have hs := RealizesF.sum13 hR hC h13
  rcases hcond with hc | hc
  · obtain ⟨u, hu⟩ := popc_pos hc
    obtain ⟨huh, hu236⟩ := h.top u hu
    have hun := (h.hi u huh).1
    have huw : u ≠ w := by rintro rfl; rw [hu] at hwt; exact absurd hwt (by simp)
    have := pair_le hR hC hun hwn huw
    linarith
  · -- another node `≥ 2.18`
    have other : ∃ u, u ≠ w ∧ nb br.hi u = true := by
      by_cases h1 : 2 ≤ popc br.mid 16
      · obtain ⟨i, j, hij, hi, hj⟩ := popc_two h1
        by_cases hiw : i = w
        · exact ⟨j, fun e => hij (hiw.trans e.symm), (h.mid j hj).1⟩
        · exact ⟨i, hiw, (h.mid i hi).1⟩
      by_cases h2 : 2 ≤ popc (highish br) 16
      · obtain ⟨i, j, hij, hi, hj⟩ := popc_two h2
        have hhi : ∀ x, nb (highish br) x = true → nb br.hi x = true := fun x hx => by
          rw [nb_highish] at hx; simp only [Bool.and_eq_true] at hx; exact hx.1.1
        by_cases hiw : i = w
        · exact ⟨j, fun e => hij (hiw.trans e.symm), hhi j hj⟩
        · exact ⟨i, hiw, hhi i hi⟩
      obtain ⟨i, hi⟩ := popc_pos (show 0 < popc br.mid 16 by omega)
      exact ⟨i, by rintro rfl; rw [hi] at hwm; exact absurd hwm (by simp), (h.mid i hi).1⟩
    obtain ⟨u, huw, huh⟩ := other
    obtain ⟨hun, h218⟩ := h.hi u huh
    have := pair_le hR hC hun hwn huw
    linarith

theorem ded_mt {br : Branch} (h : RB σ a n br) :
    ∀ v, nb (Nat.lor br.mid (highish br)) v = true → nb br.top v = false := by
  intro w hw
  rw [nb_lor, Bool.or_eq_true] at hw
  rcases hw with hw | hw
  · exact h.midtop w hw
  · rw [nb_highish] at hw; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw; exact hw.2

/-- **The deductions keep the realization.** -/
theorem rb_prop (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} (h : RB σ a n br) :
    ∃ b, propagate br = some b ∧ RB σ a n b := by
  have c1 : Nat.blt 0 (Nat.land (smallEdges br.faces) br.long) = false := by
    cases hb : Nat.blt 0 (Nat.land (smallEdges br.faces) br.long)
    · rfl
    · obtain ⟨c, h1, h2⟩ := land_pos_iff.mp hb; rw [h.sml c h1] at h2; exact absurd h2 (by simp)
  have c2 : Nat.blt 0 (Nat.land br.short br.long) = false := by
    cases hb : Nat.blt 0 (Nat.land br.short br.long)
    · rfl
    · obtain ⟨c, h1, h2⟩ := land_pos_iff.mp hb; rw [h.sl c h1] at h2; exact absurd h2 (by simp)
  have hmk0 := rb_mk hR hC h br.lo br.mid h.lo h.mid h.midtop
  unfold propagate
  simp only [c1, c2, bor_eq, Bool.or_false, sel_false]
  rw [sel_eq, nbeq_eq]
  by_cases h13 : popc (nodeMask br.faces) 16 = 13
  · rw [if_pos (by simp [h13])]
    rw [popc_nodeMask hR hC h] at h13
    have hcount := count_bound hR hC h
    have hs := RealizesF.sum13 hR hC h13
    have hlt : Nat.blt 52 (Nat.add (Nat.mul 36 (popc br.top 16))
        (Nat.mul 18 (Nat.add (popc br.mid 16) (popc (diffM (diffM br.hi br.mid) br.top) 16)))) = false := by
      rw [nblt_eq, decide_eq_false_iff_not, nadd, nmul, nmul, nadd]
      intro hc
      have : ((52 : ℕ) : ℝ) < ((36 * popc br.top 16 + 18 * (popc br.mid 16 + popc (highish br) 16) : ℕ) : ℝ) := by
        exact_mod_cast hc
      push_cast at this
      push_cast at hcount
      linarith
    rw [hlt, sel_false, sel_eq]
    split_ifs with hc
    · refine ⟨_, rfl, ?_⟩
      simp only [Bool.or_eq_true, nblt_eq, nble_eq, decide_eq_true_iff, nadd] at hc
      exact rb_mk hR hC h _ _ (ded_lo hR hC h h13 hc) (ded_mid hR hC h h13 hc) (ded_mt h)
    · exact ⟨_, rfl, hmk0⟩
  · rw [if_neg (by simp [h13])]
    exact ⟨_, rfl, hmk0⟩

/-! ## The splits -/

theorem alts_len {F : List ℕ} {as : List (List Face)} (h : alts F = some as) :
    F.length = 4 ∨ F.length = 5 ∨ F.length = 6 := by
  unfold alts at h
  split at h
  · left; assumption
  · right; left; assumption
  · right; right; assumption
  · simp at h

theorem rb_face (hR : Realizes W a n σ) {br : Branch} (h : RB σ a n br) {pre suf : List Face} {f : Face}
    (hf : firstCut br.faces = some (pre, f, suf)) {ps : List Face} (hps : AltOK σ f.nodes ps) :
    RB σ a n ⟨pre ++ ps ++ suf, br.lo, br.hi, br.mid, br.top, br.short, br.long⟩ := by
  obtain ⟨efs, hstd, hlen⟩ := firstCut_spec hf
  have hf' : firstCut (br.faces.map unflag) = some (pre.map unflag, unflag f, suf.map unflag) := by
    rw [firstCut_map_unflag, hf]; rfl
  obtain ⟨a1, a2, ea, h1, h2⟩ := h.cut.first_cut hf'
  have hpl := altOK_plain hps
  have hmem : ∀ P, P ∈ pre ++ ps ++ suf → P ∈ br.faces ∨ P ∈ ps := by
    intro P hP
    rw [efs]
    simp only [List.mem_append, List.mem_cons] at hP ⊢
    tauto
  have hpsu : ps.map unflag = ps := by
    conv_rhs => rw [← List.map_id ps]
    exact List.map_congr_left (fun P hP => (hpl P hP).2)
  refine ⟨?_, ?_, ?_, h.lo, h.hi, h.mid, h.top, h.midtop, h.short, h.long, h.sl, ?_⟩
  · show CutL σ a ((pre ++ ps ++ suf).map unflag)
    rw [List.map_append, List.map_append, hpsu, ea, List.append_assoc]
    exact h1.append (CutL.cons (Or.inr hps) h2)
  · intro P hP hb
    rcases hmem P hP with hP' | hP'
    · exact h.big P hP' hb
    · have := (hpl P hP').2; rw [← this] at hb; simp [unflag] at hb
  · intro P hP hb
    rcases hmem P hP with hP' | hP'
    · exact h.small P hP' hb
    · have := (hpl P hP').2; rw [← this] at hb; simp [unflag] at hb
  · intro c hc
    apply h.sml c
    rw [nb_smallEdges] at hc ⊢
    obtain ⟨P, hP, h3, hs, he⟩ := hc
    rcases hmem P hP with hP' | hP'
    · exact ⟨P, hP', h3, hs, he⟩
    · have := (isStd3_spec h3).1
      have h2 := (hpl P hP').1
      rw [this] at h2
      exact absurd h2 (by simp [FKind.isStd])

theorem rb_tri_big {br : Branch} (h : RB σ a n br) {j : ℕ} {P : Face} (hPj : br.faces[j]? = some P)
    (hP3 : isStd3 P = true) (hper : 6.25 ≤ perim σ P.nodes) :
    RB σ a n ⟨setAt (fun f => ⟨f.nodes, f.kind, true, f.small⟩) br.faces j, br.lo, br.hi, br.mid, br.top,
      br.short, br.long⟩ := by
  have hPm : P ∈ br.faces := List.mem_of_getElem? hPj
  refine ⟨?_, ?_, ?_, h.lo, h.hi, h.mid, h.top, h.midtop, h.short, h.long, h.sl, ?_⟩
  · show CutL σ a ((setAt _ br.faces j).map unflag)
    rw [setAt_map_unflag (fun f => ⟨f.nodes, f.kind, true, f.small⟩) (fun _ => rfl)]; exact h.cut
  · intro Q hQ hb
    rcases mem_setAt hQ with hQ' | ⟨f, hf, rfl⟩
    · exact h.big Q hQ' hb
    · rw [hPj] at hf; cases hf
      exact ⟨(isStd3_spec hP3).1, (isStd3_spec hP3).2, hper⟩
  · intro Q hQ hs
    rcases mem_setAt hQ with hQ' | ⟨f, hf, rfl⟩
    · exact h.small Q hQ' hs
    · rw [hPj] at hf; cases hf; exact h.small P hPm hs
  · intro c hc
    apply h.sml c
    rw [nb_smallEdges] at hc ⊢
    obtain ⟨Q, hQ, h3, hs, he⟩ := hc
    rcases mem_setAt hQ with hQ' | ⟨f, hf, rfl⟩
    · exact ⟨Q, hQ', h3, hs, he⟩
    · rw [hPj] at hf; cases hf; exact ⟨P, hPm, hP3, hs, he⟩

theorem rb_tri_small {br : Branch} (h : RB σ a n br) {j : ℕ} {P : Face} (hPj : br.faces[j]? = some P)
    (hP3 : isStd3 P = true) (hper : perim σ P.nodes ≤ 6.25)
    (hnl : ∀ c, nb (edgeMask P.nodes) c = true → nb br.long c = false) :
    RB σ a n ⟨setAt (fun f => ⟨f.nodes, f.kind, f.big, true⟩) br.faces j, br.lo, br.hi, br.mid, br.top,
      br.short, br.long⟩ := by
  have hPm : P ∈ br.faces := List.mem_of_getElem? hPj
  refine ⟨?_, ?_, ?_, h.lo, h.hi, h.mid, h.top, h.midtop, h.short, h.long, h.sl, ?_⟩
  · show CutL σ a ((setAt _ br.faces j).map unflag)
    rw [setAt_map_unflag (fun f => ⟨f.nodes, f.kind, f.big, true⟩) (fun _ => rfl)]; exact h.cut
  · intro Q hQ hb
    rcases mem_setAt hQ with hQ' | ⟨f, hf, rfl⟩
    · exact h.big Q hQ' hb
    · rw [hPj] at hf; cases hf; exact h.big P hPm hb
  · intro Q hQ hs
    rcases mem_setAt hQ with hQ' | ⟨f, hf, rfl⟩
    · exact h.small Q hQ' hs
    · rw [hPj] at hf; cases hf
      exact ⟨(isStd3_spec hP3).1, (isStd3_spec hP3).2, hper⟩
  · intro c hc
    rw [nb_smallEdges] at hc
    obtain ⟨Q, hQ, h3, hs, he⟩ := hc
    rcases mem_setAt hQ with hQ' | ⟨f, hf, rfl⟩
    · exact h.sml c ((nb_smallEdges _ _).mpr ⟨Q, hQ', h3, hs, he⟩)
    · rw [hPj] at hf; cases hf; exact hnl c he

/-- **One of the branches of every split that applies is realized.** -/
theorem rb_split (hR : Realizes W a n σ) (hC : Contravening W) {br : Branch} {r : Rule} {kids : List Branch}
    (h : RB σ a n br) (hs : applySplit br r = some kids) : ∃ k, k ∈ kids ∧ RB σ a n k := by
  have hn := RealizesF.n_le hR hC
  cases r with
  | face =>
    cases hfc : firstCut br.faces with
    | none => simp [applySplit, hfc] at hs
    | some x =>
      obtain ⟨pre, f, suf⟩ := x
      cases hal : alts f.nodes with
      | none => simp [applySplit, hfc, hal] at hs
      | some as =>
        simp only [applySplit, hfc, hal, Option.some.injEq] at hs
        subst hs
        obtain ⟨as', hal', ps, hps, halt⟩ := altOK_exists σ (alts_len hal)
        rw [hal] at hal'
        cases hal'
        exact ⟨_, List.mem_map_of_mem hps, rb_face hR h hfc halt⟩
  | tri j =>
    cases h3 : std3At br.faces j with
    | false => simp [applySplit, h3] at hs
    | true =>
      simp only [applySplit, h3, Option.some.injEq] at hs
      subst hs
      obtain ⟨P, hPj, hP3⟩ := std3At_spec h3
      have hPm : P ∈ br.faces := List.mem_of_getElem? hPj
      obtain ⟨hk, hl⟩ := isStd3_spec hP3
      have hF := h.std_face hPm (by rw [hk]; rfl)
      have hne := h.ne_nil hR hPm
      by_cases hlong : ∃ c, nb (edgeMask P.nodes) c = true ∧ nb br.long c = true
      · obtain ⟨c, hc1, hc2⟩ := hlong
        obtain ⟨t, -, rfl⟩ := (nb_edgeMask _ _).mp hc1
        have hd := h.long _ _ (h.node_lt hR hC hPm (fnode_mem hne t)) (h.node_lt hR hC hPm (fnode_mem hne (t + 1))) hc2
        exact ⟨_, List.mem_cons_self, rb_tri_big h hPj hP3 (long_perim hR hC hF hl hd)⟩
      · push Not at hlong
        rcases le_or_gt (perim σ P.nodes) 6.25 with hp | hp
        · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rb_tri_small h hPj hP3 hp ?_⟩
          intro c hc
          cases hlc : nb br.long c
          · rfl
          · exact absurd hlc (hlong c hc)
        · exact ⟨_, List.mem_cons_self, rb_tri_big h hPj hP3 hp.le⟩
  | node v =>
    cases hv : nb (nodeMask br.faces) v with
    | false => simp [applySplit, hv] at hs
    | true =>
      simp only [applySplit, hv, Option.some.injEq] at hs
      subst hs
      have hvn : v < n := (h.nodeMask_iff hR hC v).mp hv
      rcases le_total ‖σ v‖ 2.18 with hle | hge
      · refine ⟨_, List.mem_cons_self, { h with lo := ?_ }⟩
        intro w hw
        rw [nb_setBit, Bool.or_eq_true, decide_eq_true_iff] at hw
        rcases hw with hw | rfl
        · exact h.lo w hw
        · exact ⟨hvn, hle⟩
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, { h with hi := ?_, mid := ?_, top := ?_ }⟩
        · intro w hw
          rw [nb_setBit, Bool.or_eq_true, decide_eq_true_iff] at hw
          rcases hw with hw | rfl
          · exact h.hi w hw
          · exact ⟨hvn, hge⟩
        · intro w hw
          obtain ⟨h1, h2⟩ := h.mid w hw
          exact ⟨by show nb (setBit br.hi v) w = true; rw [nb_setBit, h1]; rfl, h2⟩
        · intro w hw
          obtain ⟨h1, h2⟩ := h.top w hw
          exact ⟨by show nb (setBit br.hi v) w = true; rw [nb_setBit, h1]; rfl, h2⟩
  | mid v =>
    cases hv : nb br.hi v with
    | false => simp [applySplit, hv] at hs
    | true =>
      simp only [applySplit, hv, Option.some.injEq] at hs
      subst hs
      have hmid_child : (nb br.top v = false) → ‖σ v‖ ≤ 2.36 →
          RB σ a n ⟨br.faces, br.lo, br.hi, setBit br.mid v, br.top, br.short, br.long⟩ := fun ht hle =>
        { h with
          mid := by
            intro w hw
            rw [nb_setBit, Bool.or_eq_true, decide_eq_true_iff] at hw
            rcases hw with hw | rfl
            · exact h.mid w hw
            · exact ⟨hv, hle⟩
          midtop := by
            intro w hw
            rw [nb_setBit, Bool.or_eq_true, decide_eq_true_iff] at hw
            rcases hw with hw | rfl
            · exact h.midtop w hw
            · exact ht }
      have htop_child : (nb br.mid v = false) → 2.36 ≤ ‖σ v‖ →
          RB σ a n ⟨br.faces, br.lo, br.hi, br.mid, setBit br.top v, br.short, br.long⟩ := fun hm hge =>
        { h with
          top := by
            intro w hw
            rw [nb_setBit, Bool.or_eq_true, decide_eq_true_iff] at hw
            rcases hw with hw | rfl
            · exact h.top w hw
            · exact ⟨hv, hge⟩
          midtop := by
            intro w hw
            show nb (setBit br.top v) w = false
            rw [nb_setBit, h.midtop w hw, Bool.false_or, decide_eq_false_iff_not]
            rintro rfl
            rw [hm] at hw
            exact absurd hw (by simp) }
      by_cases ht : nb br.top v = true
      · -- `v` is already in `top`
        refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, htop_child ?_ (h.top v ht).2⟩
        cases hm : nb br.mid v
        · rfl
        · rw [h.midtop v hm] at ht; exact absurd ht (by simp)
      · have ht' : nb br.top v = false := by simpa using ht
        by_cases hm : nb br.mid v = true
        · exact ⟨_, List.mem_cons_self, hmid_child ht' (h.mid v hm).2⟩
        · have hm' : nb br.mid v = false := by simpa using hm
          rcases le_total ‖σ v‖ 2.36 with hle | hge
          · exact ⟨_, List.mem_cons_self, hmid_child ht' hle⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, htop_child hm' hge⟩
  | edge x y =>
    cases hv : nb (allEdges br.faces) (ecode x y) with
    | false => simp [applySplit, hv] at hs
    | true =>
      simp only [applySplit, hv, Option.some.injEq] at hs
      subst hs
      set c := ecode x y with hc
      obtain ⟨P, hPm, hPe⟩ := (nb_allEdges _ _).mp hv
      obtain ⟨t, -, hct⟩ := (nb_edgeMask _ _).mp hPe
      have hne := h.ne_nil hR hPm
      have hu := h.node_lt hR hC hPm (fnode_mem hne t)
      have hw := h.node_lt hR hC hPm (fnode_mem hne (t + 1))
      -- the length of the edge with the code `c`
      have hlen : ∀ x' y', x' < n → y' < n → ecode x' y' = c → dist (σ x') (σ y') = D σ P.nodes t (t + 1) :=
        fun x' y' hx' hy' e => edge_code hR hC h hPm hx' hy' (e.trans hct)
      have hshort_child : nb br.long c = false → D σ P.nodes t (t + 1) ≤ 2.25 ∨ nb br.short c = true →
          RB σ a n ⟨br.faces, br.lo, br.hi, br.mid, br.top, setBit br.short c, br.long⟩ := fun hl hd =>
        { h with
          short := by
            intro x' y' hx' hy' hb
            rw [nb_setBit, Bool.or_eq_true, decide_eq_true_iff] at hb
            rcases hb with hb | hb
            · exact h.short x' y' hx' hy' hb
            · rcases hd with hd | hd
              · rw [hlen x' y' hx' hy' hb.symm]; exact hd
              · exact h.short x' y' hx' hy' (by rw [← hb]; exact hd)
          sl := by
            intro c' hb
            rw [nb_setBit, Bool.or_eq_true, decide_eq_true_iff] at hb
            rcases hb with hb | rfl
            · exact h.sl c' hb
            · exact hl }
      have hlong_child : nb br.short c = false → nb (smallEdges br.faces) c = false →
          2.25 ≤ D σ P.nodes t (t + 1) ∨ nb br.long c = true →
          RB σ a n ⟨br.faces, br.lo, br.hi, br.mid, br.top, br.short, setBit br.long c⟩ := fun hsh hsm hd =>
        { h with
          long := by
            intro x' y' hx' hy' hb
            rw [nb_setBit, Bool.or_eq_true, decide_eq_true_iff] at hb
            rcases hb with hb | hb
            · exact h.long x' y' hx' hy' hb
            · rcases hd with hd | hd
              · rw [hlen x' y' hx' hy' hb.symm]; exact hd
              · exact h.long x' y' hx' hy' (by rw [← hb]; exact hd)
          sl := by
            intro c' hb
            show nb (setBit br.long c) c' = false
            rw [nb_setBit, h.sl c' hb, Bool.false_or, decide_eq_false_iff_not]
            rintro rfl
            rw [hsh] at hb
            exact absurd hb (by simp)
          sml := by
            intro c' hb
            show nb (setBit br.long c) c' = false
            rw [nb_setBit, h.sml c' hb, Bool.false_or, decide_eq_false_iff_not]
            rintro rfl
            rw [hsm] at hb
            exact absurd hb (by simp) }
      by_cases hsc : nb br.short c = true
      · exact ⟨_, List.mem_cons_self, hshort_child (h.sl c hsc) (Or.inr hsc)⟩
      have hsc' : nb br.short c = false := by simpa using hsc
      by_cases hlc : nb br.long c = true
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hlong_child hsc' ?_ (Or.inr hlc)⟩
        cases hsm : nb (smallEdges br.faces) c
        · rfl
        · rw [h.sml c hsm] at hlc; exact absurd hlc (by simp)
      have hlc' : nb br.long c = false := by simpa using hlc
      rcases le_or_gt (D σ P.nodes t (t + 1)) 2.25 with hd | hd
      · exact ⟨_, List.mem_cons_self, hshort_child hlc' (Or.inl hd)⟩
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hlong_child hsc' ?_ (Or.inl hd.le)⟩
        -- an edge of a small triangle is at most `2.25`
        cases hsm : nb (smallEdges br.faces) c
        · rfl
        · exfalso
          obtain ⟨Q, hQ, -, hQs, hQe⟩ := (nb_smallEdges _ _).mp hsm
          obtain ⟨s, -, hcs⟩ := (nb_edgeMask _ _).mp hQe
          have e1 := edge_code hR hC h hQ hu hw (hct.symm.trans hcs)
          have e2 := small_edge hR hC h hQ hQs s
          have e3 : dist (σ (fnode P.nodes t)) (σ (fnode P.nodes (t + 1))) = D σ P.nodes t (t + 1) := rfl
          linarith

end Kepler.S9
