import Kepler.Analytic.Final.S9AltP

/-!
# Section 9: the pieces of (Pc) and (Ha)

* `pent2_alt` (Pc): the flat triangles `G₁G₂G₀`, `G₃G₄G₂` and the A-triangle `G₂G₄G₀`;
* `hex1_alt` (Ha): the flat triangle `G₁G₂G₀` and the pentagon `G₅G₀G₂G₃G₄` with the protracted edge `G₀G₂`.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-- **The pieces of (Pc).** -/
theorem pent2_alt (hML : MainLocal) (h138 : Ineq.Entry0138) (h194 : Ineq.Entry0194) (hR : Realizes W a n σ)
    (hC : Contravening W)
    {g0 g1 g2 g3 g4 : ℕ} (hw : Walk (pgraph W) (pp σ [g0, g1, g2, g3, g4]) 5)
    (hlt : ∀ v ∈ [g0, g1, g2, g3, g4], v < n) (hnd : [g0, g1, g2, g3, g4].Nodup)
    (hc02 : dist (σ g0) (σ g2) ≤ √8) (hc24 : dist (σ g2) (σ g4) ≤ √8) :
    (∀ P ∈ pent2 [g0, g1, g2, g3, g4], PF W n σ P) ∧
    (∀ v, ((pent2 [g0, g1, g2, g3, g4]).map fun P => angAt σ P.nodes v).sum = angAt σ [g0, g1, g2, g3, g4] v) := by
  have hpp : ∀ t, pp σ [g0, g1, g2, g3, g4] t = σ ([g0, g1, g2, g3, g4].getD (t % 5) 0) := fun t => rfl
  obtain ⟨hL, hE, hD⟩ := walk_lfan hC hw
  have hcv := hL.conv
  have hτF := walk_tau_lt hML hC hw
  have hh0 : (2 : ℝ) * h0 = 2.52 := by rw [h0_val]; norm_num
  have s8 : (2.52 : ℝ) ≤ √8 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have s83 : √8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have e01 : dist (σ g0) (σ g1) ≤ 2 * h0 := by simpa [hpp] using hE 0
  have e12 : dist (σ g1) (σ g2) ≤ 2 * h0 := by simpa [hpp] using hE 1
  have e23 : dist (σ g2) (σ g3) ≤ 2 * h0 := by simpa [hpp] using hE 2
  have e34 : dist (σ g3) (σ g4) ≤ 2 * h0 := by simpa [hpp] using hE 3
  have e40 : dist (σ g4) (σ g0) ≤ 2 * h0 := by simpa [hpp] using hE 4
  have d02 : 2 * h0 ≤ dist (σ g0) (σ g2) := by simpa [hpp] using hD 0 2 le_rfl (by norm_num) (by norm_num)
  have d24 : 2 * h0 ≤ dist (σ g2) (σ g4) := by simpa [hpp] using hD 2 4 le_rfl (by norm_num) (by norm_num)
  have hlt' := hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt'
  obtain ⟨l0, l1, l2, l3, l4⟩ := hlt'
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
  obtain ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34, -⟩ := hnd'
  have sep : ∀ {i j : ℕ}, i < n → j < n → i ≠ j → 2 ≤ dist (σ i) (σ j) := fun hi hj hij =>
    RealizesF.sep hR hC hi hj hij
  have det1 : 0 < det3 (σ g1) (σ g2) (σ g0) := by
    have := hcv.convex 0 2 le_rfl (by norm_num); simp [hpp] at this; rw [det3_cyc]; exact this
  have det3' : 0 < det3 (σ g3) (σ g4) (σ g2) := by
    have := hcv.convex 2 2 le_rfl (by norm_num); simp [hpp] at this; rw [det3_cyc]; exact this
  have detA : 0 < det3 (σ g2) (σ g4) (σ g0) := by
    have := hcv.chord_pos (a := 0) (i := 2) (b := 4) (by norm_num) (by norm_num) (by norm_num)
    simp [hpp] at this; rw [det3_cyc]; exact this
  -- `τ` is additive
  have hq : ConvPoly (subP (pp σ [g0, g1, g2, g3, g4]) 2 5) 4 :=
    hcv.sub (a := 2) (b := 5) (by norm_num) (by norm_num)
  have hsplit : tauP (pp σ [g0, g1, g2, g3, g4]) 5 = tauP (subP (pp σ [g0, g1, g2, g3, g4]) 0 2) 3 +
      tauP (subP (pp σ [g0, g1, g2, g3, g4]) 2 5) 4 := tauP_split hcv (m := 2) le_rfl (by norm_num)
  have hsplit' : tauP (subP (pp σ [g0, g1, g2, g3, g4]) 2 5) 4 =
      tauP (subP (subP (pp σ [g0, g1, g2, g3, g4]) 2 5) 0 2) 3 +
      tauP (subP (subP (pp σ [g0, g1, g2, g3, g4]) 2 5) 2 4) 3 := tauP_split hq (m := 2) le_rfl le_rfl
  have hs1 : ConvPoly (subP (pp σ [g0, g1, g2, g3, g4]) 0 2) 3 := hcv.sub (a := 0) (b := 2) (by norm_num) (by norm_num)
  have hs2 : ConvPoly (subP (subP (pp σ [g0, g1, g2, g3, g4]) 2 5) 0 2) 3 :=
    hq.sub (a := 0) (b := 2) (by norm_num) (by norm_num)
  have hs3 : ConvPoly (subP (subP (pp σ [g0, g1, g2, g3, g4]) 2 5) 2 4) 3 :=
    hq.sub (a := 2) (b := 4) (by norm_num) (by norm_num)
  have t1 : tauP (subP (pp σ [g0, g1, g2, g3, g4]) 0 2) 3 = tauTri (sx (σ g1) (σ g2) (σ g0)) := by
    rw [ConvPoly.tri_tau_eq hs1 0]; simp [subP, pp, fnode]
  have t2 : tauP (subP (subP (pp σ [g0, g1, g2, g3, g4]) 2 5) 0 2) 3 = tauTri (sx (σ g3) (σ g4) (σ g2)) := by
    rw [ConvPoly.tri_tau_eq hs2 0]; simp [subP, pp, fnode]
  have eqA : pp σ [g2, g4, g0] = fun t => subP (subP (pp σ [g0, g1, g2, g3, g4]) 2 5) 2 4 (t + 2) := by
    apply pp_eq_of (by simp) (fun t => subP_per (subP (pp σ [g0, g1, g2, g3, g4]) 2 5) 2 4 2 t)
    intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp [subP, pp, fnode]
  have t3 : tauP (subP (subP (pp σ [g0, g1, g2, g3, g4]) 2 5) 2 4) 3 = tauTri (sx (σ g2) (σ g4) (σ g0)) := by
    rw [← tri_tau σ detA, eqA]; exact (tauP_shift hs3 2).symm
  rw [t1, hsplit', t2, t3] at hsplit
  -- `τ > 0` of the three triangles
  have τ1 := tau_flat h138 hR hC l1 l2 l0 ⟨by rw [dist_comm]; exact d02, by rw [dist_comm]; exact hc02⟩
    ⟨sep l0 l1 n01, e01⟩ ⟨sep l1 l2 n12, e12⟩
  have τ2 := tau_flat h138 hR hC l3 l4 l2 ⟨by rw [dist_comm]; exact d24, by rw [dist_comm]; exact hc24⟩
    ⟨sep l2 l3 n23, e23⟩ ⟨sep l3 l4 n34, e34⟩
  have τ3 := tau_A h194 hR hC l2 l4 l0 ⟨sep l4 l0 (Ne.symm n04), e40⟩ ⟨d02, hc02⟩ ⟨d24, hc24⟩
  refine ⟨?_, ?_⟩
  · intro P hP
    simp only [pent2, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · apply tri_PF hR hC (Or.inl rfl) (by simp [l0, l1, l2]) (by simp [n12, Ne.symm n02, Ne.symm n01]) det1
        (by linarith) (by rw [dist_comm]; linarith) (by linarith) (by linarith) (by linarith)
      · intro _; exact ⟨by rw [dist_comm]; exact d02, by rw [dist_comm]; exact hc02, e12, e01⟩
      · intro h; simp at h
      · intro h; simp at h
    · apply tri_PF hR hC (Or.inr (Or.inr rfl)) (by simp [l0, l2, l4]) (by simp [n24, Ne.symm n02, Ne.symm n04])
        detA (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      · intro h; simp at h
      · intro h; simp at h
      · intro _; exact ⟨e40, d24, hc24, d02, hc02⟩
    · apply tri_PF hR hC (Or.inl rfl) (by simp [l2, l3, l4]) (by simp [n34, Ne.symm n24, Ne.symm n23]) det3'
        (by linarith) (by rw [dist_comm]; linarith) (by linarith) (by linarith) (by linarith)
      · intro _; exact ⟨by rw [dist_comm]; exact d24, by rw [dist_comm]; exact hc24, e34, e23⟩
      · intro h; simp at h
      · intro h; simp at h
  · intro v
    have i0 : azim (σ g0) (σ g1) (σ g4) = azim (σ g0) (σ g1) (σ g2) + azim (σ g0) (σ g2) (σ g4) := by
      have := hcv.phi_diff (i := 2) (l := 4) (by norm_num) (by norm_num) (by norm_num)
      simp [hpp] at this; linarith
    have i2 : azim (σ g2) (σ g3) (σ g1) =
        azim (σ g2) (σ g3) (σ g4) + azim (σ g2) (σ g4) (σ g0) + azim (σ g2) (σ g0) (σ g1) := by
      have a1 := (hcv.shift 2).phi_diff (i := 2) (l := 4) (by norm_num) (by norm_num) (by norm_num)
      have a2 := (hcv.shift 2).phi_diff (i := 3) (l := 4) (by norm_num) (by norm_num) (by norm_num)
      have a3 := (hcv.shift 2).phi_diff (i := 2) (l := 3) (by norm_num) (by norm_num) (by norm_num)
      simp [hpp] at a1 a2 a3; linarith
    have i4 : azim (σ g4) (σ g0) (σ g3) = azim (σ g4) (σ g0) (σ g2) + azim (σ g4) (σ g2) (σ g3) := by
      have := (hcv.shift 4).phi_diff (i := 3) (l := 4) (by norm_num) (by norm_num) (by norm_num)
      simp [hpp] at this; linarith
    simp only [pent2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, piece, angAt, corner, pp, fnode,
      List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    rw [i0, i2, i4]
    split_ifs <;> ring

/-! ## Hexagons: (Ha) -/

/-- **The pieces of (Ha).** -/
theorem hex1_alt (hML : MainLocal) (h138 : Ineq.Entry0138) (hR : Realizes W a n σ) (hC : Contravening W)
    {g0 g1 g2 g3 g4 g5 : ℕ} (hw : Walk (pgraph W) (pp σ [g0, g1, g2, g3, g4, g5]) 6)
    (hlt : ∀ v ∈ [g0, g1, g2, g3, g4, g5], v < n) (hnd : [g0, g1, g2, g3, g4, g5].Nodup)
    (hc02 : dist (σ g0) (σ g2) ≤ √8) :
    (∀ P ∈ hex1 [g0, g1, g2, g3, g4, g5], PF W n σ P) ∧
    (∀ v, ((hex1 [g0, g1, g2, g3, g4, g5]).map fun P => angAt σ P.nodes v).sum =
      angAt σ [g0, g1, g2, g3, g4, g5] v) := by
  have hpp : ∀ t, pp σ [g0, g1, g2, g3, g4, g5] t = σ ([g0, g1, g2, g3, g4, g5].getD (t % 6) 0) := fun t => rfl
  obtain ⟨hL, hE, hD⟩ := walk_lfan hC hw
  have hcv := hL.conv
  have hτF := walk_tau_lt hML hC hw
  have hh0 : (2 : ℝ) * h0 = 2.52 := by rw [h0_val]; norm_num
  have s8 : (2.52 : ℝ) ≤ √8 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have s83 : √8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have e01 : dist (σ g0) (σ g1) ≤ 2 * h0 := by simpa [hpp] using hE 0
  have e12 : dist (σ g1) (σ g2) ≤ 2 * h0 := by simpa [hpp] using hE 1
  have e23 : dist (σ g2) (σ g3) ≤ 2 * h0 := by simpa [hpp] using hE 2
  have e34 : dist (σ g3) (σ g4) ≤ 2 * h0 := by simpa [hpp] using hE 3
  have e45 : dist (σ g4) (σ g5) ≤ 2 * h0 := by simpa [hpp] using hE 4
  have e50 : dist (σ g5) (σ g0) ≤ 2 * h0 := by simpa [hpp] using hE 5
  have d02 : 2 * h0 ≤ dist (σ g0) (σ g2) := by simpa [hpp] using hD 0 2 le_rfl (by norm_num) (by norm_num)
  have d03 : 2 * h0 ≤ dist (σ g0) (σ g3) := by simpa [hpp] using hD 0 3 (by norm_num) (by norm_num) (by norm_num)
  have d04 : 2 * h0 ≤ dist (σ g0) (σ g4) := by simpa [hpp] using hD 0 4 (by norm_num) (by norm_num) (by norm_num)
  have d24 : 2 * h0 ≤ dist (σ g2) (σ g4) := by simpa [hpp] using hD 2 4 le_rfl (by norm_num) (by norm_num)
  have d25 : 2 * h0 ≤ dist (σ g2) (σ g5) := by simpa [hpp] using hD 2 5 (by norm_num) (by norm_num) (by norm_num)
  have d35 : 2 * h0 ≤ dist (σ g3) (σ g5) := by simpa [hpp] using hD 3 5 le_rfl (by norm_num) (by norm_num)
  have hlt' := hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt'
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := hlt'
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
  obtain ⟨⟨n01, n02, n03, n04, n05⟩, ⟨n12, n13, n14, n15⟩, ⟨n23, n24, n25⟩, ⟨n34, n35⟩, n45, -⟩ := hnd'
  have sep : ∀ {i j : ℕ}, i < n → j < n → i ≠ j → 2 ≤ dist (σ i) (σ j) := fun hi hj hij =>
    RealizesF.sep hR hC hi hj hij
  have det1 : 0 < det3 (σ g1) (σ g2) (σ g0) := by
    have := hcv.convex 0 2 le_rfl (by norm_num); simp [hpp] at this; rw [det3_cyc]; exact this
  -- the pentagon piece is a sub-polygon
  have hq : ConvPoly (subP (pp σ [g0, g1, g2, g3, g4, g5]) 2 6) 5 :=
    hcv.sub (a := 2) (b := 6) (by norm_num) (by norm_num)
  have eq5 : pp σ [g5, g0, g2, g3, g4] = fun t => subP (pp σ [g0, g1, g2, g3, g4, g5]) 2 6 (t + 3) := by
    apply pp_eq_of (by simp) (fun t => subP_per (pp σ [g0, g1, g2, g3, g4, g5]) 2 6 3 t)
    intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp [subP, pp, fnode]
  have eq5' : pp σ [g0, g2, g3, g4, g5] = fun t => subP (pp σ [g0, g1, g2, g3, g4, g5]) 2 6 (t + 4) := by
    apply pp_eq_of (by simp) (fun t => subP_per (pp σ [g0, g1, g2, g3, g4, g5]) 2 6 4 t)
    intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp [subP, pp, fnode]
  have c5 : ConvPoly (pp σ [g5, g0, g2, g3, g4]) 5 := by rw [eq5]; exact hq.shift 3
  have c5' : ConvPoly (pp σ [g0, g2, g3, g4, g5]) 5 := by rw [eq5']; exact hq.shift 4
  have τq : tauP (pp σ [g5, g0, g2, g3, g4]) 5 = tauP (subP (pp σ [g0, g1, g2, g3, g4, g5]) 2 6) 5 := by
    rw [eq5]; exact tauP_shift hq 3
  have τq' : tauP (pp σ [g0, g2, g3, g4, g5]) 5 = tauP (subP (pp σ [g0, g1, g2, g3, g4, g5]) 2 6) 5 := by
    rw [eq5']; exact tauP_shift hq 4
  -- `τ` is additive
  have hsplit : tauP (pp σ [g0, g1, g2, g3, g4, g5]) 6 = tauP (subP (pp σ [g0, g1, g2, g3, g4, g5]) 0 2) 3 +
      tauP (subP (pp σ [g0, g1, g2, g3, g4, g5]) 2 6) 5 := tauP_split hcv (m := 2) le_rfl (by norm_num)
  have hs1 : ConvPoly (subP (pp σ [g0, g1, g2, g3, g4, g5]) 0 2) 3 :=
    hcv.sub (a := 0) (b := 2) (by norm_num) (by norm_num)
  have t1 : tauP (subP (pp σ [g0, g1, g2, g3, g4, g5]) 0 2) 3 = tauTri (sx (σ g1) (σ g2) (σ g0)) := by
    rw [ConvPoly.tri_tau_eq hs1 0]; simp [subP, pp, fnode]
  -- the pentagon: Theorem `main-local` (3)
  have nd5 : [g5, g0, g2, g3, g4].Nodup := by
    simp [Ne.symm n05, Ne.symm n25, Ne.symm n35, Ne.symm n45, n02, n03, n04, n23, n24, n34]
  have nd5' : [g0, g2, g3, g4, g5].Nodup := by simp [n02, n03, n04, n05, n23, n24, n25, n34, n35, n45]
  have lt5 : ∀ v ∈ [g5, g0, g2, g3, g4], v < n := by simp [l0, l2, l3, l4, l5]
  have lt5' : ∀ v ∈ [g0, g2, g3, g4, g5], v < n := by simp [l0, l2, l3, l4, l5]
  have L5 := lfan_of_nodup hR hC lt5 nd5 c5
  have L5' := lfan_of_nodup hR hC lt5' nd5' c5'
  have pp5' : ∀ t, pp σ [g0, g2, g3, g4, g5] t = σ ([g0, g2, g3, g4, g5].getD (t % 5) 0) := fun t => rfl
  have pp5 : ∀ t, pp σ [g5, g0, g2, g3, g4] t = σ ([g5, g0, g2, g3, g4].getD (t % 5) 0) := fun t => rfl
  have hpro : EdgesPro (pp σ [g0, g2, g3, g4, g5]) 5 := by
    refine ⟨by simpa [pp5'] using d02, by simpa [pp5'] using hc02, fun i hi1 hi2 => ?_⟩
    interval_cases i <;> simp [pp5'] <;> assumption
  have hdg5' : DiagGe (pp σ [g0, g2, g3, g4, g5]) 5 (2 * h0) := by
    apply diag5_of (fun m => pp_add_len σ [g0, g2, g3, g4, g5] m)
    intro i hi
    interval_cases i <;> simp [pp5'] <;> first | assumption | (rw [dist_comm]; assumption)
  have hdg5 : DiagGe (pp σ [g5, g0, g2, g3, g4]) 5 (2 * h0) := by
    apply diag5_of (fun m => pp_add_len σ [g5, g0, g2, g3, g4] m)
    intro i hi
    interval_cases i <;> simp [pp5] <;> first | assumption | (rw [dist_comm]; assumption)
  have τ5 : 0.616 ≤ tauP (subP (pp σ [g0, g1, g2, g3, g4, g5]) 2 6) 5 := by
    rw [← τq']; exact hML.2.2.1 _ L5' hpro hdg5'
  have τ1 := tau_flat h138 hR hC l1 l2 l0 ⟨by rw [dist_comm]; exact d02, by rw [dist_comm]; exact hc02⟩
    ⟨sep l0 l1 n01, e01⟩ ⟨sep l1 l2 n12, e12⟩
  rw [t1] at hsplit
  refine ⟨?_, ?_⟩
  · intro P hP
    simp only [hex1, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · apply tri_PF hR hC (Or.inl rfl) (by simp [l0, l1, l2]) (by simp [n12, Ne.symm n02, Ne.symm n01]) det1
        (by linarith) (by rw [dist_comm]; linarith) (by linarith) (by linarith) (by linarith)
      · intro _; exact ⟨by rw [dist_comm]; exact d02, by rw [dist_comm]; exact hc02, e12, e01⟩
      · intro h; simp at h
      · intro h; simp at h
    · have hτq1 : tauP (pp σ [g5, g0, g2, g3, g4]) 5 ≤ 1.541 := by linarith [τq]
      refine ⟨by simp [piece], by simp [piece], lt5, nd5, c5, L5, ?_,
        by show 0 ≤ tauP (pp σ [g5, g0, g2, g3, g4]) 5; linarith [τq, τ5], hτq1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · show ∀ t, D σ [g5, g0, g2, g3, g4] t (t + 1) ≤ 3
        apply edges_of σ [g5, g0, g2, g3, g4] 3 (by simp)
        intro s hs; simp only [List.length_cons, List.length_nil] at hs
        interval_cases s <;> simp [D, fnode] <;> linarith [dist_comm (σ g2) (σ g0)]
      · intro h; simp [piece, FKind.isFace] at h
      · intro h; simp [piece] at h
      · intro h; simp [piece] at h
      · intro h; simp [piece] at h
      · intro h; simp [piece] at h
      · intro h; simp [piece] at h
      · intro h; simp [piece] at h
      · intro _
        refine ⟨by simp [piece], ?_, ?_, ?_, ?_, ?_, ?_, hdg5⟩ <;> simp [piece, D, fnode] <;>
          first | linarith | (rw [dist_comm]; linarith)
      · intro h; simp [piece] at h
      · intro _; show 0.616 ≤ tauP (pp σ [g5, g0, g2, g3, g4]) 5; linarith [τq, τ5]
  · intro v
    have i0 : azim (σ g0) (σ g1) (σ g5) = azim (σ g0) (σ g1) (σ g2) + azim (σ g0) (σ g2) (σ g5) := by
      have := hcv.phi_diff (i := 2) (l := 5) (by norm_num) (by norm_num) (by norm_num)
      simp [hpp] at this; linarith
    have i2 : azim (σ g2) (σ g3) (σ g1) = azim (σ g2) (σ g3) (σ g0) + azim (σ g2) (σ g0) (σ g1) := by
      have := (hcv.shift 2).phi_diff (i := 4) (l := 5) (by norm_num) (by norm_num) (by norm_num)
      simp [hpp] at this; linarith
    simp only [hex1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, piece, angAt, corner, pp, fnode,
      List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    rw [i0, i2]
    split_ifs <;> ring

end Kepler.S9
