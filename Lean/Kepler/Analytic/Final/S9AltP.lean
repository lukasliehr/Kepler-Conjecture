import Kepler.Analytic.Final.S9AltQ

/-!
# Section 9: the pieces of pentagons and hexagons

* `pent1_alt` (Pb): the flat triangle `G₁G₂G₀` and the quadrilateral `G₄G₀G₂G₃` with the protracted edge `G₀G₂`;
* `pent2_alt` (Pc): the flat triangles `G₁G₂G₀`, `G₃G₄G₂` and the A-triangle `G₂G₄G₀`;
* `hex1_alt` (Ha): the flat triangle `G₁G₂G₀` and the pentagon `G₅G₀G₂G₃G₄` with the protracted edge `G₀G₂`.

For each: the facts `PF` of the pieces (`τ ≥ 0.477` and `τ ≥ 0.616` by Theorem `main-local` (4), (3), `τ > 0` of the
triangles by the entries `6988401556`, `8082208587`, and `τ ≤ τ(F) < 1.541` because `τ` is additive), and the
angles at the nodes add up to the angles of the face.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-- A periodic function that agrees with the polygon of a list on one period is the polygon. -/
theorem pp_eq_of {l : List ℕ} {f : ℕ → R3} (hpos : 0 < l.length) (hf : ∀ t, f (t + l.length) = f t)
    (h : ∀ t, t < l.length → σ (l.getD t 0) = f t) : pp σ l = f := by
  funext t
  have hm : ∀ m, f m = f (m % l.length) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.lt_or_ge m l.length with hm | hm
      · rw [Nat.mod_eq_of_lt hm]
      · obtain ⟨q, rfl⟩ : ∃ q, m = q + l.length := ⟨m - l.length, by omega⟩
        rw [hf, ih q (by omega), Nat.add_mod_right]
  rw [← pp_mod, hm t]
  show σ (fnode l (t % l.length)) = _
  rw [fnode_lt (Nat.mod_lt _ hpos)]
  exact h _ (Nat.mod_lt _ hpos)

theorem subP_per (x : ℕ → R3) (a b s t : ℕ) :
    subP x a b (t + (b - a + 1) + s) = subP x a b (t + s) := by
  unfold subP
  rw [show t + (b - a + 1) + s = (t + s) + (b - a + 1) by ring, Nat.add_mod_right]

/-- `τ ≥ 0.2759` for an A-triangle (entry `8082208587`). -/
theorem tau_A (h194 : Ineq.Entry0194) (hR : Realizes W a n σ) (hC : Contravening W) {u v w : ℕ}
    (hu : u < n) (hv : v < n) (hw : w < n)
    (h12 : 2 ≤ dist (σ v) (σ w) ∧ dist (σ v) (σ w) ≤ 2 * h0)
    (h20 : 2 * h0 ≤ dist (σ w) (σ u) ∧ dist (σ w) (σ u) ≤ √8)
    (h01 : 2 * h0 ≤ dist (σ u) (σ v) ∧ dist (σ u) (σ v) ≤ √8) :
    0.2759 < tauTri (sx (σ u) (σ v) (σ w)) := by
  have b1 := nsq_box hR hC hu
  have b2 := nsq_box hR hC hv
  have b3 := nsq_box hR hC hw
  have h20' : 2 * h0 ≤ dist (σ u) (σ w) ∧ dist (σ u) (σ w) ≤ √8 := by rw [dist_comm]; exact h20
  have b4 := dsq_box h12.1 h12.2 (by norm_num)
  have b5 := dsq_box h20'.1 h20'.2 (by rw [h0_val]; norm_num)
  have b6 := dsq_box h01.1 h01.2 (by rw [h0_val]; norm_num)
  rw [h0_val] at b4 b5 b6
  rw [sqrt8_sq] at b5 b6
  have b4' : (4 : ℝ) ≤ ‖σ w - σ v‖ ^ 2 ∧ ‖σ w - σ v‖ ^ 2 ≤ 6.3504 := ⟨by nlinarith [b4.1], by nlinarith [b4.2]⟩
  have b5' : (6.3504 : ℝ) ≤ ‖σ w - σ u‖ ^ 2 ∧ ‖σ w - σ u‖ ^ 2 ≤ 8 := ⟨by nlinarith [b5.1], b5.2⟩
  have b6' : (6.3504 : ℝ) ≤ ‖σ v - σ u‖ ^ 2 ∧ ‖σ v - σ u‖ ^ 2 ≤ 8 := ⟨by nlinarith [b6.1], b6.2⟩
  have e := h194 (‖σ u‖ ^ 2) (‖σ v‖ ^ 2) (‖σ w‖ ^ 2) (‖σ w - σ v‖ ^ 2) (‖σ w - σ u‖ ^ 2) (‖σ v - σ u‖ ^ 2)
    b1 b2 b3 b4' b5' b6'
  simp only [Ineq.unit6] at e
  unfold tauTri
  simp only [sx]
  linarith

/-! ## Pentagons: (Pb) -/

/-- **The pieces of (Pb).** -/
theorem pent1_alt (hML : MainLocal) (h138 : Ineq.Entry0138) (hR : Realizes W a n σ) (hC : Contravening W)
    {g0 g1 g2 g3 g4 : ℕ} (hw : Walk (pgraph W) (pp σ [g0, g1, g2, g3, g4]) 5)
    (hlt : ∀ v ∈ [g0, g1, g2, g3, g4], v < n) (hnd : [g0, g1, g2, g3, g4].Nodup)
    (hc02 : dist (σ g0) (σ g2) ≤ √8) (hc03 : √8 ≤ dist (σ g0) (σ g3)) (hc24 : √8 ≤ dist (σ g2) (σ g4)) :
    (∀ P ∈ pent1 [g0, g1, g2, g3, g4], PF W n σ P) ∧
    (∀ v, ((pent1 [g0, g1, g2, g3, g4]).map fun P => angAt σ P.nodes v).sum = angAt σ [g0, g1, g2, g3, g4] v) := by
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
  -- the quadrilateral piece is a sub-polygon
  have hq : ConvPoly (subP (pp σ [g0, g1, g2, g3, g4]) 2 5) 4 := hcv.sub (a := 2) (b := 5) (by norm_num) (by norm_num)
  have eq4 : pp σ [g4, g0, g2, g3] = fun t => subP (pp σ [g0, g1, g2, g3, g4]) 2 5 (t + 2) := by
    apply pp_eq_of (by simp) (fun t => subP_per (pp σ [g0, g1, g2, g3, g4]) 2 5 2 t)
    intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp [subP, pp, fnode]
  have eq4' : pp σ [g0, g2, g3, g4] = fun t => subP (pp σ [g0, g1, g2, g3, g4]) 2 5 (t + 3) := by
    apply pp_eq_of (by simp) (fun t => subP_per (pp σ [g0, g1, g2, g3, g4]) 2 5 3 t)
    intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp [subP, pp, fnode]
  have c4 : ConvPoly (pp σ [g4, g0, g2, g3]) 4 := by rw [eq4]; exact hq.shift 2
  have c4' : ConvPoly (pp σ [g0, g2, g3, g4]) 4 := by rw [eq4']; exact hq.shift 3
  have τq : tauP (pp σ [g4, g0, g2, g3]) 4 = tauP (subP (pp σ [g0, g1, g2, g3, g4]) 2 5) 4 := by rw [eq4]; exact tauP_shift hq 2
  have τq' : tauP (pp σ [g0, g2, g3, g4]) 4 = tauP (subP (pp σ [g0, g1, g2, g3, g4]) 2 5) 4 := by rw [eq4']; exact tauP_shift hq 3
  -- `τ` is additive
  have hsplit : tauP (pp σ [g0, g1, g2, g3, g4]) 5 = tauP (subP (pp σ [g0, g1, g2, g3, g4]) 0 2) 3 + tauP (subP (pp σ [g0, g1, g2, g3, g4]) 2 5) 4 := tauP_split hcv (m := 2) le_rfl (by norm_num)
  have hs1 : ConvPoly (subP (pp σ [g0, g1, g2, g3, g4]) 0 2) 3 := hcv.sub (a := 0) (b := 2) (by norm_num) (by norm_num)
  have t1 : tauP (subP (pp σ [g0, g1, g2, g3, g4]) 0 2) 3 = tauTri (sx (σ g1) (σ g2) (σ g0)) := by
    rw [ConvPoly.tri_tau_eq hs1 0]; simp [subP, pp, fnode]
  -- the quadrilateral: Theorem `main-local` (4)
  have nd4 : [g4, g0, g2, g3].Nodup := by simp [Ne.symm n04, Ne.symm n24, Ne.symm n34, n02, n03, n23]
  have nd4' : [g0, g2, g3, g4].Nodup := by simp [n02, n03, n04, n23, n24, n34]
  have lt4 : ∀ v ∈ [g4, g0, g2, g3], v < n := by simp [l0, l2, l3, l4]
  have lt4' : ∀ v ∈ [g0, g2, g3, g4], v < n := by simp [l0, l2, l3, l4]
  have L4 := lfan_of_nodup hR hC lt4 nd4 c4
  have L4' := lfan_of_nodup hR hC lt4' nd4' c4'
  have pp4' : ∀ t, pp σ [g0, g2, g3, g4] t = σ ([g0, g2, g3, g4].getD (t % 4) 0) := fun t => rfl
  have pp4 : ∀ t, pp σ [g4, g0, g2, g3] t = σ ([g4, g0, g2, g3].getD (t % 4) 0) := fun t => rfl
  have hpro : EdgesPro (pp σ [g0, g2, g3, g4]) 4 := by
    refine ⟨by simpa [pp4'] using d02, by simpa [pp4'] using hc02, fun i hi1 hi2 => ?_⟩
    interval_cases i <;> simp [pp4'] <;> assumption
  have hdg4 : DiagGe (pp σ [g0, g2, g3, g4]) 4 √8 :=
    diag4_of (by simpa [pp4'] using hc03) (by simpa [pp4'] using hc24)
  have τ4 : 0.477 ≤ tauP (subP (pp σ [g0, g1, g2, g3, g4]) 2 5) 4 := by rw [← τq']; exact hML.2.2.2.1 _ L4' hpro hdg4
  have τ1 := tau_flat h138 hR hC l1 l2 l0 ⟨by rw [dist_comm]; exact d02, by rw [dist_comm]; exact hc02⟩
    ⟨sep l0 l1 n01, e01⟩ ⟨sep l1 l2 n12, e12⟩
  rw [t1] at hsplit
  refine ⟨?_, ?_⟩
  · intro P hP
    simp only [pent1, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · apply tri_PF hR hC (Or.inl rfl) (by simp [l0, l1, l2]) (by simp [n12, Ne.symm n02, Ne.symm n01]) det1
        (by linarith) (by rw [dist_comm]; linarith) (by linarith) (by linarith) (by linarith)
      · intro _; exact ⟨by rw [dist_comm]; exact d02, by rw [dist_comm]; exact hc02, e12, e01⟩
      · intro h; simp at h
      · intro h; simp at h
    · have hτq1 : tauP (pp σ [g4, g0, g2, g3]) 4 ≤ 1.541 := by linarith [τq]
      refine ⟨by simp [piece], by simp [piece], lt4, nd4, c4, L4, ?_,
        by show 0 ≤ tauP (pp σ [g4, g0, g2, g3]) 4; linarith [τq, τ4], hτq1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show ∀ t, D σ [g4, g0, g2, g3] t (t + 1) ≤ 3
        apply edges_of σ [g4, g0, g2, g3] 3 (by simp)
        intro s hs; simp only [List.length_cons, List.length_nil] at hs
        interval_cases s <;> simp [D, fnode] <;> linarith [dist_comm (σ g2) (σ g0)]
      · intro h; simp [piece, FKind.isFace] at h
      · intro h; simp [piece] at h
      · intro h; simp [piece] at h
      · intro h; simp [piece] at h
      · intro h; simp [piece] at h
      · intro h; simp [piece] at h
      · intro _
        refine ⟨by simp [piece], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [piece, D, fnode] <;>
          first | linarith | (rw [dist_comm]; linarith)
      · intro h; simp [piece] at h
      · intro _; show 0.477 ≤ tauP (pp σ [g4, g0, g2, g3]) 4; linarith [τq, τ4]
      · intro h; simp [piece] at h
  · intro v
    have i0 : azim (σ g0) (σ g1) (σ g4) = azim (σ g0) (σ g1) (σ g2) + azim (σ g0) (σ g2) (σ g4) := by
      have := hcv.phi_diff (i := 2) (l := 4) (by norm_num) (by norm_num) (by norm_num)
      simp [hpp] at this; linarith
    have i2 : azim (σ g2) (σ g3) (σ g1) = azim (σ g2) (σ g3) (σ g0) + azim (σ g2) (σ g0) (σ g1) := by
      have := (hcv.shift 2).phi_diff (i := 3) (l := 4) (by norm_num) (by norm_num) (by norm_num)
      simp [hpp] at this; linarith
    simp only [pent1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, piece, angAt, corner, pp, fnode,
      List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    rw [i0, i2]
    split_ifs <;> ring

end Kepler.S9
