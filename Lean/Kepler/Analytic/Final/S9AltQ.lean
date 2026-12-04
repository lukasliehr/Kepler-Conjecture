import Kepler.Analytic.Final.S9AltBase

/-!
# Section 9: the pieces of uncut faces and of quadrilaterals

* `face_PF`: a face of `a` (kinds `std`, `flatFree`, `diag3`) with the conditions of its alternative;
* `tri_PF`: a flat, super-flat or A-triangle with its edge bounds and `0 ≤ τ ≤ 1.541`;
* `quad_alt`: the two flat or super-flat triangles of (Qa), (Qb): their facts, `τ` is additive, and the angles at
  the nodes add up to the angles of the face.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-! ## Diagonals -/

theorem diag5_of {x : ℕ → R3} (hp : ∀ m, x (m + 5) = x m) {c : ℝ} (h : ∀ i, i < 5 → c ≤ dist (x i) (x (i + 2))) :
    DiagGe x 5 c := by
  intro i j hij hj hn
  have hi : i < 5 := by omega
  interval_cases i <;> interval_cases j <;> simp at hn hij ⊢
  · exact h 0 (by norm_num)
  · have := h 3 (by norm_num); rw [show (3 : ℕ) + 2 = 0 + 5 by rfl, hp, dist_comm] at this; exact this
  · exact h 1 (by norm_num)
  · have := h 4 (by norm_num); rw [show (4 : ℕ) + 2 = 1 + 5 by rfl, hp, dist_comm] at this; exact this
  · exact h 2 (by norm_num)

theorem diag4_of {x : ℕ → R3} {c : ℝ} (h0 : c ≤ dist (x 0) (x 2)) (h1 : c ≤ dist (x 1) (x 3)) : DiagGe x 4 c := by
  intro i j hij hj hn
  have hi : i < 4 := by omega
  interval_cases i <;> interval_cases j <;> simp at hn hij ⊢
  · exact h0
  · exact h1

/-! ## Uncut faces -/

/-- **The facts about an uncut face.** -/
theorem face_PF (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W) {F : List ℕ} (hF : F ∈ a)
    {k : FKind} (hk : k.isFace = true)
    (hff : k = .flatFree → F.length = 5 → ∀ i, i < 5 → √8 ≤ D σ F i (i + 2))
    (hd3 : k = .diag3 → F.length = 4 ∧ 3 ≤ D σ F 0 2 ∧ 3 ≤ D σ F 1 3) : PF W n σ (piece F k) := by
  have hw := RealizesF.walk hR hF
  obtain ⟨hL, hE, hD⟩ := walk_lfan hC hw
  have hτ := walk_tau_ge hML hC hw
  have hτ1 := walk_tau_lt hML hC hw
  have hd0 := dLoc_nonneg F.length
  have hh0 : (2 : ℝ) * h0 = 2.52 := by rw [h0_val]; norm_num
  refine ⟨hw.three, walk_le6 hC hw, fun v hv => RealizesF.mem_lt hR hF hv, RealizesF.nodup hR hC hF,
    hL.conv, hL, fun t => ?_, by show 0 ≤ tauP (pp σ F) F.length; linarith, hτ1.le, fun _ => ⟨hE, hD, hτ⟩,
    fun hk5 hl => ?_, fun hk3 => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hE t; show dist (pp σ F t) (pp σ F (t + 1)) ≤ 3; linarith
  · have hdg := diag5_of (x := pp σ F) (fun m => by rw [← hl]; exact pp_add_len σ F m) (hff hk5 hl)
    show 0.616 ≤ tauP (pp σ F) 5
    have hl' : F.length = 5 := hl
    rw [hl'] at hL
    exact hML.2.1 _ hL hE hdg
  · obtain ⟨hl, h02, h13⟩ := hd3 hk3
    refine ⟨hl, diag4_of h02 h13, ?_⟩
    show 0.467 ≤ tauP (pp σ F) 4
    rw [hl] at hL
    exact hML.2.2.2.2 _ hL hE (diag4_of h02 h13)
  all_goals (cases k <;> simp [FKind.isFace, piece] at hk ⊢)

/-! ## Triangle pieces -/

theorem D3_01 (σ : ℕ → R3) (u v w : ℕ) : D σ [u, v, w] 0 1 = dist (σ u) (σ v) := by simp [D, fnode]
theorem D3_12 (σ : ℕ → R3) (u v w : ℕ) : D σ [u, v, w] 1 2 = dist (σ v) (σ w) := by simp [D, fnode]
theorem D3_20 (σ : ℕ → R3) (u v w : ℕ) : D σ [u, v, w] 2 0 = dist (σ w) (σ u) := by simp [D, fnode]
theorem D3_23 (σ : ℕ → R3) (u v w : ℕ) : D σ [u, v, w] 2 3 = dist (σ w) (σ u) := by simp [D, fnode]

/-- **The facts about a triangle piece** (flat, super-flat or A-triangle) from its edge bounds and its `τ`. -/
theorem tri_PF (hR : Realizes W a n σ) (hC : Contravening W) {u v w : ℕ} {k : FKind}
    (hk : k = .ff ∨ k = .sf ∨ k = .af) (hlt : ∀ x ∈ [u, v, w], x < n) (hnd : [u, v, w].Nodup)
    (hdet : 0 < det3 (σ u) (σ v) (σ w))
    (h01 : dist (σ u) (σ v) ≤ 3) (h12 : dist (σ v) (σ w) ≤ 3) (h20 : dist (σ w) (σ u) ≤ 3)
    (hτ0 : 0 ≤ tauTri (sx (σ u) (σ v) (σ w))) (hτ1 : tauTri (sx (σ u) (σ v) (σ w)) ≤ 1.541)
    (hff : k = .ff → 2 * h0 ≤ dist (σ v) (σ w) ∧ dist (σ v) (σ w) ≤ √8 ∧ dist (σ u) (σ v) ≤ 2 * h0 ∧
      dist (σ w) (σ u) ≤ 2 * h0)
    (hsf : k = .sf → √8 ≤ dist (σ v) (σ w) ∧ dist (σ v) (σ w) ≤ 3 ∧ dist (σ u) (σ v) ≤ 2 * h0 ∧
      dist (σ w) (σ u) ≤ 2 * h0)
    (haf : k = .af → dist (σ v) (σ w) ≤ 2 * h0 ∧ 2 * h0 ≤ dist (σ u) (σ v) ∧ dist (σ u) (σ v) ≤ √8 ∧
      2 * h0 ≤ dist (σ w) (σ u) ∧ dist (σ w) (σ u) ≤ √8) :
    PF W n σ (piece [u, v, w] k) := by
  have hc := tri_conv_of σ hdet
  have hτ := tri_tau σ hdet
  have hL := lfan_of_nodup hR hC hlt hnd hc
  refine ⟨le_rfl, by show [u, v, w].length ≤ 6; simp, hlt, hnd, hc, hL, ?_, by show 0 ≤ tauP (pp σ [u, v, w]) 3; rw [hτ]; exact hτ0,
    by show tauP (pp σ [u, v, w]) 3 ≤ 1.541; rw [hτ]; exact hτ1,
    ?_, ?_, ?_, fun hk' => ?_, fun hk' => ?_, fun hk' => ?_, ?_, ?_, ?_, ?_⟩
  · apply edges_of σ [u, v, w] 3 (by simp)
    intro s hs
    simp only [List.length_cons, List.length_nil] at hs
    interval_cases s
    · rw [D3_01]; exact h01
    · rw [D3_12]; exact h12
    · show D σ [u, v, w] 2 3 ≤ 3
      rw [D3_23]; exact h20
  · intro hf; simp only [piece] at hf; rcases hk with rfl | rfl | rfl <;> simp [FKind.isFace] at hf
  · intro hf; simp only [piece] at hf; rcases hk with rfl | rfl | rfl <;> simp at hf
  · intro hf; simp only [piece] at hf; rcases hk with rfl | rfl | rfl <;> simp at hf
  · simp only [piece] at hk' ⊢; rw [D3_12, D3_01, D3_20]; exact ⟨rfl, hff hk'⟩
  · simp only [piece] at hk' ⊢; rw [D3_12, D3_01, D3_20]; exact ⟨rfl, hsf hk'⟩
  · simp only [piece] at hk' ⊢; rw [D3_12, D3_01, D3_20]; exact ⟨rfl, haf hk'⟩
  all_goals intro hf; simp only [piece] at hf; rcases hk with rfl | rfl | rfl <;> simp at hf

/-! ## The squared lengths of a corner -/

theorem nsq_box (hR : Realizes W a n σ) (hC : Contravening W) {i : ℕ} (hi : i < n) :
    4 ≤ ‖σ i‖ ^ 2 ∧ ‖σ i‖ ^ 2 ≤ 6.3504 :=
  norm_sq_box (RealizesF.norm_ge hR hC hi) (by rw [h0_val]; linarith [RealizesF.norm_le hR hC hi])

theorem dsq_box {p q : R3} {lo hi : ℝ} (h1 : lo ≤ dist p q) (h2 : dist p q ≤ hi) (h0 : 0 ≤ lo) :
    lo ^ 2 ≤ ‖q - p‖ ^ 2 ∧ ‖q - p‖ ^ 2 ≤ hi ^ 2 := by
  have e : ‖q - p‖ = dist p q := by rw [dist_comm, dist_eq_norm]
  rw [e]
  constructor <;> nlinarith

theorem sqrt_ge2 {x : ℝ} (h : 4 ≤ x) : 2 ≤ √x := by
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt h

theorem sqrt8_sq : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)

/-- `τ ≥ 0.103` for a flat triangle (entry `6988401556`). -/
theorem tau_flat (h138 : Ineq.Entry0138) (hR : Realizes W a n σ) (hC : Contravening W) {u v w : ℕ}
    (hu : u < n) (hv : v < n) (hw : w < n)
    (h12 : 2 * h0 ≤ dist (σ v) (σ w) ∧ dist (σ v) (σ w) ≤ √8)
    (h20 : 2 ≤ dist (σ w) (σ u) ∧ dist (σ w) (σ u) ≤ 2 * h0) (h01 : 2 ≤ dist (σ u) (σ v) ∧ dist (σ u) (σ v) ≤ 2 * h0) :
    0.103 < tauTri (sx (σ u) (σ v) (σ w)) := by
  have b1 := nsq_box hR hC hu
  have b2 := nsq_box hR hC hv
  have b3 := nsq_box hR hC hw
  have h20' : 2 ≤ dist (σ u) (σ w) ∧ dist (σ u) (σ w) ≤ 2 * h0 := by rw [dist_comm]; exact h20
  have b4 := dsq_box h12.1 h12.2 (by rw [h0_val]; norm_num)
  have b5 := dsq_box h20'.1 h20'.2 (by norm_num)
  have b6 := dsq_box h01.1 h01.2 (by norm_num)
  rw [h0_val, sqrt8_sq] at b4
  rw [h0_val] at b5 b6
  have b4' : (6.3504 : ℝ) ≤ ‖σ w - σ v‖ ^ 2 ∧ ‖σ w - σ v‖ ^ 2 ≤ 8 := ⟨by nlinarith [b4.1], b4.2⟩
  have b5' : (4 : ℝ) ≤ ‖σ w - σ u‖ ^ 2 ∧ ‖σ w - σ u‖ ^ 2 ≤ 6.3504 := ⟨by nlinarith [b5.1], by nlinarith [b5.2]⟩
  have b6' : (4 : ℝ) ≤ ‖σ v - σ u‖ ^ 2 ∧ ‖σ v - σ u‖ ^ 2 ≤ 6.3504 := ⟨by nlinarith [b6.1], by nlinarith [b6.2]⟩
  have e := h138 (‖σ u‖ ^ 2) (‖σ v‖ ^ 2) (‖σ w‖ ^ 2) (‖σ w - σ v‖ ^ 2) (‖σ w - σ u‖ ^ 2) (‖σ v - σ u‖ ^ 2)
    b1 b2 b3 b4' b5' b6'
  simp only [Ineq.unit6] at e
  unfold tauTri
  simp only [sx]
  linarith

/-- `τ ≥ 0.1054` for a super-flat triangle (entry `4840774900`). -/
theorem tau_sflat (h088 : Ineq.Entry0088) (hR : Realizes W a n σ) (hC : Contravening W) {u v w : ℕ}
    (hu : u < n) (hv : v < n) (hw : w < n)
    (h12 : √8 ≤ dist (σ v) (σ w) ∧ dist (σ v) (σ w) ≤ 3)
    (h20 : 2 ≤ dist (σ w) (σ u) ∧ dist (σ w) (σ u) ≤ 2 * h0) (h01 : 2 ≤ dist (σ u) (σ v) ∧ dist (σ u) (σ v) ≤ 2 * h0) :
    0.1054 < tauTri (sx (σ u) (σ v) (σ w)) := by
  have b1 := nsq_box hR hC hu
  have b2 := nsq_box hR hC hv
  have b3 := nsq_box hR hC hw
  have h20' : 2 ≤ dist (σ u) (σ w) ∧ dist (σ u) (σ w) ≤ 2 * h0 := by rw [dist_comm]; exact h20
  have b4 := dsq_box h12.1 h12.2 (Real.sqrt_nonneg 8)
  have b5 := dsq_box h20'.1 h20'.2 (by norm_num)
  have b6 := dsq_box h01.1 h01.2 (by norm_num)
  rw [sqrt8_sq] at b4
  rw [h0_val] at b5 b6
  have b4' : (8 : ℝ) ≤ ‖σ w - σ v‖ ^ 2 ∧ ‖σ w - σ v‖ ^ 2 ≤ 3 * 3 := ⟨b4.1, by nlinarith [b4.2]⟩
  have b5' : (4 : ℝ) ≤ ‖σ w - σ u‖ ^ 2 ∧ ‖σ w - σ u‖ ^ 2 ≤ 6.3504 := ⟨by nlinarith [b5.1], by nlinarith [b5.2]⟩
  have b6' : (4 : ℝ) ≤ ‖σ v - σ u‖ ^ 2 ∧ ‖σ v - σ u‖ ^ 2 ≤ 6.3504 := ⟨by nlinarith [b6.1], by nlinarith [b6.2]⟩
  have e := h088 (‖σ u‖ ^ 2) (‖σ v‖ ^ 2) (‖σ w‖ ^ 2) (‖σ w - σ v‖ ^ 2) (‖σ w - σ u‖ ^ 2) (‖σ v - σ u‖ ^ 2)
    b1 b2 b3 b4' b5' b6'
  simp only [Ineq.unit6, Ineq.sqrt_x1, Ineq.sqrt_x2, Ineq.sqrt_x3, Ineq.sqrt_x5, Ineq.sqrt_x6] at e
  have s1 := sqrt_ge2 b1.1
  have s2 := sqrt_ge2 b2.1
  have s3 := sqrt_ge2 b3.1
  have s5 := sqrt_ge2 b5'.1
  have s6 := sqrt_ge2 b6'.1
  unfold tauTri
  simp only [sx]
  linarith

/-! ## Quadrilaterals -/

theorem pp4 (σ : ℕ → R3) (g0 g1 g2 g3 : ℕ) :
    pp σ [g0, g1, g2, g3] 0 = σ g0 ∧ pp σ [g0, g1, g2, g3] 1 = σ g1 ∧ pp σ [g0, g1, g2, g3] 2 = σ g2 ∧
      pp σ [g0, g1, g2, g3] 3 = σ g3 ∧ pp σ [g0, g1, g2, g3] 4 = σ g0 ∧ pp σ [g0, g1, g2, g3] 5 = σ g1 := by
  simp [pp, fnode]

/-- **The two triangles of (Qa), (Qb).** -/
theorem quad_alt (hML : MainLocal) (h138 : Ineq.Entry0138) (h088 : Ineq.Entry0088) (hR : Realizes W a n σ)
    (hC : Contravening W) {k : FKind} {g0 g1 g2 g3 : ℕ}
    (hw : Walk (pgraph W) (pp σ [g0, g1, g2, g3]) 4) (hlt : ∀ v ∈ [g0, g1, g2, g3], v < n)
    (hnd : [g0, g1, g2, g3].Nodup)
    (hk : (k = .ff ∧ dist (σ g0) (σ g2) ≤ √8) ∨ (k = .sf ∧ √8 ≤ dist (σ g0) (σ g2) ∧ dist (σ g0) (σ g2) ≤ 3)) :
    (∀ P ∈ quad1 k [g0, g1, g2, g3], PF W n σ P) ∧
    (∀ v, ((quad1 k [g0, g1, g2, g3]).map fun P => angAt σ P.nodes v).sum = angAt σ [g0, g1, g2, g3] v) := by
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := pp4 σ g0 g1 g2 g3
  set x := pp σ [g0, g1, g2, g3] with hx
  have hA := hC.adm
  obtain ⟨hL, hE, hD⟩ := walk_lfan hC hw
  have hcv := hL.conv
  have hτF := walk_tau_lt hML hC hw
  have hh0 : (2 : ℝ) * h0 = 2.52 := by rw [h0_val]; norm_num
  have s8 : (2.52 : ℝ) ≤ √8 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  -- edges and diagonals of the face
  have e01 : dist (σ g0) (σ g1) ≤ 2 * h0 := by simpa [x0, x1] using hE 0
  have e12 : dist (σ g1) (σ g2) ≤ 2 * h0 := by simpa [x1, x2] using hE 1
  have e23 : dist (σ g2) (σ g3) ≤ 2 * h0 := by simpa [x2, x3] using hE 2
  have e30 : dist (σ g3) (σ g0) ≤ 2 * h0 := by simpa [x3, x4] using hE 3
  have d02 : 2 * h0 ≤ dist (σ g0) (σ g2) := by
    simpa [x0, x2] using hD 0 2 le_rfl (by norm_num) (by norm_num)
  have hlt' : ∀ v ∈ [g0, g1, g2, g3], v < n := hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt'
  obtain ⟨l0, l1, l2, l3⟩ := hlt'
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
  obtain ⟨⟨n01, n02, n03⟩, ⟨n12, n13⟩, n23, -⟩ := hnd'
  have sep : ∀ {i j : ℕ}, i < n → j < n → i ≠ j → 2 ≤ dist (σ i) (σ j) := fun hi hj hij =>
    RealizesF.sep hR hC hi hj hij
  -- the determinants
  have det1 : 0 < det3 (σ g1) (σ g2) (σ g0) := by
    have := hcv.convex 0 2 le_rfl (by norm_num)
    simp only [x0, zero_add, x1, x2] at this
    rw [det3_cyc]; exact this
  have det2 : 0 < det3 (σ g3) (σ g0) (σ g2) := by
    have := hcv.convex 2 2 le_rfl (by norm_num)
    simp only [x2, show 2 + 1 = 3 by rfl, x3, show 2 + 2 = 4 by rfl, x4] at this
    rw [det3_cyc]; exact this
  -- `τ` is additive
  have hsplit : tauP x 4 = tauP (subP x 0 2) 3 + tauP (subP x 2 4) 3 := tauP_split hcv (m := 2) le_rfl le_rfl
  have hs1 : ConvPoly (subP x 0 2) 3 := hcv.sub (a := 0) (b := 2) (by norm_num) (by norm_num)
  have hs2 : ConvPoly (subP x 2 4) 3 := hcv.sub (a := 2) (b := 4) (by norm_num) (by norm_num)
  have t1 : tauP (subP x 0 2) 3 = tauTri (sx (σ g1) (σ g2) (σ g0)) := by
    rw [ConvPoly.tri_tau_eq hs1 0]
    simp [subP, x0, x1, x2]
  have t2 : tauP (subP x 2 4) 3 = tauTri (sx (σ g3) (σ g0) (σ g2)) := by
    rw [ConvPoly.tri_tau_eq hs2 0]
    simp [subP, x2, x3, x4]
  rw [t1, t2] at hsplit
  -- the bounds of the triangles
  have s83 : √8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hcut' : (2 * h0 ≤ dist (σ g0) (σ g2) ∧ dist (σ g0) (σ g2) ≤ √8 ∧ k = .ff) ∨
      (√8 ≤ dist (σ g0) (σ g2) ∧ dist (σ g0) (σ g2) ≤ 3 ∧ k = .sf) := by
    rcases hk with ⟨rfl, h⟩ | ⟨rfl, h1, h2⟩
    · exact Or.inl ⟨d02, h, rfl⟩
    · exact Or.inr ⟨h1, h2, rfl⟩
  have hcut : (2 * h0 ≤ dist (σ g2) (σ g0) ∧ dist (σ g2) (σ g0) ≤ √8 ∧ k = .ff) ∨
      (√8 ≤ dist (σ g2) (σ g0) ∧ dist (σ g2) (σ g0) ≤ 3 ∧ k = .sf) := by
    rw [dist_comm]; exact hcut'
  have τpos : ∀ {u v w : ℕ}, u < n → v < n → w < n → u ≠ v → v ≠ w → w ≠ u →
      dist (σ u) (σ v) ≤ 2 * h0 → dist (σ w) (σ u) ≤ 2 * h0 →
      ((2 * h0 ≤ dist (σ v) (σ w) ∧ dist (σ v) (σ w) ≤ √8 ∧ k = .ff) ∨
        (√8 ≤ dist (σ v) (σ w) ∧ dist (σ v) (σ w) ≤ 3 ∧ k = .sf)) → 0 < tauTri (sx (σ u) (σ v) (σ w)) := by
    intro u v w hu hv hw' huv hvw hwu h01 h20 hc
    rcases hc with ⟨c1, c2, -⟩ | ⟨c1, c2, -⟩
    · have := tau_flat h138 hR hC hu hv hw' ⟨c1, c2⟩ ⟨sep hw' hu hwu, h20⟩ ⟨sep hu hv huv, h01⟩; linarith
    · have := tau_sflat h088 hR hC hu hv hw' ⟨c1, c2⟩ ⟨sep hw' hu hwu, h20⟩ ⟨sep hu hv huv, h01⟩; linarith
  have τ1 := τpos l1 l2 l0 n12 (Ne.symm n02) n01 e12 e01 hcut
  have τ2 := τpos l3 l0 l2 (Ne.symm n03) n02 n23 e30 e23 hcut'
  have hF : tauP x 4 = tauTri (sx (σ g1) (σ g2) (σ g0)) + tauTri (sx (σ g3) (σ g0) (σ g2)) := hsplit
  have hcut3 : dist (σ g0) (σ g2) ≤ 3 := by rcases hcut' with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> linarith
  -- the facts of the pieces
  have kc : k = .ff ∨ k = .sf ∨ k = .af := by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have pf1 : PF W n σ (piece [g1, g2, g0] k) := by
    apply tri_PF hR hC kc (by simp [l0, l1, l2]) (by simp [n12, Ne.symm n02, Ne.symm n01]) det1
      (by linarith) (by rw [dist_comm]; exact hcut3) (by linarith) τ1.le (by linarith)
    · intro hk'; rcases hcut with ⟨c1, c2, -⟩ | ⟨-, -, rfl⟩
      · exact ⟨c1, c2, e12, e01⟩
      · simp at hk'
    · intro hk'; rcases hcut with ⟨-, -, rfl⟩ | ⟨c1, c2, -⟩
      · simp at hk'
      · exact ⟨c1, c2, e12, e01⟩
    · intro hk'; rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hk'
  have pf2 : PF W n σ (piece [g3, g0, g2] k) := by
    apply tri_PF hR hC kc (by simp [l0, l2, l3]) (by simp [Ne.symm n03, n02, Ne.symm n23]) det2
      (by linarith) hcut3 (by linarith) τ2.le (by linarith)
    · intro hk'; rcases hcut' with ⟨c1, c2, -⟩ | ⟨-, -, rfl⟩
      · exact ⟨c1, c2, e30, e23⟩
      · simp at hk'
    · intro hk'; rcases hcut' with ⟨-, -, rfl⟩ | ⟨c1, c2, -⟩
      · simp at hk'
      · exact ⟨c1, c2, e30, e23⟩
    · intro hk'; rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hk'
  refine ⟨?_, ?_⟩
  · intro P hP
    simp only [quad1, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact pf1
    · exact pf2
  · -- the angles at the nodes
    intro v
    have i0 : azim (σ g0) (σ g1) (σ g3) = azim (σ g0) (σ g1) (σ g2) + azim (σ g0) (σ g2) (σ g3) := by
      have := hcv.phi_diff (i := 2) (l := 3) (by norm_num) (by norm_num) (by norm_num)
      rw [x0, x1, x2, x3] at this; linarith
    have i2 : azim (σ g2) (σ g3) (σ g1) = azim (σ g2) (σ g3) (σ g0) + azim (σ g2) (σ g0) (σ g1) := by
      have := (hcv.shift 2).phi_diff (i := 2) (l := 3) (by norm_num) (by norm_num) (by norm_num)
      simp only [show 0 + 2 = 2 by rfl, show 1 + 2 = 3 by rfl, show 2 + 2 = 4 by rfl, show 3 + 2 = 5 by rfl] at this
      rw [x2, x3, x4, x5] at this; linarith
    simp only [quad1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, piece, angAt, corner, pp, fnode,
      List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    rw [i0, i2]
    split_ifs <;> ring

end Kepler.S9
