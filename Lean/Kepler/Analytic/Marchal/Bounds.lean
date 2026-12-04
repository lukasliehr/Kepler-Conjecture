import Kepler.Analytic.Marchal.Cap

/-!
# The cells lie in the balls of radius 3 about their vertices (Lemma `cell-partition` (4), second part)

`cells_sub_closedBall`: `X ⊆ B̄(v, 3)` for every cell `X` and every `v ∈ V ∩ X` (in fact within `2√2`).
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

theorem sqrt8_lt3 : Real.sqrt 8 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- A point of the double cone is within `√8` of each end. -/
theorem dcone_dist_far {u w x : R3} (huw : u ≠ w) (h2 : 2 ≤ dist u w) (hd : dist u w < Real.sqrt 8)
    (hx : x ∈ dcone u w) : dist x u < Real.sqrt 8 := by
  rcases le_total (dist x u) (dist x w) with h | h
  · have := dcone_dist_le huw hx h
    have : Real.sqrt 2 < Real.sqrt 8 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · have hxw := dcone_dist_le (Ne.symm huw) (by rw [dcone_swap]; exact hx) h
    have hcone := hx.2
    simp only [rcone, Set.mem_setOf_eq] at hcone
    set L := dist u w with hL
    set t := dist x w with ht
    have hLn : ‖u - w‖ = L := by rw [hL, dist_eq_norm]
    have htn : ‖x - w‖ = t := by rw [ht, dist_eq_norm]
    rw [hLn, htn] at hcone
    have hs8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
    have e : dist x u ^ 2 = t ^ 2 - 2 * ⟪x - w, u - w⟫ + L ^ 2 := by
      rw [dist_eq_norm, show x - u = (x - w) - (u - w) by abel, norm_sub_sq_real, htn, hLn]
    -- `t ≤ √2 ≤ L² / √8`
    have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have hk : t ≤ L ^ 2 / Real.sqrt 8 := by
      rw [le_div_iff₀ hs8]
      have h22 : Real.sqrt 2 * Real.sqrt 8 = 4 := by
        rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 8 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have ht0 : 0 ≤ t := dist_nonneg
      nlinarith [Real.sqrt_nonneg 2]
    have h3 : 2 * (L / Real.sqrt 8 * (t * L)) = 2 * t * (L ^ 2 / Real.sqrt 8) := by ring
    have h4 : dist x u ^ 2 ≤ L ^ 2 := by
      rw [e]
      have ht0 : 0 ≤ t := dist_nonneg
      nlinarith [mul_le_mul_of_nonneg_left hk ht0]
    have h5 : L ^ 2 < Real.sqrt 8 ^ 2 := pow_lt_pow_left₀ hd (by linarith) (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 2 hs8.le (by linarith)

theorem C2_sub_ball {V : Set R3} (hV : IsPacking V) {u w : R3} (hu : u ∈ V) (hw : w ∈ V) (huw : u ≠ w)
    (hd : dist u w < Real.sqrt 8) : C2 V u w ⊆ closedBall u 3 := by
  intro x hx
  rw [mem_closedBall]
  have h2 := hV u hu w hw huw
  rcases hx with ⟨hx, -⟩ | hx
  · exact (dcone_dist_far huw h2 hd hx).le.trans sqrt8_lt3.le
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [dist_self]; norm_num
    · rw [dist_comm]; exact hd.le.trans sqrt8_lt3.le

/-- **`X ⊆ B̄(v, 3)` for every vertex `v` of a cell `X`.** -/
theorem cells_sub_closedBall {V : Set R3} (hV : IsPacking V) {X : Set R3} (hX : X ∈ cells V) {v : R3}
    (hv : v ∈ V ∩ X) : X ⊆ closedBall v 3 := by
  have h22 : Real.sqrt 2 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rcases hX with ⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, huw, hd, rfl⟩ | ⟨a, b, c, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩
  · rw [verts_C1 hV hu] at hv
    rw [Set.mem_singleton_iff] at hv
    subst hv
    rintro x (⟨-, hx⟩ | hx)
    · rw [mem_closedBall, dist_eq_norm]; linarith
    · rw [Set.mem_singleton_iff] at hx; rw [hx, mem_closedBall, dist_self]; norm_num
  · rw [verts_C2 hV hu hw huw] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact C2_sub_ball hV hu hw huw hd
    · rw [← C2_swap]; exact C2_sub_ball hV hw hu (Ne.symm huw) (by rwa [dist_comm])
  · rw [verts_tetra3 hV h] at hv
    have hG := h.gram_ne
    have hr := h.r3_lt
    obtain ⟨ha, hb, hc, da, db, dc, hD, -⟩ := h
    have e8 : ∀ x y : R3, dist (cc3 a b c) x = r3 a b c → dist (cc3 a b c) y = r3 a b c → dist x y ≤ 3 := by
      intro x y hx hy
      have := dist_le_two_r hx hy
      have : 2 * r3 a b c < 3 := by
        have : 2 * Real.sqrt 2 < 3 := by rw [← sqrt8_eq]; exact sqrt8_lt3
        linarith
      linarith
    have ra : dist (cc3 a b c) a = r3 a b c := rfl
    have rb := dist_cc3_v hG
    have rc := dist_cc3_w hG
    intro x hx
    rw [mem_closedBall]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact tetra_dist_le hx (by rw [dist_self]; norm_num) (e8 _ _ rb ra) (e8 _ _ rc ra)
        (by rw [da]; exact h22.le)
    · exact tetra_dist_le hx (e8 _ _ ra rb) (by rw [dist_self]; norm_num) (e8 _ _ rc rb)
        (by rw [db]; exact h22.le)
    · exact tetra_dist_le hx (e8 _ _ ra rc) (e8 _ _ rb rc) (by rw [dist_self]; norm_num)
        (by rw [dc]; exact h22.le)
  · rw [verts_tetra4 hV h] at hv
    have e8 : ∀ x y : R3, (x = a ∨ x = b ∨ x = c ∨ x = d) → (y = a ∨ y = b ∨ y = c ∨ y = d) → dist x y ≤ 3 := by
      intro x y hx hy
      have := dist_le_two_r (small4_dist h hx) (small4_dist h hy)
      have hr := h.2.2.2.2.2
      have : 2 * r4 a b c d < 3 := by
        have : 2 * Real.sqrt 2 < 3 := by rw [← sqrt8_eq]; exact sqrt8_lt3
        linarith
      linarith
    intro x hx
    rw [mem_closedBall]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    have hv' : v = a ∨ v = b ∨ v = c ∨ v = d := hv
    exact tetra_dist_le hx (e8 _ _ (Or.inl rfl) hv') (e8 _ _ (Or.inr (Or.inl rfl)) hv')
      (e8 _ _ (Or.inr (Or.inr (Or.inl rfl))) hv') (e8 _ _ (Or.inr (Or.inr (Or.inr rfl))) hv')

end Kepler.Marchal
