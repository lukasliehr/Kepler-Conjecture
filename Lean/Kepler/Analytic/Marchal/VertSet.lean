import Kepler.Analytic.Marchal.Contain

/-!
# The vertex sets `V ∩ X` (Lemma `cell-partition` (4), first part)
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

/-- The points of the double cone on the side of `u` are within `√2` of `u`. -/
theorem dcone_dist_le {u w x : R3} (huw : u ≠ w) (hx : x ∈ dcone u w) (hxu : dist x u ≤ dist x w) :
    dist x u ≤ Real.sqrt 2 := by
  have hE : 0 < ‖w - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huw.symm)
  have hduw : dist u w = ‖w - u‖ := by rw [dist_comm, dist_eq_norm]
  have hcone := hx.1
  simp only [rcone, Set.mem_setOf_eq] at hcone
  rw [hduw] at hcone
  have hle : ⟪x - u, w - u⟫ ≤ ‖w - u‖ ^ 2 / 2 := by
    have h2 : dist x u ^ 2 ≤ dist x w ^ 2 := pow_le_pow_left₀ dist_nonneg hxu 2
    rw [dist_eq_norm, dist_eq_norm, show x - w = (x - u) - (w - u) by abel,
      norm_sub_sq_real (x - u) (w - u)] at h2
    linarith
  have hs8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  rw [dist_eq_norm]
  have h1 : ‖w - u‖ / Real.sqrt 8 * (‖x - u‖ * ‖w - u‖) ≤ ‖w - u‖ ^ 2 / 2 := le_trans hcone hle
  have h2 : ‖x - u‖ * ‖w - u‖ ^ 2 ≤ Real.sqrt 8 / 2 * ‖w - u‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 hs8.le
    rw [show Real.sqrt 8 * (‖w - u‖ / Real.sqrt 8 * (‖x - u‖ * ‖w - u‖)) = ‖x - u‖ * ‖w - u‖ ^ 2 by
      field_simp] at this
    linarith
  have h3 : ‖x - u‖ ≤ Real.sqrt 8 / 2 := le_of_mul_le_mul_right h2 (by positivity)
  rw [sqrt8_eq] at h3
  linarith

theorem verts_C1 {V : Set R3} (hV : IsPacking V) {u : R3} (hu : u ∈ V) : V ∩ C1 V u = {u} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, ⟨-, hd⟩ | hz'⟩
    · by_contra hzu
      have := hV z hz u hu hzu
      rw [dist_eq_norm] at this
      have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    · exact hz'
  · rintro rfl
    exact ⟨hu, Or.inr rfl⟩

theorem verts_C2 {V : Set R3} (hV : IsPacking V) {u w : R3} (hu : u ∈ V) (hw : w ∈ V) (huw : u ≠ w) :
    V ∩ C2 V u w = {u, w} := by
  have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  ext z
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, ⟨hzd, -⟩ | hz'⟩
    · by_contra hc
      push Not at hc
      rcases le_total (dist z u) (dist z w) with h | h
      · have := dcone_dist_le huw hzd h
        have := hV z hz u hu hc.1
        linarith
      · rw [← dcone_swap] at hzd
        have := dcone_dist_le (Ne.symm huw) hzd h
        have := hV z hz w hw hc.2
        linarith
    · simpa using hz'
  · rintro (rfl | rfl)
    · exact ⟨hu, Or.inr (Or.inl rfl)⟩
    · exact ⟨hw, Or.inr (Or.inr rfl)⟩

theorem verts_tetra4 {V : Set R3} (hV : IsPacking V) {a b c d : R3} (h : IsSmall4 V a b c d) :
    V ∩ tetra a b c d = {a, b, c, d} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, hzT⟩
    by_contra hc
    push Not at hc
    have h1 := (small4_pow hV h hz).2 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    have h2 : dist z (cc4 a b c d) ≤ r4 a b c d :=
      tetra_dist_le hzT (by rw [dist_comm]; exact le_rfl)
        (by rw [dist_comm, small4_dist h (Or.inr (Or.inl rfl))])
        (by rw [dist_comm, small4_dist h (Or.inr (Or.inr (Or.inl rfl)))])
        (by rw [dist_comm, small4_dist h (Or.inr (Or.inr (Or.inr rfl)))])
    rw [← dist_eq_norm] at h1
    have h3 : dist z (cc4 a b c d) ^ 2 ≤ r4 a b c d ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
    linarith
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨h.1, mem_tetra_a _ _ _ _⟩
    · exact ⟨h.2.1, mem_tetra_b _ _ _ _⟩
    · exact ⟨h.2.2.1, mem_tetra_c _ _ _ _⟩
    · exact ⟨h.2.2.2.1, mem_tetra_d _ _ _ _⟩

set_option maxHeartbeats 1000000 in
theorem verts_tetra3 {V : Set R3} (hV : IsPacking V) {u v w ξ : R3} (h : IsApex V u v w ξ) :
    V ∩ tetra u v w ξ = {u, v, w} := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hu, hv, hw, du, dv, dw, hD, hξ⟩ := h
  obtain ⟨n1, n2, -, n4, -, -⟩ := ne_of_det3_ne (a := u) (b := v) (c := w) (d := ξ) hD
  have nonac : ∀ p q : R3, p ∈ V → q ∈ V → dist ξ p = Real.sqrt 2 → dist ξ q = Real.sqrt 2 → p ≠ q →
      ⟪p - ξ, q - ξ⟫ ≤ 0 := by
    intro p q hp hq dp dq hpq
    have h2 := hV p hp q hq hpq
    rw [inner_eq_half, show p - ξ - (q - ξ) = p - q by abel, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
      dist_comm p ξ, dist_comm q ξ, dp, dq, hs]
    nlinarith
  have i12 := nonac u v hu hv du dv n1
  have i13 := nonac u w hu hw du dw n2
  have i23 := nonac v w hv hw dv dw n4
  have nu : ‖u - ξ‖ ^ 2 = 2 := by rw [← dist_eq_norm, dist_comm, du, hs]
  have nv : ‖v - ξ‖ ^ 2 = 2 := by rw [← dist_eq_norm, dist_comm, dv, hs]
  have nw : ‖w - ξ‖ ^ 2 = 2 := by rw [← dist_eq_norm, dist_comm, dw, hs]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, l0, l1, l2, l3, h0, h1, h2, h3, hsum, rfl⟩
    have hzξ := hξ _ hz
    have e : l0 • u + l1 • v + l2 • w + l3 • ξ - ξ = l0 • (u - ξ) + l1 • (v - ξ) + l2 • (w - ξ) := by
      rw [show l3 = 1 - l0 - l1 - l2 by linarith]; simp only [sub_smul, one_smul, smul_sub]; abel
    have nu' : ⟪u - ξ, u - ξ⟫ = 2 := by rw [real_inner_self_eq_norm_sq, nu]
    have nv' : ⟪v - ξ, v - ξ⟫ = 2 := by rw [real_inner_self_eq_norm_sq, nv]
    have nw' : ⟪w - ξ, w - ξ⟫ = 2 := by rw [real_inner_self_eq_norm_sq, nw]
    have hn : ‖l0 • (u - ξ) + l1 • (v - ξ) + l2 • (w - ξ)‖ ^ 2 =
        2 * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2) + 2 * (l0 * l1 * ⟪u - ξ, v - ξ⟫ + l0 * l2 * ⟪u - ξ, w - ξ⟫ +
          l1 * l2 * ⟪v - ξ, w - ξ⟫) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, nu', nv', nw',
        real_inner_comm (u - ξ) (v - ξ), real_inner_comm (u - ξ) (w - ξ), real_inner_comm (v - ξ) (w - ξ)]
      ring
    have hge : 2 ≤ ‖l0 • (u - ξ) + l1 • (v - ξ) + l2 • (w - ξ)‖ ^ 2 := by
      rw [← e, ← dist_eq_norm]
      have := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hzξ 2
      rw [hs] at this
      exact this
    rw [hn] at hge
    have p1 : l0 * l1 * ⟪u - ξ, v - ξ⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) i12
    have p2 : l0 * l2 * ⟪u - ξ, w - ξ⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) i13
    have p3 : l1 * l2 * ⟪v - ξ, w - ξ⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) i23
    have hs3 : l0 + l1 + l2 ≤ 1 := by linarith
    have key : 1 ≤ l0 ^ 2 + l1 ^ 2 + l2 ^ 2 := by linarith only [hge, p1, p2, p3]
    have hsq : (l0 + l1 + l2) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hs3
    have e2 : (l0 + l1 + l2) ^ 2 = l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + 2 * (l0 * l1 + l0 * l2 + l1 * l2) := by ring
    have hpr : l0 * l1 + l0 * l2 + l1 * l2 ≤ 0 := by linarith only [hsq, e2, key]
    have m1 := mul_nonneg h0 h1
    have m2 := mul_nonneg h0 h2
    have m3 := mul_nonneg h1 h2
    have q1 : l0 * l1 = 0 := le_antisymm (by linarith only [hpr, m2, m3]) m1
    have q2 : l0 * l2 = 0 := le_antisymm (by linarith only [hpr, m1, m3]) m2
    have q3 : l1 * l2 = 0 := le_antisymm (by linarith only [hpr, m1, m2]) m3
    have hge1 : 1 ≤ l0 + l1 + l2 := by
      by_contra hc
      push Not at hc
      have := pow_lt_one₀ (by positivity) hc (by norm_num : (2 : ℕ) ≠ 0)
      linarith only [this, e2, key, q1, q2, q3]
    have hl3 : l3 = 0 := by linarith only [hge1, hsum, h3]
    rcases mul_eq_zero.mp q1 with a0 | a1
    · rcases mul_eq_zero.mp q3 with b1 | b2
      · right; right
        have : l2 = 1 := by linarith
        rw [a0, b1, this, hl3]; simp
      · right; left
        have : l1 = 1 := by linarith
        rw [a0, b2, this, hl3]; simp
    · rcases mul_eq_zero.mp q2 with b0 | b2
      · right; right
        have : l2 = 1 := by linarith
        rw [b0, a1, this, hl3]; simp
      · left
        have : l0 = 1 := by linarith
        rw [this, a1, b2, hl3]; simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨hu, mem_tetra_a _ _ _ _⟩
    · exact ⟨hv, mem_tetra_b _ _ _ _⟩
    · exact ⟨hw, mem_tetra_c _ _ _ _⟩

end Kepler.Marchal
