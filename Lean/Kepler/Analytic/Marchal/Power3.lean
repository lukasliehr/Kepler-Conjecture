import Kepler.Analytic.Marchal.Power2

/-!
# The 3- and 4-cells overlap in null sets: the main statement

`tet_cells_aedisjoint`: two different tetrahedral cells (3- or 4-cells) of a packing overlap in a null set.
-/

namespace Kepler.Marchal

open scoped RealInnerProductSpace
open MeasureTheory Metric

/-- A tetrahedral cell: a 3-cell or a 4-cell. -/
def IsTetCell (V : Set R3) (X : Set R3) : Prop :=
  (∃ u v w ξ : R3, IsApex V u v w ξ ∧ X = tetra u v w ξ) ∨
    (∃ a b c d : R3, IsSmall4 V a b c d ∧ X = tetra a b c d)

theorem ne_of_det3_ne {a b c d : R3} (hD : det3 (b - a) (c - a) (d - a) ≠ 0) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> apply hD <;> simp only [det3, PiLp.sub_apply] <;> ring

theorem two_le_dist {V : Set R3} (hV : IsPacking V) {x y : R3} (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) :
    2 ≤ dist x y := hV x hx y hy hxy

theorem dist_sq_eq_norm (x y : R3) : dist x y ^ 2 = ‖x - y‖ ^ 2 := by rw [dist_eq_norm]

/-- The power of a point of `V` with respect to the circumsphere of a small tetrahedron is `≥ 0`, and `> 0` for
the points that are not vertices (Lemma `sqrt2`). -/
theorem small4_pow {V : Set R3} (hV : IsPacking V) {a b c d : R3} (h : IsSmall4 V a b c d) {z : R3}
    (hz : z ∈ V) : r4 a b c d ^ 2 ≤ ‖z - cc4 a b c d‖ ^ 2 ∧
      (z ≠ a → z ≠ b → z ≠ c → z ≠ d → r4 a b c d ^ 2 < ‖z - cc4 a b c d‖ ^ 2) := by
  obtain ⟨ha, hb, hc, hd, hD, hr⟩ := h
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ne_of_det3_ne hD
  have hr0 : 0 ≤ r4 a b c d := dist_nonneg
  have strict : z ≠ a → z ≠ b → z ≠ c → z ≠ d → r4 a b c d ^ 2 < ‖z - cc4 a b c d‖ ^ 2 := by
    intro za zb zc zd
    have h := sqrt2_tet hD hr (two_le_dist hV ha hb n1) (two_le_dist hV ha hc n2) (two_le_dist hV ha hd n3)
      (two_le_dist hV hb hc n4) (two_le_dist hV hb hd n5) (two_le_dist hV hc hd n6)
      (two_le_dist hV hz ha za) (two_le_dist hV hz hb zb) (two_le_dist hV hz hc zc) (two_le_dist hV hz hd zd)
    rw [← dist_eq_norm]
    exact pow_lt_pow_left₀ h hr0 (by norm_num)
  refine ⟨?_, strict⟩
  by_cases za : z = a
  · subst za; rw [← dist_eq_norm, dist_comm]; exact le_rfl
  by_cases zb : z = b
  · subst zb; rw [← dist_eq_norm, dist_comm, dist_cc4 hD (Or.inl rfl)]
  by_cases zc : z = c
  · subst zc; rw [← dist_eq_norm, dist_comm, dist_cc4 hD (Or.inr (Or.inl rfl))]
  by_cases zd : z = d
  · subst zd; rw [← dist_eq_norm, dist_comm, dist_cc4 hD (Or.inr (Or.inr rfl))]
  exact (strict za zb zc zd).le

theorem small4_vert {V : Set R3} {a b c d x : R3} (h : IsSmall4 V a b c d) (hx : x = a ∨ x = b ∨ x = c ∨ x = d) :
    ‖x - cc4 a b c d‖ ^ 2 = r4 a b c d ^ 2 := by
  obtain ⟨-, -, -, -, hD, -⟩ := h
  rw [← dist_eq_norm, dist_comm]
  rcases hx with rfl | rfl | rfl | rfl
  · rfl
  · rw [dist_cc4 hD (Or.inl rfl)]
  · rw [dist_cc4 hD (Or.inr (Or.inl rfl))]
  · rw [dist_cc4 hD (Or.inr (Or.inr rfl))]

theorem small4_mem {V : Set R3} {a b c d x : R3} (h : IsSmall4 V a b c d) (hx : x = a ∨ x = b ∨ x = c ∨ x = d) :
    x ∈ V := by
  obtain ⟨ha, hb, hc, hd, -⟩ := h
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

theorem small4_r_sq {V : Set R3} {a b c d : R3} (h : IsSmall4 V a b c d) : r4 a b c d ^ 2 < 2 := by
  have hr := h.2.2.2.2.2
  have h0 : 0 ≤ r4 a b c d := dist_nonneg
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

theorem apex_pow {V : Set R3} {u v w ξ z : R3} (h : IsApex V u v w ξ) (hz : z ∈ V) : 2 ≤ ‖z - ξ‖ ^ 2 := by
  have h1 := h.2.2.2.2.2.2.2 z hz
  rw [← dist_eq_norm]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

theorem apex_vert {V : Set R3} {u v w ξ x : R3} (h : IsApex V u v w ξ) (hx : x = u ∨ x = v ∨ x = w) :
    ‖x - ξ‖ ^ 2 = 2 ∧ x ∈ V := by
  obtain ⟨hu, hv, hw, du, dv, dw, -⟩ := h
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases hx with rfl | rfl | rfl
  · exact ⟨by rw [← dist_eq_norm, dist_comm, du, hs], hu⟩
  · exact ⟨by rw [← dist_eq_norm, dist_comm, dv, hs], hv⟩
  · exact ⟨by rw [← dist_eq_norm, dist_comm, dw, hs], hw⟩

/-- 4-cell and 4-cell. -/
theorem aedisj44 {V : Set R3} (hV : IsPacking V) {a b c d a' b' c' d' : R3} (h : IsSmall4 V a b c d)
    (h' : IsSmall4 V a' b' c' d') (hne : tetra a b c d ≠ tetra a' b' c' d') :
    volume (tetra a b c d ∩ tetra a' b' c' d') = 0 := by
  set p := cc4 a b c d
  set p' := cc4 a' b' c' d'
  by_cases hp : p = p'
  · exfalso
    -- the radii agree, and every vertex of one is a vertex of the other
    have hR : r4 a b c d ^ 2 = r4 a' b' c' d' ^ 2 := by
      have v1 := small4_vert h (Or.inl rfl)
      have v2 := small4_vert h' (Or.inl rfl)
      have e1 := (small4_pow hV h' (small4_mem h (Or.inl rfl))).1
      have e2 := (small4_pow hV h (small4_mem h' (Or.inl rfl))).1
      rw [show cc4 a' b' c' d' = cc4 a b c d from hp.symm] at e1 v2
      linarith
    have sub : ∀ x, (x = a' ∨ x = b' ∨ x = c' ∨ x = d') → (x = a ∨ x = b ∨ x = c ∨ x = d) := by
      intro x hx
      by_contra hc
      push Not at hc
      have := (small4_pow hV h (small4_mem h' hx)).2 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
      rw [show cc4 a b c d = cc4 a' b' c' d' from hp, small4_vert h' hx] at this
      linarith
    have sub' : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) → (x = a' ∨ x = b' ∨ x = c' ∨ x = d') := by
      intro x hx
      by_contra hc
      push Not at hc
      have := (small4_pow hV h' (small4_mem h hx)).2 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
      rw [show cc4 a' b' c' d' = cc4 a b c d from hp.symm, small4_vert h hx] at this
      linarith
    have memT : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) → x ∈ tetra a b c d := by
      rintro x (rfl | rfl | rfl | rfl)
      · exact mem_tetra_a _ _ _ _
      · exact mem_tetra_b _ _ _ _
      · exact mem_tetra_c _ _ _ _
      · exact mem_tetra_d _ _ _ _
    have memT' : ∀ x, (x = a' ∨ x = b' ∨ x = c' ∨ x = d') → x ∈ tetra a' b' c' d' := by
      rintro x (rfl | rfl | rfl | rfl)
      · exact mem_tetra_a _ _ _ _
      · exact mem_tetra_b _ _ _ _
      · exact mem_tetra_c _ _ _ _
      · exact mem_tetra_d _ _ _ _
    apply hne
    apply Set.Subset.antisymm
    · exact tetra_subset (convex_tetra _ _ _ _) (memT' a (sub' a (Or.inl rfl)))
        (memT' b (sub' b (Or.inr (Or.inl rfl)))) (memT' c (sub' c (Or.inr (Or.inr (Or.inl rfl)))))
        (memT' d (sub' d (Or.inr (Or.inr (Or.inr rfl)))))
    · exact tetra_subset (convex_tetra _ _ _ _) (memT a' (sub a' (Or.inl rfl)))
        (memT b' (sub b' (Or.inr (Or.inl rfl)))) (memT c' (sub c' (Or.inr (Or.inr (Or.inl rfl)))))
        (memT d' (sub d' (Or.inr (Or.inr (Or.inr rfl)))))
  · apply power_sep (cX := p) (cY := p') (ρX := r4 a b c d ^ 2) (ρY := r4 a' b' c' d' ^ 2) hp
    · intro x hx
      have e1 := small4_vert h hx
      have e2 := (small4_pow hV h' (small4_mem h hx)).1
      linarith
    · intro y hy
      have e1 := small4_vert h' hy
      have e2 := (small4_pow hV h (small4_mem h' hy)).1
      linarith

/-- 3-cell and 3-cell. -/
theorem aedisj33 {V : Set R3} (hV : IsPacking V) {u v w ξ u' v' w' ξ' : R3} (h : IsApex V u v w ξ)
    (h' : IsApex V u' v' w' ξ') (hne : tetra u v w ξ ≠ tetra u' v' w' ξ') :
    volume (tetra u v w ξ ∩ tetra u' v' w' ξ') = 0 := by
  by_cases hξ : ξ = ξ'
  · subst hξ
    exact same_apex hV h h' hne
  · apply power_sep (cX := ξ) (cY := ξ') (ρX := 2) (ρY := 2) hξ
    · intro x hx
      rcases hx with hx | hx | hx | hx
      · obtain ⟨e1, e2⟩ := apex_vert h (Or.inl hx); have := apex_pow h' e2; linarith
      · obtain ⟨e1, e2⟩ := apex_vert h (Or.inr (Or.inl hx)); have := apex_pow h' e2; linarith
      · obtain ⟨e1, e2⟩ := apex_vert h (Or.inr (Or.inr hx)); have := apex_pow h' e2; linarith
      · rw [hx]; simp only [sub_self, norm_zero]; nlinarith [norm_nonneg (ξ - ξ')]
    · intro y hy
      rcases hy with hy | hy | hy | hy
      · obtain ⟨e1, e2⟩ := apex_vert h' (Or.inl hy); have := apex_pow h e2; linarith
      · obtain ⟨e1, e2⟩ := apex_vert h' (Or.inr (Or.inl hy)); have := apex_pow h e2; linarith
      · obtain ⟨e1, e2⟩ := apex_vert h' (Or.inr (Or.inr hy)); have := apex_pow h e2; linarith
      · rw [hy]; simp only [sub_self, norm_zero]; nlinarith [norm_nonneg (ξ' - ξ)]

/-- 3-cell and 4-cell. -/
theorem aedisj34 {V : Set R3} (hV : IsPacking V) {u v w ξ a b c d : R3} (h : IsApex V u v w ξ)
    (h' : IsSmall4 V a b c d) : volume (tetra u v w ξ ∩ tetra a b c d) = 0 := by
  have hR := small4_r_sq h'
  have hne : ξ ≠ cc4 a b c d := by
    intro e
    have e1 := apex_pow h (small4_mem h' (Or.inl rfl))
    rw [e, small4_vert h' (Or.inl rfl)] at e1
    linarith
  apply power_sep (cX := ξ) (cY := cc4 a b c d) (ρX := 2) (ρY := r4 a b c d ^ 2) hne
  · intro x hx
    rcases hx with hx | hx | hx | hx
    · obtain ⟨e1, e2⟩ := apex_vert h (Or.inl hx); have := (small4_pow hV h' e2).1; linarith
    · obtain ⟨e1, e2⟩ := apex_vert h (Or.inr (Or.inl hx)); have := (small4_pow hV h' e2).1; linarith
    · obtain ⟨e1, e2⟩ := apex_vert h (Or.inr (Or.inr hx)); have := (small4_pow hV h' e2).1; linarith
    · rw [hx]; simp only [sub_self, norm_zero]; nlinarith [norm_nonneg (ξ - cc4 a b c d)]
  · intro y hy
    have e1 := small4_vert h' hy
    have e2 := apex_pow h (small4_mem h' hy)
    linarith

/-- **Two different 3- or 4-cells overlap in a null set.** -/
theorem tet_cells_aedisjoint {V : Set R3} (hV : IsPacking V) {X Y : Set R3} (hX : IsTetCell V X)
    (hY : IsTetCell V Y) (hne : X ≠ Y) : volume (X ∩ Y) = 0 := by
  rcases hX with ⟨u, v, w, ξ, h, rfl⟩ | ⟨a, b, c, d, h, rfl⟩ <;>
    rcases hY with ⟨u', v', w', ξ', h', rfl⟩ | ⟨a', b', c', d', h', rfl⟩
  · exact aedisj33 hV h h' hne
  · exact aedisj34 hV h h'
  · rw [Set.inter_comm]; exact aedisj34 hV h' h
  · exact aedisj44 hV h h' hne

end Kepler.Marchal
