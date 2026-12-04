import Kepler.Analytic.Local.P6StrMove

/-!
# Straight vertices of hexagons (Section 7): separated straight vertices

For a configuration `v` of the closed hexagon system whose straight vertices are separated (no two at distance `1`
or `2`, `p6sZ`):

* **`p6s_pos_sep`**: all determinants `det(v n, v (n+1), v (n+l))` with `l = 3, 4` (not corners) are positive. If
  `det(v 0, v 1, v l) = 0`, write `v l = a v 0 + b v 1` (`qs_span`): `a, b ≥ 0` is impossible (`qs_cone`), `b < 0`
  makes `v 0` straight and then `v 5` straight or `det(v 1, v 3, v 5) = 0`, `a < 0` makes `v 1` straight and then
  `v 2` straight or `det(v 0, v 2, v 4) = 0`; a vanishing `det(v 0, v 2, v 4)` (of `v` or of its shift) makes all
  vertices straight (`p6s_chord_zero`).
* **`p6s_obtuse`**: the angle at a neighbour `B` of a straight vertex `S` with `|S| = 2` is obtuse, if the other
  edge `B C` at `B` is `2` and `|S - C| ≥ 3.01`: `|B|² ⟨C, S⟩ < ⟨B, C⟩ ⟨B, S⟩` (the margin is `0.15/4`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

theorem p6sZ_shift {v : ℕ → R3} (m s : ℕ) : p6sZ (fun n => v (n + m)) s ↔ p6sZ v (s + m) := by
  unfold p6sZ
  show det3 (v (s + m)) (v (s + 1 + m)) (v (s + 2 + m)) = 0 ↔ det3 (v (s + m)) (v (s + m + 1)) (v (s + m + 2)) = 0
  rw [show s + 1 + m = s + m + 1 by ring, show s + 2 + m = s + m + 2 by ring]

theorem p6sZ_per {v : ℕ → R3} (hp : ∀ n, v (n + 6) = v n) (s : ℕ) : p6sZ v (s + 6) ↔ p6sZ v s := by
  unfold p6sZ
  rw [show s + 6 + 1 = s + 1 + 6 by ring, show s + 6 + 2 = s + 2 + 6 by ring, hp, hp, hp]

/-- A vanishing `det(v 0, v 2, v 4)` contradicts the separation. -/
theorem p6s_chord_sep {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hsep : ∀ s, p6sZ v s → ¬ p6sZ v (s + 1) ∧ ¬ p6sZ v (s + 2)) (h : det3 (v 0) (v 2) (v 4) = 0) : False :=
  (hsep 0 (p6s_chord_zero hv h 0)).1 (p6s_chord_zero hv h 1)

set_option maxHeartbeats 1000000 in
/-- **The determinants `det(v 0, v 1, v 3)`, `det(v 0, v 1, v 4)` are positive** (separated straight vertices). -/
theorem p6s_pos_sep0 {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hsep : ∀ s, p6sZ v s → ¬ p6sZ v (s + 1) ∧ ¬ p6sZ v (s + 2)) :
    0 < det3 (v 0) (v 1) (v 3) ∧ 0 < det3 (v 0) (v 1) (v 4) := by
  have hp := hv.1
  have hn := hv.2.1
  have hd := hv.2.2.2.1
  have hdet := hv.2.2.2.2
  have v6 : v 6 = v 0 := by simpa using hp 0
  have v7 : v 7 = v 1 := by simpa using hp 1
  have v8 : v 8 = v 2 := by simpa using hp 2
  have E0 := p6s_edge hv 0
  have i01 : Indep2 (v 0) (v 1) := p6s_indep_edge hv 0
  have hcone : ∀ {s : ℕ}, det3 (v s) (v (s + 1)) (v (s + 2)) = 0 →
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ v (s + 1) = α • v s + β • v (s + 2) := fun h =>
    ps_cone (by norm_num) (fun _ => le_refl (2 : ℝ)) p6s_hi301 (fun _ => Or.inl le_rfl) (le_refl (3.01 : ℝ)) hv h
  -- the shift by one: `det(v 1, v 3, v 5) = 0` is impossible
  have hsep1 : ∀ s, p6sZ (fun n => v (n + 1)) s → ¬ p6sZ (fun n => v (n + 1)) (s + 1) ∧
      ¬ p6sZ (fun n => v (n + 1)) (s + 2) := by
    intro s hs
    rw [p6sZ_shift] at hs ⊢
    rw [p6sZ_shift, show s + 1 + 1 = s + 1 + 1 from rfl]
    have := hsep (s + 1) hs
    rw [show s + 1 + 1 = s + 1 + 1 from rfl, show s + 2 + 1 = s + 1 + 2 by ring]
    exact this
  have no135 : det3 (v 1) (v 3) (v 5) ≠ 0 := fun h =>
    p6s_chord_sep (p6s_shift hv 1) hsep1 (by
      show det3 (v (0 + 1)) (v (2 + 1)) (v (4 + 1)) = 0
      exact h)
  have no024 : det3 (v 0) (v 2) (v 4) ≠ 0 := fun h => p6s_chord_sep hv hsep h
  -- the general argument for `l = 3, 4`
  have key : ∀ l, 3 ≤ l → l ≤ 4 → 0 < det3 (v 0) (v 1) (v l) := by
    intro l hl3 hl4
    have h0 : 0 ≤ det3 (v 0) (v 1) (v l) := by
      have := hdet 0 l (by omega) (by omega)
      simpa using this
    refine lt_of_le_of_ne h0 (Ne.symm fun hz => ?_)
    have hz' : det3 (v 0) (v l) (v 1) = 0 := by rw [det3_swap23, hz, neg_zero]
    obtain ⟨a, b, hab⟩ := qs_span hz' i01
    have dl : 3.01 ≤ dist (v 0) (v l) := by
      have := hd 0 l (by omega) (by omega)
      simpa using this
    have dl1 : 3.01 ≤ dist (v 1) (v l) := by
      have := hd 1 (l - 1) (by omega) (by omega)
      rwa [show 1 + (l - 1) = l by omega] at this
    by_cases ha : 0 ≤ a
    · by_cases hb : 0 ≤ b
      · exact qs_cone ha hb hab (hn 0) (hn l) (hn 1) (by linarith) (by rw [dist_comm]; exact dl1)
          (le_trans E0.2 (p6s_hi301 0))
      · -- `b < 0`: `v 0` is straight
        push Not at hb
        have Y0 : 0 ≤ det3 (v 5) (v 0) (v 1) := by
          have h := hdet 5 2 le_rfl (by norm_num)
          rwa [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h
        have Z0 : 0 ≤ det3 (v 5) (v 0) (v l) := by
          have h := hdet 5 (l + 1) (by omega) (by omega)
          rw [show 5 + 1 = 6 from rfl, v6, show 5 + (l + 1) = l + 6 by ring, hp] at h
          exact h
        have eZ : det3 (v 5) (v 0) (v l) = b * det3 (v 5) (v 0) (v 1) := by
          rw [hab]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hY : det3 (v 5) (v 0) (v 1) = 0 := by
          by_contra hY
          have := mul_neg_of_neg_of_pos hb (lt_of_le_of_ne Y0 (Ne.symm hY))
          linarith
        have hZ : det3 (v 5) (v 0) (v l) = 0 := by rw [eZ, hY, mul_zero]
        have hz5 : p6sZ v 5 := by
          show det3 (v 5) (v (5 + 1)) (v (5 + 2)) = 0
          rw [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7]; exact hY
        rcases (show l = 3 ∨ l = 4 by omega) with rfl | rfl
        · -- `det(v 5, v 1, v 3) = 0`
          obtain ⟨α, β, hα, hβ, h0'⟩ := hcone (s := 5) hz5
          rw [show 5 + 1 = 6 from rfl, show 5 + 2 = 7 from rfl, v6, v7] at h0'
          apply no135
          have e : det3 (v 5) (v 0) (v 3) = β * det3 (v 1) (v 3) (v 5) := by
            rw [h0']; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [e] at hZ
          rcases mul_eq_zero.mp hZ with h | h
          · exact absurd h hβ.ne'
          · exact h
        · -- `v 5` straight too
          have hz4 : p6sZ v 4 := by
            show det3 (v 4) (v (4 + 1)) (v (4 + 2)) = 0
            rw [show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, v6, ← det3_cyc]; exact hZ
          exact (hsep 4 hz4).1 hz5
    · -- `a < 0`: `v 1` is straight
      push Not at ha
      have X0 : 0 ≤ det3 (v 0) (v 1) (v 2) := hdet 0 2 le_rfl (by norm_num)
      have Z0 : 0 ≤ det3 (v 1) (v 2) (v l) := by
        have h := hdet 1 (l - 1) (by omega) (by omega)
        rwa [show 1 + 1 = 2 from rfl, show 1 + (l - 1) = l by omega] at h
      have eZ : det3 (v 1) (v 2) (v l) = a * det3 (v 0) (v 1) (v 2) := by
        rw [hab]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hX : det3 (v 0) (v 1) (v 2) = 0 := by
        by_contra hX
        have := mul_neg_of_neg_of_pos ha (lt_of_le_of_ne X0 (Ne.symm hX))
        linarith
      have hZ : det3 (v 1) (v 2) (v l) = 0 := by rw [eZ, hX, mul_zero]
      have hz0 : p6sZ v 0 := hX
      rcases (show l = 3 ∨ l = 4 by omega) with rfl | rfl
      · exact (hsep 0 hz0).1 hZ
      · obtain ⟨α, β, hα, hβ, h1⟩ := hcone (s := 0) hz0
        have h1' : v 1 = α • v 0 + β • v 2 := h1
        apply no024
        have e : det3 (v 1) (v 2) (v 4) = α * det3 (v 0) (v 2) (v 4) := by
          rw [h1']; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [e] at hZ
        rcases mul_eq_zero.mp hZ with h | h
        · exact absurd h hα.ne'
        · exact h
  exact ⟨key 3 le_rfl (by norm_num), key 4 (by norm_num) le_rfl⟩

/-- **All determinants `det(v n, v (n+1), v (n+l))`, `l = 3, 4`, are positive** (separated straight vertices). -/
theorem p6s_pos_sep {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hsep : ∀ s, p6sZ v s → ¬ p6sZ v (s + 1) ∧ ¬ p6sZ v (s + 2)) (n : ℕ) :
    0 < det3 (v n) (v (n + 1)) (v (n + 3)) ∧ 0 < det3 (v n) (v (n + 1)) (v (n + 4)) := by
  have hsep' : ∀ s, p6sZ (fun m => v (m + n)) s → ¬ p6sZ (fun m => v (m + n)) (s + 1) ∧
      ¬ p6sZ (fun m => v (m + n)) (s + 2) := by
    intro s hs
    rw [p6sZ_shift] at hs
    rw [p6sZ_shift, p6sZ_shift, show s + 1 + n = s + n + 1 by ring, show s + 2 + n = s + n + 2 by ring]
    exact hsep _ hs
  have h := p6s_pos_sep0 (p6s_shift hv n) hsep'
  simp only [zero_add] at h
  rw [show 1 + n = n + 1 by ring, show 3 + n = n + 3 by ring, show 4 + n = n + 4 by ring] at h
  exact h

/-- **The angle at a neighbour of a straight vertex of norm `2` is obtuse.** -/
theorem p6s_obtuse {B C S : R3} (nB : 2 ≤ ‖B‖ ∧ ‖B‖ ≤ 2 * h0) (nC : 2 ≤ ‖C‖ ∧ ‖C‖ ≤ 2 * h0) (hS : ‖S‖ = 2)
    (eBC : dist B C = 2) (eBS : dist B S ≤ 2 * h0) (dSC : 3.01 ≤ dist S C) :
    ‖B‖ ^ 2 * ⟪C, S⟫ < ⟪B, C⟫ * ⟪B, S⟫ := by
  have hh : h0 = 1.26 := rfl
  have bB := norm_sq_box nB.1 nB.2
  have bC := norm_sq_box nC.1 nC.2
  have dBC : dist B C ^ 2 = ‖B‖ ^ 2 - 2 * ⟪B, C⟫ + ‖C‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dBS : dist B S ^ 2 = ‖B‖ ^ 2 - 2 * ⟪B, S⟫ + ‖S‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have dSC' : dist S C ^ 2 = ‖S‖ ^ 2 - 2 * ⟪S, C⟫ + ‖C‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  rw [hS] at dBS dSC'
  rw [eBC] at dBC
  have sBS : dist B S ^ 2 ≤ 6.3504 := by
    rw [hh] at eBS; nlinarith [dist_nonneg (x := B) (y := S)]
  have sSC : 9.0601 ≤ dist S C ^ 2 := by nlinarith [dist_nonneg (x := S) (y := C)]
  have cSC : ⟪C, S⟫ = ⟪S, C⟫ := real_inner_comm S C
  -- `⟨B, C⟩ ≥ 2`, `⟨B, S⟩ ≥ (|B|² - 2.3504)/2`, `⟨C, S⟩ ≤ (|C|² - 5.0601)/2`
  have hBC : ⟪B, C⟫ = (‖B‖ ^ 2 + ‖C‖ ^ 2 - 4) / 2 := by linarith
  have hBS : (‖B‖ ^ 2 - 2.3504) / 2 ≤ ⟪B, S⟫ := by linarith
  have hCS : ⟪C, S⟫ ≤ (‖C‖ ^ 2 - 5.0601) / 2 := by linarith
  have hBC0 : 0 ≤ ⟪B, C⟫ := by rw [hBC]; linarith
  have t1 := mul_le_mul_of_nonneg_left hBS hBC0
  have t2 := mul_le_mul_of_nonneg_left hCS (show 0 ≤ ‖B‖ ^ 2 by positivity)
  -- `(b + c - 4)(b - 2.3504) - 2b(c - 5.0601) ≥ 0.15`
  have q1 := mul_nonneg (sub_nonneg.2 bB.1) (sub_nonneg.2 bB.1)
  have q2 := mul_nonneg (sub_nonneg.2 bC.2) (show (0 : ℝ) ≤ ‖B‖ ^ 2 + 2.3504 by positivity)
  rw [hBC] at t1
  nlinarith

end Kepler

#print axioms Kepler.p6s_pos_sep
#print axioms Kepler.p6s_obtuse
