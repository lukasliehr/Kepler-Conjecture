import Kepler.Analytic.Local.P6StrS

/-!
# Straight vertices of hexagons (Section 7): the deformation steps of Case II

* `p6s_rot_step`: turning a straight vertex `S = α A + β B` towards `B` by a small angle (`p6s_rot_curve`): `|S|` is
  fixed, the edge to `A` increases (and stays `< 2h₀`), the edge to `B` decreases (and stays `> 2`), the vertex stays
  in the open cone of `A`, `B`, and three given diagonals stay `> 3.01`;
* `p6s_Snorm2`: if the straight vertex `v 1` has `|v 1| = 2`, `|v 0 - v 1| > 2` and `|v 5 - v 0| = 2`, the lateral
  motion of `v 0` about `ℝ v 5` (`p6s_move1` for the shifted configuration; the angle condition at `v 1` holds by
  `p6s_obtuse`) decreases `τ`;
* `p6s_Nedge`: the edge between two non-straight vertices of a minimizer with separated straight vertices and
  diagonals `> 3.01` has length `2` (`p6s_move1`).
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

theorem p6s_pos_of_mul {a x : ℝ} (ha : 0 < a) (h : 0 < a * x) : 0 < x := by
  by_contra hx
  push Not at hx
  nlinarith

/-- Two vertices at distance `≤ 2h₀` have positive inner product. -/
theorem p6s_inner_pos {a b : R3} (na : 2 ≤ ‖a‖) (nb : 2 ≤ ‖b‖) (hab : dist a b ≤ 2 * h0) : 0 < ⟪a, b⟫ := by
  have hh : h0 = 1.26 := rfl
  have d2 : dist a b ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := by rw [dist_eq_norm, norm_sub_sq_real]
  have h1 : dist a b ^ 2 ≤ 6.3504 := by
    have := dist_nonneg (x := a) (y := b)
    rw [hh] at hab
    nlinarith
  have ha2 : 4 ≤ ‖a‖ ^ 2 := by nlinarith
  have hb2 : 4 ≤ ‖b‖ ^ 2 := by nlinarith
  linarith

/-- The vertices of `prep 6 v y`. -/
theorem p6s_prep_vals (v : ℕ → R3) (y : R3) : prep 6 v y 0 = v 0 ∧ prep 6 v y 1 = y ∧ prep 6 v y 2 = v 2 ∧
    prep 6 v y 3 = v 3 ∧ prep 6 v y 4 = v 4 ∧ prep 6 v y 5 = v 5 :=
  ⟨prep_ne (by norm_num), prep_one (by norm_num) v y, prep_ne (by norm_num), prep_ne (by norm_num),
    prep_ne (by norm_num), prep_ne (by norm_num)⟩

/-- **A rotation step** of the straight vertex `S = α A + β B` towards `B`. -/
theorem p6s_rot_step {A B S P Q R : R3} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hS : S = α • A + β • B)
    (iSB : Indep2 S B) (hSA : 0 ≤ ⟪S, A⟫) (hAS : dist A S < 2 * h0) (hSB : 2 < dist S B)
    (gP : 3.01 < dist S P) (gQ : 3.01 < dist S Q) (gR : 3.01 < dist R S) :
    ∃ y : R3, (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ y = a • A + b • B) ∧ ‖y‖ = ‖S‖ ∧ dist A S < dist A y ∧
      dist A y < 2 * h0 ∧ 2 < dist y B ∧ dist y B < dist S B ∧ 3.01 < dist y P ∧ 3.01 < dist y Q ∧
      3.01 < dist R y := by
  obtain ⟨y, cy, y0, ny, hA, hev⟩ := p6s_rot_curve hα hβ hS iSB hSA
  have ev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist A (y t) < 2 * h0 :=
    q4_evF' nhdsWithin_le_nhds (continuous_const.dist cy) (by simpa [y0] using hAS)
  have ev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 < dist (y t) B :=
    q4_ev (cy.dist continuous_const) (by simpa [y0] using hSB)
  have ev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 3.01 < dist (y t) P :=
    q4_ev (cy.dist continuous_const) (by simpa [y0] using gP)
  have ev4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 3.01 < dist (y t) Q :=
    q4_ev (cy.dist continuous_const) (by simpa [y0] using gQ)
  have ev5 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 3.01 < dist R (y t) :=
    q4_ev (continuous_const.dist cy) (by simpa [y0] using gR)
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ y t = a • A + b • B) ∧ ‖y t‖ = ‖S‖ ∧
      dist A S < dist A (y t) ∧ dist A (y t) < 2 * h0 ∧ 2 < dist (y t) B ∧ dist (y t) B < dist S B ∧
      3.01 < dist (y t) P ∧ 3.01 < dist (y t) Q ∧ 3.01 < dist R (y t) := by
    filter_upwards [hev, ev1, ev2, ev3, ev4, ev5, self_mem_nhdsWithin] with t k0 k1 k2 k3 k4 k5 ht
    refine ⟨k0.2, ny t, p6s_dist_lt (ny t).symm (hA t ht), k1, k2, ?_, k3, k4, k5⟩
    rw [dist_comm (y t) B, dist_comm S B]
    exact p6s_dist_lt (ny t) k0.1
  obtain ⟨t, ht⟩ := hall.exists
  exact ⟨y t, ht⟩

set_option maxHeartbeats 1000000 in
/-- **Case `|v 1| = 2`, `|v 0 - v 1| > 2`** (straight `v 1`, `|v 5 - v 0| = 2`): the lateral motion of `v 0` about
`ℝ v 5` decreases `τ`. -/
theorem p6s_Snorm2 (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hn1 : ‖v 1‖ = 2) (e0 : 2 < dist (v 0) (v 1)) (e5 : dist (v 5) (v 0) = 2)
    (c0 : 0 < det3 (v 5) (v 0) (v 1))
    (q1 : 0 < det3 (v 0) (v 1) (v 3)) (q2 : 0 < det3 (v 0) (v 1) (v 4)) (q3 : 0 < det3 (v 5) (v 0) (v 2))
    (q4 : 0 < det3 (v 5) (v 0) (v 3)) (q5 : 0 < det3 (v 3) (v 4) (v 0)) (q6 : 0 < det3 (v 2) (v 3) (v 0))
    (g2 : 3.01 < dist (v 0) (v 2)) (g3 : 3.01 < dist (v 0) (v 3)) (g4 : 3.01 < dist (v 4) (v 0)) :
    ∃ w ∈ PG 6 loP hiP6 3.01, tauD w 6 < tauD v 6 := by
  have hp := hv.1
  have hn := hv.2.1
  have v6 : v (1 + 5) = v 0 := by simpa using hp 0
  have v7 : v (2 + 5) = v 1 := by simpa using hp 1
  have v8 : v (3 + 5) = v 2 := by simpa using hp 2
  have v9 : v (4 + 5) = v 3 := by simpa using hp 3
  have v10 : v (5 + 5) = v 4 := by simpa using hp 4
  have hob : ‖v 0‖ ^ 2 * ⟪v 5, v 1⟫ < ⟪v 0, v 5⟫ * ⟪v 0, v 1⟫ :=
    p6s_obtuse (hn 0) (hn 5) hn1 (by rw [dist_comm]; exact e5) (p6s_edge hv 0).2
      (hv.2.2.2.1 1 4 (by norm_num) (by norm_num))
  obtain ⟨w, hw, hlt⟩ := p6s_move1 (v := fun n => v (n + 5)) h087 (p6s_shift hv 5)
    (show 0 < det3 (v (0 + 5)) (v (1 + 5)) (v (2 + 5)) by rw [v6, v7]; exact c0)
    (show 0 < det3 (v (1 + 5)) (v (2 + 5)) (v (4 + 5)) by rw [v6, v7, v9]; exact q1)
    (show 0 < det3 (v (1 + 5)) (v (2 + 5)) (v (5 + 5)) by rw [v6, v7, v10]; exact q2)
    (show 0 < det3 (v (0 + 5)) (v (1 + 5)) (v (3 + 5)) by rw [v6, v8]; exact q3)
    (show 0 < det3 (v (0 + 5)) (v (1 + 5)) (v (4 + 5)) by rw [v6, v9]; exact q4)
    (show 0 < det3 (v (4 + 5)) (v (5 + 5)) (v (1 + 5)) by rw [v6, v9, v10]; exact q5)
    (show 0 < det3 (v (3 + 5)) (v (4 + 5)) (v (1 + 5)) by rw [v6, v8, v9]; exact q6)
    (Or.inr (show ‖v (1 + 5)‖ ^ 2 * ⟪v (0 + 5), v (2 + 5)⟫ < ⟪v (1 + 5), v (0 + 5)⟫ * ⟪v (1 + 5), v (2 + 5)⟫ by
      rw [v6, v7]; exact hob))
    (show 3.01 < dist (v (1 + 5)) (v (3 + 5)) by rw [v6, v8]; exact g2)
    (show 3.01 < dist (v (1 + 5)) (v (4 + 5)) by rw [v6, v9]; exact g3)
    (show 3.01 < dist (v (5 + 5)) (v (1 + 5)) by rw [v6, v10]; exact g4)
    (show 2 < dist (v (1 + 5)) (v (2 + 5)) by rw [v6, v7]; exact e0)
  exact ⟨w, hw, lt_of_lt_of_eq hlt (ps_tauD_shift hp 5)⟩

set_option maxHeartbeats 1000000 in
/-- **The edge between two non-straight vertices** `v 1`, `v 2` of a minimizer (separated straight vertices,
diagonals `> 3.01`) has length `2`. -/
theorem p6s_Nedge (h087 : Ineq.Entry0087) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01)
    (hmin : ∀ w ∈ PG 6 loP hiP6 3.01, tauD v 6 ≤ tauD w 6)
    (hdg : ∀ n l, 2 ≤ l → l + 2 ≤ 6 → 3.01 < dist (v n) (v (n + l)))
    (hsep : ∀ s, p6sZ v s → ¬ p6sZ v (s + 1) ∧ ¬ p6sZ v (s + 2)) (z0 : ¬ p6sZ v 0) (z1 : ¬ p6sZ v 1) :
    dist (v 1) (v 2) = 2 := by
  have hp := hv.1
  have hdet := hv.2.2.2.2
  have v7 : v 7 = v 1 := by simpa using hp 1
  have hE : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 2 * h0 := p6s_edge hv 1
  by_contra hne
  have h12 : 2 < dist (v 1) (v 2) := lt_of_le_of_ne hE.1 (Ne.symm hne)
  have c0 : 0 < det3 (v 0) (v 1) (v 2) := lt_of_le_of_ne (hdet 0 2 le_rfl (by norm_num)) (Ne.symm z0)
  have c1 : 0 < det3 (v 1) (v 2) (v 3) := lt_of_le_of_ne (hdet 1 2 le_rfl (by norm_num)) (Ne.symm z1)
  have s0 := p6s_pos_sep hv hsep 0
  have s1 := p6s_pos_sep hv hsep 1
  have s3 := p6s_pos_sep hv hsep 3
  have s4 := p6s_pos_sep hv hsep 4
  have g51 : 3.01 < dist (v 5) (v 1) := by
    have := hdg 5 2 le_rfl (by norm_num)
    rwa [show 5 + 2 = 7 from rfl, v7] at this
  obtain ⟨w, hw, hlt⟩ := p6s_move1 h087 hv c0 s1.1 s1.2 s0.1 s0.2
    (by have := s4.1; rwa [show 4 + 1 = 5 from rfl, show 4 + 3 = 7 from rfl, v7] at this)
    (by have := s3.2; rwa [show 3 + 1 = 4 from rfl, show 3 + 4 = 7 from rfl, v7] at this)
    (Or.inl c1) (hdg 1 2 le_rfl (by norm_num)) (hdg 1 3 (by norm_num) (by norm_num)) g51 h12
  exact absurd (hmin w hw) (not_le.mpr hlt)

end Kepler

#print axioms Kepler.p6s_rot_step
#print axioms Kepler.p6s_Snorm2
#print axioms Kepler.p6s_Nedge
