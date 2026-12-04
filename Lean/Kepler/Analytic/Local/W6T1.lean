import Kepler.Analytic.Local.W6T1A

/-!
# Lemma `6T1` for weakly convex hexagons (Section 7)

**`p6T1w_one`**: `τ ≥ 0.712` for a weakly convex hexagon with all edges `2` (`P6T1w`, `Local/W6T1Stmt.lean`), from the
entries of `6T1`, its slicing (`hs`: `τ = τ(T₁) + τ(T₃) + τ(T₅) + τ(C)` with the dihedral angles, `w6G`) and
`det(v 0, v 2, v 4) > 0` (`hdC`).
The proof is that of `p6T1` (`Local/Hex6T1.lean`): the outer simplices are in regimes, flat or not (`w6_outer`);
each has `τ ≥ -σ₀`, so `σ(C) < 0.712 + 4σ₀ < π` and `𝒜(C) > 0` by Eriksson's formula (`h6_eulerA_pos`); the
`35` entries `7550003505 a b c` (`h6_sym`) give `τ > 0.712`.
-/

namespace Kepler

open Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

/-- `solA` of a nondegenerate simplex is the sum of its dihedral angles minus `π`. -/
theorem w6_solA {a b c : R3} (hd : det3 a b c ≠ 0) :
    Cells.solA (sx a b c).x1 (sx a b c).x2 (sx a b c).x3 (sx a b c).x4 (sx a b c).x5 (sx a b c).x6 =
      dihV a b c + dihV b c a + dihV c a b - π := by
  have h1 : 0 < (sx a b c).delta := by rw [delta_eq]; positivity
  have h2 : 0 < (sx b c a).delta := by rw [delta_eq, det3_cyc]; positivity
  have h3 : 0 < (sx c a b).delta := by rw [delta_eq, det3_cyc, det3_cyc]; positivity
  rw [dihV_eq_dihatn a b c h1, dihV_eq_dihatn b c a h2, dihV_eq_dihatn c a b h3]
  simp only [Cells.solA, Ineq.dih2atn_x, Ineq.dih3atn_x, sx, norm_sub_rev a b, norm_sub_rev a c,
    norm_sub_rev b c]

theorem w6_sep {p q : R3} (hp : 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * h0) (hq : 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 * h0) (hd : 3.01 ≤ dist p q) :
    0 < ‖q - p‖ ^ 2 - (√(‖p‖ ^ 2) - √(‖q‖ ^ 2)) ^ 2 := by
  have hh : h0 = 1.26 := rfl
  rw [sqrt_norm_sq, sqrt_norm_sq]
  have e : ‖q - p‖ = dist p q := by rw [dist_comm, dist_eq_norm]
  rw [e]
  have hp2 := hp.2
  have hq2 := hq.2
  rw [hh] at hp2 hq2
  have h1 : (‖p‖ - ‖q‖) ^ 2 ≤ 0.2704 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 0.52 - (‖p‖ - ‖q‖) by linarith [hq.1])
      (show (0 : ℝ) ≤ 0.52 + (‖p‖ - ‖q‖) by linarith [hp.1])]
  have h2 : 9.0601 ≤ dist p q ^ 2 := by nlinarith
  linarith

/-- **Lemma `6T1` for one weakly convex hexagon**, given its slicing and `det(v 0, v 2, v 4) > 0`. -/
theorem p6T1w_one (h125 : Ineq.Entry0125) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185) (h820 : Ineq.Entry0820)
    (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) (h224 : Ineq.Entry0224) (h135 : Ineq.Entry0135)
    (H : H6Ents) {v : ℕ → R3} (hv : v ∈ PG 6 loP hiP6 3.01) (he : ∀ i, dist (v i) (v (i + 1)) = 2)
    (hs : tauD v 6 = w6G (v 1) (v 0) (v 2) + w6G (v 3) (v 2) (v 4) + w6G (v 5) (v 4) (v 0) + w6G (v 0) (v 2) (v 4))
    (hdC : 0 < det3 (v 0) (v 2) (v 4)) : 0.712 ≤ tauD v 6 := by
  by_contra hτ
  push Not at hτ
  have v6 : v 6 = v 0 := hv.1 0
  -- (c) the three outer simplices
  obtain ⟨⟨r1, h1, c1, t1⟩, g1⟩ := w6_outer h030 h185 h820 h821 h822 h224 h135 h125 hv he 0
  obtain ⟨⟨r3, h3, c3, t3⟩, g3⟩ := w6_outer h030 h185 h820 h821 h822 h224 h135 h125 hv he 2
  obtain ⟨⟨r5, h5, c5, t5⟩, g5⟩ := w6_outer h030 h185 h820 h821 h822 h224 h135 h125 hv he 4
  have c1' : h6RegC r1 (‖v 0‖ ^ 2) (‖v 2‖ ^ 2) (‖v 2 - v 0‖ ^ 2) := c1
  have t1' : h6RegB r1 (‖v 0‖ ^ 2) (‖v 2‖ ^ 2) (‖v 2 - v 0‖ ^ 2) ≤ w6G (v 1) (v 0) (v 2) := t1
  have c3' : h6RegC r3 (‖v 2‖ ^ 2) (‖v 4‖ ^ 2) (‖v 4 - v 2‖ ^ 2) := c3
  have t3' : h6RegB r3 (‖v 2‖ ^ 2) (‖v 4‖ ^ 2) (‖v 4 - v 2‖ ^ 2) ≤ w6G (v 3) (v 2) (v 4) := t3
  have c5' : h6RegC r5 (‖v 4‖ ^ 2) (‖v 6‖ ^ 2) (‖v 6 - v 4‖ ^ 2) := c5
  have t5' : h6RegB r5 (‖v 4‖ ^ 2) (‖v 6‖ ^ 2) (‖v 6 - v 4‖ ^ 2) ≤ w6G (v 5) (v 4) (v 6) := t5
  have g1' : -Ineq.sol0 ≤ w6G (v 1) (v 0) (v 2) := g1
  have g3' : -Ineq.sol0 ≤ w6G (v 3) (v 2) (v 4) := g3
  have g5' : -Ineq.sol0 ≤ w6G (v 5) (v 4) (v 6) := g5
  rw [v6] at t5' g5'
  rw [v6, norm_sub_rev (v 0) (v 4), h6RegC_comm] at c5'
  have e5 : h6RegB r5 (‖v 4‖ ^ 2) (‖v 6‖ ^ 2) (‖v 6 - v 4‖ ^ 2) =
      h6RegB r5 (‖v 0‖ ^ 2) (‖v 4‖ ^ 2) (‖v 4 - v 0‖ ^ 2) := by
    rw [v6, norm_sub_rev (v 0) (v 4), h6RegB_comm r5 (‖v 4‖ ^ 2)]
  rw [v6] at e5
  -- (b) `𝒜(C) > 0`
  have eC : tauTri (sx (v 0) (v 2) (v 4)) = w6G (v 0) (v 2) (v 4) := w6G_eq hdC.ne'
  have n0 := hv.2.1 0
  have n2 := hv.2.1 2
  have n4 := hv.2.1 4
  have hsol := w6_solA hdC.ne'
  have hsolid := solid_triCone (v 0) (v 2) (v 4) hdC.ne'
  have hs0 : 0 ≤ solid (triCone (v 0) (v 2) (v 4)) := by
    unfold solid; exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have q0 := mul_nonneg (sub_nonneg.2 (h6_rho_ge n0.1)) (angle_nonneg (perpTo (v 0) (v 2)) (perpTo (v 0) (v 4)))
  have q2 := mul_nonneg (sub_nonneg.2 (h6_rho_ge n2.1)) (angle_nonneg (perpTo (v 2) (v 4)) (perpTo (v 2) (v 0)))
  have q4 := mul_nonneg (sub_nonneg.2 (h6_rho_ge n4.1)) (angle_nonneg (perpTo (v 4) (v 0)) (perpTo (v 4) (v 2)))
  have hwC : w6G (v 0) (v 2) (v 4) = rho ‖v 0‖ * dihV (v 0) (v 2) (v 4) + rho ‖v 2‖ * dihV (v 2) (v 4) (v 0) +
      rho ‖v 4‖ * dihV (v 4) (v 0) (v 2) - (π + Ineq.sol0) := rfl
  have hsb := sol0_bounds
  have hpi := Real.pi_gt_d2
  have hA : 0 ≤ Ineq.eulerA_x (‖v 0‖ ^ 2) (‖v 2‖ ^ 2) (‖v 4‖ ^ 2) (‖v 4 - v 2‖ ^ 2) (‖v 4 - v 0‖ ^ 2)
      (‖v 2 - v 0‖ ^ 2) := by
    have d02 : 3.01 ≤ dist (v 0) (v 2) := (w6_data hv 0).2.1
    have d24 : 3.01 ≤ dist (v 2) (v 4) := (w6_data hv 2).2.1
    have d04 : 3.01 ≤ dist (v 0) (v 4) := by
      have h := (w6_data hv 4).2.1
      rw [show 4 + 2 = 6 by rfl, v6, dist_comm] at h
      exact h
    have l1 := w6_sep n0 n2 d02
    have l2 := w6_sep n0 n4 d04
    have l3 := w6_sep n2 n4 d24
    have hΔ : 0 < (sx (v 0) (v 2) (v 4)).delta := by rw [delta_eq]; exact mul_pos (by norm_num) (pow_pos hdC 2)
    have p0 : 0 < ‖v 0‖ ^ 2 := pow_pos (lt_of_lt_of_le two_pos n0.1) 2
    have p2 : 0 < ‖v 2‖ ^ 2 := pow_pos (lt_of_lt_of_le two_pos n2.1) 2
    have p4 : 0 < ‖v 4‖ ^ 2 := pow_pos (lt_of_lt_of_le two_pos n4.1) 2
    have hs0' : 0 ≤ Cells.solA (sx (v 0) (v 2) (v 4)).x1 (sx (v 0) (v 2) (v 4)).x2 (sx (v 0) (v 2) (v 4)).x3
        (sx (v 0) (v 2) (v 4)).x4 (sx (v 0) (v 2) (v 4)).x5 (sx (v 0) (v 2) (v 4)).x6 := by
      rw [hsol, ← hsolid]; exact hs0
    have hsπ : Cells.solA (sx (v 0) (v 2) (v 4)).x1 (sx (v 0) (v 2) (v 4)).x2 (sx (v 0) (v 2) (v 4)).x3
        (sx (v 0) (v 2) (v 4)).x4 (sx (v 0) (v 2) (v 4)).x5 (sx (v 0) (v 2) (v 4)).x6 < π := by
      rw [hsol]
      unfold dihV at q0 q2 q4 hwC ⊢
      linarith
    exact (h6_eulerA_pos p0 p2 p4 hΔ (mul_pos (mul_pos l1 l2) l3) hs0' hsπ).le
  -- the box of `C`
  have hdg : ∀ {p q : R3}, 3.01 ≤ dist p q → dist p q < 3.915 →
      3.01 * 3.01 ≤ ‖q - p‖ ^ 2 ∧ ‖q - p‖ ^ 2 ≤ 3.915 * 3.915 := by
    intro p q h1 h2
    rw [← dist_eq_norm, dist_comm]
    constructor <;> nlinarith
  have d02 := hdg (w6_data hv 0).2.1 (w6_short h125 hv he 0)
  have d24 := hdg (w6_data hv 2).2.1 (w6_short h125 hv he 2)
  have d04 : 3.01 * 3.01 ≤ ‖v 4 - v 0‖ ^ 2 ∧ ‖v 4 - v 0‖ ^ 2 ≤ 3.915 * 3.915 := by
    have h := hdg (w6_data hv 4).2.1 (w6_short h125 hv he 4)
    rw [show 4 + 2 = 6 by rfl, v6, norm_sub_rev] at h
    exact h
  -- (d) the entries `7550003505 a b c`
  have hS := h6_sym H (norm_sq_box n0.1 n0.2) (norm_sq_box n2.1 n2.2) (norm_sq_box n4.1 n4.2) d24 d04 d02 hA h3 h1
    h5 c3' c1' c5'
  have eC' : tauTri (sx (v 0) (v 2) (v 4)) = tauTri ⟨‖v 0‖ ^ 2, ‖v 2‖ ^ 2, ‖v 4‖ ^ 2, ‖v 4 - v 2‖ ^ 2,
      ‖v 4 - v 0‖ ^ 2, ‖v 2 - v 0‖ ^ 2⟩ := rfl
  linarith

end Kepler

#print axioms Kepler.w6_solA
#print axioms Kepler.p6T1w_one
