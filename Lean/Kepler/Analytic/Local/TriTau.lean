import Kepler.Analytic.Tame.Corner

/-!
# `τ` of a convex triangle

For a strictly convex polygon `x` (`ConvPoly x k`) the interior angle at `x (j+1)` is the dihedral angle
`dihatn_x` of the simplex `{0, x (j+1), x (j+2), x j}` (`ConvPoly.corner_eq_dihatn`), and for a triangle
`τ(x) = τ_tri` of the simplex of any of its corners (`ConvPoly.tri_tau_eq`), as for the faces of a plane graph
(`tri_tau_eq` in `Tame/Corner.lean`).
-/

namespace Kepler

open Set Classical GGraph
open scoped Real RealInnerProductSpace

/-- The function `τ_tri` of the list at the squared edge lengths of a simplex. -/
noncomputable def tauTri (y : SX) : ℝ :=
  Ineq.rhazimatn_x y.x1 y.x2 y.x3 y.x4 y.x5 y.x6 + Ineq.rhazim2atn_x y.x1 y.x2 y.x3 y.x4 y.x5 y.x6 +
    Ineq.rhazim3atn_x y.x1 y.x2 y.x3 y.x4 y.x5 y.x6 - (π + Ineq.const1 * π)

/-- The dihedral angle `dihatn_x` of the list at the squared edge lengths of a simplex. -/
noncomputable def dihSX (y : SX) : ℝ := Ineq.dihatn_x y.x1 y.x2 y.x3 y.x4 y.x5 y.x6

namespace ConvPoly

variable {x : ℕ → R3} {k : ℕ}

/-- The interior angle at `x (j+1)` is `dihatn_x` of its simplex. -/
theorem corner_eq_dihatn (hw : ConvPoly x k) (j : ℕ) :
    azim (x (j + 1)) (x (j + 2)) (x j) = dihSX (sx (x (j + 1)) (x (j + 2)) (x j)) := by
  have hD := hw.corner_det j
  rw [azim_eq_dihV (hw.indep_succ (j + 1)) hD]
  apply dihV_eq_dihatn
  rw [delta_eq]
  exact mul_pos four_pos (pow_pos hD 2)

/-- **`τ` of a convex triangle is `τ_tri` of the simplex of any of its corners.** -/
theorem tri_tau_eq (hw : ConvPoly x 3) (j : ℕ) : tauP x 3 = tauTri (sx (x (j + 1)) (x (j + 2)) (x j)) := by
  have hp : ∀ n, x (n + 3) = x n := fun n => hw.per n
  set r : ℕ → ℝ := fun i => rho ‖x (i + 1)‖ * azim (x (i + 1)) (x (i + 2)) (x i) with hr
  have hr3 : ∀ n, r (n + 3) = r n := by
    intro n
    simp only [hr]
    rw [show n + 3 + 1 = (n + 1) + 3 by ring, show n + 3 + 2 = (n + 2) + 3 by ring, hp, hp, hp]
  have hm : ∀ n, r n = r (n % 3) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.lt_or_ge n 3 with h | h
      · rw [Nat.mod_eq_of_lt h]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        rw [hr3, ih m (by omega), Nat.add_mod_right]
  have hsum : tauP x 3 = r j + r (j + 1) + r (j + 2) - (π + Ineq.sol0) := by
    unfold tauP
    have e : ∑ i ∈ Finset.range 3, rho ‖x (i + 1)‖ * azim (x (i + 1)) (x (i + 2)) (x i) = r 0 + r 1 + r 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hr]
    rw [e, hm j, hm (j + 1), hm (j + 2)]
    have : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases h : j % 3
    · rw [show (j + 1) % 3 = 1 by omega, show (j + 2) % 3 = 2 by omega]; push_cast; ring
    · rw [show (j + 1) % 3 = 2 by omega, show (j + 2) % 3 = 0 by omega]; push_cast; ring
    · rw [show (j + 1) % 3 = 0 by omega, show (j + 2) % 3 = 1 by omega]; push_cast; ring
  rw [hsum, tauTri, const1_mul_pi]
  have t1 : Ineq.rhazimatn_x (sx (x (j + 1)) (x (j + 2)) (x j)).x1 (sx (x (j + 1)) (x (j + 2)) (x j)).x2
      (sx (x (j + 1)) (x (j + 2)) (x j)).x3 (sx (x (j + 1)) (x (j + 2)) (x j)).x4
      (sx (x (j + 1)) (x (j + 2)) (x j)).x5 (sx (x (j + 1)) (x (j + 2)) (x j)).x6 = r j := by
    simp only [hr]
    unfold Ineq.rhazimatn_x
    rw [hw.corner_eq_dihatn j, dihSX]
    simp only [sx]
    rw [sqrt_norm_sq, rho_fun_eq]
  have t2 : Ineq.rhazim2atn_x (sx (x (j + 1)) (x (j + 2)) (x j)).x1 (sx (x (j + 1)) (x (j + 2)) (x j)).x2
      (sx (x (j + 1)) (x (j + 2)) (x j)).x3 (sx (x (j + 1)) (x (j + 2)) (x j)).x4
      (sx (x (j + 1)) (x (j + 2)) (x j)).x5 (sx (x (j + 1)) (x (j + 2)) (x j)).x6 = r (j + 1) := by
    simp only [hr]
    unfold Ineq.rhazim2atn_x
    have e := hw.corner_eq_dihatn (j + 1)
    rw [show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring, hp j, sx_cyc, dihSX] at e
    rw [show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring, hp j, e]
    simp only [sx]
    rw [sqrt_norm_sq, rho_fun_eq]
  have t3 : Ineq.rhazim3atn_x (sx (x (j + 1)) (x (j + 2)) (x j)).x1 (sx (x (j + 1)) (x (j + 2)) (x j)).x2
      (sx (x (j + 1)) (x (j + 2)) (x j)).x3 (sx (x (j + 1)) (x (j + 2)) (x j)).x4
      (sx (x (j + 1)) (x (j + 2)) (x j)).x5 (sx (x (j + 1)) (x (j + 2)) (x j)).x6 = r (j + 2) := by
    simp only [hr]
    unfold Ineq.rhazim3atn_x
    have e := hw.corner_eq_dihatn (j + 2)
    rw [show j + 2 + 1 = j + 3 by ring, show j + 2 + 2 = (j + 1) + 3 by ring, hp j, hp (j + 1), sx_cyc,
      sx_cyc, dihSX] at e
    rw [show j + 2 + 1 = j + 3 by ring, show j + 2 + 2 = (j + 1) + 3 by ring, hp j, hp (j + 1), e]
    simp only [sx]
    rw [sqrt_norm_sq, rho_fun_eq]
  rw [t1, t2, t3]

end ConvPoly

end Kepler

#print axioms Kepler.ConvPoly.tri_tau_eq
