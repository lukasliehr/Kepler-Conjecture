import Kepler.Analytic.Cells.OpenG3
import Kepler.Analytic.Cells.GenSupport

/-!
# The symmetries of a simplex, and the reduction of Computation `TSKAJXY` for 4-cells

`γ₄`, `Δ` and `R²` are invariant under the 24 permutations of the vertices (Section 5.7, *Symmetries*). Besides
`v₂ ↔ v₃` and `v₀ ↔ v₁` (`EntryLemmas.lean`) we use the rotation `v₁ → v₂ → v₃` about `v₀`,
`y ↦ (y₂, y₃, y₁, y₅, y₆, y₄)` (`*_rot`), and `(v₀ v₂)(v₁ v₃)`, `y ↦ (y₄, y₂, y₆, y₁, y₅, y₃)` (`*_opp`), which
moves the edge opposite to `v₀v₁` to `v₀v₁`. These generate the group, so (`tsk4_wlog`) a property invariant under
them holds if it holds when `y₁ = max yᵢ` and `y₂ = max (y₂, y₃, y₅, y₆)`.
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

theorem dihatn_swapAB (a1 a2 a3 a4 a5 a6 : ℝ) : dihatn_x a1 a5 a6 a4 a2 a3 = dihatn_x a1 a2 a3 a4 a5 a6 :=
  (dihatn_swapA a1 a6 a5 a4 a3 a2).trans (dihatn_swapB a1 a2 a3 a4 a5 a6)

theorem delta_rot (y1 y2 y3 y4 y5 y6 : ℝ) : delta y2 y3 y1 y5 y6 y4 = delta y1 y2 y3 y4 y5 y6 := by
  unfold delta
  exact odelta_perm2 _ _ _ _ _ _

theorem delta_x_opp (x1 x2 x3 x4 x5 x6 : ℝ) : delta_x x4 x2 x6 x1 x5 x3 = delta_x x1 x2 x3 x4 x5 x6 := by
  unfold delta_x
  ring

theorem delta_opp (y1 y2 y3 y4 y5 y6 : ℝ) : delta y4 y2 y6 y1 y5 y3 = delta y1 y2 y3 y4 y5 y6 := by
  unfold delta
  exact delta_x_opp _ _ _ _ _ _

theorem rho_x_rot (x1 x2 x3 x4 x5 x6 : ℝ) : rho_x x2 x3 x1 x5 x6 x4 = rho_x x1 x2 x3 x4 x5 x6 := by
  unfold rho_x
  ring

theorem rho_x_opp (x1 x2 x3 x4 x5 x6 : ℝ) : rho_x x4 x2 x6 x1 x5 x3 = rho_x x1 x2 x3 x4 x5 x6 := by
  unfold rho_x
  ring

theorem rad2_rot (y1 y2 y3 y4 y5 y6 : ℝ) : rad2 y2 y3 y1 y5 y6 y4 = rad2 y1 y2 y3 y4 y5 y6 := by
  unfold rad2 rad2_x
  rw [rho_x_rot, odelta_perm2]

theorem rad2_opp (y1 y2 y3 y4 y5 y6 : ℝ) : rad2 y4 y2 y6 y1 y5 y3 = rad2 y1 y2 y3 y4 y5 y6 := by
  unfold rad2 rad2_x
  rw [rho_x_opp, delta_x_opp]

theorem vol_x_rot (x1 x2 x3 x4 x5 x6 : ℝ) : vol_x x2 x3 x1 x5 x6 x4 = vol_x x1 x2 x3 x4 x5 x6 := by
  unfold vol_x
  rw [odelta_perm2]

theorem vol_x_opp (x1 x2 x3 x4 x5 x6 : ℝ) : vol_x x4 x2 x6 x1 x5 x3 = vol_x x1 x2 x3 x4 x5 x6 := by
  unfold vol_x
  rw [delta_x_opp]

/-- `γ₄` is invariant under the rotation `v₁ → v₂ → v₃` (the dihedral angles are permuted). -/
theorem gamma4_rot (y1 y2 y3 y4 y5 y6 : ℝ) : gamma4 y2 y3 y1 y5 y6 y4 = gamma4 y1 y2 y3 y4 y5 y6 := by
  unfold gamma4
  rw [vol_x_rot]
  simp only [dih2atn_x, dih3atn_x, dih4atn_x, dih5atn_x, dih6atn_x]
  ring

/-- `γ₄` is invariant under `(v₀ v₂)(v₁ v₃)`. -/
theorem gamma4_opp (y1 y2 y3 y4 y5 y6 : ℝ) : gamma4 y4 y2 y6 y1 y5 y3 = gamma4 y1 y2 y3 y4 y5 y6 := by
  unfold gamma4
  rw [vol_x_opp]
  simp only [dih2atn_x, dih3atn_x, dih4atn_x, dih5atn_x, dih6atn_x]
  rw [dihatn_swapAB (y2 ^ 2) (y3 ^ 2) (y1 ^ 2) (y5 ^ 2) (y6 ^ 2) (y4 ^ 2),
    dihatn_swapAB (y6 ^ 2) (y1 ^ 2) (y5 ^ 2) (y3 ^ 2) (y4 ^ 2) (y2 ^ 2),
    dihatn_swapAB (y5 ^ 2) (y3 ^ 2) (y4 ^ 2) (y2 ^ 2) (y6 ^ 2) (y1 ^ 2),
    dihatn_swapAB (y3 ^ 2) (y1 ^ 2) (y2 ^ 2) (y6 ^ 2) (y4 ^ 2) (y5 ^ 2)]
  ring

/-! ## The hypotheses of Computation `TSKAJXY` for 4-cells -/

/-- Edge lengths in `[2, √8]`, none critical, `Δ > 0`, `R² < 2`. -/
structure TskHyp (y1 y2 y3 y4 y5 y6 : ℝ) : Prop where
  l1 : 2 ≤ y1
  u1 : y1 ≤ Ineq.sqrt8
  l2 : 2 ≤ y2
  u2 : y2 ≤ Ineq.sqrt8
  l3 : 2 ≤ y3
  u3 : y3 ≤ Ineq.sqrt8
  l4 : 2 ≤ y4
  u4 : y4 ≤ Ineq.sqrt8
  l5 : 2 ≤ y5
  u5 : y5 ≤ Ineq.sqrt8
  l6 : 2 ≤ y6
  u6 : y6 ≤ Ineq.sqrt8
  n1 : ¬ CritY y1
  n2 : ¬ CritY y2
  n3 : ¬ CritY y3
  n4 : ¬ CritY y4
  n5 : ¬ CritY y5
  n6 : ¬ CritY y6
  dpos : 0 < delta y1 y2 y3 y4 y5 y6
  rlt : rad2 y1 y2 y3 y4 y5 y6 < 2

theorem TskHyp.rot {y1 y2 y3 y4 y5 y6 : ℝ} (h : TskHyp y1 y2 y3 y4 y5 y6) : TskHyp y2 y3 y1 y5 y6 y4 :=
  ⟨h.l2, h.u2, h.l3, h.u3, h.l1, h.u1, h.l5, h.u5, h.l6, h.u6, h.l4, h.u4, h.n2, h.n3, h.n1, h.n5, h.n6, h.n4,
    by rw [delta_rot]; exact h.dpos, by rw [rad2_rot]; exact h.rlt⟩

theorem TskHyp.opp {y1 y2 y3 y4 y5 y6 : ℝ} (h : TskHyp y1 y2 y3 y4 y5 y6) : TskHyp y4 y2 y6 y1 y5 y3 :=
  ⟨h.l4, h.u4, h.l2, h.u2, h.l6, h.u6, h.l1, h.u1, h.l5, h.u5, h.l3, h.u3, h.n4, h.n2, h.n6, h.n1, h.n5, h.n3,
    by rw [delta_opp]; exact h.dpos, by rw [rad2_opp]; exact h.rlt⟩

theorem TskHyp.swapA {y1 y2 y3 y4 y5 y6 : ℝ} (h : TskHyp y1 y2 y3 y4 y5 y6) : TskHyp y1 y3 y2 y4 y6 y5 :=
  ⟨h.l1, h.u1, h.l3, h.u3, h.l2, h.u2, h.l4, h.u4, h.l6, h.u6, h.l5, h.u5, h.n1, h.n3, h.n2, h.n4, h.n6, h.n5,
    by rw [delta_swap23]; exact h.dpos, by rw [rad2_swap23]; exact h.rlt⟩

theorem TskHyp.swapB {y1 y2 y3 y4 y5 y6 : ℝ} (h : TskHyp y1 y2 y3 y4 y5 y6) : TskHyp y1 y6 y5 y4 y3 y2 :=
  ⟨h.l1, h.u1, h.l6, h.u6, h.l5, h.u5, h.l4, h.u4, h.l3, h.u3, h.l2, h.u2, h.n1, h.n6, h.n5, h.n4, h.n3, h.n2,
    by rw [delta_swapB]; exact h.dpos, by rw [rad2_swapB]; exact h.rlt⟩

/-! ## The reduction -/

/-- A property of 6-tuples invariant under the generators holds if it holds when `y₁` is the largest entry and
`y₂` the largest of `y₂, y₃, y₅, y₆`. -/
theorem tsk4_wlog (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (hrot : ∀ y1 y2 y3 y4 y5 y6, P y2 y3 y1 y5 y6 y4 → P y1 y2 y3 y4 y5 y6)
    (hopp : ∀ y1 y2 y3 y4 y5 y6, P y4 y2 y6 y1 y5 y3 → P y1 y2 y3 y4 y5 y6)
    (hA : ∀ y1 y2 y3 y4 y5 y6, P y1 y3 y2 y4 y6 y5 → P y1 y2 y3 y4 y5 y6)
    (hB : ∀ y1 y2 y3 y4 y5 y6, P y1 y6 y5 y4 y3 y2 → P y1 y2 y3 y4 y5 y6)
    (hmain : ∀ y1 y2 y3 y4 y5 y6, y2 ≤ y1 → y3 ≤ y1 → y4 ≤ y1 → y5 ≤ y1 → y6 ≤ y1 →
      y3 ≤ y2 → y5 ≤ y2 → y6 ≤ y2 → P y1 y2 y3 y4 y5 y6) :
    ∀ y1 y2 y3 y4 y5 y6, P y1 y2 y3 y4 y5 y6 := by
  -- `y₁` the largest entry
  have L1 : ∀ y1 y2 y3 y4 y5 y6, y2 ≤ y1 → y3 ≤ y1 → y4 ≤ y1 → y5 ≤ y1 → y6 ≤ y1 →
      P y1 y2 y3 y4 y5 y6 := by
    intro y1 y2 y3 y4 y5 y6 h2 h3 h4 h5 h6
    have hs : ({y2, y3, y5, y6} : Finset ℝ).Nonempty := ⟨y2, by simp⟩
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ id hs
    have m2 : y2 ≤ m := hmax y2 (by simp)
    have m3 : y3 ≤ m := hmax y3 (by simp)
    have m5 : y5 ≤ m := hmax y5 (by simp)
    have m6 : y6 ≤ m := hmax y6 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hmain _ _ _ _ _ _ h2 h3 h4 h5 h6 m3 m5 m6
    · exact hA _ _ _ _ _ _ (hmain _ _ _ _ _ _ h3 h2 h4 h6 h5 m2 m6 m5)
    · exact hA _ _ _ _ _ _ (hB _ _ _ _ _ _ (hmain _ _ _ _ _ _ h5 h6 h4 h2 h3 m6 m2 m3))
    · exact hB _ _ _ _ _ _ (hmain _ _ _ _ _ _ h6 h5 h4 h3 h2 m5 m3 m2)
  intro y1 y2 y3 y4 y5 y6
  have hs : ({y1, y2, y3, y4, y5, y6} : Finset ℝ).Nonempty := ⟨y1, by simp⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ id hs
  have m1 : y1 ≤ m := hmax y1 (by simp)
  have m2 : y2 ≤ m := hmax y2 (by simp)
  have m3 : y3 ≤ m := hmax y3 (by simp)
  have m4 : y4 ≤ m := hmax y4 (by simp)
  have m5 : y5 ≤ m := hmax y5 (by simp)
  have m6 : y6 ≤ m := hmax y6 (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact L1 _ _ _ _ _ _ m2 m3 m4 m5 m6
  · exact hrot _ _ _ _ _ _ (L1 _ _ _ _ _ _ m3 m1 m5 m6 m4)
  · exact hrot _ _ _ _ _ _ (hrot _ _ _ _ _ _ (L1 _ _ _ _ _ _ m1 m2 m6 m4 m5))
  · exact hopp _ _ _ _ _ _ (L1 _ _ _ _ _ _ m2 m6 m1 m5 m3)
  · exact hrot _ _ _ _ _ _ (hopp _ _ _ _ _ _ (L1 _ _ _ _ _ _ m3 m4 m2 m6 m1))
  · exact hrot _ _ _ _ _ _ (hrot _ _ _ _ _ _ (hopp _ _ _ _ _ _ (L1 _ _ _ _ _ _ m1 m5 m3 m4 m2)))

end Cells

end Kepler
