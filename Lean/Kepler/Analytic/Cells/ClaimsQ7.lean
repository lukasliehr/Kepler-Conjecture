import Kepler.Analytic.Cells.GenQ7

/-!
# (Q7) from the entries

`MKFKQWU` (336): a 4-cell with `y₂, y₃, y₅, y₆ ≥ 2h₋` has `R² > 2`; so one of these edges is `< 2h₋`, and a
symmetry of the cell fixing the spine (`v₂ ↔ v₃`, `v₀ ↔ v₁`, or both) moves it to `y₂`. Then `q7_core` (from
`ZTGIJCF4`) gives `g > a₅ + b₅ α`.
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-- **(Q7)** from `ZTGIJCF4 i₃ i₄ i₅ i₆ 1821661595`, `MKFKQWU` and `GLFVCVK4 2477216213`. -/
theorem claimQ7_of (hZ : EntriesZT) (hG : EntriesGLF) (h336 : Entry0336) : ClaimQ7 := by
  intro y1 y2 y3 y4 y5 y6 hc
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cell4_nonneg hc
  by_cases q2 : y2 < 2 * hm
  · exact q7_core hZ hG hc q2
  by_cases q3 : y3 < 2 * hm
  · have := q7_core hZ hG (cell4_swap23 hc) q3
    rwa [dih1_swap23, g4_swap23] at this
  by_cases q6 : y6 < 2 * hm
  · have := q7_core hZ hG (cell4_swapB hc) q6
    rwa [dih1_swapB, g4_swapB] at this
  by_cases q5 : y5 < 2 * hm
  · have := q7_core hZ hG (cell4_swap23 (cell4_swapB hc)) q5
    rwa [dih1_swap23, dih1_swapB, g4_swap23, g4_swapB] at this
  push Not at q2 q3 q5 q6
  have H := h336 _ _ _ _ _ _ ⟨bx_lohm hc.crit.1, bx_hihp n1 hc.crit.2⟩ ⟨bx_lohm q2, bx_hi8 n2 hc.hi2⟩
    ⟨bx_lohm q3, bx_hi8 n3 hc.hi3⟩ ⟨bx_lo4 hc.lo4, bx_hi8 n4 hc.hi4⟩ ⟨bx_lohm q5, bx_hi8 n5 hc.hi5⟩
    ⟨bx_lohm q6, bx_hi8 n6 hc.hi6⟩
  exact absurd H (fun H => rad_contra hc.rad_lt H)

end Cells

end Kepler
