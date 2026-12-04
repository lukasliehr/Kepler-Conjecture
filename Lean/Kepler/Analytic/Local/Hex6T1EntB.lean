import Kepler.Analytic.Local.Hex6T1EntA

/-!
# Lemma `6T1` (Section 7): the entries `7550003505 a b c` (`a ≥ 1`) and their assembly

Written by `certgen/hex6t1/gen6t1.py` (which also checks the form of the entries). For `0 ≤ a ≤ b ≤ c ≤ 4`, the
entry `7550003505 a b c` in the form `τ(C) + β_a + β_b + β_c > 0.712` (`h6_e…`): `C` has the squared edge lengths
`(x₁, …, x₆)` in the box `[4, 6.3504]³ × [3.01², 3.915²]³` and `𝒜(C) ≥ 0`, the outer simplices on the edges `234`,
`126`, `135` of `C` (base norms² `x₂, x₃`, `x₁, x₂`, `x₁, x₃` and base lengths² `x₄`, `x₆`, `x₅`) are in the
regimes `a`, `b`, `c` (`h6RegC`, `h6RegB`), and the diagonals are ordered (`x₄ ≤ x₆` if `a = b`, `x₆ ≤ x₅` if
`b = c`).

**`h6_sorted`**: all `35` cases.
-/

namespace Kepler

open Real

theorem h6_e111 (h : Ineq.Entry0161) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (_c1 : h6RegC 1 x2 x3 x4) (_c2 : h6RegC 1 x1 x2 x6)
    (_c3 : h6RegC 1 x1 x3 x5) (o1 : (1 : ℕ) = 1 → x4 ≤ x6) (o2 : (1 : ℕ) = 1 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 1 x2 x3 x4 + h6RegB 1 x1 x2 x6 + h6RegB 1 x1 x3 x5 := by
  have q1 := Real.sqrt_le_sqrt (o1 rfl)
  have q2 := Real.sqrt_le_sqrt (o2 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + 0 + 0 + 0
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x4, Ineq.sqrt_x6, Ineq.sqrt_x5] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E <;> linarith

theorem h6_e112 (h : Ineq.Entry0162) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (_c1 : h6RegC 1 x2 x3 x4) (_c2 : h6RegC 1 x1 x2 x6)
    (c3 : h6RegC 2 x1 x3 x5) (o1 : (1 : ℕ) = 1 → x4 ≤ x6) (_o2 : (1 : ℕ) = 2 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 1 x2 x3 x4 + h6RegB 1 x1 x2 x6 + h6RegB 2 x1 x3 x5 := by
  have c3a : 100 ≤ h6D0 x1 x3 x5 := c3
  have q1 := Real.sqrt_le_sqrt (o1 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + 0 + 0 + (h6mu x1 x3 * √(h6D0 x1 x3 x5) - Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x4, Ineq.sqrt_x6, h6n_s135, h6n_c135, h6n_mu] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E <;> linarith

theorem h6_e113 (h : Ineq.Entry0163) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (_c1 : h6RegC 1 x2 x3 x4) (_c2 : h6RegC 1 x1 x2 x6)
    (c3 : h6RegC 3 x1 x3 x5) (o1 : (1 : ℕ) = 1 → x4 ≤ x6) (_o2 : (1 : ℕ) = 3 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 1 x2 x3 x4 + h6RegB 1 x1 x2 x6 + h6RegB 3 x1 x3 x5 := by
  obtain ⟨c3a, c3b⟩ : 16 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 100 := c3
  have q1 := Real.sqrt_le_sqrt (o1 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + 0 + 0 + (h6mu x1 x3 * ((h6D0 x1 x3 x5 - 16) / 14 + 4) - Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x4, Ineq.sqrt_x6, h6n_m135, h6n_c135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E <;> linarith

theorem h6_e114 (h : Ineq.Entry0164) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (_c1 : h6RegC 1 x2 x3 x4) (_c2 : h6RegC 1 x1 x2 x6)
    (c3 : h6RegC 4 x1 x3 x5) (o1 : (1 : ℕ) = 1 → x4 ≤ x6) (_o2 : (1 : ℕ) = 4 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 1 x2 x3 x4 + h6RegB 1 x1 x2 x6 + h6RegB 4 x1 x3 x5 := by
  obtain ⟨c3a, c3b⟩ : 0 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 16 := c3
  have q1 := Real.sqrt_le_sqrt (o1 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + 0 + 0 + (-Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x4, Ineq.sqrt_x6, h6n_c135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E <;> linarith

theorem h6_e122 (h : Ineq.Entry0165) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (_c1 : h6RegC 1 x2 x3 x4) (c2 : h6RegC 2 x1 x2 x6)
    (c3 : h6RegC 2 x1 x3 x5) (_o1 : (1 : ℕ) = 2 → x4 ≤ x6) (o2 : (2 : ℕ) = 2 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 1 x2 x3 x4 + h6RegB 2 x1 x2 x6 + h6RegB 2 x1 x3 x5 := by
  have c2a : 100 ≤ h6D0 x1 x2 x6 := c2
  have c3a : 100 ≤ h6D0 x1 x3 x5 := c3
  have q2 := Real.sqrt_le_sqrt (o2 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + 0 + (h6mu x1 x2 * √(h6D0 x1 x2 x6) - Ineq.sol0) +
      (h6mu x1 x3 * √(h6D0 x1 x3 x5) - Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x5, Ineq.sqrt_x6, h6n_s126, h6n_c126, h6n_s135, h6n_c135, h6n_mu] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E <;> linarith

theorem h6_e123 (h : Ineq.Entry0166) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (_c1 : h6RegC 1 x2 x3 x4) (c2 : h6RegC 2 x1 x2 x6)
    (c3 : h6RegC 3 x1 x3 x5) (_o1 : (1 : ℕ) = 2 → x4 ≤ x6) (_o2 : (2 : ℕ) = 3 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 1 x2 x3 x4 + h6RegB 2 x1 x2 x6 + h6RegB 3 x1 x3 x5 := by
  have c2a : 100 ≤ h6D0 x1 x2 x6 := c2
  obtain ⟨c3a, c3b⟩ : 16 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 100 := c3
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + 0 + (h6mu x1 x2 * √(h6D0 x1 x2 x6) - Ineq.sol0) +
      (h6mu x1 x3 * ((h6D0 x1 x3 x5 - 16) / 14 + 4) - Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, h6n_s126, h6n_c126, h6n_m135, h6n_c135, h6n_mu] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E <;> linarith

theorem h6_e124 (h : Ineq.Entry0167) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (_c1 : h6RegC 1 x2 x3 x4) (c2 : h6RegC 2 x1 x2 x6)
    (c3 : h6RegC 4 x1 x3 x5) (_o1 : (1 : ℕ) = 2 → x4 ≤ x6) (_o2 : (2 : ℕ) = 4 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 1 x2 x3 x4 + h6RegB 2 x1 x2 x6 + h6RegB 4 x1 x3 x5 := by
  have c2a : 100 ≤ h6D0 x1 x2 x6 := c2
  obtain ⟨c3a, c3b⟩ : 0 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 16 := c3
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + 0 + (h6mu x1 x2 * √(h6D0 x1 x2 x6) - Ineq.sol0) + (-Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, h6n_s126, h6n_c126, h6n_c135, h6n_mu] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E <;> linarith

theorem h6_e133 (h : Ineq.Entry0168) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (_c1 : h6RegC 1 x2 x3 x4) (c2 : h6RegC 3 x1 x2 x6)
    (c3 : h6RegC 3 x1 x3 x5) (_o1 : (1 : ℕ) = 3 → x4 ≤ x6) (o2 : (3 : ℕ) = 3 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 1 x2 x3 x4 + h6RegB 3 x1 x2 x6 + h6RegB 3 x1 x3 x5 := by
  obtain ⟨c2a, c2b⟩ : 16 ≤ h6D0 x1 x2 x6 ∧ h6D0 x1 x2 x6 ≤ 100 := c2
  obtain ⟨c3a, c3b⟩ : 16 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 100 := c3
  have q2 := Real.sqrt_le_sqrt (o2 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + 0 + (h6mu x1 x2 * ((h6D0 x1 x2 x6 - 16) / 14 + 4) - Ineq.sol0) +
      (h6mu x1 x3 * ((h6D0 x1 x3 x5 - 16) / 14 + 4) - Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x5, Ineq.sqrt_x6, h6n_m126, h6n_c126, h6n_m135, h6n_c135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E <;> linarith

theorem h6_e134 (h : Ineq.Entry0169) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (_c1 : h6RegC 1 x2 x3 x4) (c2 : h6RegC 3 x1 x2 x6)
    (c3 : h6RegC 4 x1 x3 x5) (_o1 : (1 : ℕ) = 3 → x4 ≤ x6) (_o2 : (3 : ℕ) = 4 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 1 x2 x3 x4 + h6RegB 3 x1 x2 x6 + h6RegB 4 x1 x3 x5 := by
  obtain ⟨c2a, c2b⟩ : 16 ≤ h6D0 x1 x2 x6 ∧ h6D0 x1 x2 x6 ≤ 100 := c2
  obtain ⟨c3a, c3b⟩ : 0 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 16 := c3
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + 0 + (h6mu x1 x2 * ((h6D0 x1 x2 x6 - 16) / 14 + 4) - Ineq.sol0) +
      (-Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, h6n_m126, h6n_c126, h6n_c135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E <;> linarith

theorem h6_e144 (h : Ineq.Entry0170) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (_c1 : h6RegC 1 x2 x3 x4) (c2 : h6RegC 4 x1 x2 x6)
    (c3 : h6RegC 4 x1 x3 x5) (_o1 : (1 : ℕ) = 4 → x4 ≤ x6) (o2 : (4 : ℕ) = 4 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 1 x2 x3 x4 + h6RegB 4 x1 x2 x6 + h6RegB 4 x1 x3 x5 := by
  obtain ⟨c2a, c2b⟩ : 0 ≤ h6D0 x1 x2 x6 ∧ h6D0 x1 x2 x6 ≤ 16 := c2
  obtain ⟨c3a, c3b⟩ : 0 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 16 := c3
  have q2 := Real.sqrt_le_sqrt (o2 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + 0 + (-Ineq.sol0) + (-Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x5, Ineq.sqrt_x6, h6n_c126, h6n_c135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E <;> linarith

theorem h6_e222 (h : Ineq.Entry0171) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 2 x2 x3 x4) (c2 : h6RegC 2 x1 x2 x6)
    (c3 : h6RegC 2 x1 x3 x5) (o1 : (2 : ℕ) = 2 → x4 ≤ x6) (o2 : (2 : ℕ) = 2 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 2 x2 x3 x4 + h6RegB 2 x1 x2 x6 + h6RegB 2 x1 x3 x5 := by
  have c1a : 100 ≤ h6D0 x2 x3 x4 := c1
  have c2a : 100 ≤ h6D0 x1 x2 x6 := c2
  have c3a : 100 ≤ h6D0 x1 x3 x5 := c3
  have q1 := Real.sqrt_le_sqrt (o1 rfl)
  have q2 := Real.sqrt_le_sqrt (o2 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + (h6mu x2 x3 * √(h6D0 x2 x3 x4) - Ineq.sol0) +
      (h6mu x1 x2 * √(h6D0 x1 x2 x6) - Ineq.sol0) + (h6mu x1 x3 * √(h6D0 x1 x3 x5) - Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x4, Ineq.sqrt_x6, Ineq.sqrt_x5, h6n_s234, h6n_c234, h6n_s126, h6n_c126,
    h6n_s135, h6n_c135, h6n_mu] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E <;> linarith

theorem h6_e223 (h : Ineq.Entry0172) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 2 x2 x3 x4) (c2 : h6RegC 2 x1 x2 x6)
    (c3 : h6RegC 3 x1 x3 x5) (o1 : (2 : ℕ) = 2 → x4 ≤ x6) (_o2 : (2 : ℕ) = 3 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 2 x2 x3 x4 + h6RegB 2 x1 x2 x6 + h6RegB 3 x1 x3 x5 := by
  have c1a : 100 ≤ h6D0 x2 x3 x4 := c1
  have c2a : 100 ≤ h6D0 x1 x2 x6 := c2
  obtain ⟨c3a, c3b⟩ : 16 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 100 := c3
  have q1 := Real.sqrt_le_sqrt (o1 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + (h6mu x2 x3 * √(h6D0 x2 x3 x4) - Ineq.sol0) +
      (h6mu x1 x2 * √(h6D0 x1 x2 x6) - Ineq.sol0) + (h6mu x1 x3 * ((h6D0 x1 x3 x5 - 16) / 14 + 4) - Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x4, Ineq.sqrt_x6, h6n_s234, h6n_c234, h6n_s126, h6n_c126, h6n_m135,
    h6n_c135, h6n_mu] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E <;> linarith

theorem h6_e224 (h : Ineq.Entry0173) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 2 x2 x3 x4) (c2 : h6RegC 2 x1 x2 x6)
    (c3 : h6RegC 4 x1 x3 x5) (o1 : (2 : ℕ) = 2 → x4 ≤ x6) (_o2 : (2 : ℕ) = 4 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 2 x2 x3 x4 + h6RegB 2 x1 x2 x6 + h6RegB 4 x1 x3 x5 := by
  have c1a : 100 ≤ h6D0 x2 x3 x4 := c1
  have c2a : 100 ≤ h6D0 x1 x2 x6 := c2
  obtain ⟨c3a, c3b⟩ : 0 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 16 := c3
  have q1 := Real.sqrt_le_sqrt (o1 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + (h6mu x2 x3 * √(h6D0 x2 x3 x4) - Ineq.sol0) +
      (h6mu x1 x2 * √(h6D0 x1 x2 x6) - Ineq.sol0) + (-Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x4, Ineq.sqrt_x6, h6n_s234, h6n_c234, h6n_s126, h6n_c126, h6n_c135,
    h6n_mu] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E <;> linarith

theorem h6_e233 (h : Ineq.Entry0174) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 2 x2 x3 x4) (c2 : h6RegC 3 x1 x2 x6)
    (c3 : h6RegC 3 x1 x3 x5) (_o1 : (2 : ℕ) = 3 → x4 ≤ x6) (o2 : (3 : ℕ) = 3 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 2 x2 x3 x4 + h6RegB 3 x1 x2 x6 + h6RegB 3 x1 x3 x5 := by
  have c1a : 100 ≤ h6D0 x2 x3 x4 := c1
  obtain ⟨c2a, c2b⟩ : 16 ≤ h6D0 x1 x2 x6 ∧ h6D0 x1 x2 x6 ≤ 100 := c2
  obtain ⟨c3a, c3b⟩ : 16 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 100 := c3
  have q2 := Real.sqrt_le_sqrt (o2 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + (h6mu x2 x3 * √(h6D0 x2 x3 x4) - Ineq.sol0) +
      (h6mu x1 x2 * ((h6D0 x1 x2 x6 - 16) / 14 + 4) - Ineq.sol0) +
      (h6mu x1 x3 * ((h6D0 x1 x3 x5 - 16) / 14 + 4) - Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x5, Ineq.sqrt_x6, h6n_s234, h6n_c234, h6n_m126, h6n_c126, h6n_m135,
    h6n_c135, h6n_mu] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E | E <;> linarith

theorem h6_e234 (h : Ineq.Entry0175) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 2 x2 x3 x4) (c2 : h6RegC 3 x1 x2 x6)
    (c3 : h6RegC 4 x1 x3 x5) (_o1 : (2 : ℕ) = 3 → x4 ≤ x6) (_o2 : (3 : ℕ) = 4 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 2 x2 x3 x4 + h6RegB 3 x1 x2 x6 + h6RegB 4 x1 x3 x5 := by
  have c1a : 100 ≤ h6D0 x2 x3 x4 := c1
  obtain ⟨c2a, c2b⟩ : 16 ≤ h6D0 x1 x2 x6 ∧ h6D0 x1 x2 x6 ≤ 100 := c2
  obtain ⟨c3a, c3b⟩ : 0 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 16 := c3
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + (h6mu x2 x3 * √(h6D0 x2 x3 x4) - Ineq.sol0) +
      (h6mu x1 x2 * ((h6D0 x1 x2 x6 - 16) / 14 + 4) - Ineq.sol0) + (-Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, h6n_s234, h6n_c234, h6n_m126, h6n_c126, h6n_c135, h6n_mu] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E <;> linarith

theorem h6_e244 (h : Ineq.Entry0176) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 2 x2 x3 x4) (c2 : h6RegC 4 x1 x2 x6)
    (c3 : h6RegC 4 x1 x3 x5) (_o1 : (2 : ℕ) = 4 → x4 ≤ x6) (o2 : (4 : ℕ) = 4 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 2 x2 x3 x4 + h6RegB 4 x1 x2 x6 + h6RegB 4 x1 x3 x5 := by
  have c1a : 100 ≤ h6D0 x2 x3 x4 := c1
  obtain ⟨c2a, c2b⟩ : 0 ≤ h6D0 x1 x2 x6 ∧ h6D0 x1 x2 x6 ≤ 16 := c2
  obtain ⟨c3a, c3b⟩ : 0 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 16 := c3
  have q2 := Real.sqrt_le_sqrt (o2 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + (h6mu x2 x3 * √(h6D0 x2 x3 x4) - Ineq.sol0) + (-Ineq.sol0) +
      (-Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x5, Ineq.sqrt_x6, h6n_s234, h6n_c234, h6n_c126, h6n_c135, h6n_mu] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E | E <;> linarith

theorem h6_e333 (h : Ineq.Entry0177) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 3 x2 x3 x4) (c2 : h6RegC 3 x1 x2 x6)
    (c3 : h6RegC 3 x1 x3 x5) (o1 : (3 : ℕ) = 3 → x4 ≤ x6) (o2 : (3 : ℕ) = 3 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 3 x2 x3 x4 + h6RegB 3 x1 x2 x6 + h6RegB 3 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 16 ≤ h6D0 x2 x3 x4 ∧ h6D0 x2 x3 x4 ≤ 100 := c1
  obtain ⟨c2a, c2b⟩ : 16 ≤ h6D0 x1 x2 x6 ∧ h6D0 x1 x2 x6 ≤ 100 := c2
  obtain ⟨c3a, c3b⟩ : 16 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 100 := c3
  have q1 := Real.sqrt_le_sqrt (o1 rfl)
  have q2 := Real.sqrt_le_sqrt (o2 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + (h6mu x2 x3 * ((h6D0 x2 x3 x4 - 16) / 14 + 4) - Ineq.sol0) +
      (h6mu x1 x2 * ((h6D0 x1 x2 x6 - 16) / 14 + 4) - Ineq.sol0) +
      (h6mu x1 x3 * ((h6D0 x1 x3 x5 - 16) / 14 + 4) - Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x4, Ineq.sqrt_x6, Ineq.sqrt_x5, h6n_m234, h6n_c234, h6n_m126, h6n_c126,
    h6n_m135, h6n_c135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E | E | E | E <;> linarith

theorem h6_e334 (h : Ineq.Entry0178) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 3 x2 x3 x4) (c2 : h6RegC 3 x1 x2 x6)
    (c3 : h6RegC 4 x1 x3 x5) (o1 : (3 : ℕ) = 3 → x4 ≤ x6) (_o2 : (3 : ℕ) = 4 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 3 x2 x3 x4 + h6RegB 3 x1 x2 x6 + h6RegB 4 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 16 ≤ h6D0 x2 x3 x4 ∧ h6D0 x2 x3 x4 ≤ 100 := c1
  obtain ⟨c2a, c2b⟩ : 16 ≤ h6D0 x1 x2 x6 ∧ h6D0 x1 x2 x6 ≤ 100 := c2
  obtain ⟨c3a, c3b⟩ : 0 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 16 := c3
  have q1 := Real.sqrt_le_sqrt (o1 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + (h6mu x2 x3 * ((h6D0 x2 x3 x4 - 16) / 14 + 4) - Ineq.sol0) +
      (h6mu x1 x2 * ((h6D0 x1 x2 x6 - 16) / 14 + 4) - Ineq.sol0) + (-Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x4, Ineq.sqrt_x6, h6n_m234, h6n_c234, h6n_m126, h6n_c126, h6n_c135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E | E | E <;> linarith

theorem h6_e344 (h : Ineq.Entry0179) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 3 x2 x3 x4) (c2 : h6RegC 4 x1 x2 x6)
    (c3 : h6RegC 4 x1 x3 x5) (_o1 : (3 : ℕ) = 4 → x4 ≤ x6) (o2 : (4 : ℕ) = 4 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 3 x2 x3 x4 + h6RegB 4 x1 x2 x6 + h6RegB 4 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 16 ≤ h6D0 x2 x3 x4 ∧ h6D0 x2 x3 x4 ≤ 100 := c1
  obtain ⟨c2a, c2b⟩ : 0 ≤ h6D0 x1 x2 x6 ∧ h6D0 x1 x2 x6 ≤ 16 := c2
  obtain ⟨c3a, c3b⟩ : 0 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 16 := c3
  have q2 := Real.sqrt_le_sqrt (o2 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + (h6mu x2 x3 * ((h6D0 x2 x3 x4 - 16) / 14 + 4) - Ineq.sol0) +
      (-Ineq.sol0) + (-Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x5, Ineq.sqrt_x6, h6n_m234, h6n_c234, h6n_c126, h6n_c135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E | E | E <;> linarith

theorem h6_e444 (h : Ineq.Entry0180) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 4 x2 x3 x4) (c2 : h6RegC 4 x1 x2 x6)
    (c3 : h6RegC 4 x1 x3 x5) (o1 : (4 : ℕ) = 4 → x4 ≤ x6) (o2 : (4 : ℕ) = 4 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 4 x2 x3 x4 + h6RegB 4 x1 x2 x6 + h6RegB 4 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 0 ≤ h6D0 x2 x3 x4 ∧ h6D0 x2 x3 x4 ≤ 16 := c1
  obtain ⟨c2a, c2b⟩ : 0 ≤ h6D0 x1 x2 x6 ∧ h6D0 x1 x2 x6 ≤ 16 := c2
  obtain ⟨c3a, c3b⟩ : 0 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 16 := c3
  have q1 := Real.sqrt_le_sqrt (o1 rfl)
  have q2 := Real.sqrt_le_sqrt (o2 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + (-Ineq.sol0) + (-Ineq.sol0) + (-Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x4, Ineq.sqrt_x6, Ineq.sqrt_x5, h6n_c234, h6n_c126, h6n_c135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E | E | E | E <;> linarith

/-- **The `35` entries**: `τ(C) + β_a + β_b + β_c > 0.712` for `a ≤ b ≤ c` (with the diagonals ordered when
two regimes coincide). -/
theorem h6_sorted (H : H6Ents) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc4 : c ≤ 4)
    (c1 : h6RegC a x2 x3 x4) (c2 : h6RegC b x1 x2 x6) (c3 : h6RegC c x1 x3 x5) (o1 : a = b → x4 ≤ x6)
    (o2 : b = c → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB a x2 x3 x4 + h6RegB b x1 x2 x6 + h6RegB c x1 x3 x5 := by
  obtain rfl | rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  · -- a = 0
    obtain rfl | rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    · -- b = 0
      obtain rfl | rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
      · exact h6_e000 H.e000 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e001 H.e001 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e002 H.e002 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e003 H.e003 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e004 H.e004 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
    · -- b = 1
      obtain rfl | rfl | rfl | rfl : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
      · exact h6_e011 H.e011 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e012 H.e012 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e013 H.e013 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e014 H.e014 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
    · -- b = 2
      obtain rfl | rfl | rfl : c = 2 ∨ c = 3 ∨ c = 4 := by omega
      · exact h6_e022 H.e022 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e023 H.e023 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e024 H.e024 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
    · -- b = 3
      obtain rfl | rfl : c = 3 ∨ c = 4 := by omega
      · exact h6_e033 H.e033 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e034 H.e034 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
    · -- b = 4
      obtain rfl : c = 4 := by omega
      · exact h6_e044 H.e044 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
  · -- a = 1
    obtain rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    · -- b = 1
      obtain rfl | rfl | rfl | rfl : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
      · exact h6_e111 H.e111 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e112 H.e112 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e113 H.e113 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e114 H.e114 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
    · -- b = 2
      obtain rfl | rfl | rfl : c = 2 ∨ c = 3 ∨ c = 4 := by omega
      · exact h6_e122 H.e122 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e123 H.e123 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e124 H.e124 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
    · -- b = 3
      obtain rfl | rfl : c = 3 ∨ c = 4 := by omega
      · exact h6_e133 H.e133 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e134 H.e134 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
    · -- b = 4
      obtain rfl : c = 4 := by omega
      · exact h6_e144 H.e144 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
  · -- a = 2
    obtain rfl | rfl | rfl : b = 2 ∨ b = 3 ∨ b = 4 := by omega
    · -- b = 2
      obtain rfl | rfl | rfl : c = 2 ∨ c = 3 ∨ c = 4 := by omega
      · exact h6_e222 H.e222 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e223 H.e223 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e224 H.e224 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
    · -- b = 3
      obtain rfl | rfl : c = 3 ∨ c = 4 := by omega
      · exact h6_e233 H.e233 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e234 H.e234 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
    · -- b = 4
      obtain rfl : c = 4 := by omega
      · exact h6_e244 H.e244 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
  · -- a = 3
    obtain rfl | rfl : b = 3 ∨ b = 4 := by omega
    · -- b = 3
      obtain rfl | rfl : c = 3 ∨ c = 4 := by omega
      · exact h6_e333 H.e333 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
      · exact h6_e334 H.e334 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
    · -- b = 4
      obtain rfl : c = 4 := by omega
      · exact h6_e344 H.e344 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2
  · -- a = 4
    obtain rfl : b = 4 := by omega
    · -- b = 4
      obtain rfl : c = 4 := by omega
      · exact h6_e444 H.e444 b1 b2 b3 b4 b5 b6 hA c1 c2 c3 o1 o2

end Kepler

#print axioms Kepler.h6_sorted
