import Kepler.Analytic.Local.Hex6T1Norm

/-!
# Lemma `6T1` (Section 7): the entries `7550003505 a b c` (`a = 0`)

Written by `certgen/hex6t1/gen6t1.py` (which also checks the form of the entries). For `0 ≤ a ≤ b ≤ c ≤ 4`, the
entry `7550003505 a b c` in the form `τ(C) + β_a + β_b + β_c > 0.712` (`h6_e…`): `C` has the squared edge lengths
`(x₁, …, x₆)` in the box `[4, 6.3504]³ × [3.01², 3.915²]³` and `𝒜(C) ≥ 0`, the outer simplices on the edges `234`,
`126`, `135` of `C` (base norms² `x₂, x₃`, `x₁, x₂`, `x₁, x₃` and base lengths² `x₄`, `x₆`, `x₅`) are in the
regimes `a`, `b`, `c` (`h6RegC`, `h6RegB`), and the diagonals are ordered (`x₄ ≤ x₆` if `a = b`, `x₆ ≤ x₅` if
`b = c`).
-/

namespace Kepler

open Real

theorem h6_e000 (h : Ineq.Entry0146) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 0 x2 x3 x4) (c2 : h6RegC 0 x1 x2 x6)
    (c3 : h6RegC 0 x1 x3 x5) (o1 : (0 : ℕ) = 0 → x4 ≤ x6) (o2 : (0 : ℕ) = 0 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 0 x2 x3 x4 + h6RegB 0 x1 x2 x6 + h6RegB 0 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 0 ≤ h6D0 x2 x3 x4 ∧ h6DH x2 x3 x4 ≤ 0 := c1
  obtain ⟨c2a, c2b⟩ : 0 ≤ h6D0 x1 x2 x6 ∧ h6DH x1 x2 x6 ≤ 0 := c2
  obtain ⟨c3a, c3b⟩ : 0 ≤ h6D0 x1 x3 x5 ∧ h6DH x1 x3 x5 ≤ 0 := c3
  have q1 := Real.sqrt_le_sqrt (o1 rfl)
  have q2 := Real.sqrt_le_sqrt (o2 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x2 x3 x4 4 4) +
      Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x1 x2 x6 4 4) + Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x1 x3 x5 4 4)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x4, Ineq.sqrt_x6, Ineq.sqrt_x5, h6n_f234, h6n_c234, h6n_h234, h6n_f126,
    h6n_c126, h6n_h126, h6n_f135, h6n_c135, h6n_h135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E | E | E | E <;> linarith

theorem h6_e001 (h : Ineq.Entry0147) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 0 x2 x3 x4) (c2 : h6RegC 0 x1 x2 x6)
    (_c3 : h6RegC 1 x1 x3 x5) (o1 : (0 : ℕ) = 0 → x4 ≤ x6) (_o2 : (0 : ℕ) = 1 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 0 x2 x3 x4 + h6RegB 0 x1 x2 x6 + h6RegB 1 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 0 ≤ h6D0 x2 x3 x4 ∧ h6DH x2 x3 x4 ≤ 0 := c1
  obtain ⟨c2a, c2b⟩ : 0 ≤ h6D0 x1 x2 x6 ∧ h6DH x1 x2 x6 ≤ 0 := c2
  have q1 := Real.sqrt_le_sqrt (o1 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x2 x3 x4 4 4) +
      Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x1 x2 x6 4 4) + 0
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x4, Ineq.sqrt_x6, h6n_f234, h6n_c234, h6n_h234, h6n_f126, h6n_c126,
    h6n_h126] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E <;> linarith

theorem h6_e002 (h : Ineq.Entry0148) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 0 x2 x3 x4) (c2 : h6RegC 0 x1 x2 x6)
    (c3 : h6RegC 2 x1 x3 x5) (o1 : (0 : ℕ) = 0 → x4 ≤ x6) (_o2 : (0 : ℕ) = 2 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 0 x2 x3 x4 + h6RegB 0 x1 x2 x6 + h6RegB 2 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 0 ≤ h6D0 x2 x3 x4 ∧ h6DH x2 x3 x4 ≤ 0 := c1
  obtain ⟨c2a, c2b⟩ : 0 ≤ h6D0 x1 x2 x6 ∧ h6DH x1 x2 x6 ≤ 0 := c2
  have c3a : 100 ≤ h6D0 x1 x3 x5 := c3
  have q1 := Real.sqrt_le_sqrt (o1 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x2 x3 x4 4 4) +
      Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x1 x2 x6 4 4) + (h6mu x1 x3 * √(h6D0 x1 x3 x5) - Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x4, Ineq.sqrt_x6, h6n_f234, h6n_c234, h6n_h234, h6n_f126, h6n_c126,
    h6n_h126, h6n_s135, h6n_c135, h6n_mu] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E | E <;> linarith

theorem h6_e003 (h : Ineq.Entry0149) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 0 x2 x3 x4) (c2 : h6RegC 0 x1 x2 x6)
    (c3 : h6RegC 3 x1 x3 x5) (o1 : (0 : ℕ) = 0 → x4 ≤ x6) (_o2 : (0 : ℕ) = 3 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 0 x2 x3 x4 + h6RegB 0 x1 x2 x6 + h6RegB 3 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 0 ≤ h6D0 x2 x3 x4 ∧ h6DH x2 x3 x4 ≤ 0 := c1
  obtain ⟨c2a, c2b⟩ : 0 ≤ h6D0 x1 x2 x6 ∧ h6DH x1 x2 x6 ≤ 0 := c2
  obtain ⟨c3a, c3b⟩ : 16 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 100 := c3
  have q1 := Real.sqrt_le_sqrt (o1 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x2 x3 x4 4 4) +
      Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x1 x2 x6 4 4) +
      (h6mu x1 x3 * ((h6D0 x1 x3 x5 - 16) / 14 + 4) - Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x4, Ineq.sqrt_x6, h6n_f234, h6n_c234, h6n_h234, h6n_f126, h6n_c126,
    h6n_h126, h6n_m135, h6n_c135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E | E | E <;> linarith

theorem h6_e004 (h : Ineq.Entry0150) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 0 x2 x3 x4) (c2 : h6RegC 0 x1 x2 x6)
    (c3 : h6RegC 4 x1 x3 x5) (o1 : (0 : ℕ) = 0 → x4 ≤ x6) (_o2 : (0 : ℕ) = 4 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 0 x2 x3 x4 + h6RegB 0 x1 x2 x6 + h6RegB 4 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 0 ≤ h6D0 x2 x3 x4 ∧ h6DH x2 x3 x4 ≤ 0 := c1
  obtain ⟨c2a, c2b⟩ : 0 ≤ h6D0 x1 x2 x6 ∧ h6DH x1 x2 x6 ≤ 0 := c2
  obtain ⟨c3a, c3b⟩ : 0 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 16 := c3
  have q1 := Real.sqrt_le_sqrt (o1 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x2 x3 x4 4 4) +
      Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x1 x2 x6 4 4) + (-Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x4, Ineq.sqrt_x6, h6n_f234, h6n_c234, h6n_h234, h6n_f126, h6n_c126,
    h6n_h126, h6n_c135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E | E | E <;> linarith

theorem h6_e011 (h : Ineq.Entry0151) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 0 x2 x3 x4) (_c2 : h6RegC 1 x1 x2 x6)
    (_c3 : h6RegC 1 x1 x3 x5) (_o1 : (0 : ℕ) = 1 → x4 ≤ x6) (o2 : (1 : ℕ) = 1 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 0 x2 x3 x4 + h6RegB 1 x1 x2 x6 + h6RegB 1 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 0 ≤ h6D0 x2 x3 x4 ∧ h6DH x2 x3 x4 ≤ 0 := c1
  have q2 := Real.sqrt_le_sqrt (o2 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x2 x3 x4 4 4) + 0 + 0
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x5, Ineq.sqrt_x6, h6n_f234, h6n_c234, h6n_h234] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E <;> linarith

theorem h6_e012 (h : Ineq.Entry0152) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 0 x2 x3 x4) (_c2 : h6RegC 1 x1 x2 x6)
    (c3 : h6RegC 2 x1 x3 x5) (_o1 : (0 : ℕ) = 1 → x4 ≤ x6) (_o2 : (1 : ℕ) = 2 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 0 x2 x3 x4 + h6RegB 1 x1 x2 x6 + h6RegB 2 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 0 ≤ h6D0 x2 x3 x4 ∧ h6DH x2 x3 x4 ≤ 0 := c1
  have c3a : 100 ≤ h6D0 x1 x3 x5 := c3
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x2 x3 x4 4 4) + 0 +
      (h6mu x1 x3 * √(h6D0 x1 x3 x5) - Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, h6n_f234, h6n_c234, h6n_h234, h6n_s135, h6n_c135, h6n_mu] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E <;> linarith

theorem h6_e013 (h : Ineq.Entry0153) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 0 x2 x3 x4) (_c2 : h6RegC 1 x1 x2 x6)
    (c3 : h6RegC 3 x1 x3 x5) (_o1 : (0 : ℕ) = 1 → x4 ≤ x6) (_o2 : (1 : ℕ) = 3 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 0 x2 x3 x4 + h6RegB 1 x1 x2 x6 + h6RegB 3 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 0 ≤ h6D0 x2 x3 x4 ∧ h6DH x2 x3 x4 ≤ 0 := c1
  obtain ⟨c3a, c3b⟩ : 16 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 100 := c3
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x2 x3 x4 4 4) + 0 +
      (h6mu x1 x3 * ((h6D0 x1 x3 x5 - 16) / 14 + 4) - Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, h6n_f234, h6n_c234, h6n_h234, h6n_m135, h6n_c135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E <;> linarith

theorem h6_e014 (h : Ineq.Entry0154) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 0 x2 x3 x4) (_c2 : h6RegC 1 x1 x2 x6)
    (c3 : h6RegC 4 x1 x3 x5) (_o1 : (0 : ℕ) = 1 → x4 ≤ x6) (_o2 : (1 : ℕ) = 4 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 0 x2 x3 x4 + h6RegB 1 x1 x2 x6 + h6RegB 4 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 0 ≤ h6D0 x2 x3 x4 ∧ h6DH x2 x3 x4 ≤ 0 := c1
  obtain ⟨c3a, c3b⟩ : 0 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 16 := c3
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x2 x3 x4 4 4) + 0 +
      (-Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, h6n_f234, h6n_c234, h6n_h234, h6n_c135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E <;> linarith

theorem h6_e022 (h : Ineq.Entry0155) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 0 x2 x3 x4) (c2 : h6RegC 2 x1 x2 x6)
    (c3 : h6RegC 2 x1 x3 x5) (_o1 : (0 : ℕ) = 2 → x4 ≤ x6) (o2 : (2 : ℕ) = 2 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 0 x2 x3 x4 + h6RegB 2 x1 x2 x6 + h6RegB 2 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 0 ≤ h6D0 x2 x3 x4 ∧ h6DH x2 x3 x4 ≤ 0 := c1
  have c2a : 100 ≤ h6D0 x1 x2 x6 := c2
  have c3a : 100 ≤ h6D0 x1 x3 x5 := c3
  have q2 := Real.sqrt_le_sqrt (o2 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x2 x3 x4 4 4) +
      (h6mu x1 x2 * √(h6D0 x1 x2 x6) - Ineq.sol0) + (h6mu x1 x3 * √(h6D0 x1 x3 x5) - Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x5, Ineq.sqrt_x6, h6n_f234, h6n_c234, h6n_h234, h6n_s126, h6n_c126,
    h6n_s135, h6n_c135, h6n_mu] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E <;> linarith

theorem h6_e023 (h : Ineq.Entry0156) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 0 x2 x3 x4) (c2 : h6RegC 2 x1 x2 x6)
    (c3 : h6RegC 3 x1 x3 x5) (_o1 : (0 : ℕ) = 2 → x4 ≤ x6) (_o2 : (2 : ℕ) = 3 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 0 x2 x3 x4 + h6RegB 2 x1 x2 x6 + h6RegB 3 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 0 ≤ h6D0 x2 x3 x4 ∧ h6DH x2 x3 x4 ≤ 0 := c1
  have c2a : 100 ≤ h6D0 x1 x2 x6 := c2
  obtain ⟨c3a, c3b⟩ : 16 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 100 := c3
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x2 x3 x4 4 4) +
      (h6mu x1 x2 * √(h6D0 x1 x2 x6) - Ineq.sol0) + (h6mu x1 x3 * ((h6D0 x1 x3 x5 - 16) / 14 + 4) - Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, h6n_f234, h6n_c234, h6n_h234, h6n_s126, h6n_c126, h6n_m135, h6n_c135, h6n_mu] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E <;> linarith

theorem h6_e024 (h : Ineq.Entry0157) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 0 x2 x3 x4) (c2 : h6RegC 2 x1 x2 x6)
    (c3 : h6RegC 4 x1 x3 x5) (_o1 : (0 : ℕ) = 2 → x4 ≤ x6) (_o2 : (2 : ℕ) = 4 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 0 x2 x3 x4 + h6RegB 2 x1 x2 x6 + h6RegB 4 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 0 ≤ h6D0 x2 x3 x4 ∧ h6DH x2 x3 x4 ≤ 0 := c1
  have c2a : 100 ≤ h6D0 x1 x2 x6 := c2
  obtain ⟨c3a, c3b⟩ : 0 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 16 := c3
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x2 x3 x4 4 4) +
      (h6mu x1 x2 * √(h6D0 x1 x2 x6) - Ineq.sol0) + (-Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, h6n_f234, h6n_c234, h6n_h234, h6n_s126, h6n_c126, h6n_c135, h6n_mu] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E <;> linarith

theorem h6_e033 (h : Ineq.Entry0158) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 0 x2 x3 x4) (c2 : h6RegC 3 x1 x2 x6)
    (c3 : h6RegC 3 x1 x3 x5) (_o1 : (0 : ℕ) = 3 → x4 ≤ x6) (o2 : (3 : ℕ) = 3 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 0 x2 x3 x4 + h6RegB 3 x1 x2 x6 + h6RegB 3 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 0 ≤ h6D0 x2 x3 x4 ∧ h6DH x2 x3 x4 ≤ 0 := c1
  obtain ⟨c2a, c2b⟩ : 16 ≤ h6D0 x1 x2 x6 ∧ h6D0 x1 x2 x6 ≤ 100 := c2
  obtain ⟨c3a, c3b⟩ : 16 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 100 := c3
  have q2 := Real.sqrt_le_sqrt (o2 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x2 x3 x4 4 4) +
      (h6mu x1 x2 * ((h6D0 x1 x2 x6 - 16) / 14 + 4) - Ineq.sol0) +
      (h6mu x1 x3 * ((h6D0 x1 x3 x5 - 16) / 14 + 4) - Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x5, Ineq.sqrt_x6, h6n_f234, h6n_c234, h6n_h234, h6n_m126, h6n_c126,
    h6n_m135, h6n_c135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E | E | E <;> linarith

theorem h6_e034 (h : Ineq.Entry0159) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 0 x2 x3 x4) (c2 : h6RegC 3 x1 x2 x6)
    (c3 : h6RegC 4 x1 x3 x5) (_o1 : (0 : ℕ) = 3 → x4 ≤ x6) (_o2 : (3 : ℕ) = 4 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 0 x2 x3 x4 + h6RegB 3 x1 x2 x6 + h6RegB 4 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 0 ≤ h6D0 x2 x3 x4 ∧ h6DH x2 x3 x4 ≤ 0 := c1
  obtain ⟨c2a, c2b⟩ : 16 ≤ h6D0 x1 x2 x6 ∧ h6D0 x1 x2 x6 ≤ 100 := c2
  obtain ⟨c3a, c3b⟩ : 0 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 16 := c3
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x2 x3 x4 4 4) +
      (h6mu x1 x2 * ((h6D0 x1 x2 x6 - 16) / 14 + 4) - Ineq.sol0) + (-Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, h6n_f234, h6n_c234, h6n_h234, h6n_m126, h6n_c126, h6n_c135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E | E <;> linarith

theorem h6_e044 (h : Ineq.Entry0160) {x1 x2 x3 x4 x5 x6 : ℝ} (b1 : 4 ≤ x1 ∧ x1 ≤ 6.3504)
    (b2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (b3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (b4 : 3.01 * 3.01 ≤ x4 ∧ x4 ≤ 3.915 * 3.915)
    (b5 : 3.01 * 3.01 ≤ x5 ∧ x5 ≤ 3.915 * 3.915) (b6 : 3.01 * 3.01 ≤ x6 ∧ x6 ≤ 3.915 * 3.915)
    (hA : 0 ≤ Ineq.eulerA_x x1 x2 x3 x4 x5 x6) (c1 : h6RegC 0 x2 x3 x4) (c2 : h6RegC 4 x1 x2 x6)
    (c3 : h6RegC 4 x1 x3 x5) (_o1 : (0 : ℕ) = 4 → x4 ≤ x6) (o2 : (4 : ℕ) = 4 → x6 ≤ x5) :
    0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + h6RegB 0 x2 x3 x4 + h6RegB 4 x1 x2 x6 + h6RegB 4 x1 x3 x5 := by
  obtain ⟨c1a, c1b⟩ : 0 ≤ h6D0 x2 x3 x4 ∧ h6DH x2 x3 x4 ≤ 0 := c1
  obtain ⟨c2a, c2b⟩ : 0 ≤ h6D0 x1 x2 x6 ∧ h6D0 x1 x2 x6 ≤ 16 := c2
  obtain ⟨c3a, c3b⟩ : 0 ≤ h6D0 x1 x3 x5 ∧ h6D0 x1 x3 x5 ≤ 16 := c3
  have q2 := Real.sqrt_le_sqrt (o2 rfl)
  show 0.712 < tauTri ⟨x1, x2, x3, x4, x5, x6⟩ + Ineq.flat_term_x (Ineq.edge2_flatD_x1 0 x2 x3 x4 4 4) +
      (-Ineq.sol0) + (-Ineq.sol0)
  have E := h x1 x2 x3 x4 x5 x6 b1 b2 b3 b4 b5 b6
  simp only [Ineq.unit6, one_mul, Ineq.sqrt_x5, Ineq.sqrt_x6, h6n_f234, h6n_c234, h6n_h234, h6n_c126, h6n_c135] at E
  have T := h6_tauTri_eq x1 x2 x3 x4 x5 x6
  have hc := const1_mul_pi
  rcases E with E | E | E | E | E | E | E | E | E <;> linarith

end Kepler
