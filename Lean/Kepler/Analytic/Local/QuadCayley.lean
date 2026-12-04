import Kepler.Analytic.Local.QuadBasic

/-!
# The five-point Cayley–Menger relation (Section 7, Lemma `4T3` (b))

* `q4_gram4`: the Gram determinant of four vectors of `ℝ³` vanishes (a polynomial identity in the coordinates).
* **`q4_cayley`**: for the five points `0, A, B, C, E` with `|A - B| = |B - C| = |C - E| = 2` and `|A - E| = 3.01`, the
  quadratic `q(X)` of the list in the squared cross diagonal `X = |B - E|²` vanishes:
  `υ(|A|², |C|², |A - C|²) (X - 3.01²)² + (2·3.01² υ + cayleytr6u) (X - 3.01²) + cayleyR6u = 0`
  (it is `-16` times the Gram determinant of `A, B, C, E`, with the inner products written by the squared lengths).
-/

namespace Kepler

open scoped Real RealInnerProductSpace

/-! ## The five-point Cayley–Menger relation -/

/-- The determinant of the symmetric matrix `[[a, b, c, d], [b, e, f, g], [c, f, h, i], [d, g, i, j]]`. -/
noncomputable def gram4 (a b c d e f g h i j : ℝ) : ℝ :=
  a * e * h * j - a * e * i * i - a * f * f * j + a * f * i * g + a * g * f * i - a * g * h * g - b * b * h * j +
    b * b * i * i + b * f * c * j - b * f * i * d - b * g * c * i + b * g * h * d + c * b * f * j - c * b * i * g -
    c * e * c * j + c * e * i * d + c * g * c * g - c * g * f * d - d * b * f * i + d * b * h * g + d * e * c * i -
    d * e * h * d - d * f * c * g + d * f * f * d

/-- **Four vectors of `ℝ³` have a vanishing Gram determinant.** -/
theorem q4_gram4 (A B C E : R3) :
    gram4 ⟪A, A⟫ ⟪A, B⟫ ⟪A, C⟫ ⟪A, E⟫ ⟪B, B⟫ ⟪B, C⟫ ⟪B, E⟫ ⟪C, C⟫ ⟪C, E⟫ ⟪E, E⟫ = 0 := by
  simp only [gram4, inner_eq]
  ring

set_option maxHeartbeats 2000000 in
/-- **The quadratic of the cross diagonal** (the five points `0, A, B, C, E` with `|A - B| = |B - C| = |C - E| = 2`,
`|A - E| = 3.01`): `q(X) = 0` for `X = |B - E|²`, with the polynomials `cayleytr6u`, `cayleyR6u` of the list. -/
theorem q4_cayley (A B C E : R3) (hAB : ‖A - B‖ ^ 2 = 4) (hBC : ‖B - C‖ ^ 2 = 4)
    (hAE : ‖A - E‖ ^ 2 = 3.01 * 3.01) (hCE : ‖C - E‖ ^ 2 = 4) :
    Ineq.ups_x (‖A‖ ^ 2) (‖C‖ ^ 2) (‖A - C‖ ^ 2) * (‖B - E‖ ^ 2 - 3.01 * 3.01) ^ 2 +
      (2 * (3.01 * 3.01) * Ineq.ups_x (‖A‖ ^ 2) (‖C‖ ^ 2) (‖A - C‖ ^ 2) +
        Ineq.cayleytr6u (‖B‖ ^ 2) (‖A‖ ^ 2) (‖C‖ ^ 2) (‖A - C‖ ^ 2) 4 (‖E‖ ^ 2)) * (‖B - E‖ ^ 2 - 3.01 * 3.01) +
      Ineq.cayleyR6u (‖B‖ ^ 2) (‖A‖ ^ 2) (‖C‖ ^ 2) (‖A - C‖ ^ 2) 4 (‖E‖ ^ 2) = 0 := by
  have g := q4_gram4 A B C E
  have pol : ∀ P Q : R3, ⟪P, Q⟫ = (‖P‖ ^ 2 + ‖Q‖ ^ 2 - ‖P - Q‖ ^ 2) / 2 := fun P Q => by
    rw [norm_sub_sq_real]
    ring
  rw [pol A B, pol A C, pol A E, pol B C, pol B E, pol C E, real_inner_self_eq_norm_sq A,
    real_inner_self_eq_norm_sq B, real_inner_self_eq_norm_sq C, real_inner_self_eq_norm_sq E, hAB, hAE, hBC,
    hCE] at g
  simp only [gram4] at g
  unfold Ineq.ups_x Ineq.cayleytr6u Ineq.cayleyR6u
  linear_combination (-16 : ℝ) * g

end Kepler

#print axioms Kepler.q4_gram4
#print axioms Kepler.q4_cayley
