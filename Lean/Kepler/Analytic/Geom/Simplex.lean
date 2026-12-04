import Kepler.Statement
import Kepler.Ineq.Functions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-!
# Section 2 of the text: simplices (Lemma `CM`, the algebraic parts)

* Coordinates of `ℝ³`: `inner_eq`, `norm_sq_eq`, `dist_sq_eq`; the determinant `det3`.
* For three vectors `a, b, c` (the edges `v₁ - v₀`, `v₂ - v₀`, `v₃ - v₀` of a simplex) the squared edge lengths
  `x₁, …, x₆` (`sx a b c`), and the identities of Lemma `CM`: `Δ = 4 det(a, b, c)²` (`delta_eq`), `υ(x₁, x₂, x₆) =
  4 (|a|²|b|² - ⟨a, b⟩²)` (`ups_eq`), `Δ₄ = 4 (|a|² ⟨b, c⟩ - ⟨a, b⟩⟨a, c⟩)` (`delta4_eq`), and
  `υ(x₁, x₂, x₆) υ(x₁, x₃, x₅) - Δ₄² = 4 x₁ Δ` (`ups_ups_sub`).
* The dihedral angle `dihV a b c` along the edge `a`: the angle between the components of `b` and `c` orthogonal
  to `a`. **`dihV_eq_dihatn`**: if `Δ > 0`, it is the function `dihatn_x` of the list.
-/

namespace Kepler

open scoped Real RealInnerProductSpace
open InnerProductGeometry

/-! ## Coordinates -/

theorem inner_eq (x y : R3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

theorem norm_sq_eq (x : R3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

theorem dist_sq_eq (x y : R3) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  simp only [PiLp.sub_apply]

/-- The determinant of three vectors of `ℝ³`. -/
def det3 (a b c : R3) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-! ## The squared edge lengths of a simplex -/

/-- The squared edge lengths `(x₁, …, x₆)` of the simplex `{0, a, b, c}`, numbered as in the text: `x₁, x₂, x₃` the
edges from `0`, and `x₄, x₅, x₆` the opposite edges `bc`, `ac`, `ab`. -/
structure SX where
  x1 : ℝ
  x2 : ℝ
  x3 : ℝ
  x4 : ℝ
  x5 : ℝ
  x6 : ℝ

noncomputable def sx (a b c : R3) : SX :=
  ⟨‖a‖ ^ 2, ‖b‖ ^ 2, ‖c‖ ^ 2, ‖c - b‖ ^ 2, ‖c - a‖ ^ 2, ‖b - a‖ ^ 2⟩

/-- `Δ` of the list at a tuple. -/
noncomputable def SX.delta (x : SX) : ℝ := Ineq.delta_x x.x1 x.x2 x.x3 x.x4 x.x5 x.x6
noncomputable def SX.delta4 (x : SX) : ℝ := Ineq.delta_x4 x.x1 x.x2 x.x3 x.x4 x.x5 x.x6

/-- `υ(a, b, c) = 2ab + 2bc + 2ca - a² - b² - c²` (sixteen times the squared area of a triangle with the squared
sides `a, b, c`). -/
def ups (a b c : ℝ) : ℝ := 2 * a * b + 2 * b * c + 2 * c * a - a ^ 2 - b ^ 2 - c ^ 2

theorem ups_eq_list (a b c : ℝ) : ups a b c = Ineq.ups_x a b c := by
  unfold ups Ineq.ups_x
  ring

/-- The coordinates of `a, b, c` (nine numbers). -/
private theorem sub_coords (x y : R3) (i : Fin 3) : (x - y) i = x i - y i := by simp

theorem sx_coords (a b c : R3) :
    sx a b c = ⟨a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2, b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2, c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2,
      (c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2 + (c 2 - b 2) ^ 2, (c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2 + (c 2 - a 2) ^ 2,
      (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2⟩ := by
  simp only [sx, norm_sq_eq, sub_coords]

/-- **Cayley–Menger**: `Δ = 4 det(a, b, c)²` (so `Δ = 144 vol²`). -/
theorem delta_eq (a b c : R3) : (sx a b c).delta = 4 * det3 a b c ^ 2 := by
  rw [sx_coords]
  simp only [SX.delta, Ineq.delta_x, det3]
  ring

theorem delta_nonneg (a b c : R3) : 0 ≤ (sx a b c).delta := by
  rw [delta_eq]
  positivity

/-- `Δ₄ = 4 (|a|² ⟨b, c⟩ - ⟨a, b⟩ ⟨a, c⟩)`. -/
theorem delta4_eq (a b c : R3) : (sx a b c).delta4 = 4 * (‖a‖ ^ 2 * ⟪b, c⟫ - ⟪a, b⟫ * ⟪a, c⟫) := by
  rw [sx_coords, norm_sq_eq, inner_eq, inner_eq, inner_eq]
  simp only [SX.delta4, Ineq.delta_x4]
  ring

/-- `υ(x₁, x₂, x₆) = 4 (|a|² |b|² - ⟨a, b⟩²)`. -/
theorem ups_eq (a b c : R3) :
    ups (sx a b c).x1 (sx a b c).x2 (sx a b c).x6 = 4 * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) := by
  rw [sx_coords, norm_sq_eq, norm_sq_eq, inner_eq]
  simp only [ups]
  ring

/-- `υ(x₁, x₃, x₅) = 4 (|a|² |c|² - ⟨a, c⟩²)`. -/
theorem ups_eq' (a b c : R3) :
    ups (sx a b c).x1 (sx a b c).x3 (sx a b c).x5 = 4 * (‖a‖ ^ 2 * ‖c‖ ^ 2 - ⟪a, c⟫ ^ 2) := by
  rw [sx_coords, norm_sq_eq, norm_sq_eq, inner_eq]
  simp only [ups]
  ring

/-- **`υ(x₁, x₂, x₆) υ(x₁, x₃, x₅) - Δ₄² = 4 x₁ Δ`** (a polynomial identity). -/
theorem ups_ups_sub (x1 x2 x3 x4 x5 x6 : ℝ) :
    ups x1 x2 x6 * ups x1 x3 x5 - Ineq.delta_x4 x1 x2 x3 x4 x5 x6 ^ 2 =
      4 * x1 * Ineq.delta_x x1 x2 x3 x4 x5 x6 := by
  simp only [ups, Ineq.delta_x4, Ineq.delta_x]
  ring

/-! ## The dihedral angle -/

/-- The component of `b` orthogonal to `a`. -/
noncomputable def perpTo (a b : R3) : R3 := b - (⟪a, b⟫ / ‖a‖ ^ 2) • a

theorem inner_perpTo (a b c : R3) (ha : a ≠ 0) :
    ⟪perpTo a b, perpTo a c⟫ = (‖a‖ ^ 2 * ⟪b, c⟫ - ⟪a, b⟫ * ⟪a, c⟫) / ‖a‖ ^ 2 := by
  have h : ‖a‖ ^ 2 ≠ 0 := by positivity
  simp only [perpTo, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm a b, RCLike.conj_to_real]
  field_simp
  ring

theorem norm_perpTo_sq (a b : R3) (ha : a ≠ 0) :
    ‖perpTo a b‖ ^ 2 = (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) / ‖a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_perpTo a b b ha, real_inner_self_eq_norm_sq]
  ring

/-- The dihedral angle of the simplex `{0, a, b, c}` along the edge `0a`: the angle between the components of
`b` and `c` orthogonal to `a`. -/
noncomputable def dihV (a b c : R3) : ℝ := angle (perpTo a b) (perpTo a c)

/-- **The dihedral angle by the arc tangent** (Lemma `CM` (3)): if `Δ > 0`, then `dihV a b c` is the function
`dihatn_x` of the list. -/
theorem dihV_eq_dihatn (a b c : R3) (hΔ : 0 < (sx a b c).delta) :
    dihV a b c = Ineq.dihatn_x (sx a b c).x1 (sx a b c).x2 (sx a b c).x3 (sx a b c).x4 (sx a b c).x5
      (sx a b c).x6 := by
  set x := sx a b c with hx
  have ha : a ≠ 0 := by
    rintro rfl
    have := delta_eq 0 b c
    rw [show det3 0 b c = 0 by simp [det3]] at this
    rw [← hx] at this
    linarith [this]
  have hx1 : x.x1 = ‖a‖ ^ 2 := rfl
  have hx1pos : 0 < x.x1 := by rw [hx1]; positivity
  -- the two areas and their product
  have hU : ups x.x1 x.x2 x.x6 * ups x.x1 x.x3 x.x5 - x.delta4 ^ 2 = 4 * x.x1 * x.delta :=
    ups_ups_sub _ _ _ _ _ _
  have hu1 := ups_eq a b c
  have hu2 := ups_eq' a b c
  rw [← hx] at hu1 hu2
  have hu1n : 0 ≤ ups x.x1 x.x2 x.x6 := by
    rw [hu1]
    have := real_inner_mul_inner_self_le a b
    have h2 : ⟪a, b⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
      have := abs_real_inner_le_norm a b
      calc ⟪a, b⟫ ^ 2 = |⟪a, b⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (‖a‖ * ‖b‖) ^ 2 := by gcongr
        _ = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by ring
    linarith
  have hu2n : 0 ≤ ups x.x1 x.x3 x.x5 := by
    rw [hu2]
    have h2 : ⟪a, c⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖c‖ ^ 2 := by
      have := abs_real_inner_le_norm a c
      calc ⟪a, c⟫ ^ 2 = |⟪a, c⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (‖a‖ * ‖c‖) ^ 2 := by gcongr
        _ = ‖a‖ ^ 2 * ‖c‖ ^ 2 := by ring
    linarith
  have hprod : x.delta4 ^ 2 < ups x.x1 x.x2 x.x6 * ups x.x1 x.x3 x.x5 := by
    have : 0 < 4 * x.x1 * x.delta := by positivity
    linarith
  have hu1p : 0 < ups x.x1 x.x2 x.x6 := by
    rcases hu1n.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hprod
      nlinarith [sq_nonneg x.delta4]
  have hu2p : 0 < ups x.x1 x.x3 x.x5 := by
    rcases hu2n.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hprod
      nlinarith [sq_nonneg x.delta4]
  -- the cosine of the dihedral angle
  set P := ups x.x1 x.x2 x.x6 * ups x.x1 x.x3 x.x5 with hP
  have hPpos : 0 < P := mul_pos hu1p hu2p
  have hcos : ⟪perpTo a b, perpTo a c⟫ / (‖perpTo a b‖ * ‖perpTo a c‖) = x.delta4 / Real.sqrt P := by
    have hn1 : ‖perpTo a b‖ = Real.sqrt (ups x.x1 x.x2 x.x6) / (2 * ‖a‖) := by
      rw [← Real.sqrt_sq (norm_nonneg (perpTo a b)), norm_perpTo_sq a b ha, hu1]
      rw [show 4 * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) = (2 * ‖a‖) ^ 2 * ((‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) /
        ‖a‖ ^ 2) by field_simp; ring]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      field_simp
    have hn2 : ‖perpTo a c‖ = Real.sqrt (ups x.x1 x.x3 x.x5) / (2 * ‖a‖) := by
      rw [← Real.sqrt_sq (norm_nonneg (perpTo a c)), norm_perpTo_sq a c ha, hu2]
      rw [show 4 * (‖a‖ ^ 2 * ‖c‖ ^ 2 - ⟪a, c⟫ ^ 2) = (2 * ‖a‖) ^ 2 * ((‖a‖ ^ 2 * ‖c‖ ^ 2 - ⟪a, c⟫ ^ 2) /
        ‖a‖ ^ 2) by field_simp; ring]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      field_simp
    have hd4 : x.delta4 = 4 * (‖a‖ ^ 2 * ⟪b, c⟫ - ⟪a, b⟫ * ⟪a, c⟫) := delta4_eq a b c
    rw [inner_perpTo a b c ha, hn1, hn2, hd4, hP, Real.sqrt_mul hu1n]
    have hs1 : 0 < Real.sqrt (ups x.x1 x.x2 x.x6) := Real.sqrt_pos.mpr hu1p
    have hs2 : 0 < Real.sqrt (ups x.x1 x.x3 x.x5) := Real.sqrt_pos.mpr hu2p
    have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
    field_simp
    ring
  -- the cosine lies in `(-1, 1)`
  set cs := x.delta4 / Real.sqrt P with hcs
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hPpos
  have hcs2 : cs ^ 2 < 1 := by
    rw [hcs, div_pow, Real.sq_sqrt hPpos.le, div_lt_one hPpos]
    exact hprod
  have hcs_mem : cs ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (cs + 1), sq_nonneg (cs - 1)]
  -- `arccos cs = π / 2 - arctan (Δ₄ / √(4 x₁ Δ))`
  have h1cs : 1 - cs ^ 2 = 4 * x.x1 * x.delta / P := by
    rw [hcs, div_pow, Real.sq_sqrt hPpos.le]
    field_simp
    linarith [hU]
  have hratio : cs / Real.sqrt (1 - cs ^ 2) = x.delta4 / Real.sqrt (4 * x.x1 * x.delta) := by
    rw [h1cs, Real.sqrt_div (by positivity), hcs]
    have h4 : 0 < Real.sqrt (4 * x.x1 * x.delta) := Real.sqrt_pos.mpr (by positivity)
    field_simp
  unfold dihV angle
  rw [hcos, Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_eq_arctan hcs_mem, hratio]
  simp only [Ineq.dihatn_x, SX.delta4, SX.delta] at *
  rw [neg_div, Real.arctan_neg]
  ring

end Kepler
