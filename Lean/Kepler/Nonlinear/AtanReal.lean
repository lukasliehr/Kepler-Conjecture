import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# (C1) Nonlinear inequalities: the facts about the arc tangent that the checker uses

* `arctan_sub_atanPoly_le`: the series of the arc tangent with its remainder,
  `|atan τ - Σ_{i ≤ K} (-1)^i τ^(2i+1) / (2i+1)| ≤ τ^(2K+3) / (2K+3)` for `τ ≥ 0`;
* `abs_arctan_sub_self_le`: `|atan w - w| ≤ |w|³ / 3`;
* `abs_arctan_sub_arctan_le`: `|atan a - atan b| ≤ |a - b|`;
* `arctan_taylor2`: the polynomial of degree two of the arc tangent at a point `m`, with the remainder that
  `opAtan` adds to the error of a model.
-/

namespace Kepler.Nonlinear

open Real Finset

/-- The partial sum of the series of the arc tangent. -/
noncomputable def atanPoly (K : ℕ) (τ : ℝ) : ℝ :=
  ∑ i ∈ range (K + 1), (-1 : ℝ) ^ i * τ ^ (2 * i + 1) / (2 * i + 1)

theorem atanPoly_zero (K : ℕ) : atanPoly K 0 = 0 := by
  unfold atanPoly
  refine Finset.sum_eq_zero (fun i _ => ?_)
  simp

theorem hasDerivAt_atanPoly (K : ℕ) (τ : ℝ) :
    HasDerivAt (atanPoly K) (∑ i ∈ range (K + 1), (-τ ^ 2) ^ i) τ := by
  have h : ∀ i ∈ range (K + 1),
      HasDerivAt (fun τ : ℝ => (-1 : ℝ) ^ i * τ ^ (2 * i + 1) / (2 * i + 1)) ((-τ ^ 2) ^ i) τ := by
    intro i _
    have h1 := ((hasDerivAt_pow (2 * i + 1) τ).const_mul ((-1 : ℝ) ^ i)).div_const ((2 : ℝ) * i + 1)
    have hne : ((2 : ℝ) * i + 1) ≠ 0 := by positivity
    have e2 : (-τ ^ 2) ^ i = (-1 : ℝ) ^ i * τ ^ (2 * i) := by rw [neg_pow, ← pow_mul]
    have e : (-1 : ℝ) ^ i * (((2 * i + 1 : ℕ) : ℝ) * τ ^ (2 * i + 1 - 1)) / ((2 : ℝ) * i + 1) = (-τ ^ 2) ^ i := by
      rw [e2, Nat.add_sub_cancel]
      push_cast
      field_simp
    rw [e] at h1
    exact h1
  exact HasDerivAt.fun_sum h

theorem geom_neg_sq (K : ℕ) (τ : ℝ) :
    ∑ i ∈ range (K + 1), (-τ ^ 2) ^ i = (1 - (-τ ^ 2) ^ (K + 1)) / (1 + τ ^ 2) := by
  have hne : (1 + τ ^ 2) ≠ 0 := by positivity
  have h := geom_sum_mul (-τ ^ 2) (K + 1)
  rw [eq_div_iff hne]
  linarith

/-- **The series of the arc tangent**, with its remainder. -/
theorem arctan_sub_atanPoly_le (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    |arctan τ - atanPoly K τ| ≤ τ ^ (2 * K + 3) / (2 * K + 3) := by
  have hpos : (0 : ℝ) < 2 * K + 3 := by positivity
  -- the derivative of the remainder
  have hR : ∀ x : ℝ, HasDerivAt (fun x => arctan x - atanPoly K x) ((-x ^ 2) ^ (K + 1) / (1 + x ^ 2)) x := by
    intro x
    have h := (hasDerivAt_arctan x).sub (hasDerivAt_atanPoly K x)
    have e : 1 / (1 + x ^ 2) - ∑ i ∈ range (K + 1), (-x ^ 2) ^ i = (-x ^ 2) ^ (K + 1) / (1 + x ^ 2) := by
      rw [geom_neg_sq]
      have hne : (1 + x ^ 2) ≠ 0 := by positivity
      field_simp
      ring
    rw [e] at h
    exact h
  have hP : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ (2 * K + 3) / (2 * K + 3)) (x ^ (2 * K + 2)) x := by
    intro x
    have h := (hasDerivAt_pow (2 * K + 3) x).div_const ((2 : ℝ) * K + 3)
    have e : ((2 * K + 3 : ℕ) : ℝ) * x ^ (2 * K + 3 - 1) / ((2 : ℝ) * K + 3) = x ^ (2 * K + 2) := by
      rw [show 2 * K + 3 - 1 = 2 * K + 2 by omega]
      push_cast
      field_simp
    rw [e] at h
    exact h
  have hbd : ∀ x : ℝ, |(-x ^ 2) ^ (K + 1) / (1 + x ^ 2)| ≤ x ^ (2 * K + 2) := by
    intro x
    have h1 : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    have e : |(-x ^ 2) ^ (K + 1)| = x ^ (2 * K + 2) := by
      rw [abs_pow, abs_neg, abs_of_nonneg (sq_nonneg x), ← pow_mul, show 2 * (K + 1) = 2 * K + 2 by ring]
    rw [abs_div, e, abs_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2)]
    exact div_le_self (by rw [show 2 * K + 2 = 2 * (K + 1) by ring, pow_mul]; positivity) h1
  have hG1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ (2 * K + 3) / (2 * K + 3) - (arctan x - atanPoly K x))
      (x ^ (2 * K + 2) - (-x ^ 2) ^ (K + 1) / (1 + x ^ 2)) x := fun x => (hP x).sub (hR x)
  have hG2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ (2 * K + 3) / (2 * K + 3) + (arctan x - atanPoly K x))
      (x ^ (2 * K + 2) + (-x ^ 2) ^ (K + 1) / (1 + x ^ 2)) x := fun x => (hP x).add (hR x)
  have hm1 : Monotone (fun x : ℝ => x ^ (2 * K + 3) / (2 * K + 3) - (arctan x - atanPoly K x)) := by
    refine monotone_of_deriv_nonneg (fun x => (hG1 x).differentiableAt) (fun x => ?_)
    rw [(hG1 x).deriv]
    have := abs_le.mp (hbd x)
    linarith
  have hm2 : Monotone (fun x : ℝ => x ^ (2 * K + 3) / (2 * K + 3) + (arctan x - atanPoly K x)) := by
    refine monotone_of_deriv_nonneg (fun x => (hG2 x).differentiableAt) (fun x => ?_)
    rw [(hG2 x).deriv]
    have := abs_le.mp (hbd x)
    linarith
  have h1 := hm1 hτ
  have h2 := hm2 hτ
  simp only [arctan_zero, atanPoly_zero, sub_self, sub_zero, add_zero] at h1 h2
  rw [zero_pow (by omega), zero_div] at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem atanPoly_zero_order (w : ℝ) : atanPoly 0 w = w := by
  simp [atanPoly]

/-- `|atan w - w| ≤ |w|³ / 3`. -/
theorem abs_arctan_sub_self_le (w : ℝ) : |arctan w - w| ≤ |w| ^ 3 / 3 := by
  have key : ∀ v : ℝ, 0 ≤ v → |arctan v - v| ≤ v ^ 3 / 3 := by
    intro v hv
    have h := arctan_sub_atanPoly_le 0 hv
    rw [atanPoly_zero_order] at h
    norm_num at h
    exact h
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg hw]
    exact key w hw
  · have h := key (-w) (by linarith)
    rw [arctan_neg, show -arctan w - -w = -(arctan w - w) by ring, abs_neg] at h
    rw [abs_of_nonpos hw]
    exact h

/-- The arc tangent does not increase distances. -/
theorem abs_arctan_sub_arctan_le (a b : ℝ) : |arctan a - arctan b| ≤ |a - b| := by
  have hm : Monotone (fun x : ℝ => x - arctan x) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x - arctan x) (1 - 1 / (1 + x ^ 2)) x :=
      fun x => (hasDerivAt_id x).sub (hasDerivAt_arctan x)
    refine monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) (fun x => ?_)
    rw [(hd x).deriv]
    have h1 : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    have : 1 / (1 + x ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact h1
    linarith
  rcases le_total a b with hab | hab
  · have h1 := hm hab
    have h2 := arctan_mono hab
    simp only at h1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h1 := hm hab
    have h2 := arctan_mono hab
    simp only at h1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- **The polynomial of degree two of the arc tangent at `m`.** With `w = (u - m) / (1 + m u)` the difference
`atan u - atan m` is `atan w`, and `w` differs from `(u - m) / (1 + m²) - m (u - m)² / (1 + m²)²` by
`m² (u - m)³ / ((1 + m²)² (1 + m u))`. -/
theorem arctan_taylor2 {u m h : ℝ} (hh : |u - m| ≤ h) (hden : 0 < 1 + m ^ 2 - |m| * h) :
    |arctan u - (arctan m + (u - m) / (1 + m ^ 2) - m * (u - m) ^ 2 / (1 + m ^ 2) ^ 2)| ≤
      (h / (1 + m ^ 2 - |m| * h)) ^ 3 / 3 + m ^ 2 * h ^ 3 / ((1 + m ^ 2) ^ 2 * (1 + m ^ 2 - |m| * h)) := by
  set d := u - m with hd
  set q := 1 + m ^ 2 with hq
  set den := q - |m| * h with hdn
  have hq1 : (1 : ℝ) ≤ q := by rw [hq]; nlinarith [sq_nonneg m]
  have hqpos : 0 < q := by linarith
  have hh0 : 0 ≤ h := le_trans (abs_nonneg _) hh
  have hmd : |m * d| ≤ |m| * h := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  have hD : den ≤ q + m * d := by
    have := (abs_le.mp hmd).1
    rw [hdn]
    linarith
  have hDpos : 0 < q + m * d := lt_of_lt_of_le hden hD
  have hmu : 1 + m * u = q + m * d := by rw [hq, hd]; ring
  -- the difference of the arc tangents
  have hw : arctan u - arctan m = arctan (d / (q + m * d)) := by
    have hlt : u * (-m) < 1 := by nlinarith
    have h := arctan_add hlt
    rw [arctan_neg] at h
    rw [show u + -m = d by rw [hd]; ring, show 1 - u * (-m) = q + m * d by rw [hq, hd]; ring] at h
    linarith
  set w := d / (q + m * d) with hwd
  have hwabs : |w| ≤ h / den := by
    rw [hwd, abs_div, abs_of_pos hDpos]
    calc |d| / (q + m * d) ≤ h / (q + m * d) := div_le_div_of_nonneg_right hh hDpos.le
      _ ≤ h / den := div_le_div_of_nonneg_left hh0 hden hD
  have h1 : |arctan w - w| ≤ (h / den) ^ 3 / 3 := by
    refine (abs_arctan_sub_self_le w).trans ?_
    have : |w| ^ 3 ≤ (h / den) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hwabs 3
    linarith
  have h2 : |w - (d / q - m * d ^ 2 / q ^ 2)| ≤ m ^ 2 * h ^ 3 / (q ^ 2 * den) := by
    have hq0 : q ≠ 0 := hqpos.ne'
    have hD0 : q + m * d ≠ 0 := hDpos.ne'
    have e : w - (d / q - m * d ^ 2 / q ^ 2) = m ^ 2 * d ^ 3 / (q ^ 2 * (q + m * d)) := by
      rw [hwd]
      generalize hDg : q + m * d = Dg at hD0 ⊢
      have hDg' : Dg = q + m * d := hDg.symm
      field_simp
      rw [hDg']
      ring
    rw [e, abs_div, abs_mul, abs_of_nonneg (sq_nonneg m), abs_pow,
      abs_of_pos (by positivity : 0 < q ^ 2 * (q + m * d))]
    have hd3 : |d| ^ 3 ≤ h ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hh 3
    calc m ^ 2 * |d| ^ 3 / (q ^ 2 * (q + m * d)) ≤ m ^ 2 * h ^ 3 / (q ^ 2 * (q + m * d)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hd3 (sq_nonneg m)
      _ ≤ m ^ 2 * h ^ 3 / (q ^ 2 * den) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hD (by positivity)
  have e : arctan u - (arctan m + d / q - m * d ^ 2 / q ^ 2) =
      (arctan w - w) + (w - (d / q - m * d ^ 2 / q ^ 2)) := by
    have := hw
    linarith
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end Kepler.Nonlinear
