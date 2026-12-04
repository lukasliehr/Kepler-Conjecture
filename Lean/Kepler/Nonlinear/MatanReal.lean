import Kepler.Nonlinear.AtanReal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# (C1) Nonlinear inequalities: the function `matan`

`matan x` is `atan (√x) / √x` for `x > 0`, `1` at `0` and `artanh (√(-x)) / √(-x)` for `x < 0` (the definition
of Flyspeck). For `|x| < 1` it is the sum of the series `Σ (-x)^i / (2 i + 1)`.

* `matan_pos_sub_le`, `matan_neg_sub_le`: the partial sums with their remainders;
* `matan_series_bound`: for `|x| ≤ 1/8` the partial sum with `K + 1` terms is within `1 / (8^K · 7 · (2 K + 3))`
  of `matan x`. This is the bound that the checker adds to the error of a model (`opMatan`).
-/

namespace Kepler.Nonlinear

open Real Finset

/-- The number `h₋` of the text (Section 1). -/
noncomputable def hminus : ℝ := 1.2317544220903043901

/-- **The function `matan`.** -/
noncomputable def matan (x : ℝ) : ℝ :=
  if x = 0 then 1
  else if 0 < x then arctan (sqrt x) / sqrt x
  else (1 / 2) * log ((1 + sqrt (-x)) / (1 - sqrt (-x))) / sqrt (-x)

/-- The partial sum of the series of `matan`. -/
noncomputable def matanPoly (K : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range (K + 1), (-x) ^ i / (2 * i + 1)

theorem matan_zero : matan 0 = 1 := by
  unfold matan
  rw [if_pos rfl]

theorem matan_of_pos {x : ℝ} (hx : 0 < x) : matan x = arctan (sqrt x) / sqrt x := by
  unfold matan
  rw [if_neg hx.ne', if_pos hx]

theorem matan_of_neg {x : ℝ} (hx : x < 0) :
    matan x = (1 / 2) * log ((1 + sqrt (-x)) / (1 - sqrt (-x))) / sqrt (-x) := by
  unfold matan
  rw [if_neg hx.ne, if_neg (not_lt.mpr hx.le)]

theorem matanPoly_zero (K : ℕ) : matanPoly K 0 = 1 := by
  unfold matanPoly
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [neg_zero, zero_pow hi, zero_div]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos K)) h

/-! ## Positive arguments -/

theorem matan_pos_sub_le (K : ℕ) {x : ℝ} (hx : 0 < x) :
    |matan x - matanPoly K x| ≤ x ^ (K + 1) / (2 * K + 3) := by
  have hs : 0 < sqrt x := sqrt_pos.mpr hx
  have hx2 : sqrt x ^ 2 = x := sq_sqrt hx.le
  have e2 : matanPoly K x = atanPoly K (sqrt x) / sqrt x := by
    unfold matanPoly atanPoly
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e : (-x) ^ i = (-1 : ℝ) ^ i * x ^ i := neg_pow x i
    have e' : sqrt x ^ (2 * i + 1) = x ^ i * sqrt x := by rw [pow_succ, pow_mul, hx2]
    rw [e, e']
    field_simp
  rw [matan_of_pos hx, e2, ← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  have h := arctan_sub_atanPoly_le K hs.le
  have e3 : sqrt x ^ (2 * K + 3) = x ^ (K + 1) * sqrt x := by
    rw [show 2 * K + 3 = 2 * (K + 1) + 1 by ring, pow_succ, pow_mul, hx2]
  rw [e3] at h
  calc |arctan (sqrt x) - atanPoly K (sqrt x)| ≤ x ^ (K + 1) * sqrt x / (2 * K + 3) := h
    _ = x ^ (K + 1) / (2 * K + 3) * sqrt x := by ring

/-! ## Negative arguments -/

/-- A function with a derivative that is not negative on an interval does not decrease on it. -/
theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) (h0 : ∀ t ∈ Set.Icc a b, 0 ≤ f' t) : f a ≤ f b := by
  have hm : MonotoneOn f (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv]
      exact h0 t ⟨ht.1.le, ht.2.le⟩
  exact hm ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab

/-- The partial sum of the series of the inverse hyperbolic tangent. -/
noncomputable def atanhPoly (K : ℕ) (t : ℝ) : ℝ := ∑ i ∈ range (K + 1), t ^ (2 * i + 1) / (2 * i + 1)

theorem atanhPoly_zero (K : ℕ) : atanhPoly K 0 = 0 := by
  unfold atanhPoly
  refine Finset.sum_eq_zero (fun i _ => ?_)
  simp

theorem hasDerivAt_atanhPoly (K : ℕ) (t : ℝ) :
    HasDerivAt (atanhPoly K) (∑ i ∈ range (K + 1), (t ^ 2) ^ i) t := by
  have h : ∀ i ∈ range (K + 1),
      HasDerivAt (fun t : ℝ => t ^ (2 * i + 1) / (2 * i + 1)) ((t ^ 2) ^ i) t := by
    intro i _
    have h1 := (hasDerivAt_pow (2 * i + 1) t).div_const ((2 : ℝ) * i + 1)
    have hne : ((2 : ℝ) * i + 1) ≠ 0 := by positivity
    have e : ((2 * i + 1 : ℕ) : ℝ) * t ^ (2 * i + 1 - 1) / ((2 : ℝ) * i + 1) = (t ^ 2) ^ i := by
      rw [Nat.add_sub_cancel, ← pow_mul]
      push_cast
      field_simp
    rw [e] at h1
    exact h1
  exact HasDerivAt.fun_sum h

/-- The remainder of the series of the inverse hyperbolic tangent on `[0, 1)`. -/
theorem artanh_sub_poly (K : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 ≤ (1 / 2) * log ((1 + s) / (1 - s)) - atanhPoly K s ∧
      (1 / 2) * log ((1 + s) / (1 - s)) - atanhPoly K s ≤ s ^ (2 * K + 3) / ((2 * K + 3) * (1 - s ^ 2)) := by
  have hpos : (0 : ℝ) < 2 * K + 3 := by positivity
  have hC : 0 < 1 - s ^ 2 := by nlinarith
  -- the function and its derivative on `[0, s]`
  set f : ℝ → ℝ := fun t => (1 / 2) * (log (1 + t) - log (1 - t)) - atanhPoly K t with hf
  have hfd : ∀ t ∈ Set.Icc 0 s, HasDerivAt f (t ^ (2 * K + 2) / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : (1 + t) ≠ 0 := by linarith [ht.1]
    have h2 : (1 - t) ≠ 0 := by linarith [ht.2]
    have h3 : (1 - t ^ 2) ≠ 0 := by
      have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      exact this.ne'
    have d1 : HasDerivAt (fun t : ℝ => log (1 + t)) (1 / (1 + t)) t := ((hasDerivAt_id t).const_add 1).log h1
    have d2 : HasDerivAt (fun t : ℝ => log (1 - t)) (-1 / (1 - t)) t := ((hasDerivAt_id t).const_sub 1).log h2
    have d3 := ((d1.sub d2).const_mul (1 / 2 : ℝ)).sub (hasDerivAt_atanhPoly K t)
    have hg := geom_sum_mul (t ^ 2) (K + 1)
    have e : (1 / 2 : ℝ) * (1 / (1 + t) - -1 / (1 - t)) - ∑ i ∈ range (K + 1), (t ^ 2) ^ i =
        t ^ (2 * K + 2) / (1 - t ^ 2) := by
      have hsum : ∑ i ∈ range (K + 1), (t ^ 2) ^ i = (1 - (t ^ 2) ^ (K + 1)) / (1 - t ^ 2) := by
        rw [eq_div_iff h3]
        linarith
      rw [hsum, ← pow_mul, show 2 * (K + 1) = 2 * K + 2 by ring]
      have h3' : (1 - t ^ 2) = (1 + t) * (1 - t) := by ring
      rw [h3']
      field_simp
      ring
    rw [e] at d3
    exact d3
  have hlog : (1 / 2) * log ((1 + s) / (1 - s)) - atanhPoly K s = f s := by
    rw [hf]
    show _ = (1 / 2) * (log (1 + s) - log (1 - s)) - atanhPoly K s
    rw [log_div (by linarith) (by linarith)]
  have hf0 : f 0 = 0 := by
    rw [hf]
    show (1 / 2) * (log (1 + 0) - log (1 - 0)) - atanhPoly K 0 = 0
    rw [atanhPoly_zero]
    simp
  rw [hlog]
  constructor
  · have h := le_of_hasDerivAt_nonneg hs0 hfd (fun t ht => by
      have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h4 : (0 : ℝ) ≤ t ^ (2 * K + 2) := by
        rw [show 2 * K + 2 = 2 * (K + 1) by ring, pow_mul]
        positivity
      positivity)
    rw [hf0] at h
    exact h
  · -- the difference of the bound and the function does not decrease
    have hP : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ (2 * K + 3) / ((2 * K + 3) * (1 - s ^ 2)))
        (t ^ (2 * K + 2) / (1 - s ^ 2)) t := by
      intro t
      have h := (hasDerivAt_pow (2 * K + 3) t).div_const (((2 : ℝ) * K + 3) * (1 - s ^ 2))
      have e : ((2 * K + 3 : ℕ) : ℝ) * t ^ (2 * K + 3 - 1) / (((2 : ℝ) * K + 3) * (1 - s ^ 2)) =
          t ^ (2 * K + 2) / (1 - s ^ 2) := by
        rw [show 2 * K + 3 - 1 = 2 * K + 2 by omega]
        push_cast
        field_simp
      rw [e] at h
      exact h
    have hG : ∀ t ∈ Set.Icc 0 s, HasDerivAt
        (fun t : ℝ => t ^ (2 * K + 3) / ((2 * K + 3) * (1 - s ^ 2)) - f t)
        (t ^ (2 * K + 2) / (1 - s ^ 2) - t ^ (2 * K + 2) / (1 - t ^ 2)) t :=
      fun t ht => (hP t).sub (hfd t ht)
    have h := le_of_hasDerivAt_nonneg hs0 hG (fun t ht => by
      have h5 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h6 : 1 - s ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h4 : (0 : ℝ) ≤ t ^ (2 * K + 2) := by
        rw [show 2 * K + 2 = 2 * (K + 1) by ring, pow_mul]
        positivity
      have := div_le_div_of_nonneg_left h4 hC h6
      linarith)
    simp only [hf0, sub_zero] at h
    rw [zero_pow (by omega), zero_div] at h
    linarith

theorem matan_neg_sub_le (K : ℕ) {x : ℝ} (hx : x < 0) (hx1 : -1 < x) :
    |matan x - matanPoly K x| ≤ (-x) ^ (K + 1) / ((2 * K + 3) * (1 - -x)) := by
  have hv : 0 < -x := by linarith
  have hs : 0 < sqrt (-x) := sqrt_pos.mpr hv
  have hs2 : sqrt (-x) ^ 2 = -x := sq_sqrt hv.le
  have hs1 : sqrt (-x) < 1 := by
    rw [show (1 : ℝ) = sqrt 1 by simp]
    exact sqrt_lt_sqrt hv.le (by linarith)
  have e2 : matanPoly K x = atanhPoly K (sqrt (-x)) / sqrt (-x) := by
    unfold matanPoly atanhPoly
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e' : sqrt (-x) ^ (2 * i + 1) = (-x) ^ i * sqrt (-x) := by rw [pow_succ, pow_mul, hs2]
    rw [e']
    field_simp
  obtain ⟨h1, h2⟩ := artanh_sub_poly K hs.le hs1
  have e3 : sqrt (-x) ^ (2 * K + 3) = (-x) ^ (K + 1) * sqrt (-x) := by
    rw [show 2 * K + 3 = 2 * (K + 1) + 1 by ring, pow_succ, pow_mul, hs2]
  rw [e3, hs2] at h2
  rw [matan_of_neg hx, e2, ← sub_div, abs_div, abs_of_pos hs, abs_of_nonneg h1, div_le_iff₀ hs]
  calc (1 / 2) * log ((1 + sqrt (-x)) / (1 - sqrt (-x))) - atanhPoly K (sqrt (-x))
      ≤ (-x) ^ (K + 1) * sqrt (-x) / ((2 * K + 3) * (1 - -x)) := h2
    _ = (-x) ^ (K + 1) / ((2 * K + 3) * (1 - -x)) * sqrt (-x) := by ring

/-! ## The bound of the checker -/

/-- **The series of `matan` on `[-1/8, 1/8]`.** -/
theorem matan_series_bound (K : ℕ) {x : ℝ} (hx : |x| ≤ 1 / 8) :
    |matan x - matanPoly K x| ≤ 1 / (8 ^ K * (7 * (2 * K + 3))) := by
  have hpos : (0 : ℝ) < 2 * K + 3 := by positivity
  have h8 : (0 : ℝ) < 8 ^ K := by positivity
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  rcases lt_trichotomy x 0 with hneg | hzero | hp
  · have hv : 0 < -x := by linarith
    have hv8 : -x ≤ 1 / 8 := by linarith
    refine (matan_neg_sub_le K hneg (by linarith)).trans ?_
    have hpow : (-x) ^ (K + 1) ≤ (1 / 8 : ℝ) ^ (K + 1) := pow_le_pow_left₀ hv.le hv8 (K + 1)
    have hden : (2 * (K : ℝ) + 3) * (7 / 8) ≤ (2 * K + 3) * (1 - -x) := by nlinarith
    calc (-x) ^ (K + 1) / ((2 * K + 3) * (1 - -x))
        ≤ (1 / 8 : ℝ) ^ (K + 1) / ((2 * K + 3) * (1 - -x)) :=
          div_le_div_of_nonneg_right hpow (by nlinarith)
      _ ≤ (1 / 8 : ℝ) ^ (K + 1) / ((2 * K + 3) * (7 / 8)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 1 / (8 ^ K * (7 * (2 * K + 3))) := by
          rw [pow_succ, one_div_pow]
          field_simp
  · rw [hzero, matan_zero, matanPoly_zero, sub_self, abs_zero]
    positivity
  · refine (matan_pos_sub_le K hp).trans ?_
    have hpow : x ^ (K + 1) ≤ (1 / 8 : ℝ) ^ (K + 1) := pow_le_pow_left₀ hp.le hu (K + 1)
    calc x ^ (K + 1) / (2 * K + 3) ≤ (1 / 8 : ℝ) ^ (K + 1) / (2 * K + 3) :=
          div_le_div_of_nonneg_right hpow hpos.le
      _ = 1 / (8 ^ K * (8 * (2 * K + 3))) := by
          rw [pow_succ, one_div_pow]
          field_simp
      _ ≤ 1 / (8 ^ K * (7 * (2 * K + 3))) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith) h8.le)

end Kepler.Nonlinear
