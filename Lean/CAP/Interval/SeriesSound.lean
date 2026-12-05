module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import CAP.Interval.Kernel
public import CAP.Interval.Series

/-!
# Power series: the sum, Horner's rule and the tail

For `α, β ≥ 1` the function `serF α β` is the sum of the series with the terms
`serTerm α β x i = (-1) ^ i * x ^ (2 * i) / serDen α β i`, where `serDen α β i = ∏ j < i, (2 * j + α) * (2 * j + β)`.

* `ser_tail`: if `2 x ^ 2 ≤ (2 N + α) (2 N + β)`, the partial sum with `N` terms differs from the sum by at most
  twice the term `N`: from there on every term is at most half of the term before it.
* `horR`, `horR_eq`: Horner's rule for the partial sum.
* `cos_eq_ser`, `sinc_eq_ser`: the series of the cosine and of `sin x / x`.
-/

@[expose] public section

namespace CAP.Interval

open Finset

/-! ## The series -/

theorem serK_pos {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (i : ℕ) : 0 < serK α β i := by
  show 0 < (2 * i + α) * (2 * i + β)
  exact Nat.mul_pos (by omega) (by omega)

theorem serK_mono (α β : ℕ) {i j : ℕ} (h : i ≤ j) : serK α β i ≤ serK α β j := by
  show (2 * i + α) * (2 * i + β) ≤ (2 * j + α) * (2 * j + β)
  exact Nat.mul_le_mul (by omega) (by omega)

/-- The denominator of the term `i`. -/
noncomputable def serDen (α β i : ℕ) : ℝ := ∏ j ∈ range i, (serK α β j : ℝ)

theorem serDen_pos {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (i : ℕ) : 0 < serDen α β i :=
  prod_pos fun j _ => by exact_mod_cast serK_pos hα hβ j

theorem serDen_succ (α β i : ℕ) : serDen α β (i + 1) = serDen α β i * serK α β i := prod_range_succ _ _

/-- The term `i` of the series. -/
noncomputable def serTerm (α β : ℕ) (x : ℝ) (i : ℕ) : ℝ := (-1) ^ i * x ^ (2 * i) / serDen α β i

/-- The sum of the series. -/
noncomputable def serF (α β : ℕ) (x : ℝ) : ℝ := ∑' i, serTerm α β x i

theorem abs_serTerm {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (x : ℝ) (i : ℕ) :
    |serTerm α β x i| = x ^ (2 * i) / serDen α β i := by
  have h0 : (0 : ℝ) ≤ x ^ (2 * i) := by rw [pow_mul]; positivity
  unfold serTerm
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (serDen_pos hα hβ i),
    abs_of_nonneg h0]

theorem abs_serTerm_succ {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (x : ℝ) (i : ℕ) :
    |serTerm α β x (i + 1)| = |serTerm α β x i| * (x ^ 2 / serK α β i) := by
  rw [abs_serTerm hα hβ, abs_serTerm hα hβ, serDen_succ]
  have h1 : (0 : ℝ) < serDen α β i := serDen_pos hα hβ i
  have h2 : (0 : ℝ) < (serK α β i : ℝ) := by exact_mod_cast serK_pos hα hβ i
  rw [show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
  field_simp

/-- A series whose terms from the index `N` on are bounded by `C 2 ^ (-j)` is summable, and its sum differs
from the partial sum with `N` terms by at most `2 C`. -/
theorem tail_geom {f : ℕ → ℝ} {N : ℕ} {C : ℝ} (h : ∀ j, |f (j + N)| ≤ C * (1 / 2) ^ j) :
    Summable f ∧ |∑' i, f i - ∑ i ∈ range N, f i| ≤ 2 * C := by
  have hg : Summable (fun j : ℕ => C * (1 / 2 : ℝ) ^ j) := summable_geometric_two.mul_left C
  have hs : Summable (fun j => f (j + N)) :=
    Summable.of_norm_bounded hg (fun j => by rw [Real.norm_eq_abs]; exact h j)
  have hf : Summable f := (summable_nat_add_iff N).mp hs
  refine ⟨hf, ?_⟩
  have e : ∑' i, f i - ∑ i ∈ range N, f i = ∑' j, f (j + N) := by
    rw [← hf.sum_add_tsum_nat_add N]; ring
  rw [e]
  have h1 : |∑' j, f (j + N)| ≤ ∑' j, |f (j + N)| := by
    have := norm_tsum_le_tsum_norm (f := fun j => f (j + N)) (by simpa [Real.norm_eq_abs] using hs.abs)
    simpa [Real.norm_eq_abs] using this
  have h2 : ∑' j, |f (j + N)| ≤ ∑' j, C * (1 / 2 : ℝ) ^ j := hs.abs.tsum_le_tsum h hg
  have h3 : ∑' j, C * (1 / 2 : ℝ) ^ j = 2 * C := by rw [tsum_mul_left, tsum_geometric_two]; ring
  linarith

theorem serTerm_decay {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) {x : ℝ} {N : ℕ}
    (h : 2 * x ^ 2 ≤ (serK α β N : ℝ)) (j : ℕ) :
    |serTerm α β x (j + N)| ≤ |serTerm α β x N| * (1 / 2) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j + 1 + N = (j + N) + 1 by ring, abs_serTerm_succ hα hβ, pow_succ]
    have hK : (serK α β N : ℝ) ≤ serK α β (j + N) := by exact_mod_cast serK_mono α β (Nat.le_add_left N j)
    have hpos : (0 : ℝ) < serK α β (j + N) := by exact_mod_cast serK_pos hα hβ (j + N)
    have hq : x ^ 2 / (serK α β (j + N) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hpos]; linarith
    calc |serTerm α β x (j + N)| * (x ^ 2 / serK α β (j + N))
        ≤ (|serTerm α β x N| * (1 / 2) ^ j) * (1 / 2) :=
          mul_le_mul ih hq (by positivity) (by positivity)
      _ = |serTerm α β x N| * ((1 / 2) ^ j * (1 / 2)) := by ring

/-- **The tail of the series.** -/
theorem ser_tail {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) {x : ℝ} {N : ℕ} (h : 2 * x ^ 2 ≤ (serK α β N : ℝ)) :
    |serF α β x - ∑ i ∈ range N, serTerm α β x i| ≤ 2 * (x ^ (2 * N) / serDen α β N) := by
  have h1 := (tail_geom (f := serTerm α β x) (N := N) (C := |serTerm α β x N|) (serTerm_decay hα hβ h)).2
  rw [abs_serTerm hα hβ x N] at h1
  exact h1

/-! ## Horner's rule -/

/-- Horner's rule for the partial sum with `c + 1` terms of the series with the denominators `k 0, k 1, …` at a
point with the square `z`. -/
noncomputable def horR (z : ℝ) : (ℕ → ℝ) → ℕ → ℝ
  | _, 0 => 1
  | k, c + 1 => 1 - z / k 0 * horR z (fun j => k (j + 1)) c

theorem horR_eq (z : ℝ) : ∀ (c : ℕ) (k : ℕ → ℝ),
    horR z k c = ∑ i ∈ range (c + 1), (-1) ^ i * z ^ i / ∏ j ∈ range i, k j := by
  intro c
  induction c with
  | zero => intro k; simp [horR]
  | succ c ih =>
    intro k
    have h0 : ∑ i ∈ range (c + 1 + 1), (-1) ^ i * z ^ i / ∏ j ∈ range i, k j
        = ∑ i ∈ range (c + 1), (-1) ^ (i + 1) * z ^ (i + 1) / ∏ j ∈ range (i + 1), k j + 1 := by
      rw [sum_range_succ']; simp
    have hB : ∑ i ∈ range (c + 1), (-1) ^ (i + 1) * z ^ (i + 1) / ∏ j ∈ range (i + 1), k j
        = -(z / k 0 * ∑ i ∈ range (c + 1), (-1) ^ i * z ^ i / ∏ j ∈ range i, k (j + 1)) := by
      rw [mul_sum, ← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [prod_range_succ', pow_succ, pow_succ]
      ring
    rw [h0, hB]
    show 1 - z / k 0 * horR z (fun j => k (j + 1)) c = _
    rw [ih]
    ring

theorem ser_partial_eq (α β : ℕ) (μ : ℝ) (N : ℕ) :
    horR (μ ^ 2) (fun j => (serK α β j : ℝ)) N = ∑ i ∈ range (N + 1), serTerm α β μ i := by
  rw [horR_eq]
  apply sum_congr rfl
  intro i _
  unfold serTerm serDen
  rw [← pow_mul]

/-! ## The cosine and `sinc` -/

theorem serDen_one_two (i : ℕ) : serDen 1 2 i = ((2 * i).factorial : ℝ) := by
  induction i with
  | zero => simp [serDen]
  | succ i ih =>
    rw [serDen_succ, ih, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    show ((2 * i).factorial : ℝ) * (((2 * i + 1) * (2 * i + 2) : ℕ) : ℝ) = _
    push_cast
    ring

theorem cos_eq_ser (x : ℝ) : Real.cos x = serF 1 2 x := by
  have h := Real.hasSum_cos x
  have e : (fun n : ℕ => (-1) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℝ)) = serTerm 1 2 x := by
    funext n
    unfold serTerm
    rw [serDen_one_two]
  rw [e] at h
  exact h.tsum_eq.symm

theorem serDen_two_three (i : ℕ) : serDen 2 3 i = ((2 * i + 1).factorial : ℝ) := by
  induction i with
  | zero => simp [serDen]
  | succ i ih =>
    rw [serDen_succ, ih, show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by ring,
      Nat.factorial_succ (2 * i + 1 + 1), Nat.factorial_succ (2 * i + 1)]
    show ((2 * i + 1).factorial : ℝ) * (((2 * i + 2) * (2 * i + 3) : ℕ) : ℝ) = _
    push_cast
    ring

theorem sinc_eq_ser (x : ℝ) : Real.sinc x = serF 2 3 x := by
  by_cases hx : x = 0
  · subst hx
    rw [Real.sinc_zero]
    symm
    show ∑' i, serTerm 2 3 0 i = 1
    rw [tsum_eq_single 0]
    · simp [serTerm, serDen]
    · intro i hi
      unfold serTerm
      rw [zero_pow (by omega), mul_zero, zero_div]
  · rw [Real.sinc_of_ne_zero hx]
    have h := (Real.hasSum_sin x).div_const x
    have e : (fun n : ℕ => (-1) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) / x) = serTerm 2 3 x := by
      funext n
      unfold serTerm
      rw [serDen_two_three, pow_succ]
      field_simp
    rw [e] at h
    exact h.tsum_eq.symm

end CAP.Interval
