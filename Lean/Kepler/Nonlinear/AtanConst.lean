import Kepler.Nonlinear.OpSound

/-!
# (C1) Nonlinear inequalities: the arc tangent of a number (`atanC`)

`atanC_sound`: if the flag of `atanC S K piM piD x` is true and `|π - piM 2^-S| ≤ piD 2^-S`, then
`|atan (x 2^-S) - θ 2^-S| ≤ δ 2^-S` for its two numbers `θ` and `δ`.

The steps of the proof follow the code. `atG_err`: Horner's rule in natural numbers is within `2 K + 1` units of
its real value, the partial sum `Σ_{i ≤ K} (-τ²)^i / (2 i + 1)` (`atR_closed`). `atan_small`: for any `t < one`
and `τ = t / one` the number `2 τ / (1 - τ²)` has the arc tangent `2 atan τ`, the series gives `atan τ` with its
remainder, and the arc tangent does not increase distances, which bounds the distance to the argument `y / one`.
For `x > one` the argument is `one / x` and `atan (x / one) = π / 2 - atan (one / x)`.
-/

namespace Kepler.Nonlinear

open CAP.TaylorModel Real Finset

/-! ## Natural numbers and real numbers -/

/-- A quotient of natural numbers, rounded down, as a real number. -/
theorem nat_div_real (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b < ((a / b : ℕ) : ℝ) + 1 := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ hbr]
    exact_mod_cast Nat.div_mul_le_self a b
  · rw [div_lt_iff₀ hbr]
    have h := Nat.lt_div_mul_add hb (a := a)
    have h' : a < (a / b + 1) * b := by nlinarith
    exact_mod_cast h'

theorem nat_div_abs (a b : ℕ) (hb : 0 < b) : |((a / b : ℕ) : ℝ) - (a : ℝ) / b| ≤ 1 := by
  obtain ⟨h1, h2⟩ := nat_div_real a b hb
  rw [abs_le]
  constructor <;> linarith

/-- A truncated difference of natural numbers is not farther from a real number that is not negative than
the difference. -/
theorem tsub_err (a b : ℕ) (e : ℝ) (he : 0 ≤ e) : |((a - b : ℕ) : ℝ) - e| ≤ |(a : ℝ) - b - e| := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]
    have hab : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg he, abs_of_nonpos (by linarith)]
    linarith

/-! ## Horner's rule -/

theorem atG_zero (one oo z h d : ℕ) : atG one oo z 0 h d = h := rfl

theorem atG_succ (one oo z k h d : ℕ) :
    atG one oo z (k + 1) h d = atG one oo z k (one / (d - 2) - z * h / oo) (d - 2) := by
  show frc (Nat.sub d 2) (fun d' => frc (Nat.sub (Nat.div one d') (Nat.div (Nat.mul z h) oo))
    fun h' => atG one oo z k h' d') = _
  rw [frc_eq, frc_eq]
  rfl

/-- The real value of Horner's rule: `k` steps `η ↦ 1 / (d - 2) - ζ η`. -/
noncomputable def atR (ζ : ℝ) : ℕ → ℝ → ℕ → ℝ
  | 0, η, _ => η
  | k + 1, η, d => atR ζ k (1 / ((d - 2 : ℕ) : ℝ) - ζ * η) (d - 2)

theorem atR_closed (ζ : ℝ) : ∀ (k : ℕ) (η : ℝ),
    atR ζ k η (2 * k + 1) = ∑ i ∈ range k, (-ζ) ^ i / (2 * i + 1) + (-ζ) ^ k * η
  | 0, η => by simp [atR]
  | k + 1, η => by
    rw [atR, show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega, atR_closed ζ k, Finset.sum_range_succ]
    push_cast
    ring

/-- Horner's rule in natural numbers is within two units a step of its real value. -/
theorem atG_err {one oo z : ℕ} (hoo : 0 < oo) (hz : z ≤ oo) :
    ∀ (k h d : ℕ) (η : ℝ), 2 * k + 1 ≤ d → 0 ≤ η → η ≤ 1 / (d : ℝ) →
      |(atG one oo z k h d : ℝ) - one * atR ((z : ℝ) / oo) k η d| ≤ |(h : ℝ) - one * η| + 2 * k
  | 0, h, d, η, _, _, _ => by simp [atG_zero, atR]
  | k + 1, h, d, η, hd, h0, h1 => by
    rw [atG_succ, atR]
    have hoor : (0 : ℝ) < oo := by exact_mod_cast hoo
    set ζ := (z : ℝ) / oo with hζ
    have hζ0 : 0 ≤ ζ := by rw [hζ]; positivity
    have hζ1 : ζ ≤ 1 := by
      rw [hζ, div_le_one hoor]
      exact_mod_cast hz
    have he : 0 < d - 2 := by omega
    have her : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := by exact_mod_cast he
    have hdr : (0 : ℝ) < (d : ℝ) := by
      have : 0 < d := by omega
      exact_mod_cast this
    have hed : ((d - 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 2
    have hinv : 1 / (d : ℝ) ≤ 1 / ((d - 2 : ℕ) : ℝ) := one_div_le_one_div_of_le her hed
    have hζη : ζ * η ≤ η := by nlinarith
    have hη'0 : 0 ≤ 1 / ((d - 2 : ℕ) : ℝ) - ζ * η := by linarith
    have hη'1 : 1 / ((d - 2 : ℕ) : ℝ) - ζ * η ≤ 1 / ((d - 2 : ℕ) : ℝ) := by nlinarith
    have ih := atG_err (one := one) hoo hz k (one / (d - 2) - z * h / oo) (d - 2)
      (1 / ((d - 2 : ℕ) : ℝ) - ζ * η) (by omega) hη'0 hη'1
    have hone0 : (0 : ℝ) ≤ one := by positivity
    -- the two quotients
    have hA := nat_div_abs one (d - 2) he
    have hB := nat_div_abs (z * h) oo hoo
    have hBz : ((z * h : ℕ) : ℝ) / oo = ζ * h := by
      rw [hζ]
      push_cast
      ring
    rw [hBz] at hB
    have hstep : |((one / (d - 2) - z * h / oo : ℕ) : ℝ) - one * (1 / ((d - 2 : ℕ) : ℝ) - ζ * η)| ≤
        |(h : ℝ) - one * η| + 2 := by
      refine (tsub_err _ _ _ (mul_nonneg hone0 hη'0)).trans ?_
      have e : ((one / (d - 2) : ℕ) : ℝ) - ((z * h / oo : ℕ) : ℝ) - one * (1 / ((d - 2 : ℕ) : ℝ) - ζ * η) =
          (((one / (d - 2) : ℕ) : ℝ) - (one : ℝ) / ((d - 2 : ℕ) : ℝ)) -
            (((z * h / oo : ℕ) : ℝ) - ζ * h) - ζ * ((h : ℝ) - one * η) := by ring
      rw [e]
      have hζh : |ζ * ((h : ℝ) - one * η)| ≤ |(h : ℝ) - one * η| := by
        rw [abs_mul, abs_of_nonneg hζ0]
        exact mul_le_of_le_one_left (abs_nonneg _) hζ1
      have t1 := abs_sub (((one / (d - 2) : ℕ) : ℝ) - (one : ℝ) / ((d - 2 : ℕ) : ℝ) -
        (((z * h / oo : ℕ) : ℝ) - ζ * h)) (ζ * ((h : ℝ) - one * η))
      have t2 := abs_sub (((one / (d - 2) : ℕ) : ℝ) - (one : ℝ) / ((d - 2 : ℕ) : ℝ))
        (((z * h / oo : ℕ) : ℝ) - ζ * h)
      linarith
    push_cast
    push_cast at ih
    linarith

/-! ## The reduced argument -/

/-- `t ≈ tan (atan (y / one) / 2)` (not proved; any `t < one` is admissible). -/
def atT (one y : ℕ) : ℕ :=
  Nat.div (Nat.mul y one) (Nat.add one (isqrt (Nat.add (Nat.mul one one) (Nat.mul y y))))

/-- The series for `atan (t / one)`, in units. -/
def atHalf (one K t : ℕ) : ℕ :=
  Nat.div (Nat.mul t (atG one (Nat.mul one one) (Nat.mul t t) K (Nat.div one (Nat.add (Nat.mul 2 K) 1))
    (Nat.add (Nat.mul 2 K) 1))) one

/-- The bound of the remainder of the series, in units. -/
def atTrunc (one K t : ℕ) : ℕ :=
  Nat.add (Nat.div (Nat.div (Nat.pow t (Nat.add (Nat.mul 2 K) 3)) (Nat.pow one (Nat.add (Nat.mul 2 K) 2)))
    (Nat.add (Nat.mul 2 K) 3)) 1

/-- The distance of `y / one` from `2 t one / (one² - t²)`, in units, rounded up. -/
def atDev (one y t : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.add (Nat.sub (Nat.mul y (Nat.sub (Nat.mul one one) (Nat.mul t t)))
      (Nat.mul (Nat.mul (Nat.mul 2 t) one) one))
    (Nat.sub (Nat.mul (Nat.mul (Nat.mul 2 t) one) one) (Nat.mul y (Nat.sub (Nat.mul one one) (Nat.mul t t)))))
    (Nat.sub (Nat.sub (Nat.mul one one) (Nat.mul t t)) 1)) (Nat.sub (Nat.mul one one) (Nat.mul t t))

/-- The error of `2 atHalf` as `atan (y / one)`, in units. -/
def atE0 (one K y t : ℕ) : ℕ :=
  Nat.add (Nat.mul 2 (Nat.add (Nat.add (Nat.mul 2 K) 4) (atTrunc one K t))) (atDev one y t)

theorem atanC_eq (S K piM piD x : ℕ) : atanC S K piM piD x =
    (cond (Nat.blt (2 ^ S) x)
        (Nat.sub (Nat.shiftRight piM 1)
          (Nat.mul 2 (atHalf (2 ^ S) K (atT (2 ^ S) (cond (Nat.blt (2 ^ S) x) (Nat.div (Nat.mul (2 ^ S) (2 ^ S)) x) x)))))
        (Nat.mul 2 (atHalf (2 ^ S) K (atT (2 ^ S) (cond (Nat.blt (2 ^ S) x) (Nat.div (Nat.mul (2 ^ S) (2 ^ S)) x) x)))),
      cond (Nat.blt (2 ^ S) x)
        (Nat.add (atE0 (2 ^ S) K (cond (Nat.blt (2 ^ S) x) (Nat.div (Nat.mul (2 ^ S) (2 ^ S)) x) x)
          (atT (2 ^ S) (cond (Nat.blt (2 ^ S) x) (Nat.div (Nat.mul (2 ^ S) (2 ^ S)) x) x)))
          (Nat.add (Nat.shiftRight piD 1) 3))
        (atE0 (2 ^ S) K (cond (Nat.blt (2 ^ S) x) (Nat.div (Nat.mul (2 ^ S) (2 ^ S)) x) x)
          (atT (2 ^ S) (cond (Nat.blt (2 ^ S) x) (Nat.div (Nat.mul (2 ^ S) (2 ^ S)) x) x))),
      Nat.blt (atT (2 ^ S) (cond (Nat.blt (2 ^ S) x) (Nat.div (Nat.mul (2 ^ S) (2 ^ S)) x) x)) (2 ^ S) &&
        Nat.blt 0 (Nat.sub (Nat.mul (2 ^ S) (2 ^ S))
          (Nat.mul (atT (2 ^ S) (cond (Nat.blt (2 ^ S) x) (Nat.div (Nat.mul (2 ^ S) (2 ^ S)) x) x))
            (atT (2 ^ S) (cond (Nat.blt (2 ^ S) x) (Nat.div (Nat.mul (2 ^ S) (2 ^ S)) x) x))))) := by
  simp only [atanC, atT, atHalf, atTrunc, atDev, atE0, frc_eq, Nat.pow_eq]

/-- The partial sum of the series as the value of Horner's rule. -/
theorem atanPoly_eq_atR (K : ℕ) (τ : ℝ) :
    atanPoly K τ = τ * atR (τ ^ 2) K (1 / ((2 * K + 1 : ℕ) : ℝ)) (2 * K + 1) := by
  have e : ∀ i : ℕ, (-τ ^ 2) ^ i = (-1 : ℝ) ^ i * τ ^ (2 * i) := fun i => by rw [neg_pow, ← pow_mul]
  rw [atR_closed, atanPoly, Finset.sum_range_succ, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [e i]
    ring
  · rw [e K]
    push_cast
    ring

/-- **The arc tangent of the reduced argument.** For every `t < one`, `2 atHalf` is `atan (y / one)` in units,
up to `atE0`. -/
theorem atan_small {one K y t : ℕ} (hone : 0 < one) (ht : t < one) :
    |arctan ((y : ℝ) / one) - ((2 * atHalf one K t : ℕ) : ℝ) / one| ≤ ((atE0 one K y t : ℕ) : ℝ) / one := by
  have honer : (0 : ℝ) < one := by exact_mod_cast hone
  have htr : (t : ℝ) < one := by exact_mod_cast ht
  set τ : ℝ := (t : ℝ) / one with hτ
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hτ1 : τ < 1 := by rw [hτ, div_lt_one honer]; exact htr
  -- Horner's rule
  set s := atG one (Nat.mul one one) (Nat.mul t t) K (Nat.div one (Nat.add (Nat.mul 2 K) 1))
    (Nat.add (Nat.mul 2 K) 1) with hs
  have hoo : 0 < Nat.mul one one := Nat.mul_pos hone hone
  have hz : Nat.mul t t ≤ Nat.mul one one := Nat.mul_le_mul ht.le ht.le
  have hK1 : 0 < Nat.add (Nat.mul 2 K) 1 := by show 0 < 2 * K + 1; omega
  have hζ : ((Nat.mul t t : ℕ) : ℝ) / ((Nat.mul one one : ℕ) : ℝ) = τ ^ 2 := by
    show ((t * t : ℕ) : ℝ) / ((one * one : ℕ) : ℝ) = τ ^ 2
    rw [hτ]
    push_cast
    field_simp
  have hG := atG_err (one := one) hoo hz K (Nat.div one (Nat.add (Nat.mul 2 K) 1)) (Nat.add (Nat.mul 2 K) 1)
    (1 / ((2 * K + 1 : ℕ) : ℝ)) (by show 2 * K + 1 ≤ 2 * K + 1; exact le_refl _) (by positivity)
    (by show (1 : ℝ) / ((2 * K + 1 : ℕ) : ℝ) ≤ 1 / (((2 * K + 1 : ℕ) : ℕ) : ℝ); exact le_refl _)
  rw [hζ] at hG
  have h0 : |((one / (2 * K + 1) : ℕ) : ℝ) - one * (1 / ((2 * K + 1 : ℕ) : ℝ))| ≤ 1 := by
    have := nat_div_abs one (2 * K + 1) (by omega)
    rw [show (one : ℝ) * (1 / ((2 * K + 1 : ℕ) : ℝ)) = (one : ℝ) / ((2 * K + 1 : ℕ) : ℝ) by ring]
    exact this
  have hsR : |(s : ℝ) - one * atR (τ ^ 2) K (1 / ((2 * K + 1 : ℕ) : ℝ)) (2 * K + 1)| ≤ 2 * K + 1 := by
    have hG' : |(s : ℝ) - one * atR (τ ^ 2) K (1 / ((2 * K + 1 : ℕ) : ℝ)) (2 * K + 1)| ≤
        |((one / (2 * K + 1) : ℕ) : ℝ) - one * (1 / ((2 * K + 1 : ℕ) : ℝ))| + 2 * K := hG
    linarith
  -- the series
  set P := atR (τ ^ 2) K (1 / ((2 * K + 1 : ℕ) : ℝ)) (2 * K + 1) with hP
  have hser := arctan_sub_atanPoly_le K hτ0
  rw [atanPoly_eq_atR] at hser
  -- half
  have hhalf : |((atHalf one K t : ℕ) : ℝ) / one - τ * P| ≤ (2 * K + 2) / one := by
    have hq := nat_div_abs (t * s) one hone
    have e : ((atHalf one K t : ℕ) : ℝ) = ((t * s / one : ℕ) : ℝ) := rfl
    rw [e]
    have e2 : ((t * s / one : ℕ) : ℝ) / one - τ * P =
        (((t * s / one : ℕ) : ℝ) - ((t * s : ℕ) : ℝ) / one) / one + τ * (((s : ℝ) - one * P) / one) := by
      rw [hτ]
      push_cast
      field_simp
      ring
    rw [e2]
    have b1 : |(((t * s / one : ℕ) : ℝ) - ((t * s : ℕ) : ℝ) / one) / one| ≤ 1 / one := by
      rw [abs_div, abs_of_pos honer]
      exact div_le_div_of_nonneg_right hq honer.le
    have b2 : |τ * (((s : ℝ) - one * P) / one)| ≤ (2 * K + 1) / one := by
      rw [abs_mul, abs_of_nonneg hτ0, abs_div, abs_of_pos honer]
      calc τ * (|(s : ℝ) - one * P| / one) ≤ 1 * (|(s : ℝ) - one * P| / one) :=
            mul_le_mul_of_nonneg_right hτ1.le (by positivity)
        _ ≤ (2 * K + 1) / one := by
            rw [one_mul]
            exact div_le_div_of_nonneg_right hsR honer.le
    calc |(((t * s / one : ℕ) : ℝ) - ((t * s : ℕ) : ℝ) / one) / one + τ * (((s : ℝ) - one * P) / one)|
        ≤ 1 / one + (2 * K + 1) / one := (abs_add_le _ _).trans (add_le_add b1 b2)
      _ = (2 * K + 2) / one := by ring
  -- the remainder of the series, in units
  have htrunc : τ ^ (2 * K + 3) / (2 * K + 3) ≤ ((atTrunc one K t : ℕ) : ℝ) / one := by
    have hpow : 0 < one ^ (2 * K + 2) := Nat.pow_pos hone
    have e : ((atTrunc one K t : ℕ) : ℝ) = ((t ^ (2 * K + 3) / one ^ (2 * K + 2) / (2 * K + 3) : ℕ) : ℝ) + 1 := by
      show (((t ^ (2 * K + 3) / one ^ (2 * K + 2) / (2 * K + 3) + 1 : ℕ) : ℕ) : ℝ) = _
      push_cast
      ring
    rw [e, Nat.div_div_eq_div_mul]
    have hq := (nat_div_real (t ^ (2 * K + 3)) (one ^ (2 * K + 2) * (2 * K + 3)) (by positivity)).2
    rw [le_div_iff₀ honer]
    have e3 : τ ^ (2 * K + 3) / (2 * K + 3) * one =
        ((t ^ (2 * K + 3) : ℕ) : ℝ) / ((one ^ (2 * K + 2) * (2 * K + 3) : ℕ) : ℝ) := by
      rw [hτ, div_pow]
      push_cast
      rw [show (one : ℝ) ^ (2 * K + 3) = (one : ℝ) ^ (2 * K + 2) * one by ring]
      field_simp
    rw [e3]
    exact hq.le
  have hatan : |arctan τ - ((atHalf one K t : ℕ) : ℝ) / one| ≤ (2 * K + 2 + (atTrunc one K t : ℕ)) / one := by
    have t1 := abs_sub_le (arctan τ) (τ * P) (((atHalf one K t : ℕ) : ℝ) / one)
    have t2 : |τ * P - ((atHalf one K t : ℕ) : ℝ) / one| ≤ (2 * K + 2) / one := by
      rw [abs_sub_comm]; exact hhalf
    have t3 : |arctan τ - τ * P| ≤ ((atTrunc one K t : ℕ) : ℝ) / one := hser.trans htrunc
    calc |arctan τ - ((atHalf one K t : ℕ) : ℝ) / one| ≤ |arctan τ - τ * P| + |τ * P - ((atHalf one K t : ℕ) : ℝ) / one| := t1
      _ ≤ ((atTrunc one K t : ℕ) : ℝ) / one + (2 * K + 2) / one := add_le_add t3 t2
      _ = (2 * K + 2 + (atTrunc one K t : ℕ)) / one := by ring
  -- the double angle
  set a1 : ℕ := 2 * t * one with ha1
  set b1 : ℕ := one * one - t * t with hb1
  have hb1pos : 0 < b1 := by
    have : t * t < one * one := Nat.mul_lt_mul'' ht ht
    omega
  have hb1r : (b1 : ℝ) = (one : ℝ) * one - (t : ℝ) * t := by
    rw [hb1, Nat.cast_sub (Nat.mul_le_mul ht.le ht.le)]
    push_cast
    ring
  have hb1rpos : (0 : ℝ) < b1 := by exact_mod_cast hb1pos
  have hdouble : 2 * arctan τ = arctan ((a1 : ℝ) / b1) := by
    have h := two_mul_arctan (x := τ) (by linarith) hτ1
    rw [h]
    congr 1
    rw [hb1r, ha1, hτ]
    push_cast
    field_simp
  -- the distance of the argument
  have hdev : |(y : ℝ) / one - (a1 : ℝ) / b1| ≤ ((atDev one y t : ℕ) : ℝ) / one := by
    have e : ((atDev one y t : ℕ) : ℝ) = (((y * b1 - a1 * one + (a1 * one - y * b1) + (b1 - 1)) / b1 : ℕ) : ℝ) := rfl
    rw [e]
    have hc := le_ceil_div (y * b1 - a1 * one + (a1 * one - y * b1)) b1 hb1pos
    have habs : |(y : ℝ) * b1 - (a1 : ℝ) * one| = ((y * b1 - a1 * one + (a1 * one - y * b1) : ℕ) : ℝ) := by
      rcases le_total (a1 * one) (y * b1) with h | h
      · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h]
        push_cast
        rw [abs_of_nonneg]
        have : ((a1 * one : ℕ) : ℝ) ≤ ((y * b1 : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at this
        linarith
      · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h]
        push_cast
        rw [abs_of_nonpos]
        · ring
        have : ((y * b1 : ℕ) : ℝ) ≤ ((a1 * one : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at this
        linarith
    have e2 : (y : ℝ) / one - (a1 : ℝ) / b1 = ((y : ℝ) * b1 - (a1 : ℝ) * one) / b1 / one := by
      field_simp
    rw [e2, abs_div, abs_div, abs_of_pos honer, abs_of_pos hb1rpos, habs]
    exact div_le_div_of_nonneg_right hc honer.le
  -- together
  have hlip := abs_arctan_sub_arctan_le ((y : ℝ) / one) ((a1 : ℝ) / b1)
  rw [← hdouble] at hlip
  have e0 : ((atE0 one K y t : ℕ) : ℝ) = 2 * (2 * K + 4 + (atTrunc one K t : ℕ)) + (atDev one y t : ℕ) := by
    show (((2 * (2 * K + 4 + atTrunc one K t) + atDev one y t : ℕ) : ℕ) : ℝ) = _
    push_cast
    ring
  rw [e0]
  have e1 : ((2 * atHalf one K t : ℕ) : ℝ) / one = 2 * (((atHalf one K t : ℕ) : ℝ) / one) := by
    push_cast
    ring
  rw [e1]
  have t1 := abs_sub_le (arctan ((y : ℝ) / one)) (2 * arctan τ) (2 * (((atHalf one K t : ℕ) : ℝ) / one))
  have t2 : |2 * arctan τ - 2 * (((atHalf one K t : ℕ) : ℝ) / one)| ≤ 2 * ((2 * K + 2 + (atTrunc one K t : ℕ)) / one) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hatan (by norm_num)
  have t3 : |arctan ((y : ℝ) / one) - 2 * arctan τ| ≤ ((atDev one y t : ℕ) : ℝ) / one := hlip.trans hdev
  have hpos4 : (0 : ℝ) ≤ 4 / one := by positivity
  calc |arctan ((y : ℝ) / one) - 2 * (((atHalf one K t : ℕ) : ℝ) / one)|
      ≤ ((atDev one y t : ℕ) : ℝ) / one + 2 * ((2 * K + 2 + (atTrunc one K t : ℕ)) / one) := t1.trans (add_le_add t3 t2)
    _ ≤ (2 * (2 * K + 4 + (atTrunc one K t : ℕ)) + (atDev one y t : ℕ)) / one := by
        have : (2 * (2 * K + 4 + ((atTrunc one K t : ℕ) : ℝ)) + (atDev one y t : ℕ)) / one =
            ((atDev one y t : ℕ) : ℝ) / one + 2 * ((2 * K + 2 + (atTrunc one K t : ℕ)) / one) + 4 / one := by ring
        rw [this]
        linarith

end Kepler.Nonlinear
