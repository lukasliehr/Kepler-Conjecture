import Kepler.Nonlinear.AtanConst

/-!
# (C1) Nonlinear inequalities: soundness of the arc tangent of a model

* `atanC_sound`: the two numbers of `atanC` enclose the arc tangent of a number (both cases of the argument).
* `atanCore_sound`: the polynomial of degree two at the centre, with the remainder of `arctan_taylor2`.
* `opAtan_sound`: `opAtan` encloses the arc tangent of the function of its argument; if the argument has no
  model, the result is the constant `0` with the error `π / 2`.
-/

namespace Kepler.Nonlinear

open CAP.TaylorModel Real

/-! ## The arc tangent of a number -/

theorem shiftRight_one (n : ℕ) : Nat.shiftRight n 1 = n / 2 := by
  show n >>> 1 = n / 2
  simp [Nat.shiftRight_eq_div_pow]

/-- **The arc tangent of a number.** -/
theorem atanC_sound (S K piM piD x : ℕ) (hπ : |π - (piM : ℝ) / 2 ^ S| ≤ (piD : ℝ) / 2 ^ S)
    (hok : (atanC S K piM piD x).2.2 = true) :
    |arctan ((x : ℝ) / 2 ^ S) - ((atanC S K piM piD x).1 : ℝ) / 2 ^ S| ≤
      ((atanC S K piM piD x).2.1 : ℝ) / 2 ^ S := by
  rw [atanC_eq] at hok ⊢
  have hone : 0 < 2 ^ S := Nat.pow_pos (by norm_num)
  have hcast : (((2 ^ S : ℕ) : ℕ) : ℝ) = (2 : ℝ) ^ S := by push_cast; rfl
  have hD : (0 : ℝ) < 2 ^ S := by positivity
  simp only [Bool.and_eq_true, Nat.blt_eq] at hok
  obtain ⟨ht, _⟩ := hok
  cases hb : Nat.blt (2 ^ S) x
  · -- the argument is at most one
    rw [hb] at ht
    simp only [cond_false] at ht ⊢
    have h := atan_small (K := K) (y := x) hone ht
    rw [hcast] at h
    exact h
  · -- the argument is above one
    rw [hb] at ht
    simp only [cond_true] at ht ⊢
    have hx : 2 ^ S < x := by simpa using hb
    have hxpos : 0 < x := lt_trans hone hx
    have hxr : (0 : ℝ) < x := by exact_mod_cast hxpos
    set y := Nat.div (Nat.mul (2 ^ S) (2 ^ S)) x with hy
    set t := atT (2 ^ S) y with htd
    have h := atan_small (K := K) (y := y) hone ht
    rw [hcast] at h
    -- the reciprocal
    have hinv : arctan ((x : ℝ) / 2 ^ S) = π / 2 - arctan ((2 : ℝ) ^ S / x) := by
      have h1 := arctan_inv_of_pos (x := (2 : ℝ) ^ S / x) (by positivity)
      rw [inv_div] at h1
      exact h1
    have hyq := nat_div_real (2 ^ S * 2 ^ S) x hxpos
    have hyr : |(2 : ℝ) ^ S / x - (y : ℝ) / 2 ^ S| ≤ 1 / 2 ^ S := by
      have e : (y : ℝ) = ((2 ^ S * 2 ^ S / x : ℕ) : ℝ) := rfl
      have e2 : (2 : ℝ) ^ S / x - (y : ℝ) / 2 ^ S = (((2 ^ S * 2 ^ S : ℕ) : ℝ) / x - (y : ℝ)) / 2 ^ S := by
        push_cast
        field_simp
      rw [e2, abs_div, abs_of_pos hD, e]
      apply div_le_div_of_nonneg_right _ hD.le
      rw [abs_le]
      constructor <;> linarith [hyq.1, hyq.2]
    have hlip := (abs_arctan_sub_arctan_le ((2 : ℝ) ^ S / x) ((y : ℝ) / 2 ^ S)).trans hyr
    -- half of π
    have hpi : |π / 2 - ((piM / 2 : ℕ) : ℝ) / 2 ^ S| ≤ ((piD / 2 + 1 : ℕ) : ℝ) / 2 ^ S := by
      have e1 : (piM : ℝ) = 2 * ((piM / 2 : ℕ) : ℝ) + ((piM % 2 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod piM 2).symm
      have e2 : (piD : ℝ) = 2 * ((piD / 2 : ℕ) : ℝ) + ((piD % 2 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod piD 2).symm
      have m1 : ((piM % 2 : ℕ) : ℝ) ≤ 1 := by
        have : piM % 2 ≤ 1 := by omega
        exact_mod_cast this
      have m2 : ((piD % 2 : ℕ) : ℝ) ≤ 1 := by
        have : piD % 2 ≤ 1 := by omega
        exact_mod_cast this
      have m3 : (0 : ℝ) ≤ ((piM % 2 : ℕ) : ℝ) := by positivity
      have hπ' := abs_le.mp hπ
      rw [← sub_nonneg, ← sub_nonneg (b := π - (piM : ℝ) / 2 ^ S)] at hπ'
      have key : π / 2 - ((piM / 2 : ℕ) : ℝ) / 2 ^ S =
          (π - (piM : ℝ) / 2 ^ S) / 2 + ((piM % 2 : ℕ) : ℝ) / 2 / 2 ^ S := by
        rw [e1]
        push_cast
        field_simp
        ring
      have b1 : |(π - (piM : ℝ) / 2 ^ S) / 2| ≤ (piD : ℝ) / 2 ^ S / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right hπ (by norm_num)
      have b2 : |((piM % 2 : ℕ) : ℝ) / 2 / 2 ^ S| ≤ 1 / 2 / 2 ^ S := by
        rw [abs_of_nonneg (by positivity)]
        apply div_le_div_of_nonneg_right _ hD.le
        linarith
      rw [key]
      refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
      push_cast
      rw [e2]
      have : ((2 * ((piD / 2 : ℕ) : ℝ) + ((piD % 2 : ℕ) : ℝ)) / 2 ^ S / 2 + 1 / 2 / 2 ^ S) =
          (((piD / 2 : ℕ) : ℝ) + ((piD % 2 : ℕ) : ℝ) / 2 + 1 / 2) / 2 ^ S := by
        field_simp
      rw [this]
      apply div_le_div_of_nonneg_right _ hD.le
      linarith
    -- together, with the truncated difference
    have hAnn : 0 ≤ arctan ((x : ℝ) / 2 ^ S) * 2 ^ S :=
      mul_nonneg (arctan_nonneg.mpr (by positivity)) hD.le
    have hsum : |(((piM / 2 : ℕ) : ℝ) / 2 ^ S - ((2 * atHalf (2 ^ S) K t : ℕ) : ℝ) / 2 ^ S) -
        arctan ((x : ℝ) / 2 ^ S)| ≤
        ((piD / 2 + 1 : ℕ) : ℝ) / 2 ^ S + 1 / 2 ^ S + ((atE0 (2 ^ S) K y t : ℕ) : ℝ) / 2 ^ S := by
      have e : (((piM / 2 : ℕ) : ℝ) / 2 ^ S - ((2 * atHalf (2 ^ S) K t : ℕ) : ℝ) / 2 ^ S) -
          arctan ((x : ℝ) / 2 ^ S) =
          -(π / 2 - ((piM / 2 : ℕ) : ℝ) / 2 ^ S) +
            (arctan ((2 : ℝ) ^ S / x) - arctan ((y : ℝ) / 2 ^ S)) +
            (arctan ((y : ℝ) / 2 ^ S) - ((2 * atHalf (2 ^ S) K t : ℕ) : ℝ) / 2 ^ S) := by
        rw [hinv]
        ring
      rw [e]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_neg]
      exact add_le_add (add_le_add hpi hlip) h
    have hts := tsub_err (piM / 2) (2 * atHalf (2 ^ S) K t) (arctan ((x : ℝ) / 2 ^ S) * 2 ^ S) hAnn
    have hfin : |((piM / 2 - 2 * atHalf (2 ^ S) K t : ℕ) : ℝ) / 2 ^ S - arctan ((x : ℝ) / 2 ^ S)| ≤
        |(((piM / 2 : ℕ) : ℝ) / 2 ^ S - ((2 * atHalf (2 ^ S) K t : ℕ) : ℝ) / 2 ^ S) -
          arctan ((x : ℝ) / 2 ^ S)| := by
      have e1 : ((piM / 2 - 2 * atHalf (2 ^ S) K t : ℕ) : ℝ) / 2 ^ S - arctan ((x : ℝ) / 2 ^ S) =
          (((piM / 2 - 2 * atHalf (2 ^ S) K t : ℕ) : ℝ) - arctan ((x : ℝ) / 2 ^ S) * 2 ^ S) / 2 ^ S := by
        field_simp
      have e2 : (((piM / 2 : ℕ) : ℝ) / 2 ^ S - ((2 * atHalf (2 ^ S) K t : ℕ) : ℝ) / 2 ^ S) -
          arctan ((x : ℝ) / 2 ^ S) =
          (((piM / 2 : ℕ) : ℝ) - ((2 * atHalf (2 ^ S) K t : ℕ) : ℝ) - arctan ((x : ℝ) / 2 ^ S) * 2 ^ S) /
            2 ^ S := by
        field_simp
      rw [e1, e2, abs_div, abs_div, abs_of_pos hD]
      exact div_le_div_of_nonneg_right hts hD.le
    show |arctan ((x : ℝ) / 2 ^ S) -
        ((Nat.sub (Nat.shiftRight piM 1) (Nat.mul 2 (atHalf (2 ^ S) K t)) : ℕ) : ℝ) / 2 ^ S| ≤
      ((Nat.add (atE0 (2 ^ S) K y t) (Nat.add (Nat.shiftRight piD 1) 3) : ℕ) : ℝ) / 2 ^ S
    rw [shiftRight_one, shiftRight_one]
    have e7 : ((Nat.sub (piM / 2) (Nat.mul 2 (atHalf (2 ^ S) K t)) : ℕ) : ℝ) =
        ((piM / 2 - 2 * atHalf (2 ^ S) K t : ℕ) : ℝ) := rfl
    have e8 : ((Nat.add (atE0 (2 ^ S) K y t) (Nat.add (piD / 2) 3) : ℕ) : ℝ) =
        ((atE0 (2 ^ S) K y t : ℕ) : ℝ) + ((piD / 2 : ℕ) : ℝ) + 3 := by
      show (((atE0 (2 ^ S) K y t + (piD / 2 + 3) : ℕ) : ℕ) : ℝ) = _
      push_cast
      ring
    rw [e7, e8, abs_sub_comm]
    refine (hfin.trans hsum).trans ?_
    push_cast
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hD.le
    linarith

/-! ## The numbers of the polynomial of degree two, in units -/

/-- `1 / (1 + m²)` in units: `D³ / Q` for `|m| = c₀ / D` and `Q = D² + c₀²`. -/
theorem at_scal1 {D c0 : ℕ} (hD : 0 < D) {m : ℝ} (hm : |m| = (c0 : ℝ) / (D : ℝ)) :
    |1 / (1 + m ^ 2) - ((D ^ 3 / (D * D + c0 * c0) : ℕ) : ℝ) / (D : ℝ)| ≤ 1 / (D : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hQpos : 0 < D * D + c0 * c0 := by have := Nat.mul_pos hD hD; omega
  have hQr : ((D * D + c0 * c0 : ℕ) : ℝ) = (D : ℝ) ^ 2 + (c0 : ℝ) ^ 2 := by push_cast; ring
  have hQrpos : (0 : ℝ) < (D : ℝ) ^ 2 + (c0 : ℝ) ^ 2 := by positivity
  have hm2 : m ^ 2 = (c0 : ℝ) ^ 2 / (D : ℝ) ^ 2 := by rw [← sq_abs, hm, div_pow]
  have e : 1 / (1 + m ^ 2) = ((D ^ 3 : ℕ) : ℝ) / ((D * D + c0 * c0 : ℕ) : ℝ) / (D : ℝ) := by
    rw [hm2, hQr]
    push_cast
    field_simp
  have hq := nat_div_abs (D ^ 3) (D * D + c0 * c0) hQpos
  rw [e, ← sub_div, abs_div, abs_of_pos hDr, abs_sub_comm]
  exact div_le_div_of_nonneg_right hq hDr.le

/-- `|m| / (1 + m²)²` in units: `c₀ D⁴ / Q²`. -/
theorem at_scal2 {D c0 : ℕ} (hD : 0 < D) {m : ℝ} (hm : |m| = (c0 : ℝ) / (D : ℝ)) :
    |(|m| / (1 + m ^ 2) ^ 2) - ((c0 * D ^ 4 / ((D * D + c0 * c0) * (D * D + c0 * c0)) : ℕ) : ℝ) / (D : ℝ)| ≤
      1 / (D : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hQpos : 0 < D * D + c0 * c0 := by have := Nat.mul_pos hD hD; omega
  have hQr : ((D * D + c0 * c0 : ℕ) : ℝ) = (D : ℝ) ^ 2 + (c0 : ℝ) ^ 2 := by push_cast; ring
  have hQrpos : (0 : ℝ) < (D : ℝ) ^ 2 + (c0 : ℝ) ^ 2 := by positivity
  have hm2 : m ^ 2 = (c0 : ℝ) ^ 2 / (D : ℝ) ^ 2 := by rw [← sq_abs, hm, div_pow]
  have e : |m| / (1 + m ^ 2) ^ 2 =
      ((c0 * D ^ 4 : ℕ) : ℝ) / (((D * D + c0 * c0) * (D * D + c0 * c0) : ℕ) : ℝ) / (D : ℝ) := by
    rw [hm, hm2]
    push_cast
    rw [show ((D : ℝ) * D + (c0 : ℝ) * c0) = (D : ℝ) ^ 2 + (c0 : ℝ) ^ 2 by ring]
    field_simp
  have hq := nat_div_abs (c0 * D ^ 4) ((D * D + c0 * c0) * (D * D + c0 * c0)) (Nat.mul_pos hQpos hQpos)
  rw [e, ← sub_div, abs_div, abs_of_pos hDr, abs_sub_comm]
  exact div_le_div_of_nonneg_right hq hDr.le

/-- The remainder of `arctan_taylor2` for `|m| = c₀ / D` and `h = ρ / D`, in units, rounded up. -/
theorem at_rem {D c0 rho : ℕ} (hD : 0 < D) (hlt : c0 * rho < D * D + c0 * c0) {m : ℝ}
    (hm : |m| = (c0 : ℝ) / (D : ℝ)) :
    0 < 1 + m ^ 2 - |m| * ((rho : ℝ) / (D : ℝ)) ∧
    ((rho : ℝ) / (D : ℝ) / (1 + m ^ 2 - |m| * ((rho : ℝ) / (D : ℝ)))) ^ 3 / 3 +
      m ^ 2 * ((rho : ℝ) / (D : ℝ)) ^ 3 / ((1 + m ^ 2) ^ 2 * (1 + m ^ 2 - |m| * ((rho : ℝ) / (D : ℝ)))) ≤
      (((rho * (D * D) + (D * D + c0 * c0 - c0 * rho - 1)) / (D * D + c0 * c0 - c0 * rho) *
          ((rho * (D * D) + (D * D + c0 * c0 - c0 * rho - 1)) / (D * D + c0 * c0 - c0 * rho) *
            ((rho * (D * D) + (D * D + c0 * c0 - c0 * rho - 1)) / (D * D + c0 * c0 - c0 * rho))) /
          (3 * (D * D)) +
        c0 * c0 * (rho * (rho * rho)) * (D * D) /
          ((D * D + c0 * c0) * (D * D + c0 * c0) * (D * D + c0 * c0 - c0 * rho)) + 2 : ℕ) : ℝ) / (D : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  set Q := D * D + c0 * c0 with hQ
  set den := Q - c0 * rho with hden
  have hdenpos : 0 < den := by omega
  have hQpos : 0 < Q := by omega
  have hQr : (Q : ℝ) = (D : ℝ) ^ 2 + (c0 : ℝ) ^ 2 := by rw [hQ]; push_cast; ring
  have hdenr : (den : ℝ) = (Q : ℝ) - (c0 : ℝ) * rho := by
    rw [hden, Nat.cast_sub hlt.le]
    push_cast
    ring
  have hdenrpos : (0 : ℝ) < den := by exact_mod_cast hdenpos
  have hQrpos : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hm2 : m ^ 2 = (c0 : ℝ) ^ 2 / (D : ℝ) ^ 2 := by rw [← sq_abs, hm, div_pow]
  have e1 : 1 + m ^ 2 = (Q : ℝ) / (D : ℝ) ^ 2 := by rw [hm2, hQr]; field_simp
  have e2 : 1 + m ^ 2 - |m| * ((rho : ℝ) / D) = (den : ℝ) / (D : ℝ) ^ 2 := by
    rw [e1, hm, hdenr]
    field_simp
  refine ⟨by rw [e2]; positivity, ?_⟩
  rw [e2, e1, hm2]
  set wb := (rho * (D * D) + (den - 1)) / den with hwb
  have hwbr : (rho : ℝ) * ((D : ℝ) * D) / den ≤ (wb : ℝ) := by
    have := le_ceil_div (rho * (D * D)) den hdenpos
    push_cast at this
    exact this
  have t1 : ((rho : ℝ) / D / ((den : ℝ) / (D : ℝ) ^ 2)) ^ 3 / 3 ≤
      (((wb * (wb * wb) / (3 * (D * D)) : ℕ) : ℝ) + 1) / D := by
    have ha : (rho : ℝ) / D / ((den : ℝ) / (D : ℝ) ^ 2) = (rho : ℝ) * ((D : ℝ) * D) / den / D := by
      field_simp
    have hb : (rho : ℝ) * ((D : ℝ) * D) / den / D ≤ (wb : ℝ) / D := div_le_div_of_nonneg_right hwbr hDr.le
    have hnn : 0 ≤ (rho : ℝ) * ((D : ℝ) * D) / den / D := by positivity
    have hc : ((rho : ℝ) * ((D : ℝ) * D) / den / D) ^ 3 ≤ ((wb : ℝ) / D) ^ 3 := pow_le_pow_left₀ hnn hb 3
    have hq := (nat_div_real (wb * (wb * wb)) (3 * (D * D)) (Nat.mul_pos (by norm_num) (Nat.mul_pos hD hD))).2
    push_cast at hq
    rw [ha]
    have hd : ((wb : ℝ) / D) ^ 3 / 3 = ((wb : ℝ) * ((wb : ℝ) * wb) / (3 * ((D : ℝ) * D))) / D := by
      field_simp
    calc ((rho : ℝ) * ((D : ℝ) * D) / den / D) ^ 3 / 3 ≤ ((wb : ℝ) / D) ^ 3 / 3 := by linarith
      _ = ((wb : ℝ) * ((wb : ℝ) * wb) / (3 * ((D : ℝ) * D))) / D := hd
      _ ≤ (((wb * (wb * wb) / (3 * (D * D)) : ℕ) : ℝ) + 1) / D := div_le_div_of_nonneg_right hq.le hDr.le
  have t2 : (c0 : ℝ) ^ 2 / (D : ℝ) ^ 2 * ((rho : ℝ) / D) ^ 3 /
      (((Q : ℝ) / (D : ℝ) ^ 2) ^ 2 * ((den : ℝ) / (D : ℝ) ^ 2)) ≤
      (((c0 * c0 * (rho * (rho * rho)) * (D * D) / (Q * Q * den) : ℕ) : ℝ) + 1) / D := by
    have hq := (nat_div_real (c0 * c0 * (rho * (rho * rho)) * (D * D)) (Q * Q * den)
      (Nat.mul_pos (Nat.mul_pos hQpos hQpos) hdenpos)).2
    push_cast at hq
    have ha : (c0 : ℝ) ^ 2 / (D : ℝ) ^ 2 * ((rho : ℝ) / D) ^ 3 /
        (((Q : ℝ) / (D : ℝ) ^ 2) ^ 2 * ((den : ℝ) / (D : ℝ) ^ 2)) =
        ((c0 : ℝ) * c0 * ((rho : ℝ) * ((rho : ℝ) * rho)) * ((D : ℝ) * D) / ((Q : ℝ) * Q * den)) / D := by
      field_simp
    rw [ha]
    exact div_le_div_of_nonneg_right hq.le hDr.le
  have e3 : (((wb * (wb * wb) / (3 * (D * D)) +
      c0 * c0 * (rho * (rho * rho)) * (D * D) / (Q * Q * den) + 2 : ℕ)) : ℝ) / D =
      (((wb * (wb * wb) / (3 * (D * D)) : ℕ) : ℝ) + 1) / D +
        (((c0 * c0 * (rho * (rho * rho)) * (D * D) / (Q * Q * den) : ℕ) : ℝ) + 1) / D := by
    push_cast
    ring
  rw [e3]
  exact add_le_add t1 t2

/-! ## The arc tangent of a model -/

/-- `u - m` for the centre `m` of `u`. -/
def atU (c : Ctx) (u : TM) : TM := refresh c (addC c (!(coef0 c u).1) (coef0 c u).2 0 u)

/-- The range of `u - m`, in units. -/
def atRho (c : Ctx) (u : TM) : ℕ := Nat.add (atU c u).s (atU c u).e

/-- `1 + m²` in units squared. -/
def atQ (c : Ctx) (u : TM) : ℕ := Nat.add (Nat.mul c.twoS c.twoS) (Nat.mul (coef0 c u).2 (coef0 c u).2)

/-- The bound of `|w|`, in units, rounded up. -/
def atWb (c : Ctx) (u : TM) : ℕ :=
  Nat.div (Nat.add (Nat.mul (atRho c u) (Nat.mul c.twoS c.twoS))
    (Nat.sub (Nat.sub (atQ c u) (Nat.mul (coef0 c u).2 (atRho c u))) 1))
    (Nat.sub (atQ c u) (Nat.mul (coef0 c u).2 (atRho c u)))

/-- The remainder of the polynomial of degree two, in units, rounded up. -/
def atRem (c : Ctx) (u : TM) : ℕ :=
  Nat.add (Nat.add
    (Nat.div (Nat.mul (atWb c u) (Nat.mul (atWb c u) (atWb c u))) (Nat.mul 3 (Nat.mul c.twoS c.twoS)))
    (Nat.div (Nat.mul (Nat.mul (Nat.mul (coef0 c u).2 (coef0 c u).2)
        (Nat.mul (atRho c u) (Nat.mul (atRho c u) (atRho c u)))) (Nat.mul c.twoS c.twoS))
      (Nat.mul (Nat.mul (atQ c u) (atQ c u)) (Nat.sub (atQ c u) (Nat.mul (coef0 c u).2 (atRho c u)))))) 2

/-- The polynomial of degree two with the arc tangent of the centre. -/
def atBase (c : Ctx) (p : NPar) (u : TM) : TM :=
  addC c (coef0 c u).1 (atanC c.S p.nA p.piM p.piD (coef0 c u).2).1
    (atanC c.S p.nA p.piM p.piD (coef0 c u).2).2.1
    (add c (smul c false (Nat.div (Nat.pow c.twoS 3) (atQ c u)) 1 (atU c u))
      (smul c (!(coef0 c u).1)
        (Nat.div (Nat.mul (coef0 c u).2 (Nat.pow c.twoS 4)) (Nat.mul (atQ c u) (atQ c u))) 1
        (refresh c (mul c (atU c u) (atU c u)))))

theorem atanCore_eq (c : Ctx) (p : NPar) (u : TM) : atanCore c p u =
    ⟨(refresh c (widen (atBase c p u) (atRem c u))).v, (refresh c (widen (atBase c p u) (atRem c u))).a,
      (refresh c (widen (atBase c p u) (atRem c u))).s, (refresh c (widen (atBase c p u) (atRem c u))).e,
      (refresh c (widen (atBase c p u) (atRem c u))).ok &&
        (atanC c.S p.nA p.piM p.piD (coef0 c u).2).2.2 &&
        Nat.blt (Nat.mul (coef0 c u).2 (atRho c u)) (atQ c u)⟩ := by
  simp only [atanCore, atU, atRho, atQ, atWb, atRem, atBase, frc_eq, withT_eq]

variable {X : Type*} (M : Sem X)

/-- **The arc tangent of a model with a valid polynomial of degree two.** -/
theorem atanCore_sound {p : NPar} (hπ : |π - (p.piM : ℝ) / 2 ^ M.c.S| ≤ (p.piD : ℝ) / 2 ^ M.c.S)
    {u : TM} {f : X → ℝ} (hu : Valid M u f) :
    Valid M (atanCore M.c p u) (fun t => arctan (f t)) := by
  intro hok
  rw [atanCore_eq] at hok ⊢
  have hok' : ((refresh M.c (widen (atBase M.c p u) (atRem M.c u))).ok &&
      (atanC M.c.S p.nA p.piM p.piD (coef0 M.c u).2).2.2 &&
      Nat.blt (Nat.mul (coef0 M.c u).2 (atRho M.c u)) (atQ M.c u)) = true := hok
  simp only [Bool.and_eq_true, Nat.blt_eq] at hok'
  obtain ⟨⟨hTok, hAok⟩, hlt⟩ := hok'
  have hDS : M.c.twoS = 2 ^ M.c.S := M.hS
  have hDpos : 0 < M.c.twoS := by rw [hDS]; exact Nat.pow_pos (by norm_num)
  have hDr : ((M.c.twoS : ℕ) : ℝ) = 2 ^ M.c.S := by rw [hDS]; push_cast; rfl
  have hD : (0 : ℝ) < 2 ^ M.c.S := by positivity
  -- the flags
  have hBok : (atBase M.c p u).ok = true := hTok
  have hsum := addC_ok hBok
  obtain ⟨hs1, hs2⟩ := add_ok hsum
  have hUok : (atU M.c u).ok = true := smul_ok hs1
  have hU2 := smul_ok hs2
  have hUUok : (mul M.c (atU M.c u) (atU M.c u)).ok = true := hU2
  have hCok : (addC M.c (!(coef0 M.c u).1) (coef0 M.c u).2 0 u).ok = true := hUok
  have huok : u.ok = true := addC_ok hCok
  -- the centre
  set m : ℝ := (if (coef0 M.c u).1 = true then -((coef0 M.c u).2 : ℝ) else ((coef0 M.c u).2 : ℝ)) / 2 ^ M.c.S
    with hm
  have hmabs : |m| = ((coef0 M.c u).2 : ℝ) / ((M.c.twoS : ℕ) : ℝ) := by
    rw [hm, hDr, abs_div, abs_of_pos hD]
    split_ifs
    · rw [abs_neg, abs_of_nonneg (by positivity)]
    · rw [abs_of_nonneg (by positivity)]
  -- the enclosures
  have eu := hu huok
  have hκ0 : |(-m) - (if (!(coef0 M.c u).1) = true then -((coef0 M.c u).2 : ℝ) else ((coef0 M.c u).2 : ℝ)) /
      2 ^ M.c.S| ≤ ((0 : ℕ) : ℝ) / 2 ^ M.c.S := by
    rw [hm]
    cases (coef0 M.c u).1 <;> simp [neg_div]
  have eU : M.Encl (atU M.c u) (fun t => f t + (-m)) :=
    M.refresh (M.addC eu (!(coef0 M.c u).1) (coef0 M.c u).2 0 (-m) hκ0 hCok)
  have eU2 := M.refresh (M.mul eU eU hUUok)
  have hσ1 : |1 / (1 + m ^ 2) -
      (if false = true then -((Nat.div (Nat.pow M.c.twoS 3) (atQ M.c u) : ℕ) : ℝ)
        else ((Nat.div (Nat.pow M.c.twoS 3) (atQ M.c u) : ℕ) : ℝ)) / 2 ^ M.c.S| ≤ ((1 : ℕ) : ℝ) / 2 ^ M.c.S := by
    have h := at_scal1 hDpos hmabs
    rw [hDr] at h
    have hk : ((Nat.div (Nat.pow M.c.twoS 3) (atQ M.c u) : ℕ) : ℝ) =
        ((M.c.twoS ^ 3 / (M.c.twoS * M.c.twoS + (coef0 M.c u).2 * (coef0 M.c u).2) : ℕ) : ℝ) := rfl
    rw [hk]
    simpa using h
  have hσ2 : |(-m / (1 + m ^ 2) ^ 2) -
      (if (!(coef0 M.c u).1) = true then
          -((Nat.div (Nat.mul (coef0 M.c u).2 (Nat.pow M.c.twoS 4)) (Nat.mul (atQ M.c u) (atQ M.c u)) : ℕ) : ℝ)
        else ((Nat.div (Nat.mul (coef0 M.c u).2 (Nat.pow M.c.twoS 4)) (Nat.mul (atQ M.c u) (atQ M.c u)) : ℕ) : ℝ)) /
        2 ^ M.c.S| ≤ ((1 : ℕ) : ℝ) / 2 ^ M.c.S := by
    have h := at_scal2 hDpos hmabs
    rw [hDr] at h
    have hk : ((Nat.div (Nat.mul (coef0 M.c u).2 (Nat.pow M.c.twoS 4)) (Nat.mul (atQ M.c u) (atQ M.c u)) : ℕ) : ℝ) =
        (((coef0 M.c u).2 * M.c.twoS ^ 4 /
          ((M.c.twoS * M.c.twoS + (coef0 M.c u).2 * (coef0 M.c u).2) *
            (M.c.twoS * M.c.twoS + (coef0 M.c u).2 * (coef0 M.c u).2)) : ℕ) : ℝ) := rfl
    rw [hk]
    have hq : (0 : ℝ) < (1 + m ^ 2) ^ 2 := by positivity
    by_cases hs : (coef0 M.c u).1 = true
    · have hmneg : m ≤ 0 := by
        rw [hm, if_pos hs]
        exact div_nonpos_of_nonpos_of_nonneg (by simp) hD.le
      have e : -m / (1 + m ^ 2) ^ 2 = |m| / (1 + m ^ 2) ^ 2 := by rw [abs_of_nonpos hmneg]
      rw [e]
      simp only [hs, Bool.not_true, Bool.false_eq_true, if_false, Nat.cast_one]
      exact h
    · have hs' : (coef0 M.c u).1 = false := by simpa using hs
      have hmpos : 0 ≤ m := by
        rw [hm, if_neg hs]
        positivity
      have e : -m / (1 + m ^ 2) ^ 2 = -(|m| / (1 + m ^ 2) ^ 2) := by rw [abs_of_nonneg hmpos]; ring
      rw [e]
      simp only [hs', Bool.not_false, if_true, Nat.cast_one]
      rw [neg_div, ← neg_sub', abs_neg]
      exact h
  have e1 := M.smul eU false _ 1 (1 / (1 + m ^ 2)) hσ1 hs1
  have e2 := M.smul eU2 (!(coef0 M.c u).1) _ 1 (-m / (1 + m ^ 2) ^ 2) hσ2 hs2
  have e3 := M.add e1 e2 hsum
  -- the arc tangent of the centre
  have hA := atanC_sound M.c.S p.nA p.piM p.piD (coef0 M.c u).2 hπ hAok
  have hκ : |arctan m - (if (coef0 M.c u).1 = true then
        -((atanC M.c.S p.nA p.piM p.piD (coef0 M.c u).2).1 : ℝ)
      else ((atanC M.c.S p.nA p.piM p.piD (coef0 M.c u).2).1 : ℝ)) / 2 ^ M.c.S| ≤
      ((atanC M.c.S p.nA p.piM p.piD (coef0 M.c u).2).2.1 : ℝ) / 2 ^ M.c.S := by
    rw [hm]
    split_ifs
    · rw [neg_div, arctan_neg, neg_div, ← neg_sub', abs_neg]
      exact hA
    · exact hA
  have e4 : M.Encl (atBase M.c p u) _ := M.addC e3 (coef0 M.c u).1 _ _ (arctan m) hκ hBok
  -- the remainder
  have hlt' : (coef0 M.c u).2 * atRho M.c u < M.c.twoS * M.c.twoS + (coef0 M.c u).2 * (coef0 M.c u).2 := hlt
  obtain ⟨hden, hrem⟩ := at_rem hDpos hlt' hmabs
  rw [hDr] at hden hrem
  have key : ∀ t ∈ M.D, |arctan (f t) - (1 / (1 + m ^ 2) * (f t + -m) +
      -m / (1 + m ^ 2) ^ 2 * ((f t + -m) * (f t + -m)) + arctan m)| ≤
      ((atRem M.c u : ℕ) : ℝ) / 2 ^ M.c.S := by
    intro t ht
    have h1 : |f t + -m| ≤ ((atRho M.c u : ℕ) : ℝ) / 2 ^ M.c.S := M.range eU t ht
    have h1' : |f t - m| ≤ ((atRho M.c u : ℕ) : ℝ) / 2 ^ M.c.S := by
      rw [sub_eq_add_neg]
      exact h1
    have h2 := arctan_taylor2 h1' hden
    have e : 1 / (1 + m ^ 2) * (f t + -m) + -m / (1 + m ^ 2) ^ 2 * ((f t + -m) * (f t + -m)) + arctan m =
        arctan m + (f t - m) / (1 + m ^ 2) - m * (f t - m) ^ 2 / (1 + m ^ 2) ^ 2 := by ring
    rw [e]
    exact h2.trans hrem
  have e5 := M.refresh (M.widen (atRem M.c u) e4 key)
  exact M.of_fields e5 rfl rfl rfl rfl

/-- **The arc tangent.** The result encloses the arc tangent of the function of the argument; if the argument
has no model, or a test fails, the result is the constant `0` with the error `π / 2`. -/
theorem opAtan_sound {p : NPar} (hπ : |π - (p.piM : ℝ) / 2 ^ M.c.S| ≤ (p.piD : ℝ) / 2 ^ M.c.S)
    {u : TM} {f : X → ℝ} (hu : Valid M u f) :
    Valid M (opAtan M.c p u) (fun t => arctan (f t)) := by
  intro hok
  have e : opAtan M.c p u =
      cond (atanCore M.c p u).ok (atanCore M.c p u) (constTM M.c false 0 (piHalfUp p)) := by
    simp only [opAtan, withT_eq]
  rw [e] at hok ⊢
  have hD : (0 : ℝ) < 2 ^ M.c.S := by positivity
  cases hc : (atanCore M.c p u).ok
  · rw [hc] at hok
    simp only [cond_false] at hok ⊢
    have h0ok : (constTM M.c false 0 0).ok = true := hok
    have h0 := M.constTM_sound false 0 0 0 (by simp) h0ok
    refine M.of_fields (M.widen (piHalfUp p) h0 (fun t _ => ?_)) rfl rfl rfl rfl
    rw [sub_zero]
    have h1 := arctan_lt_pi_div_two (f t)
    have h2 := neg_pi_div_two_lt_arctan (f t)
    have hπ' := (abs_le.mp hπ).2
    have hup : π / 2 ≤ ((piHalfUp p : ℕ) : ℝ) / 2 ^ M.c.S := by
      have e1 : ((piHalfUp p : ℕ) : ℝ) = (((p.piM + p.piD) / 2 : ℕ) : ℝ) + 1 := by
        show (((Nat.shiftRight (Nat.add p.piM p.piD) 1 + 1 : ℕ) : ℕ) : ℝ) = _
        rw [shiftRight_one]
        push_cast
        rfl
      have hq := (nat_div_real (p.piM + p.piD) 2 (by norm_num)).2
      push_cast at hq
      rw [e1, le_div_iff₀ hD]
      have : π * 2 ^ M.c.S ≤ (p.piM : ℝ) + p.piD := by
        have h3 : π ≤ (p.piM : ℝ) / 2 ^ M.c.S + (p.piD : ℝ) / 2 ^ M.c.S := by linarith
        rw [← add_div, le_div_iff₀ hD] at h3
        exact h3
      linarith
    rw [abs_le]
    constructor <;> linarith
  · simp only [cond_true]
    exact atanCore_sound M hπ hu hc

end Kepler.Nonlinear
