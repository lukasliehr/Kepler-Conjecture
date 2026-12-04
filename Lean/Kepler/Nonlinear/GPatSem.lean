import Kepler.Nonlinear.GPatSound
import Kepler.Nonlinear.Kernel

/-!
# The models of a pattern are a semantics; the model of a variable

* `GPat.sem`: the models of a `GPat` are a semantics (`CAP.TaylorModel.Sem`), so the composite operations of
  `CAP/TaylorModel/Sem.lean` hold for them (as `Pat.sem` in Lean4CAP).
* `varT_sound`: the model `varT` of a variable on an interval `[lo, hi]` (units), for a kept slot: it encloses
  `x ↦ (lo + hi) / 2 + (hi - lo) / 2 · u`, where `u` is the monomial of the slot at `x` (the proof of
  `Pat.varTM_sound` in Lean4CAP).
-/

namespace CAP.TaylorModel
open Nat

/-- **The models of a pattern are a semantics.** -/
def GPat.sem {X : Type*} (P : GPat X) : Sem X where
  c := P.c
  D := P.D
  Encl := P.Encl
  hS := rfl
  congr := fun h hfg => h.congr hfg
  of_fields := fun h hv ha hs he => h.of_fields hv ha hs he
  widen := fun δ h hfg => P.widen_sound δ h hfg
  self := fun h => P.self_sound h
  range := fun h => P.range_sound h
  rangeX := fun h => P.rangeX_sound h
  zero := P.zero_sound
  neg := fun h => P.neg_sound h
  add := fun hA hB hok => P.add_sound hA hB hok
  addC := fun hA ng mag dq κ hκ hok => P.addC_sound hA ng mag dq κ hκ hok
  smul := fun hA ng q dq σ hσ hok => P.smul_sound hA ng q dq σ hσ hok
  mul := fun hA hB hok => P.mul_sound hA hB hok
  refresh := fun h => P.refresh_sound h

theorem GPat.ev_at {X : Type*} (P : GPat X) (x : X) {sl : ℕ} (hsl : sl < P.n) (z : ℤ) :
    P.ev x (fun k => if k = sl then z else 0) = z * P.mon x sl := by
  unfold GPat.ev
  rw [Finset.sum_eq_single sl]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_range.mpr hsl) h

end CAP.TaylorModel

namespace Kepler.Nonlinear

open CAP.TaylorModel

/-- Half of a natural number, rounded down, is within one half of the half. -/
theorem half_err (S n : ℕ) :
    |(n : ℝ) / (2 : ℝ) / (2 : ℝ) ^ S - ((n >>> 1 : ℕ) : ℝ) / (2 : ℝ) ^ S| ≤ 1 / (2 : ℝ) ^ S := by
  have hD : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have e1 : n >>> 1 = n / 2 := by simp [Nat.shiftRight_eq_div_pow]
  have e2 : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) := by
    have := Nat.div_add_mod n 2
    exact_mod_cast this.symm
  have h3 : ((n % 2 : ℕ) : ℝ) ≤ 1 := by
    have : n % 2 ≤ 1 := by omega
    exact_mod_cast this
  have h4 : (0 : ℝ) ≤ ((n % 2 : ℕ) : ℝ) := by positivity
  rw [e1]
  have e3 : (n : ℝ) / (2 : ℝ) / (2 : ℝ) ^ S - ((n / 2 : ℕ) : ℝ) / (2 : ℝ) ^ S =
      (((n % 2 : ℕ) : ℝ) / 2) / (2 : ℝ) ^ S := by
    rw [e2]
    field_simp
    ring
  rw [e3, abs_div, abs_of_pos hD]
  apply div_le_div_of_nonneg_right _ hD.le
  rw [abs_of_nonneg (by positivity)]
  linarith

/-- **The model of a variable**: for a kept slot `sl ≠ 0`, `varT` encloses the function
`x ↦ (lo + hi) / 2 + (hi - lo) / 2 · u` (units `2^-S`), where `u` is the monomial of the slot at `x`. -/
theorem varT_sound {X : Type*} (P : GPat X) {sl : ℕ} (hsl : P.kp sl = true) (hsl0 : sl ≠ 0)
    (hsln : sl < P.n) (lo hi : ℕ) (hok : (varT P.c sl lo hi).ok = true) :
    P.Encl (varT P.c sl lo hi)
      (fun x => ((lo + hi : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ P.S + ((hi - lo : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ P.S * P.mon x sl) := by
  set Mm := (lo + hi) >>> 1 with hMm
  set Rr := (hi - lo) >>> 1 with hRr
  have hs : Mm + Rr < 2 ^ P.B := by
    have e : (varT P.c sl lo hi).ok = Nat.blt (Mm + Rr) (2 ^ P.B) := rfl
    rw [e] at hok
    simpa using hok
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero P.n_pos.ne'
  set α : ℕ → ℕ := fun k => (if k = 0 then Mm else 0) + (if k = sl then Rr else 0) with hα
  have hsp : pk P.W P.n (fun k => if k = 0 then Mm else 0) = Mm := by rw [hn']; exact pk_single _ _ _
  have hss : sm P.n (fun k => if k = 0 then Mm else 0) = Mm := by rw [hn']; exact sm_single _ _
  have ha : (varT P.c sl lo hi).a = pk P.W P.n α := by
    show Mm + Rr <<< (P.W * sl) = _
    rw [hα, ← pk_add, hsp, pk_at hsln, Nat.shiftLeft_eq]
  have hαle : ∀ k, α k ≤ Mm + Rr := by
    intro k
    rw [hα]
    simp only
    split_ifs <;> omega
  have hBW : 2 ^ P.B ≤ 2 ^ P.W := Nat.pow_le_pow_right (by norm_num) (by have := P.BW; omega)
  have hlt : pk P.W P.n α < 2 ^ (P.W * P.n) :=
    pk_lt P.W0 (fun k _ => lt_of_le_of_lt (hαle k) (hs.trans_le hBW))
  refine ⟨fun k => ((α k : ℕ) : ℤ), α, ⟨?_, ha, fun k => by simp, ?_, hs, ?_⟩, ?_⟩
  · show ((varT P.c sl lo hi).a : ℤ) = _
    rw [ha, hz_natCast]
    exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)).symm
  · show Mm + Rr = _
    rw [hα, sm_add, hss, sm_at hsln]
  · intro k hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [P.h0] at hk
      exact absurd hk (by simp)
    have hks : k ≠ sl := by
      rintro rfl
      rw [hsl] at hk
      exact absurd hk (by simp)
    rw [hα]
    simp [hk0, hks]
  · intro x hx
    have h1 := half_err P.S (lo + hi)
    have h2 := half_err P.S (hi - lo)
    have hu := P.mon_le x hx sl
    have hev : P.ev x (fun k => ((α k : ℕ) : ℤ)) = (Mm : ℝ) + (Rr : ℝ) * P.mon x sl := by
      rw [P.ev_congr x (d := fun k => (if k = 0 then (Mm : ℤ) else 0) + (if k = sl then (Rr : ℤ) else 0))
        (fun k _ => by rw [hα]; push_cast; split_ifs <;> simp), P.ev_add, P.ev_single hx, P.ev_at x hsln]
      push_cast
      ring
    show |((lo + hi : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ P.S + ((hi - lo : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ P.S * P.mon x sl -
      P.ev x (fun k => ((α k : ℕ) : ℤ)) / 2 ^ P.S| ≤ ((2 : ℕ) : ℝ) / 2 ^ P.S
    rw [hev]
    have hD : (0 : ℝ) < 2 ^ P.S := by positivity
    have e : ((lo + hi : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ P.S + ((hi - lo : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ P.S * P.mon x sl -
        ((Mm : ℝ) + (Rr : ℝ) * P.mon x sl) / 2 ^ P.S =
        (((lo + hi : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ P.S - (Mm : ℝ) / 2 ^ P.S) +
          (((hi - lo : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ P.S - (Rr : ℝ) / 2 ^ P.S) * P.mon x sl := by ring
    rw [e]
    calc |(((lo + hi : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ P.S - (Mm : ℝ) / 2 ^ P.S) +
          (((hi - lo : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ P.S - (Rr : ℝ) / 2 ^ P.S) * P.mon x sl|
        ≤ |((lo + hi : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ P.S - (Mm : ℝ) / 2 ^ P.S| +
          |((hi - lo : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ P.S - (Rr : ℝ) / 2 ^ P.S| * |P.mon x sl| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 / 2 ^ P.S + 1 / 2 ^ P.S * 1 :=
          add_le_add h1 (mul_le_mul h2 hu (abs_nonneg _) (by positivity))
      _ = ((2 : ℕ) : ℝ) / 2 ^ P.S := by push_cast; ring

end Kepler.Nonlinear
