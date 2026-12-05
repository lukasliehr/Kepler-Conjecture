module

public import CAP.TaylorModel.Trig
public import CAP.TaylorModel.Core2
public import CAP.Interval.Expr
public import CAP.TaylorModel.TrigSound
public import CAP.TaylorModel.Comp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import CAP.Interval.ExprSound
public import CAP.TaylorModel.ProgVal

/-!
# A semantics of Taylor models, and the cosine and the sine for every semantics

`Sem X` is a context `c`, a set `D` of points of `X` and an enclosure `Encl T f` of a function `f : X → ℝ` by a
model `T`, together with the soundness of the elementary operations of `Core.lean` (`neg`, `add`, `addC`, `smul`,
`mul`, `refresh`, the two range bounds). The composite operations are compositions of these in the kernel code,
and their soundness is proved here once, for every semantics:

* `Sem.constTM_sound`, `Sem.recip_sound`;
* `Sem.altGo_sound`, `Sem.altSeries_sound`, `Sem.cosTM_sound`, `Sem.sinTM_sound`.
-/

@[expose] public section

namespace CAP.TaylorModel

open CAP.Interval (Ex serK serF serDen horR)

/-- A semantics of the models of a context on a set of points. -/
structure Sem (X : Type*) where
  /-- the context -/
  c : Ctx
  /-- the points -/
  D : Set X
  /-- the enclosure of a function by a model -/
  Encl : TM → (X → ℝ) → Prop
  hS : c.twoS = 2 ^ c.S
  congr : ∀ {T : TM} {f g : X → ℝ}, Encl T f → (∀ x ∈ D, f x = g x) → Encl T g
  of_fields : ∀ {T T' : TM} {f : X → ℝ}, Encl T f → T'.v = T.v → T'.a = T.a → T'.s = T.s → T'.e = T.e →
    Encl T' f
  widen : ∀ {T : TM} {f g : X → ℝ} (δ : ℕ), Encl T f → (∀ x ∈ D, |g x - f x| ≤ (δ : ℝ) / 2 ^ c.S) →
    Encl (widen T δ) g
  self : ∀ {T : TM} {f : X → ℝ}, Encl T f → ∃ g, Encl (polyOnly T) g
  range : ∀ {T : TM} {f : X → ℝ}, Encl T f → ∀ x ∈ D, |f x| ≤ (range T : ℝ) / 2 ^ c.S
  rangeX : ∀ {T : TM} {f : X → ℝ}, Encl T f → ∀ x ∈ D, |f x| ≤ (rangeX c T : ℝ) / 2 ^ c.S
  zero : Encl zeroTM (fun _ => 0)
  neg : ∀ {A : TM} {f : X → ℝ}, Encl A f → Encl (neg c A) (fun x => -f x)
  add : ∀ {A B : TM} {f g : X → ℝ}, Encl A f → Encl B g → (add c A B).ok = true →
    Encl (add c A B) (fun x => f x + g x)
  addC : ∀ {A : TM} {f : X → ℝ}, Encl A f → ∀ (ng : Bool) (mag dq : ℕ) (κ : ℝ),
    |κ - (if ng then -(mag : ℝ) else mag) / 2 ^ c.S| ≤ (dq : ℝ) / 2 ^ c.S → (addC c ng mag dq A).ok = true →
    Encl (addC c ng mag dq A) (fun x => f x + κ)
  smul : ∀ {A : TM} {f : X → ℝ}, Encl A f → ∀ (ng : Bool) (q dq : ℕ) (σ : ℝ),
    |σ - (if ng then -(q : ℝ) else q) / 2 ^ c.S| ≤ (dq : ℝ) / 2 ^ c.S → (smul c ng q dq A).ok = true →
    Encl (smul c ng q dq A) (fun x => σ * f x)
  mul : ∀ {A B : TM} {f g : X → ℝ}, Encl A f → Encl B g → (mul c A B).ok = true →
    Encl (mul c A B) (fun x => f x * g x)
  refresh : ∀ {A : TM} {f : X → ℝ}, Encl A f → Encl (refresh c A) f

namespace Sem

variable {X : Type*} (M : Sem X)

/-! ## Constants -/

theorem ratMag_eq (n d : ℕ) : ratMag M.c n d = (n * 2 ^ M.c.S) / d := by
  show Nat.div (Nat.mul n M.c.twoS) d = _
  rw [M.hS]
  rfl

theorem ratMag_err (a : Bool × ℕ × ℕ) :
    |qval a - (if a.1 then -((ratMag M.c a.2.1 a.2.2 : ℕ) : ℝ) else ((ratMag M.c a.2.1 a.2.2 : ℕ) : ℝ)) /
      2 ^ M.c.S| ≤ ((1 : ℕ) : ℝ) / 2 ^ M.c.S := by
  have h := CAP.TaylorModel.ratMag_err (N := 0) (S := M.c.S) (B := 0) (W := 0) a
  have e : ratMag (mkCtx 0 M.c.S 0 0) a.2.1 a.2.2 = ratMag M.c a.2.1 a.2.2 := by
    rw [M.ratMag_eq]
    rfl
  rw [e] at h
  exact h

/-- The number `1` is the constant `twoS` units. -/
theorem one_exact : |(1 : ℝ) - (if false = true then -((M.c.twoS : ℕ) : ℝ) else ((M.c.twoS : ℕ) : ℝ)) / 2 ^ M.c.S|
    ≤ ((0 : ℕ) : ℝ) / 2 ^ M.c.S := by
  rw [M.hS]
  simp

theorem constTM_sound (ng : Bool) (mag dq : ℕ) (κ : ℝ)
    (hκ : |κ - (if ng then -(mag : ℝ) else mag) / 2 ^ M.c.S| ≤ (dq : ℝ) / 2 ^ M.c.S)
    (hok : (constTM M.c ng mag dq).ok = true) : M.Encl (constTM M.c ng mag dq) (fun _ => κ) :=
  M.congr (M.addC M.zero ng mag dq κ hκ hok) (fun x _ => by simp)

/-! ## Reciprocals -/

/-- A model has a polynomial: without its error it encloses a function. -/
def Poly (T : TM) : Prop := ∃ g, M.Encl (polyOnly T) g

/-- A model encloses the function of its polynomial. -/
theorem Poly.encl {M : Sem X} {T : TM} (h : M.Poly T) : ∃ r, M.Encl (polyOnly T) r ∧ M.Encl T r := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, hr, M.of_fields (M.widen T.e hr (fun x _ => ?_)) rfl rfl rfl (Nat.zero_add _).symm⟩
  rw [sub_self, abs_zero]
  positivity

/-- `recip` certifies `q ≠ 0` on `D` and encloses `1/q` by the polynomial of the witness. -/
theorem recip_sound {Q R : TM} {q : X → ℝ} (hQ : M.Encl Q q) (hR : M.Poly R)
    (hok : (recip M.c Q R).ok = true) :
    (∀ x ∈ M.D, q x ≠ 0) ∧ M.Encl (recip M.c Q R) (fun x => (q x)⁻¹) := by
  obtain ⟨r, hr0, hrR⟩ := hR.encl
  have hokE : (recip M.c Q R).ok = (R.ok &&
      (CAP.TaylorModel.addC M.c false M.c.twoS 0 (CAP.TaylorModel.neg M.c (CAP.TaylorModel.mul M.c R Q))).ok &&
      Nat.blt (2 * CAP.TaylorModel.rangeX M.c (CAP.TaylorModel.addC M.c false M.c.twoS 0
        (CAP.TaylorModel.neg M.c (CAP.TaylorModel.mul M.c R Q)))) M.c.twoS) := rfl
  rw [hokE] at hok
  simp only [Bool.and_eq_true, Nat.blt_eq] at hok
  obtain ⟨⟨_, hDok⟩, heps⟩ := hok
  have hnegok : (CAP.TaylorModel.neg M.c (CAP.TaylorModel.mul M.c R Q)).ok = true := addC_ok hDok
  have hmulok : (CAP.TaylorModel.mul M.c R Q).ok = true := hnegok
  have hM := M.mul hrR hQ hmulok
  have hN := M.neg hM
  have hDc := M.addC hN false M.c.twoS 0 1 M.one_exact hDok
  have hrange := M.rangeX hDc
  set eps := CAP.TaylorModel.rangeX M.c (CAP.TaylorModel.addC M.c false M.c.twoS 0
    (CAP.TaylorModel.neg M.c (CAP.TaylorModel.mul M.c R Q))) with heps_def
  rw [M.hS] at heps
  have hD : (0 : ℝ) < 2 ^ M.c.S := by positivity
  have hepsR : (eps : ℝ) / 2 ^ M.c.S < 1 / 2 := by
    rw [div_lt_iff₀ hD]
    have : ((2 * eps : ℕ) : ℝ) < ((2 ^ M.c.S : ℕ) : ℝ) := by exact_mod_cast heps
    push_cast at this
    linarith
  have hpt : ∀ x ∈ M.D, q x ≠ 0 ∧
      |(q x)⁻¹ - r x| ≤ (eps : ℝ) / 2 ^ M.c.S * ((R.s : ℝ) / 2 ^ M.c.S) / (1 - (eps : ℝ) / 2 ^ M.c.S) := by
    intro x hx
    have h1 := hrange x hx
    have h2 : |1 - r x * q x| ≤ (eps : ℝ) / 2 ^ M.c.S := by
      rw [show 1 - r x * q x = -(r x * q x) + 1 by ring]
      exact h1
    have h3 : |r x| ≤ (R.s : ℝ) / 2 ^ M.c.S := by
      have := M.range hr0 x hx
      simpa [CAP.TaylorModel.range, polyOnly] using this
    exact recip_err_real h2 hepsR h3
  refine ⟨fun x hx => (hpt x hx).1, ?_⟩
  have he : (recip M.c Q R).e = R.e + (R.s * eps + (2 ^ M.c.S - eps - 1)) / (2 ^ M.c.S - eps) := by
    show R.e + (R.s * eps + (M.c.twoS - eps - 1)) / (M.c.twoS - eps) = _
    rw [M.hS]
  refine M.of_fields (M.widen (R.e + (R.s * eps + (2 ^ M.c.S - eps - 1)) / (2 ^ M.c.S - eps)) hr0
    (fun x hx => ?_)) rfl rfl rfl (by rw [he]; exact (Nat.zero_add _).symm)
  have h := (hpt x hx).2
  have hden : 0 < 2 ^ M.c.S - eps := by omega
  have hceil := le_ceil_div (R.s * eps) (2 ^ M.c.S - eps) hden
  have hepsle : eps ≤ 2 ^ M.c.S := by omega
  have hcastden : ((2 ^ M.c.S - eps : ℕ) : ℝ) = 2 ^ M.c.S - eps := by push_cast [Nat.cast_sub hepsle]; ring
  rw [hcastden] at hceil
  push_cast at hceil
  have hRe : (0 : ℝ) ≤ R.e := by positivity
  have hdpos : (0 : ℝ) < 2 ^ M.c.S - eps := by
    have : ((eps : ℕ) : ℝ) < ((2 ^ M.c.S : ℕ) : ℝ) := by exact_mod_cast (by omega : eps < 2 ^ M.c.S)
    push_cast at this
    linarith
  have hfrac : (eps : ℝ) / 2 ^ M.c.S * ((R.s : ℝ) / 2 ^ M.c.S) / (1 - (eps : ℝ) / 2 ^ M.c.S) =
      ((R.s : ℝ) * eps / (2 ^ M.c.S - eps)) / 2 ^ M.c.S := by
    field_simp
  rw [hfrac] at h
  push_cast
  calc |(q x)⁻¹ - r x| ≤ ((R.s : ℝ) * eps / (2 ^ M.c.S - eps)) / 2 ^ M.c.S := h
    _ ≤ ((((R.s * eps + (2 ^ M.c.S - eps - 1)) / (2 ^ M.c.S - eps) : ℕ) : ℝ)) / 2 ^ M.c.S :=
        div_le_div_of_nonneg_right (by exact_mod_cast hceil) hD.le
    _ ≤ ((R.e : ℝ) + (((R.s * eps + (2 ^ M.c.S - eps - 1)) / (2 ^ M.c.S - eps) : ℕ) : ℝ)) / 2 ^ M.c.S := by
        gcongr
        linarith

/-! ## cos and sin -/

/-- **Soundness of the nested rule.** -/
theorem altGo_sound {α β : ℕ} {Z : TM} {z : X → ℝ} (hZ : M.Encl Z z) :
    ∀ (n off : ℕ), (altGo M.c α β Z n off).ok = true →
      M.Encl (altGo M.c α β Z n off) (fun x => horR (z x) (fun j => (serK α β (off + j) : ℝ)) n) := by
  intro n
  induction n with
  | zero =>
    intro off hok
    rw [altGo_zero] at hok ⊢
    exact M.constTM_sound false M.c.twoS 0 (1 : ℝ) M.one_exact hok
  | succ n ih =>
    intro off hok
    rw [altGo_succ] at hok ⊢
    have h1 : (CAP.TaylorModel.neg M.c (CAP.TaylorModel.smul M.c false (ratMag M.c 1 (serK α β off)) 1
        (CAP.TaylorModel.mul M.c Z (altGo M.c α β Z n (off + 1))))).ok = true := addC_ok hok
    have h2 : (CAP.TaylorModel.smul M.c false (ratMag M.c 1 (serK α β off)) 1
        (CAP.TaylorModel.mul M.c Z (altGo M.c α β Z n (off + 1)))).ok = true := h1
    have h3 := smul_ok h2
    have hH := ih (off + 1) (mul_ok h3).2
    have hm := M.mul hZ hH h3
    have hs := M.smul hm false (ratMag M.c 1 (serK α β off)) 1
      (qval (false, 1, serK α β off)) (M.ratMag_err (false, 1, serK α β off)) h2
    have ha := M.addC (M.neg hs) false M.c.twoS 0 (1 : ℝ) M.one_exact hok
    refine M.congr ha (fun x _ => ?_)
    have e : (fun j => (serK α β (off + (j + 1)) : ℝ)) = fun j => (serK α β (off + 1 + j) : ℝ) := by
      funext j
      rw [show off + (j + 1) = off + 1 + j by omega]
    show -(qval (false, 1, serK α β off) * (z x * horR (z x) (fun j => (serK α β (off + 1 + j) : ℝ)) n)) + 1
      = 1 - z x / (serK α β (off + 0) : ℝ) * horR (z x) (fun j => (serK α β (off + (j + 1)) : ℝ)) n
    have hq : qval (false, 1, serK α β off) = 1 / (serK α β off : ℝ) := by simp [qval]
    rw [e, Nat.add_zero, hq]
    ring_nf

/-- **Soundness of the series.** -/
theorem altSeries_sound {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) {Z0 : TM} {f : X → ℝ}
    (hZ : M.Encl Z0 (fun x => f x ^ 2)) (n : ℕ) (hok : (altSeries M.c α β n Z0).ok = true) :
    M.Encl (altSeries M.c α β n Z0) (fun x => serF α β (f x)) := by
  obtain ⟨hH, _, hr⟩ := altSeries_ok hok
  have hZr := M.refresh hZ
  have hG := M.altGo_sound (α := α) (β := β) hZr n 0 hH
  set Z := CAP.TaylorModel.refresh M.c Z0 with hZdef
  set rz := Z.s + Z.e with hrz
  rw [M.hS] at hr
  have hr' : 2 * rz ≤ serK α β (n + 1) * 2 ^ M.c.S := hr
  have h2S : (0 : ℝ) < 2 ^ M.c.S := by positivity
  have hden : (0 : ℝ) < serDen α β (n + 1) := CAP.Interval.serDen_pos hα hβ (n + 1)
  have hden' : serDen α β (n + 1) ≠ 0 := hden.ne'
  have hDpos : 0 < (2 ^ M.c.S) ^ n * serDenN α β (n + 1) := by
    have h : (0 : ℝ) < (((2 ^ M.c.S) ^ n * serDenN α β (n + 1) : ℕ) : ℝ) := by
      push_cast
      rw [serDenN_eq]
      positivity
    exact_mod_cast h
  have hrem : ∀ x ∈ M.D,
      |serF α β (f x) - horR (f x ^ 2) (fun j => (serK α β (0 + j) : ℝ)) n| ≤
        (((2 * rz ^ (n + 1) + (M.c.twoS ^ n * serDenN α β (n + 1) - 1))
          / (M.c.twoS ^ n * serDenN α β (n + 1)) : ℕ) : ℝ) / 2 ^ M.c.S := by
    rw [M.hS]
    intro x hx
    have hx0 : (0 : ℝ) ≤ f x ^ 2 := sq_nonneg _
    have hxb : f x ^ 2 ≤ (rz : ℝ) / 2 ^ M.c.S := by
      have h := M.range hZr x hx
      rw [abs_of_nonneg hx0] at h
      exact h
    have hk : 2 * f x ^ 2 ≤ (serK α β (n + 1) : ℝ) := by
      have h1 : ((2 * rz : ℕ) : ℝ) ≤ ((serK α β (n + 1) * 2 ^ M.c.S : ℕ) : ℝ) := by exact_mod_cast hr'
      push_cast at h1
      have h2 : 2 * ((rz : ℝ) / 2 ^ M.c.S) ≤ serK α β (n + 1) := by
        rw [← mul_div_assoc, div_le_iff₀ h2S]
        exact h1
      linarith
    have htail := CAP.Interval.ser_tail hα hβ hk
    have e0 : (fun j => (serK α β (0 + j) : ℝ)) = fun j => (serK α β j : ℝ) := by
      funext j
      rw [Nat.zero_add]
    rw [e0, CAP.Interval.ser_partial_eq]
    refine htail.trans ?_
    have hpow : f x ^ (2 * (n + 1)) ≤ ((rz : ℝ) / 2 ^ M.c.S) ^ (n + 1) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ hx0 hxb (n + 1)
    have hceil := le_ceil_div (2 * rz ^ (n + 1)) ((2 ^ M.c.S) ^ n * serDenN α β (n + 1)) hDpos
    calc 2 * (f x ^ (2 * (n + 1)) / serDen α β (n + 1))
        ≤ 2 * (((rz : ℝ) / 2 ^ M.c.S) ^ (n + 1) / serDen α β (n + 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow hden.le) (by norm_num)
      _ = (((2 * rz ^ (n + 1) : ℕ) : ℝ) / (((2 ^ M.c.S) ^ n * serDenN α β (n + 1) : ℕ) : ℝ)) / 2 ^ M.c.S := by
          push_cast
          rw [serDenN_eq, div_pow, pow_succ]
          field_simp
          ring
      _ ≤ _ := div_le_div_of_nonneg_right hceil h2S.le
  have hw := M.widen _ hG hrem
  exact M.of_fields hw rfl rfl rfl rfl

/-- **Soundness of the cosine.** -/
theorem cosTM_sound {G : TM} {g : X → ℝ} (hG : M.Encl G g) (n : ℕ) (hok : (cosTM M.c n G).ok = true) :
    M.Encl (cosTM M.c n G) (fun x => Real.cos (g x)) := by
  have hok' : (altSeries M.c 1 2 n (CAP.TaylorModel.mul M.c G G)).ok = true := hok
  have hZ := M.congr (M.mul hG hG (altSeries_ok hok').2.1) (g := fun x => g x ^ 2) (fun x _ => by ring)
  have h := M.altSeries_sound (by norm_num) (by norm_num) hZ n hok'
  exact M.congr h (fun x _ => (CAP.Interval.cos_eq_ser (g x)).symm)

/-- **Soundness of the sine.** -/
theorem sinTM_sound {G : TM} {g : X → ℝ} (hG : M.Encl G g) (n : ℕ) (hok : (sinTM M.c n G).ok = true) :
    M.Encl (sinTM M.c n G) (fun x => Real.sin (g x)) := by
  have hok' : (CAP.TaylorModel.mul M.c G (altSeries M.c 2 3 n (CAP.TaylorModel.mul M.c G G))).ok = true := hok
  have hA := (mul_ok hok').2
  have hZ := M.congr (M.mul hG hG (altSeries_ok hA).2.1) (g := fun x => g x ^ 2) (fun x _ => by ring)
  have h := M.altSeries_sound (by norm_num) (by norm_num) hZ n hA
  have hm := M.mul hG h hok'
  refine M.congr hm (fun x _ => ?_)
  show g x * serF 2 3 (g x) = Real.sin (g x)
  rw [← CAP.Interval.sinc_eq_ser, mul_sinc]

end Sem

end CAP.TaylorModel
