import Kepler.Nonlinear.Ext
import Kepler.Nonlinear.Entry
import Kepler.Nonlinear.MatanReal

/-!
# (C1) Nonlinear inequalities: soundness of the extended programs

* `opSin_sound`, `opCos_sound`: the series `sinTM`, `cosTM`, for every semantics;
* `opSqrt_pos`: a square root with a valid model has a positive argument on the points;
* `maG_sound`, `opMatan_sound`: Horner's rule for the series of `matan` with the bound `matan_series_bound`, and
  `atan (√u) / √u` for a positive argument;
* `XInstr.val`, `xprogVal`: the real values of extended instructions and programs; `xrun_sound`;
* `xentry_sound`: the theorem of an entry whose disjuncts are extended programs.
-/

namespace Kepler.Nonlinear

open CAP.TaylorModel

variable {X : Type*} (M : Sem X)

/-! ## Sines and cosines -/

theorem opSin_sound {x : TM} {f : X → ℝ} (hx : Valid M x f) :
    Valid M (opSin M.c x) (fun t => Real.sin (f t)) := by
  intro hok
  have hok' : (sinTM M.c 9 x).ok = true := hok
  exact M.refresh (M.sinTM_sound (hx (sinTM_ok hok')) 9 hok')

theorem opCos_sound {x : TM} {f : X → ℝ} (hx : Valid M x f) :
    Valid M (opCos M.c x) (fun t => Real.cos (f t)) := by
  intro hok
  have hok' : (cosTM M.c 9 x).ok = true := hok
  exact M.refresh (M.cosTM_sound (hx (cosTM_ok hok')) 9 hok')

/-! ## Square roots and reciprocals with valid models -/

/-- A reciprocal with a valid model has an argument with a valid model. -/
theorem opInv_ok {c : Ctx} {D : TM} (h : (opInv c D).ok = true) : D.ok = true := by
  rw [opInv_eq] at h
  have h' : ((recip c D (invR c D)).ok && Nat.blt 0 (coef0 c D).2) = true := h
  rw [Bool.and_eq_true] at h'
  obtain ⟨_, hmul⟩ := recip_ok h'.1
  exact (mul_ok hmul).2

/-- **A square root with a valid model**: the argument is positive on the points. -/
theorem opSqrt_pos {u : TM} {f : X → ℝ} (hu : Valid M u f) (hok : (opSqrt M.c u).ok = true) :
    ∀ t ∈ M.D, 0 < f t := by
  rw [opSqrt_eq] at hok
  have hok' : ((sqrtP M.c u).ok && (sqrtE M.c u).ok && !(coef0 M.c u).1 &&
      Nat.blt (Nat.add (sqrtU M.c u).s (sqrtU M.c u).e) (coef0 M.c u).2 &&
      Nat.blt (sqrtV M.c u).s (sqrtR M.c u) &&
      Nat.ble (Nat.mul (sqrtR M.c u) (sqrtR M.c u)) (Nat.mul (coef0 M.c u).2 M.c.twoS)) = true := hok
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hok'
  obtain ⟨⟨⟨⟨⟨hPok, hEok⟩, _⟩, hrho⟩, _⟩, _⟩ := hok'
  have hD : (0 : ℝ) < 2 ^ M.c.S := by positivity
  have hE0 : (add M.c u (neg M.c (mul M.c (sqrtP M.c u) (sqrtP M.c u)))).ok = true := hEok
  obtain ⟨huok, _⟩ := add_ok hE0
  have hP0 : (addC M.c false (sqrtR M.c u) 0 (polyOnly (sqrtV M.c u))).ok = true := hPok
  have hP1 := addC_ok hP0
  have hVok : (sqrtV M.c u).ok = true := hP1
  have hVadd : (add M.c (smul M.c false (Nat.div (Nat.mul M.c.twoS M.c.twoS) (Nat.mul 2 (sqrtR M.c u))) 0
      (sqrtU M.c u))
      (smul M.c true (Nat.div (Nat.pow M.c.twoS 4)
        (Nat.mul 8 (Nat.mul (sqrtR M.c u) (Nat.mul (sqrtR M.c u) (sqrtR M.c u))))) 0
        (refresh M.c (mul M.c (sqrtU M.c u) (sqrtU M.c u))))).ok = true := hVok
  obtain ⟨hs1, _⟩ := add_ok hVadd
  have hUok : (sqrtU M.c u).ok = true := smul_ok hs1
  have hCok : (addC M.c true (coef0 M.c u).2 0 u).ok = true := hUok
  have eU : M.Encl (sqrtU M.c u) (fun t => f t + (-((coef0 M.c u).2 : ℝ)) / 2 ^ M.c.S) :=
    M.refresh (M.addC (hu huok) true (coef0 M.c u).2 0 _ (exact_neg M (coef0 M.c u).2) hCok)
  intro t ht
  have hr : |f t + (-((coef0 M.c u).2 : ℝ)) / 2 ^ M.c.S| ≤
      ((Nat.add (sqrtU M.c u).s (sqrtU M.c u).e : ℕ) : ℝ) / 2 ^ M.c.S := M.range eU t ht
  have h1 := (abs_le.mp hr).1
  have hlt : ((Nat.add (sqrtU M.c u).s (sqrtU M.c u).e : ℕ) : ℝ) < (((coef0 M.c u).2 : ℕ) : ℝ) := by
    exact_mod_cast hrho
  have h2 := div_lt_div_of_pos_right hlt hD
  have e : (-((coef0 M.c u).2 : ℝ)) / 2 ^ M.c.S = -(((coef0 M.c u).2 : ℝ) / 2 ^ M.c.S) := by ring
  rw [e] at h1
  linarith

/-! ## The function `matan` -/

theorem maG_zero (c : Ctx) (u : TM) (i : ℕ) :
    maG c u 0 i = constTM c false (ratMag c 1 (Nat.add (Nat.mul 2 i) 1)) 1 := rfl

theorem maG_succ (c : Ctx) (u : TM) (k i : ℕ) : maG c u (k + 1) i =
    refresh c (addC c false (ratMag c 1 (Nat.add (Nat.mul 2 i) 1)) 1
      (neg c (mul c u (maG c u k (Nat.add i 1))))) := by
  show withT (maG c u k (Nat.add i 1)) (fun h =>
    refresh c (addC c false (ratMag c 1 (Nat.add (Nat.mul 2 i) 1)) 1 (neg c (mul c u h)))) = _
  rw [withT_eq]

/-- The real value of Horner's rule: `Σ_{j ≤ k} (-x)^j / (2 (i + j) + 1)`. -/
noncomputable def maR (x : ℝ) : ℕ → ℕ → ℝ
  | 0, i => qval (false, 1, 2 * i + 1)
  | k + 1, i => -(x * maR x k (i + 1)) + qval (false, 1, 2 * i + 1)

theorem maR_closed (x : ℝ) : ∀ (k i : ℕ),
    maR x k i = ∑ j ∈ Finset.range (k + 1), (-x) ^ j / (2 * ((i + j : ℕ) : ℝ) + 1)
  | 0, i => by
    simp [maR, qval]
  | k + 1, i => by
    have ih := maR_closed x k (i + 1)
    rw [Finset.sum_range_succ' _ (k + 1)]
    show -(x * maR x k (i + 1)) + qval (false, 1, 2 * i + 1) = _
    rw [ih, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [pow_succ]
      push_cast
      ring
    · simp [qval]

theorem maR_matanPoly (x : ℝ) (K : ℕ) : maR x K 0 = matanPoly K x := by
  rw [maR_closed]
  unfold matanPoly
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp

/-- **Horner's rule on models.** -/
theorem maG_sound {u : TM} {f : X → ℝ} (hu : M.Encl u f) : ∀ (k i : ℕ), (maG M.c u k i).ok = true →
    M.Encl (maG M.c u k i) (fun t => maR (f t) k i)
  | 0, i, hok => by
    rw [maG_zero] at hok ⊢
    exact M.constTM_sound false _ 1 _ (M.ratMag_err (false, 1, 2 * i + 1)) hok
  | k + 1, i, hok => by
    rw [maG_succ] at hok ⊢
    have hok1 : (addC M.c false (ratMag M.c 1 (Nat.add (Nat.mul 2 i) 1)) 1
        (neg M.c (mul M.c u (maG M.c u k (Nat.add i 1))))).ok = true := hok
    have hok2 := addC_ok hok1
    have hok3 : (mul M.c u (maG M.c u k (Nat.add i 1))).ok = true := hok2
    have ih := maG_sound hu k (i + 1) (mul_ok hok3).2
    have hm := M.mul hu ih hok3
    exact M.refresh (M.addC (M.neg hm) false _ 1 _ (M.ratMag_err (false, 1, 2 * i + 1)) hok1)

/-- `u - c₀` for the centre `c₀` of `u`. -/
def maU (c : Ctx) (u : TM) : TM := refresh c (addC c (!(coef0 c u).1) (coef0 c u).2 0 u)

theorem opMatan_eq (c : Ctx) (p : NPar) (u : TM) : opMatan c p u =
    cond (Nat.ble (Nat.mul 8 (Nat.add (coef0 c u).2 (Nat.add (maU c u).s (maU c u).e))) c.twoS)
      (⟨(maG c u 13 0).v, (maG c u 13 0).a, (maG c u 13 0).s, Nat.add (maG c u 13 0).e (matanTail c),
        (maG c u 13 0).ok && (maU c u).ok⟩ : TM)
      (opDiv c (opAtan c p (opSqrt c u)) (opSqrt c u)) := by
  simp only [opMatan, maU, frc_eq, withT_eq]

/-- The bound of the rest of the series in units. -/
theorem matanTail_bound (c : Ctx) (S : ℕ) (hS : c.twoS = 2 ^ S) :
    (1 : ℝ) / (8 ^ 13 * (7 * (2 * ((13 : ℕ) : ℝ) + 3))) ≤ ((matanTail c : ℕ) : ℝ) / 2 ^ S := by
  have hb : 0 < 8 ^ 13 * (7 * 29) := by norm_num
  have h := (nat_div_real c.twoS (8 ^ 13 * (7 * 29)) hb).2
  have hD : (0 : ℝ) < 2 ^ S := by positivity
  have e : ((matanTail c : ℕ) : ℝ) = ((c.twoS / (8 ^ 13 * (7 * 29)) : ℕ) : ℝ) + 1 := by
    show (((c.twoS / (8 ^ 13 * (7 * 29)) + 1 : ℕ) : ℕ) : ℝ) = _
    push_cast
    rfl
  have hbr : (((8 ^ 13 * (7 * 29) : ℕ) : ℕ) : ℝ) = 8 ^ 13 * (7 * (2 * ((13 : ℕ) : ℝ) + 3)) := by
    push_cast
    norm_num
  have h2 : ((c.twoS : ℕ) : ℝ) = 2 ^ S := by
    rw [hS]
    push_cast
    rfl
  rw [e, le_div_iff₀ hD, ← hbr]
  rw [h2] at h
  have e3 : (1 : ℝ) / (((8 ^ 13 * (7 * 29) : ℕ) : ℕ) : ℝ) * 2 ^ S =
      2 ^ S / (((8 ^ 13 * (7 * 29) : ℕ) : ℕ) : ℝ) := by ring
  rw [e3]
  exact h.le

/-- **The function `matan` of a model.** -/
theorem opMatan_sound {p : NPar} (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ M.c.S| ≤ (p.piD : ℝ) / 2 ^ M.c.S)
    {u : TM} {f : X → ℝ} (hu : Valid M u f) :
    Valid M (opMatan M.c p u) (fun t => matan (f t)) := by
  intro hok
  rw [opMatan_eq] at hok ⊢
  have hD : (0 : ℝ) < 2 ^ M.c.S := by positivity
  cases hc : Nat.ble (Nat.mul 8 (Nat.add (coef0 M.c u).2 (Nat.add (maU M.c u).s (maU M.c u).e))) M.c.twoS
  · -- the quotient of the arc tangent of the root and the root
    rw [hc] at hok
    simp only [cond_false] at hok ⊢
    have e : opDiv M.c (opAtan M.c p (opSqrt M.c u)) (opSqrt M.c u) =
        refresh M.c (mul M.c (opAtan M.c p (opSqrt M.c u)) (opInv M.c (opSqrt M.c u))) := by
      simp only [opDiv, withT_eq]
    have hok' : (mul M.c (opAtan M.c p (opSqrt M.c u)) (opInv M.c (opSqrt M.c u))).ok = true := by
      rw [e] at hok
      exact hok
    have hsok : (opSqrt M.c u).ok = true := opInv_ok (mul_ok hok').2
    have hpos := opSqrt_pos M hu hsok
    have hs := opSqrt_sound M hu
    have hd := opDiv_sound M (opAtan_sound M hπ hs) hs hok
    exact M.congr hd (fun t ht => by rw [matan_of_pos (hpos t ht)])
  · -- the series
    rw [hc] at hok
    simp only [cond_true] at hok ⊢
    have hok' : ((maG M.c u 13 0).ok && (maU M.c u).ok) = true := hok
    rw [Bool.and_eq_true] at hok'
    obtain ⟨hHok, hUok⟩ := hok'
    have hCok : (addC M.c (!(coef0 M.c u).1) (coef0 M.c u).2 0 u).ok = true := hUok
    have huok : u.ok = true := addC_ok hCok
    have eu := hu huok
    have eU : M.Encl (maU M.c u) (fun t => f t +
        (if (!(coef0 M.c u).1) = true then -((coef0 M.c u).2 : ℝ) else ((coef0 M.c u).2 : ℝ)) / 2 ^ M.c.S) :=
      M.refresh (M.addC eu (!(coef0 M.c u).1) (coef0 M.c u).2 0 _
        (exact_const M (!(coef0 M.c u).1) (coef0 M.c u).2) hCok)
    have eH := maG_sound M eu 13 0 hHok
    have hle : 8 * ((coef0 M.c u).2 + ((maU M.c u).s + (maU M.c u).e)) ≤ M.c.twoS := Nat.le_of_ble_eq_true hc
    have hf8 : ∀ t ∈ M.D, |f t| ≤ 1 / 8 := by
      intro t ht
      have hr : |f t + (if (!(coef0 M.c u).1) = true then -((coef0 M.c u).2 : ℝ)
          else ((coef0 M.c u).2 : ℝ)) / 2 ^ M.c.S| ≤
          ((Nat.add (maU M.c u).s (maU M.c u).e : ℕ) : ℝ) / 2 ^ M.c.S := M.range eU t ht
      have hκ : |(if (!(coef0 M.c u).1) = true then -((coef0 M.c u).2 : ℝ)
          else ((coef0 M.c u).2 : ℝ)) / 2 ^ M.c.S| = ((coef0 M.c u).2 : ℝ) / 2 ^ M.c.S := by
        have h0 : (0 : ℝ) ≤ ((coef0 M.c u).2 : ℝ) / 2 ^ M.c.S := by positivity
        split_ifs
        · rw [neg_div, abs_neg, abs_of_nonneg h0]
        · rw [abs_of_nonneg h0]
      have h1 : |f t| ≤ |f t + (if (!(coef0 M.c u).1) = true then -((coef0 M.c u).2 : ℝ)
          else ((coef0 M.c u).2 : ℝ)) / 2 ^ M.c.S| + |(if (!(coef0 M.c u).1) = true then -((coef0 M.c u).2 : ℝ)
          else ((coef0 M.c u).2 : ℝ)) / 2 ^ M.c.S| := by
        have := abs_sub (f t + (if (!(coef0 M.c u).1) = true then -((coef0 M.c u).2 : ℝ)
          else ((coef0 M.c u).2 : ℝ)) / 2 ^ M.c.S) ((if (!(coef0 M.c u).1) = true then -((coef0 M.c u).2 : ℝ)
          else ((coef0 M.c u).2 : ℝ)) / 2 ^ M.c.S)
        rw [add_sub_cancel_right] at this
        exact this
      rw [hκ] at h1
      have hle' : ((8 * ((coef0 M.c u).2 + ((maU M.c u).s + (maU M.c u).e)) : ℕ) : ℝ) ≤ ((M.c.twoS : ℕ) : ℝ) := by
        exact_mod_cast hle
      have h2S : ((M.c.twoS : ℕ) : ℝ) = 2 ^ M.c.S := by
        rw [M.hS]
        push_cast
        rfl
      rw [h2S] at hle'
      push_cast at hle'
      have hr' : |f t + (if (!(coef0 M.c u).1) = true then -((coef0 M.c u).2 : ℝ)
          else ((coef0 M.c u).2 : ℝ)) / 2 ^ M.c.S| ≤
          (((maU M.c u).s : ℝ) + ((maU M.c u).e : ℝ)) / 2 ^ M.c.S := by
        have e : ((Nat.add (maU M.c u).s (maU M.c u).e : ℕ) : ℝ) = ((maU M.c u).s : ℝ) + ((maU M.c u).e : ℝ) := by
          show (((maU M.c u).s + (maU M.c u).e : ℕ) : ℝ) = _
          push_cast
          rfl
        rw [e] at hr
        exact hr
      have h3 : ((coef0 M.c u).2 : ℝ) / 2 ^ M.c.S + (((maU M.c u).s : ℝ) + ((maU M.c u).e : ℝ)) / 2 ^ M.c.S ≤ 1 / 8 := by
        rw [← add_div, div_le_iff₀ hD]
        linarith
      linarith
    have key : ∀ t ∈ M.D, |matan (f t) - maR (f t) 13 0| ≤ ((matanTail M.c : ℕ) : ℝ) / 2 ^ M.c.S := by
      intro t ht
      rw [maR_matanPoly]
      exact (matan_series_bound 13 (hf8 t ht)).trans (matanTail_bound M.c M.c.S M.hS)
    exact M.of_fields (M.widen (matanTail M.c) eH key) rfl rfl rfl rfl

/-! ## Extended instructions and programs -/

/-- The real value of the register that an extended instruction defines. -/
noncomputable def XInstr.val (κ : ℕ → ℝ) (env : List ℝ) : XInstr → ℝ
  | .base i => i.val κ env
  | .sin a => Real.sin (env.getD a 0)
  | .cos a => Real.cos (env.getD a 0)
  | .matan a => Kepler.Nonlinear.matan (env.getD a 0)

/-- The constant of an extended instruction lies in its ball. -/
def XInstr.ballOK (S : ℕ) (κ : ℕ → ℝ) : XInstr → Prop
  | .base i => i.ballOK S κ
  | _ => True

/-- The real value of the last register of an extended program. -/
noncomputable def xprogVal (κ : ℕ → ℝ) : List XInstr → List ℝ → ℝ
  | [], env => env.getD 0 0
  | i :: is, env => xprogVal κ is (i.val κ env :: env)

theorem xrun_nil (c : Ctx) (p : NPar) (env : List TM) : xrun c p [] env = nthM env 0 := rfl

theorem xrun_cons (c : Ctx) (p : NPar) (i : XInstr) (is : List XInstr) (env : List TM) :
    xrun c p (i :: is) env = xrun c p is (xstep c p env i :: env) := by
  show withT (xstep c p env i) (fun t => xrun c p is (t :: env)) = _
  rw [withT_eq]

/-- **One extended instruction.** -/
theorem xstep_sound {p : NPar} (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ M.c.S| ≤ (p.piD : ℝ) / 2 ^ M.c.S)
    {κ : ℕ → ℝ} {envT : List TM} {envF : List (X → ℝ)} (h : EnvValid M envT envF) :
    ∀ i : XInstr, i.ballOK M.c.S κ →
      Valid M (xstep M.c p envT i) (fun t => i.val κ (envF.map (fun g => g t)))
  | .base i, hb => step_sound M hπ h i hb
  | .sin a, _ => opSin_sound M (nthM_valid M h a)
  | .cos a, _ => opCos_sound M (nthM_valid M h a)
  | .matan a, _ => opMatan_sound M hπ (nthM_valid M h a)

/-- **An extended program.** -/
theorem xrun_sound {p : NPar} (hπ : |Real.pi - (p.piM : ℝ) / 2 ^ M.c.S| ≤ (p.piD : ℝ) / 2 ^ M.c.S)
    {κ : ℕ → ℝ} : ∀ (prog : List XInstr) {envT : List TM} {envF : List (X → ℝ)},
    EnvValid M envT envF → (∀ i ∈ prog, i.ballOK M.c.S κ) →
      Valid M (xrun M.c p prog envT) (fun t => xprogVal κ prog (envF.map (fun g => g t)))
  | [], envT, envF, h, _ => by
    rw [xrun_nil]
    exact nthM_valid M h 0
  | i :: is, envT, envF, h, hb => by
    rw [xrun_cons]
    have hs := xstep_sound M hπ (κ := κ) h i (hb i (List.mem_cons_self))
    have h' : EnvValid M (xstep M.c p envT i :: envT) ((fun t => i.val κ (envF.map (fun g => g t))) :: envF) :=
      List.Forall₂.cons hs h
    exact xrun_sound hπ is h' (fun j hj => hb j (List.mem_cons_of_mem _ hj))

/-- A program of `Kernel.lean` as an extended program has the same value. -/
theorem xprogVal_base (κ : ℕ → ℝ) : ∀ (prog : List Instr) (env : List ℝ),
    xprogVal κ (prog.map XInstr.base) env = progVal κ prog env
  | [], _ => rfl
  | i :: is, env => by
    show xprogVal κ (is.map XInstr.base) ((XInstr.base i).val κ env :: env) = progVal κ is (i.val κ env :: env)
    exact xprogVal_base κ is _

/-! ## The test of an extended disjunct on a box -/

/-- **The test of an extended disjunct on a box.** -/
theorem xleafK_sound {prog : List XInstr} {κ : ℕ → ℝ} (hb : ∀ i ∈ prog, i.ballOK 44 κ) {strict : Bool} {b : Box}
    (h : leafK c6 par6 strict (xrunEv prog) b = true) : ∀ x : ℕ → ℝ, b.mem x →
      if strict = true then xprogVal κ prog [x 5, x 4, x 3, x 2, x 1, x 0] < 0
      else xprogVal κ prog [x 5, x 4, x 3, x 2, x 1, x 0] ≤ 0 := by
  rw [leafK_eq, ← M6_c] at h
  have henv : EnvValid M6
      [varT M6.c 52 b.l5 b.h5, varT M6.c 47 b.l4 b.h4, varT M6.c 45 b.l3 b.h3, varT M6.c 39 b.l2 b.h2,
        varT M6.c 36 b.l1 b.h1, varT M6.c 35 b.l0 b.h0]
      [fun t => ((b.l5 + b.h5 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 + ((b.h5 - b.l5 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 * t 5,
        fun t => ((b.l4 + b.h4 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 + ((b.h4 - b.l4 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 * t 4,
        fun t => ((b.l3 + b.h3 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 + ((b.h3 - b.l3 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 * t 3,
        fun t => ((b.l2 + b.h2 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 + ((b.h2 - b.l2 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 * t 2,
        fun t => ((b.l1 + b.h1 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 + ((b.h1 - b.l1 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 * t 1,
        fun t => ((b.l0 + b.h0 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 + ((b.h0 - b.l0 : ℕ) : ℝ) / (2 : ℝ) / (2 : ℝ) ^ 44 * t 0] :=
    List.Forall₂.cons (var_valid (a := 5) (by norm_num) (by decide))
      (List.Forall₂.cons (var_valid (a := 4) (by norm_num) (by decide))
        (List.Forall₂.cons (var_valid (a := 3) (by norm_num) (by decide))
          (List.Forall₂.cons (var_valid (a := 2) (by norm_num) (by decide))
            (List.Forall₂.cons (var_valid (a := 1) (by norm_num) (by decide))
              (List.Forall₂.cons (var_valid (a := 0) (by norm_num) (by decide)) List.Forall₂.nil)))))
  have hrun := xrun_sound M6 pi_par6 (κ := κ) prog henv hb
  have hleaf := leafOK_sound M6 hrun h
  intro x hx
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hx
  obtain ⟨τ0, hτ0, e0⟩ := affine_point h0.1 h0.2
  obtain ⟨τ1, hτ1, e1⟩ := affine_point h1.1 h1.2
  obtain ⟨τ2, hτ2, e2⟩ := affine_point h2.1 h2.2
  obtain ⟨τ3, hτ3, e3⟩ := affine_point h3.1 h3.2
  obtain ⟨τ4, hτ4, e4⟩ := affine_point h4.1 h4.2
  obtain ⟨τ5, hτ5, e5⟩ := affine_point h5.1 h5.2
  set t : ℕ → ℝ := fun a => match a with
    | 0 => τ0 | 1 => τ1 | 2 => τ2 | 3 => τ3 | 4 => τ4 | 5 => τ5 | _ => 0 with ht
  have htD : t ∈ M6.D := by
    intro i
    show |t i| ≤ 1
    rw [ht]
    match i with
    | 0 => exact hτ0
    | 1 => exact hτ1
    | 2 => exact hτ2
    | 3 => exact hτ3
    | 4 => exact hτ4
    | 5 => exact hτ5
    | n + 6 => simp
  have hfin := hleaf t htD
  simp only [List.map] at hfin
  have t0 : t 0 = τ0 := rfl
  have t1 : t 1 = τ1 := rfl
  have t2 : t 2 = τ2 := rfl
  have t3 : t 3 = τ3 := rfl
  have t4 : t 4 = τ4 := rfl
  have t5 : t 5 = τ5 := rfl
  rw [t0, t1, t2, t3, t4, t5, e0, e1, e2, e3, e4, e5] at hfin
  exact hfin

/-! ## The theorem of an entry with extended programs -/

/-- The constant of an extended instruction is a constant of the list, with the ball of the list. -/
def xinstrConstOK (consts : List (CExpr × Bool × ℕ × ℕ)) : XInstr → Bool
  | .base i => instrConstOK consts i
  | _ => true

/-- The instructions of an extended program use the balls of the list of constants. -/
def xprogConstOK (consts : List (CExpr × Bool × ℕ × ℕ)) (prog : List XInstr) : Bool :=
  prog.all (xinstrConstOK consts)

theorem xballOK_of_const {consts : List (CExpr × Bool × ℕ × ℕ)} (hc : constsOK consts = true) {η : ℕ → ℝ}
    (hη : ∀ c ∈ consts, c.1.atomsOK 64 η) : ∀ i : XInstr, xinstrConstOK consts i = true →
    i.ballOK 44 (constVal consts η)
  | .base i, h => ballOK_of_const hc hη i h
  | .sin _, _ => trivial
  | .cos _, _ => trivial
  | .matan _, _ => trivial

/-- **The theorem of an entry with extended programs.** -/
theorem xentry_sound {consts : List (CExpr × Bool × ℕ × ℕ)} (hc : constsOK consts = true) {η : ℕ → ℝ}
    (hη : ∀ c ∈ consts, c.1.atomsOK 64 η) {progs : List (Bool × List XInstr)}
    (hp : (progs.all fun sp => xprogConstOK consts sp.2) = true) {tree : Tree} {b : Box}
    (h : check (progs.map fun sp => leafK c6 par6 sp.1 (xrunEv sp.2)) tree b = true) :
    ∀ x : ℕ → ℝ, b.mem x → ∃ (d : ℕ) (sp : Bool × List XInstr), progs[d]? = some sp ∧
      (if sp.1 = true then xprogVal (constVal consts η) sp.2 [x 5, x 4, x 3, x 2, x 1, x 0] < 0
        else xprogVal (constVal consts η) sp.2 [x 5, x 4, x 3, x 2, x 1, x 0] ≤ 0) := by
  intro x hx
  refine check_sound (Q := fun d x => ∃ sp : Bool × List XInstr, progs[d]? = some sp ∧
    (if sp.1 = true then xprogVal (constVal consts η) sp.2 [x 5, x 4, x 3, x 2, x 1, x 0] < 0
      else xprogVal (constVal consts η) sp.2 [x 5, x 4, x 3, x 2, x 1, x 0] ≤ 0)) ?_ tree b h x hx
  intro d f hf b' hfb x' hx'
  rw [List.getElem?_map] at hf
  cases hsp : progs[d]? with
  | none => rw [hsp] at hf; simp at hf
  | some sp =>
    rw [hsp] at hf
    have hf' : leafK c6 par6 sp.1 (xrunEv sp.2) = f := by simpa using hf
    rw [← hf'] at hfb
    have hmem : sp ∈ progs := List.mem_of_getElem? hsp
    rw [List.all_eq_true] at hp
    have hpc := hp sp hmem
    unfold xprogConstOK at hpc
    rw [List.all_eq_true] at hpc
    exact ⟨sp, rfl, xleafK_sound (fun i hi => xballOK_of_const hc hη i (hpc i hi)) hfb x' hx'⟩

end Kepler.Nonlinear
