import Kepler.Nonlinear.Tree
import Kepler.Nonlinear.AtanReal
import CAP.TaylorModel.Sem
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# (C1) Nonlinear inequalities: soundness of the operations on models

For every semantics `M : Sem X` of `CAP/TaylorModel/Sem.lean` (a context, a set of points and an enclosure of functions by
models) the operations of `Kernel.lean` are sound: if the result is valid (its flag is true), it encloses the
function. `Valid M T f` states this for a model `T` and a function `f`.

* `opAdd_sound`, `opSub_sound`, `opNeg_sound`, `opMul_sound`, `opAddK_sound`, `opMulK_sound`, `cst_sound`;
* `opInv_sound`, `opDiv_sound`: the polynomial `invR` and the test `recip` of the library;
* `opSqrt_sound`: the polynomial `sqrtP`, the defect `sqrtE` and `|√u - P| = |u - P²| / (√u + P)`.

The arc tangent is in `AtanSound.lean`.
-/

namespace Kepler.Nonlinear

open CAP.TaylorModel

variable {X : Type*} (M : Sem X)

/-- A model that is valid encloses the function. -/
def Valid (T : TM) (f : X → ℝ) : Prop := T.ok = true → M.Encl T f

/-- A number of units is at distance zero from itself. -/
theorem exact_const (ng : Bool) (mag : ℕ) :
    |(if ng then -(mag : ℝ) else mag) / 2 ^ M.c.S - (if ng then -(mag : ℝ) else mag) / 2 ^ M.c.S| ≤
      ((0 : ℕ) : ℝ) / 2 ^ M.c.S := by
  rw [sub_self, abs_zero]
  positivity

theorem exact_neg (mag : ℕ) :
    |(-(mag : ℝ)) / 2 ^ M.c.S - (if true = true then -(mag : ℝ) else mag) / 2 ^ M.c.S| ≤
      ((0 : ℕ) : ℝ) / 2 ^ M.c.S := by
  simp

theorem exact_pos (mag : ℕ) :
    |(mag : ℝ) / 2 ^ M.c.S - (if false = true then -(mag : ℝ) else mag) / 2 ^ M.c.S| ≤
      ((0 : ℕ) : ℝ) / 2 ^ M.c.S := by
  simp

/-! ## Sums and products -/

theorem opAdd_sound {x y : TM} {f g : X → ℝ} (hx : Valid M x f) (hy : Valid M y g) :
    Valid M (opAdd M.c x y) (fun t => f t + g t) := by
  intro hok
  have hok' : (add M.c x y).ok = true := hok
  obtain ⟨h1, h2⟩ := add_ok hok'
  exact M.refresh (M.add (hx h1) (hy h2) hok')

theorem opSub_sound {x y : TM} {f g : X → ℝ} (hx : Valid M x f) (hy : Valid M y g) :
    Valid M (opSub M.c x y) (fun t => f t - g t) := by
  intro hok
  have hok' : (add M.c x (neg M.c y)).ok = true := hok
  obtain ⟨h1, h2⟩ := add_ok hok'
  have h2' : y.ok = true := h2
  exact M.congr (M.refresh (M.add (hx h1) (M.neg (hy h2')) hok')) (fun t _ => by ring)

theorem opNeg_sound {x : TM} {f : X → ℝ} (hx : Valid M x f) : Valid M (opNeg M.c x) (fun t => -f t) := by
  intro hok
  have h : x.ok = true := hok
  exact M.neg (hx h)

theorem opMul_sound {x y : TM} {f g : X → ℝ} (hx : Valid M x f) (hy : Valid M y g) :
    Valid M (opMul M.c x y) (fun t => f t * g t) := by
  intro hok
  have hok' : (mul M.c x y).ok = true := hok
  obtain ⟨h1, h2⟩ := mul_ok hok'
  exact M.refresh (M.mul (hx h1) (hy h2) hok')

theorem cst_sound (ng : Bool) (mag dq : ℕ) (κ : ℝ)
    (hκ : |κ - (if ng then -(mag : ℝ) else mag) / 2 ^ M.c.S| ≤ (dq : ℝ) / 2 ^ M.c.S) :
    Valid M (constTM M.c ng mag dq) (fun _ => κ) :=
  fun hok => M.constTM_sound ng mag dq κ hκ hok

theorem opAddK_sound {x : TM} {f : X → ℝ} (hx : Valid M x f) (ng : Bool) (mag dq : ℕ) (κ : ℝ)
    (hκ : |κ - (if ng then -(mag : ℝ) else mag) / 2 ^ M.c.S| ≤ (dq : ℝ) / 2 ^ M.c.S) :
    Valid M (opAddK M.c ng mag dq x) (fun t => f t + κ) := by
  intro hok
  have hok' : (addC M.c ng mag dq x).ok = true := hok
  exact M.refresh (M.addC (hx (addC_ok hok')) ng mag dq κ hκ hok')

theorem opMulK_sound {x : TM} {f : X → ℝ} (hx : Valid M x f) (ng : Bool) (mag dq : ℕ) (κ : ℝ)
    (hκ : |κ - (if ng then -(mag : ℝ) else mag) / 2 ^ M.c.S| ≤ (dq : ℝ) / 2 ^ M.c.S) :
    Valid M (opMulK M.c ng mag dq x) (fun t => κ * f t) := by
  intro hok
  have hok' : (smul M.c ng mag dq x).ok = true := hok
  exact M.smul (hx (smul_ok hok')) ng mag dq κ hκ hok'

/-! ## Reciprocals -/

/-- The polynomial of `opInv`: `(1 - δ + δ²) / m` for the centre `m` of `D` and `δ = (D - m) / m`. -/
def invR (c : Ctx) (D : TM) : TM :=
  refresh c (polyOnly (smul c (coef0 c D).1 (Nat.div (Nat.mul c.twoS c.twoS) (coef0 c D).2) 0
    (addC c false c.twoS 0
      (add c
        (neg c (smul c (coef0 c D).1 (Nat.div (Nat.mul c.twoS c.twoS) (coef0 c D).2) 0
          (refresh c (addC c (!(coef0 c D).1) (coef0 c D).2 0 D))))
        (refresh c (mul c
          (smul c (coef0 c D).1 (Nat.div (Nat.mul c.twoS c.twoS) (coef0 c D).2) 0
            (refresh c (addC c (!(coef0 c D).1) (coef0 c D).2 0 D)))
          (smul c (coef0 c D).1 (Nat.div (Nat.mul c.twoS c.twoS) (coef0 c D).2) 0
            (refresh c (addC c (!(coef0 c D).1) (coef0 c D).2 0 D)))))))))

theorem opInv_eq (c : Ctx) (D : TM) : opInv c D =
    ⟨(recip c D (invR c D)).v, (recip c D (invR c D)).a, (recip c D (invR c D)).s, (recip c D (invR c D)).e,
      (recip c D (invR c D)).ok && Nat.blt 0 (coef0 c D).2⟩ := by
  simp only [opInv, invR, frc_eq, withT_eq]

theorem invR_poly {D : TM} {d : X → ℝ} (hD : M.Encl D d) (hok : (invR M.c D).ok = true) :
    M.Poly (invR M.c D) := by
  have hX : (smul M.c (coef0 M.c D).1 (Nat.div (Nat.mul M.c.twoS M.c.twoS) (coef0 M.c D).2) 0
      (addC M.c false M.c.twoS 0
        (add M.c
          (neg M.c (smul M.c (coef0 M.c D).1 (Nat.div (Nat.mul M.c.twoS M.c.twoS) (coef0 M.c D).2) 0
            (refresh M.c (addC M.c (!(coef0 M.c D).1) (coef0 M.c D).2 0 D))))
          (refresh M.c (mul M.c
            (smul M.c (coef0 M.c D).1 (Nat.div (Nat.mul M.c.twoS M.c.twoS) (coef0 M.c D).2) 0
              (refresh M.c (addC M.c (!(coef0 M.c D).1) (coef0 M.c D).2 0 D)))
            (smul M.c (coef0 M.c D).1 (Nat.div (Nat.mul M.c.twoS M.c.twoS) (coef0 M.c D).2) 0
              (refresh M.c (addC M.c (!(coef0 M.c D).1) (coef0 M.c D).2 0 D)))))))).ok = true := hok
  have hWok := smul_ok hX
  have hAok := addC_ok hWok
  obtain ⟨hnδ, hδ2ok⟩ := add_ok hAok
  have hδok : (smul M.c (coef0 M.c D).1 (Nat.div (Nat.mul M.c.twoS M.c.twoS) (coef0 M.c D).2) 0
      (refresh M.c (addC M.c (!(coef0 M.c D).1) (coef0 M.c D).2 0 D))).ok = true := hnδ
  have hmok : (mul M.c
      (smul M.c (coef0 M.c D).1 (Nat.div (Nat.mul M.c.twoS M.c.twoS) (coef0 M.c D).2) 0
        (refresh M.c (addC M.c (!(coef0 M.c D).1) (coef0 M.c D).2 0 D)))
      (smul M.c (coef0 M.c D).1 (Nat.div (Nat.mul M.c.twoS M.c.twoS) (coef0 M.c D).2) 0
        (refresh M.c (addC M.c (!(coef0 M.c D).1) (coef0 M.c D).2 0 D)))).ok = true := hδ2ok
  have hΔok := smul_ok hδok
  have hCok : (addC M.c (!(coef0 M.c D).1) (coef0 M.c D).2 0 D).ok = true := hΔok
  have e1 := M.refresh (M.addC hD (!(coef0 M.c D).1) (coef0 M.c D).2 0 _
    (exact_const M (!(coef0 M.c D).1) (coef0 M.c D).2) hCok)
  have e2 := M.smul e1 (coef0 M.c D).1 (Nat.div (Nat.mul M.c.twoS M.c.twoS) (coef0 M.c D).2) 0 _
    (exact_const M (coef0 M.c D).1 _) hδok
  have e3 := M.refresh (M.mul e2 e2 hmok)
  have e4 := M.addC (M.add (M.neg e2) e3 hAok) false M.c.twoS 0 1 M.one_exact hWok
  have e5 := M.smul e4 (coef0 M.c D).1 (Nat.div (Nat.mul M.c.twoS M.c.twoS) (coef0 M.c D).2) 0 _
    (exact_const M (coef0 M.c D).1 _) hX
  obtain ⟨g, hg⟩ := M.self e5
  exact ⟨g, M.of_fields (M.refresh hg) rfl rfl rfl rfl⟩

/-- **The reciprocal.** -/
theorem opInv_sound {D : TM} {d : X → ℝ} (hD : Valid M D d) : Valid M (opInv M.c D) (fun t => (d t)⁻¹) := by
  intro hok
  rw [opInv_eq] at hok ⊢
  have hok' : ((recip M.c D (invR M.c D)).ok && Nat.blt 0 (coef0 M.c D).2) = true := hok
  rw [Bool.and_eq_true] at hok'
  obtain ⟨hR, hmul⟩ := recip_ok hok'.1
  have hDok : D.ok = true := (mul_ok hmul).2
  have h := (M.recip_sound (hD hDok) (invR_poly M (hD hDok) hR) hok'.1).2
  exact M.of_fields h rfl rfl rfl rfl

/-- **The quotient.** -/
theorem opDiv_sound {x y : TM} {f g : X → ℝ} (hx : Valid M x f) (hy : Valid M y g) :
    Valid M (opDiv M.c x y) (fun t => f t / g t) := by
  intro hok
  have e : opDiv M.c x y = refresh M.c (mul M.c x (opInv M.c y)) := by simp only [opDiv, withT_eq]
  rw [e] at hok ⊢
  have hok' : (mul M.c x (opInv M.c y)).ok = true := hok
  obtain ⟨h1, h2⟩ := mul_ok hok'
  exact M.congr (M.refresh (M.mul (hx h1) (opInv_sound M hy h2) hok')) (fun t _ => by rw [div_eq_mul_inv])

/-! ## Square roots -/

/-- `|√f - g| ≤ ε / L` from `|f - g²| ≤ ε` and `√f + g ≥ L > 0`. -/
theorem sqrt_defect {f g ε L : ℝ} (hf : 0 ≤ f) (hε : |f - g ^ 2| ≤ ε) (hL : 0 < L) (hLs : L ≤ Real.sqrt f + g) :
    |Real.sqrt f - g| ≤ ε / L := by
  have hs : 0 < Real.sqrt f + g := lt_of_lt_of_le hL hLs
  have e : Real.sqrt f - g = (f - g ^ 2) / (Real.sqrt f + g) := by
    rw [eq_div_iff hs.ne']
    have := Real.sq_sqrt hf
    nlinarith
  rw [e, abs_div, abs_of_pos hs]
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) hε
  calc |f - g ^ 2| / (Real.sqrt f + g) ≤ ε / (Real.sqrt f + g) := div_le_div_of_nonneg_right hε hs.le
    _ ≤ ε / L := div_le_div_of_nonneg_left hε0 hL hLs

/-- A lower bound of a square root from a number `r` with `r² ≤ c₀ D`: `r (c₀ - ρ) / c₀ ≤ √((c₀ - ρ) D)` in
units, that is, divided by `D`, at most `√((c₀ - ρ) / D)`. -/
theorem sqrt_lower {r c0 rho D : ℕ} (hD : 0 < D) (hr : r * r ≤ c0 * D) (hrho : rho < c0) :
    ((r * (c0 - rho) / c0 : ℕ) : ℝ) / D ≤ Real.sqrt (((c0 - rho : ℕ) : ℝ) / D) := by
  set ra := r * (c0 - rho) / c0 with hra
  have hc0 : 0 < c0 := by omega
  have h1 : ra * c0 ≤ r * (c0 - rho) := Nat.div_mul_le_self _ _
  have h2 : (ra * c0) * (ra * c0) ≤ (r * (c0 - rho)) * (r * (c0 - rho)) := Nat.mul_le_mul h1 h1
  have h4 : (r * r) * ((c0 - rho) * (c0 - rho)) ≤ (c0 * D) * ((c0 - rho) * (c0 - rho)) :=
    Nat.mul_le_mul_right _ hr
  have h5 : (c0 - rho) * (c0 - rho) ≤ (c0 - rho) * c0 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h6 : (ra * ra) * (c0 * c0) ≤ (D * (c0 - rho)) * (c0 * c0) := by
    calc (ra * ra) * (c0 * c0) = (ra * c0) * (ra * c0) := by ring
      _ ≤ (r * (c0 - rho)) * (r * (c0 - rho)) := h2
      _ = (r * r) * ((c0 - rho) * (c0 - rho)) := by ring
      _ ≤ (c0 * D) * ((c0 - rho) * (c0 - rho)) := h4
      _ ≤ (c0 * D) * ((c0 - rho) * c0) := Nat.mul_le_mul_left _ h5
      _ = (D * (c0 - rho)) * (c0 * c0) := by ring
  have h7 : ra * ra ≤ D * (c0 - rho) := Nat.le_of_mul_le_mul_right h6 (Nat.mul_pos hc0 hc0)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_div_iff₀ (by positivity) hDr]
  have h8 : ((ra * ra : ℕ) : ℝ) ≤ ((D * (c0 - rho) : ℕ) : ℝ) := by exact_mod_cast h7
  push_cast at h8
  nlinarith

/-- `u - c₀` for the centre `c₀` of `u`. -/
def sqrtU (c : Ctx) (u : TM) : TM := refresh c (addC c true (coef0 c u).2 0 u)

/-- The approximation of the root of the centre. -/
def sqrtR (c : Ctx) (u : TM) : ℕ := isqrt (Nat.mul (coef0 c u).2 c.twoS)

/-- The part `(u - c₀) / (2 r) - (u - c₀)² / (8 r³)` of the polynomial. -/
def sqrtV (c : Ctx) (u : TM) : TM :=
  refresh c (add c (smul c false (Nat.div (Nat.mul c.twoS c.twoS) (Nat.mul 2 (sqrtR c u))) 0 (sqrtU c u))
    (smul c true (Nat.div (Nat.pow c.twoS 4)
      (Nat.mul 8 (Nat.mul (sqrtR c u) (Nat.mul (sqrtR c u) (sqrtR c u))))) 0
      (refresh c (mul c (sqrtU c u) (sqrtU c u)))))

/-- The polynomial of `opSqrt`. -/
def sqrtP (c : Ctx) (u : TM) : TM := addC c false (sqrtR c u) 0 (polyOnly (sqrtV c u))

/-- The defect `u - P²`. -/
def sqrtE (c : Ctx) (u : TM) : TM := add c u (neg c (mul c (sqrtP c u) (sqrtP c u)))

/-- The lower bound of `√u + P` in units. -/
def sqrtL (c : Ctx) (u : TM) : ℕ :=
  Nat.add (Nat.div (Nat.mul (sqrtR c u) (Nat.sub (coef0 c u).2 (Nat.add (sqrtU c u).s (sqrtU c u).e)))
    (coef0 c u).2) (Nat.sub (sqrtR c u) (sqrtV c u).s)

theorem opSqrt_eq (c : Ctx) (u : TM) : opSqrt c u =
    ⟨(sqrtP c u).v, (sqrtP c u).a, (sqrtP c u).s,
      Nat.div (Nat.add (Nat.mul (rangeX c (sqrtE c u)) c.twoS) (Nat.sub (sqrtL c u) 1)) (sqrtL c u),
      (sqrtP c u).ok && (sqrtE c u).ok && !(coef0 c u).1 &&
        Nat.blt (Nat.add (sqrtU c u).s (sqrtU c u).e) (coef0 c u).2 &&
        Nat.blt (sqrtV c u).s (sqrtR c u) &&
        Nat.ble (Nat.mul (sqrtR c u) (sqrtR c u)) (Nat.mul (coef0 c u).2 c.twoS)⟩ := by
  simp only [opSqrt, sqrtU, sqrtR, sqrtV, sqrtP, sqrtE, sqrtL, frc_eq, withT_eq]

/-- **The square root.** -/
theorem opSqrt_sound {u : TM} {f : X → ℝ} (hu : Valid M u f) :
    Valid M (opSqrt M.c u) (fun t => Real.sqrt (f t)) := by
  intro hok
  rw [opSqrt_eq] at hok ⊢
  have hok' : ((sqrtP M.c u).ok && (sqrtE M.c u).ok && !(coef0 M.c u).1 &&
      Nat.blt (Nat.add (sqrtU M.c u).s (sqrtU M.c u).e) (coef0 M.c u).2 &&
      Nat.blt (sqrtV M.c u).s (sqrtR M.c u) &&
      Nat.ble (Nat.mul (sqrtR M.c u) (sqrtR M.c u)) (Nat.mul (coef0 M.c u).2 M.c.twoS)) = true := hok
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hok'
  obtain ⟨⟨⟨⟨⟨hPok, hEok⟩, _⟩, hrho⟩, hVr⟩, hrr⟩ := hok'
  set c0 := (coef0 M.c u).2 with hc0
  set r := sqrtR M.c u with hr
  set S := M.c.S with hS
  have hD : (0 : ℝ) < 2 ^ S := by positivity
  -- validity of the parts
  have hE0 : (add M.c u (neg M.c (mul M.c (sqrtP M.c u) (sqrtP M.c u)))).ok = true := hEok
  obtain ⟨huok, hnok⟩ := add_ok hE0
  have hPPok : (mul M.c (sqrtP M.c u) (sqrtP M.c u)).ok = true := hnok
  have hP0 : (addC M.c false r 0 (polyOnly (sqrtV M.c u))).ok = true := hPok
  have hP1 := addC_ok hP0
  have hVok : (sqrtV M.c u).ok = true := hP1
  have hVadd : (add M.c (smul M.c false (Nat.div (Nat.mul M.c.twoS M.c.twoS) (Nat.mul 2 r)) 0 (sqrtU M.c u))
      (smul M.c true (Nat.div (Nat.pow M.c.twoS 4) (Nat.mul 8 (Nat.mul r (Nat.mul r r)))) 0
        (refresh M.c (mul M.c (sqrtU M.c u) (sqrtU M.c u))))).ok = true := hVok
  obtain ⟨hs1, hs2⟩ := add_ok hVadd
  have hUok : (sqrtU M.c u).ok = true := smul_ok hs1
  have hs2' := smul_ok hs2
  have hUUok : (mul M.c (sqrtU M.c u) (sqrtU M.c u)).ok = true := hs2'
  have hCok : (addC M.c true c0 0 u).ok = true := hUok
  -- the enclosures
  have eu := hu huok
  have eU : M.Encl (sqrtU M.c u) (fun t => f t + (-(c0 : ℝ)) / 2 ^ S) :=
    M.refresh (M.addC eu true c0 0 _ (exact_neg M c0) hCok)
  have eU2 := M.refresh (M.mul eU eU hUUok)
  have eV : M.Encl (sqrtV M.c u) _ := M.refresh (M.add (M.smul eU false _ 0 _ (exact_const M false _) hs1)
    (M.smul eU2 true _ 0 _ (exact_const M true _) hs2) hVadd)
  obtain ⟨v, hv⟩ := M.self eV
  have eP : M.Encl (sqrtP M.c u) (fun t => v t + (r : ℝ) / 2 ^ S) :=
    M.addC hv false r 0 _ (exact_pos M r) hPok
  have eE := M.add eu (M.neg (M.mul eP eP hPPok)) hEok
  -- the bounds
  have hrange : ∀ t ∈ M.D, |f t + (-(c0 : ℝ)) / 2 ^ S| ≤ ((Nat.add (sqrtU M.c u).s (sqrtU M.c u).e : ℕ) : ℝ) / 2 ^ S :=
    fun t ht => M.range eU t ht
  have hvr : ∀ t ∈ M.D, |v t| ≤ ((sqrtV M.c u).s : ℝ) / 2 ^ S := by
    intro t ht
    have h := M.range hv t ht
    have e : CAP.TaylorModel.range (polyOnly (sqrtV M.c u)) = (sqrtV M.c u).s := rfl
    rw [e] at h
    exact h
  have heps : ∀ t ∈ M.D, |f t + -((v t + (r : ℝ) / 2 ^ S) * (v t + (r : ℝ) / 2 ^ S))| ≤
      (rangeX M.c (sqrtE M.c u) : ℝ) / 2 ^ S := fun t ht => M.rangeX eE t ht
  set rho := Nat.add (sqrtU M.c u).s (sqrtU M.c u).e with hrhod
  set L := sqrtL M.c u with hLd
  set eps := rangeX M.c (sqrtE M.c u) with hepsd
  have hrholt : rho < c0 := hrho
  have hLe : L = r * (c0 - rho) / c0 + (r - (sqrtV M.c u).s) := rfl
  have hLpos : 0 < L := by
    have h0 : 0 < r - (sqrtV M.c u).s := Nat.sub_pos_of_lt hVr
    rw [hLe]
    exact Nat.lt_of_lt_of_le h0 (Nat.le_add_left _ _)
  have htwoS : M.c.twoS = 2 ^ S := M.hS
  have hrr' : r * r ≤ c0 * 2 ^ S := by rw [← htwoS]; exact hrr
  -- the error of the result
  have key : ∀ t ∈ M.D, |Real.sqrt (f t) - (v t + (r : ℝ) / 2 ^ S)| ≤
      (((eps * 2 ^ S + (L - 1)) / L : ℕ) : ℝ) / 2 ^ S := by
    intro t ht
    have h1 := abs_le.mp (hrange t ht)
    have hc0r : ((rho : ℕ) : ℝ) < ((c0 : ℕ) : ℝ) := by exact_mod_cast hrholt
    have hfl : (((c0 - rho : ℕ) : ℕ) : ℝ) / 2 ^ S ≤ f t := by
      rw [Nat.cast_sub hrholt.le, sub_div]
      have := h1.1
      have e : (-(c0 : ℝ)) / 2 ^ S = -((c0 : ℝ) / 2 ^ S) := by ring
      rw [e] at this
      linarith
    have hf0 : 0 ≤ f t := le_trans (by positivity) hfl
    have hsq : ((r * (c0 - rho) / c0 : ℕ) : ℝ) / 2 ^ S ≤ Real.sqrt (f t) := by
      have h := sqrt_lower (D := 2 ^ S) (by positivity) hrr' hrholt
      push_cast at h
      exact h.trans (Real.sqrt_le_sqrt (by exact_mod_cast hfl))
    have hg : ((r - (sqrtV M.c u).s : ℕ) : ℝ) / 2 ^ S ≤ v t + (r : ℝ) / 2 ^ S := by
      have h2 := abs_le.mp (hvr t ht)
      have hVr' : (sqrtV M.c u).s < r := hVr
      rw [Nat.cast_sub hVr'.le, sub_div]
      linarith [h2.1]
    have hLs : (L : ℝ) / 2 ^ S ≤ Real.sqrt (f t) + (v t + (r : ℝ) / 2 ^ S) := by
      rw [hLe]
      push_cast
      rw [add_div]
      exact add_le_add hsq hg
    have hd := sqrt_defect hf0 (ε := (eps : ℝ) / 2 ^ S) (g := v t + (r : ℝ) / 2 ^ S)
      (by
        have := heps t ht
        rw [show f t - (v t + (r : ℝ) / 2 ^ S) ^ 2 =
          f t + -((v t + (r : ℝ) / 2 ^ S) * (v t + (r : ℝ) / 2 ^ S)) by ring]
        exact this)
      (by positivity : (0 : ℝ) < (L : ℝ) / 2 ^ S) hLs
    have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
    have e : (eps : ℝ) / 2 ^ S / ((L : ℝ) / 2 ^ S) = ((eps : ℝ) * 2 ^ S / L) / 2 ^ S := by
      field_simp
    rw [e] at hd
    refine hd.trans (div_le_div_of_nonneg_right ?_ hD.le)
    have hceil := le_ceil_div (eps * 2 ^ S) L hLpos
    push_cast at hceil
    exact hceil
  refine M.of_fields (M.widen ((eps * 2 ^ S + (L - 1)) / L) eP key) rfl rfl rfl ?_
  show Nat.div (Nat.add (Nat.mul eps M.c.twoS) (Nat.sub L 1)) L =
    (sqrtP M.c u).e + (eps * 2 ^ S + (L - 1)) / L
  have he : (sqrtP M.c u).e = 0 := rfl
  rw [he, htwoS, Nat.zero_add]
  rfl

end Kepler.Nonlinear
