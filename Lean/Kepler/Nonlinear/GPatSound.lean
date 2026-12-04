import Kepler.Nonlinear.GPat

/-!
# Taylor models for a pattern of kept slots whose products may leave the pattern: soundness

The soundness of the operations of `Core.lean` and `Core2.lean` for the context of a `GPat` (see `GPat.lean`):
`neg_sound`, `add_sound`, `addC_sound`, `smul_sound`, `mul_sound`, `range_sound`, `rangeX_sound`,
`refresh_sound`, `zero_sound`, `widen_sound`, `self_sound`; the models are a semantics (`GPat.sem`), so the
composite operations of `CAP/TaylorModel/Sem.lean` hold for them.

The proofs are those of `CAP/TaylorModel/PatSound.lean`, except for the product: `evalAt_mul_weak` compares the
product of two polynomials with the kept part of the product of their coefficients.
-/

namespace CAP.TaylorModel

open Nat

/-! ## The product of two polynomials and the kept part of the product of their coefficients -/

theorem evalAt_shift0 (u : ℕ → ℝ) (p : ℕ) : ∀ (b : List ℤ) (q : ℕ),
    evalAt u (p + q) b = evalAt (fun j => u (p + j)) q b
  | [], _ => rfl
  | c :: L, q => by
    rw [evalAt_cons, evalAt_cons, show p + q + 1 = p + (q + 1) by omega, evalAt_shift0 u p L (q + 1)]

theorem evalAt_smul (c : ℝ) (v : ℕ → ℝ) : ∀ (b : List ℤ) (q : ℕ),
    evalAt (fun j => c * v j) q b = c * evalAt v q b
  | [], _ => by simp
  | x :: L, q => by
    rw [evalAt_cons, evalAt_cons, evalAt_smul c v L (q + 1)]
    ring

theorem evalAt_nonneg (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j) : ∀ (β : List ℕ) (q : ℕ),
    0 ≤ evalAt e q (β.map (fun n : ℕ => (n : ℤ)))
  | [], _ => by simp
  | y :: ys, q => by
    rw [List.map_cons, evalAt_cons]
    have := evalAt_nonneg e he ys (q + 1)
    have h1 : (0 : ℝ) ≤ (((y : ℕ) : ℤ) : ℝ) * e q := mul_nonneg (by exact_mod_cast Nat.zero_le y) (he q)
    linarith

/-- Two values of a list of coefficients, for monomials that differ by at most `e` where the coefficients do
not vanish. -/
theorem evalAt_sub_le (v v' e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j) : ∀ (b : List ℤ) (β : List ℕ) (q : ℕ),
    b.length = β.length → Dom b β →
    (∀ j, b.getD j 0 ≠ 0 → |v (q + j) - v' (q + j)| ≤ e (q + j)) →
    |evalAt v q b - evalAt v' q b| ≤ evalAt e q (β.map (fun n : ℕ => (n : ℤ)))
  | [], [], _, _, _, _ => by simp
  | c :: L, y :: ys, q, hl, hd, h => by
    obtain ⟨hc, hL⟩ := hd.tail
    have ih := evalAt_sub_le v v' e he L ys (q + 1) (by simpa using hl) hL (fun j hj => by
      have := h (j + 1) (by simpa using hj)
      rw [show q + (j + 1) = q + 1 + j by omega] at this
      exact this)
    rw [evalAt_cons, evalAt_cons, List.map_cons, evalAt_cons]
    have h0 : |(c : ℝ) * v q - (c : ℝ) * v' q| ≤ (((y : ℕ) : ℤ) : ℝ) * e q := by
      by_cases hc0 : c = 0
      · subst hc0
        simp only [Int.cast_zero, zero_mul, sub_self, abs_zero]
        exact mul_nonneg (by exact_mod_cast Nat.zero_le y) (he q)
      · have hq := h 0 (by simpa using hc0)
        rw [Nat.add_zero] at hq
        rw [← mul_sub, abs_mul]
        have hc' : |(c : ℝ)| ≤ (((y : ℕ) : ℤ) : ℝ) := by exact_mod_cast hc
        exact mul_le_mul hc' hq (abs_nonneg _) (by exact_mod_cast Nat.zero_le y)
    calc |(c : ℝ) * v q + evalAt v (q + 1) L - ((c : ℝ) * v' q + evalAt v' (q + 1) L)|
        = |((c : ℝ) * v q - (c : ℝ) * v' q) + (evalAt v (q + 1) L - evalAt v' (q + 1) L)| := by ring_nf
      _ ≤ |(c : ℝ) * v q - (c : ℝ) * v' q| + |evalAt v (q + 1) L - evalAt v' (q + 1) L| := abs_add_le _ _
      _ ≤ (((y : ℕ) : ℤ) : ℝ) * e q + evalAt e (q + 1) (ys.map (fun n : ℕ => (n : ℤ))) := add_le_add h0 ih
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl

/-- **The product rule for a pattern.** The product of two polynomials against the kept part of the product of
their coefficients: where the slot `i + j` is kept the monomials multiply, and the other products of monomials
are bounded by `1`, so the difference is at most the mass of the products of the bounds off the pattern. -/
theorem evalAt_mul_weak (u : ℕ → ℝ) (kp : ℕ → Bool) (hu : ∀ k, |u k| ≤ 1) (b : List ℤ) (β : List ℕ)
    (hlb : b.length = β.length) (hb : Dom b β) :
    ∀ (a : List ℤ) (α : List ℕ) (p : ℕ), a.length = α.length → Dom a α →
      (∀ i j, a.getD i 0 ≠ 0 → b.getD j 0 ≠ 0 → kp (p + i + j) = true → u (p + i + j) = u (p + i) * u j) →
      |evalAt u p a * evalAt u 0 b - bil (fun k => if kp k = true then u k else 0) p a b| ≤
        bil (fun k => if kp k = true then 0 else 1) p (α.map (fun n : ℕ => (n : ℤ)))
          (β.map (fun n : ℕ => (n : ℤ)))
  | [], [], _, _, _, _ => by simp [bil]
  | x :: xs, y :: ys, p, hl, hd, h => by
    obtain ⟨hx, hxs⟩ := hd.tail
    have ih := evalAt_mul_weak u kp hu b β hlb hb xs ys (p + 1) (by simpa using hl) hxs (fun i j hi hj hk => by
      have := h (i + 1) j (by simpa using hi) hj (by rw [show p + (i + 1) + j = p + 1 + i + j by omega]; exact hk)
      rw [show p + (i + 1) + j = p + 1 + i + j by omega, show p + (i + 1) = p + 1 + i by omega] at this
      exact this)
    set uk : ℕ → ℝ := fun k => if kp k = true then u k else 0 with huk
    set ind : ℕ → ℝ := fun k => if kp k = true then 0 else 1 with hind
    have hind0 : ∀ j, 0 ≤ ind j := fun j => by rw [hind]; simp only; split_ifs <;> norm_num
    have h1 : |(x : ℝ) * (u p * evalAt u 0 b) - (x : ℝ) * evalAt uk p b| ≤
        (((y : ℕ) : ℤ) : ℝ) * evalAt ind p (β.map (fun n : ℕ => (n : ℤ))) := by
      have hnn : 0 ≤ evalAt ind p (β.map (fun n : ℕ => (n : ℤ))) := evalAt_nonneg ind hind0 β p
      by_cases hx0 : x = 0
      · subst hx0
        simp only [Int.cast_zero, zero_mul, sub_self, abs_zero]
        exact mul_nonneg (by exact_mod_cast Nat.zero_le y) hnn
      · rw [← mul_sub, abs_mul]
        have hx' : |(x : ℝ)| ≤ (((y : ℕ) : ℤ) : ℝ) := by exact_mod_cast hx
        refine mul_le_mul hx' ?_ (abs_nonneg _) (by exact_mod_cast Nat.zero_le y)
        have e1 : u p * evalAt u 0 b = evalAt (fun j => u p * u j) 0 b := (evalAt_smul (u p) u b 0).symm
        have e2 : evalAt uk p b = evalAt (fun j => uk (p + j)) 0 b := by
          have := evalAt_shift0 uk p b 0
          rwa [Nat.add_zero] at this
        have e3 : evalAt ind p (β.map (fun n : ℕ => (n : ℤ))) =
            evalAt (fun j => ind (p + j)) 0 (β.map (fun n : ℕ => (n : ℤ))) := by
          have := evalAt_shift0 ind p (β.map (fun n : ℕ => (n : ℤ))) 0
          rwa [Nat.add_zero] at this
        rw [e1, e2, e3]
        refine evalAt_sub_le _ _ _ (fun j => hind0 (p + j)) b β 0 hlb hb (fun j hj => ?_)
        simp only [Nat.zero_add]
        by_cases hk : kp (p + j) = true
        · have := h 0 j (by simpa using hx0) hj (by simpa using hk)
          simp only [Nat.add_zero] at this
          rw [huk, hind]
          simp only [if_pos hk]
          rw [this, sub_self, abs_zero]
        · rw [huk, hind]
          simp only [if_neg hk]
          rw [sub_zero, abs_mul]
          calc |u p| * |u j| ≤ 1 * 1 := mul_le_mul (hu p) (hu j) (abs_nonneg _) (by norm_num)
            _ = 1 := by norm_num
    show |((x : ℝ) * u p + evalAt u (p + 1) xs) * evalAt u 0 b -
        ((x : ℝ) * evalAt uk p b + bil uk (p + 1) xs b)| ≤
      (((y : ℕ) : ℤ) : ℝ) * evalAt ind p (β.map (fun n : ℕ => (n : ℤ))) +
        bil ind (p + 1) (ys.map (fun n : ℕ => (n : ℤ))) (β.map (fun n : ℕ => (n : ℤ)))
    calc |((x : ℝ) * u p + evalAt u (p + 1) xs) * evalAt u 0 b - ((x : ℝ) * evalAt uk p b + bil uk (p + 1) xs b)|
        = |((x : ℝ) * (u p * evalAt u 0 b) - (x : ℝ) * evalAt uk p b) +
            (evalAt u (p + 1) xs * evalAt u 0 b - bil uk (p + 1) xs b)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 ih)
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl


namespace GPat

variable {X : Type*} {P : GPat X}

/-! ## Basic enclosures -/

theorem Encl.congr {T : TM} {f g : X → ℝ} (h : P.Encl T f) (hfg : ∀ x ∈ P.D, f x = g x) : P.Encl T g := by
  obtain ⟨c, α, hR, hf⟩ := h
  exact ⟨c, α, hR, fun x hx => by rw [← hfg x hx]; exact hf x hx⟩

theorem Encl.of_fields {T T' : TM} {f : X → ℝ} (h : P.Encl T f) (hv : T'.v = T.v)
    (ha : T'.a = T.a) (hs : T'.s = T.s) (he : T'.e = T.e) : P.Encl T' f := by
  obtain ⟨c, α, hR, hf⟩ := h
  refine ⟨c, α, ⟨by rw [hv]; exact hR.hv, by rw [ha]; exact hR.ha, hR.dom, by rw [hs]; exact hR.hs,
    by rw [hs]; exact hR.sB, hR.sup⟩, fun x hx => by rw [he]; exact hf x hx⟩

variable (P)

theorem widen_sound {T : TM} {f g : X → ℝ} (δ : ℕ) (h : P.Encl T f)
    (hfg : ∀ x ∈ P.D, |g x - f x| ≤ (δ : ℝ) / 2 ^ P.S) : P.Encl (widen T δ) g := by
  obtain ⟨c, α, hR, hf⟩ := h
  refine ⟨c, α, ⟨hR.hv, hR.ha, hR.dom, hR.hs, hR.sB, hR.sup⟩, fun x hx => ?_⟩
  have h1 := hf x hx
  have h2 := hfg x hx
  show |g x - P.ev x c / 2 ^ P.S| ≤ ((T.e + δ : ℕ) : ℝ) / 2 ^ P.S
  push_cast
  calc |g x - P.ev x c / 2 ^ P.S| ≤ |g x - f x| + |f x - P.ev x c / 2 ^ P.S| := abs_sub_le _ _ _
    _ ≤ (δ : ℝ) / 2 ^ P.S + (T.e : ℝ) / 2 ^ P.S := add_le_add h2 h1
    _ = ((T.e : ℝ) + δ) / 2 ^ P.S := by ring

/-- The polynomial of a model, without its error. -/
theorem self_sound {T : TM} {f : X → ℝ} (h : P.Encl T f) : ∃ g, P.Encl (polyOnly T) g := by
  obtain ⟨c, α, hR, _⟩ := h
  exact ⟨fun x => P.ev x c / 2 ^ P.S, c, α, ⟨hR.hv, hR.ha, hR.dom, hR.hs, hR.sB, hR.sup⟩,
    fun x _ => by simp only [sub_self, abs_zero]; positivity⟩

theorem zero_sound : P.Encl zeroTM (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => 0, ⟨?_, ?_, fun k => by simp, ?_, ?_, fun _ _ => rfl⟩, fun x _ => ?_⟩
  · show ((0 : ℕ) : ℤ) = _
    rw [hz_ext (ℓ := 0) (Nat.zero_le _) (fun _ _ => rfl)]
    simp [hz]
  · show 0 = _
    rw [pk_ext (ℓ := 0) (Nat.zero_le _) (fun _ _ => rfl)]
    simp [pk]
  · show 0 = _
    rw [sm_ext (ℓ := 0) (Nat.zero_le _) (fun _ _ => rfl)]
    simp [sm]
  · show 0 < 2 ^ P.B
    positivity
  · simp [ev, zeroTM]

theorem range_sound {T : TM} {f : X → ℝ} (h : P.Encl T f) :
    ∀ x ∈ P.D, |f x| ≤ (range T : ℝ) / 2 ^ P.S := by
  obtain ⟨c, α, hR, hf⟩ := h
  intro x hx
  have h1 := hf x hx
  have h2 := hR.abs_ev_le hx
  have hD : (0 : ℝ) < 2 ^ P.S := by positivity
  have h3 : |P.ev x c / 2 ^ P.S| ≤ (T.s : ℝ) / 2 ^ P.S := by
    rw [abs_div, abs_of_pos hD]; exact div_le_div_of_nonneg_right h2 hD.le
  have : (range T : ℝ) = T.s + T.e := by simp [range]
  rw [this, add_div]
  calc |f x| ≤ |f x - P.ev x c / 2 ^ P.S| + |P.ev x c / 2 ^ P.S| := by
        have := abs_sub_abs_le_abs_sub (f x) (P.ev x c / 2 ^ P.S); linarith
    _ ≤ (T.e : ℝ) / 2 ^ P.S + (T.s : ℝ) / 2 ^ P.S := add_le_add h1 h3
    _ = _ := by ring

/-! ## neg, add, addC -/

theorem neg_sound {A : TM} {f : X → ℝ} (hA : P.Encl A f) : P.Encl (neg P.c A) (fun x => -f x) := by
  obtain ⟨c, α, hR, hf⟩ := hA
  have hvle : A.v ≤ 2 ^ (P.W * P.n) := hR.v_lt.le
  refine ⟨fun k => -c k, α, ⟨?_, hR.ha, fun k => by rw [abs_neg]; exact hR.dom k, hR.hs, hR.sB, hR.sup⟩, ?_⟩
  · show ((((2 ^ (P.W * P.n) - A.v) &&& (2 ^ (P.W * P.n) - 1) : ℕ)) : ℤ) = _
    rw [toZ_mod_mask, Nat.cast_sub hvle, hz_neg]
    have hv := hR.hv
    rw [show ((2 ^ (P.W * P.n) : ℕ) : ℤ) - (A.v : ℤ) = -(A.v : ℤ) + 2 ^ (P.W * P.n) * 1 by
      push_cast; ring, Int.add_mul_emod_self_left, hv, neg_emod_emod]
  · intro x hx
    have := hf x hx
    show |-f x - P.ev x (fun k => -c k) / 2 ^ P.S| ≤ (A.e : ℝ) / 2 ^ P.S
    rw [P.ev_neg, show -f x - -P.ev x c / 2 ^ P.S = -(f x - P.ev x c / 2 ^ P.S) by ring, abs_neg]
    exact this

theorem add_sound {A B' : TM} {f g : X → ℝ} (hA : P.Encl A f) (hB : P.Encl B' g)
    (hok : (add P.c A B').ok = true) : P.Encl (add P.c A B') (fun x => f x + g x) := by
  obtain ⟨cA, αA, hRA, hfA⟩ := hA
  obtain ⟨cB, αB, hRB, hfB⟩ := hB
  have hs : A.s + B'.s < 2 ^ P.B := by
    have : (add P.c A B').ok = (A.ok && B'.ok && Nat.blt (A.s + B'.s) (2 ^ P.B)) := rfl
    rw [this] at hok
    simp only [Bool.and_eq_true, Nat.blt_eq] at hok
    exact hok.2
  refine ⟨fun k => cA k + cB k, fun k => αA k + αB k, ⟨?_, ?_, ?_, ?_, hs, ?_⟩, ?_⟩
  · show (((A.v + B'.v) &&& (2 ^ (P.W * P.n) - 1) : ℕ) : ℤ) = _
    rw [toZ_mod_mask, hz_add]
    push_cast
    rw [Int.add_emod, hRA.hv, hRB.hv, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  · show A.a + B'.a = _
    rw [hRA.ha, hRB.ha, pk_add]
  · intro k
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (hRA.dom k) (hRB.dom k))
  · show A.s + B'.s = _
    rw [hRA.hs, hRB.hs, sm_add]
  · intro k hk
    rw [hRA.sup k hk, hRB.sup k hk]
  · intro x hx
    have h1 := hfA x hx
    have h2 := hfB x hx
    show |f x + g x - P.ev x (fun k => cA k + cB k) / 2 ^ P.S| ≤ ((A.e + B'.e : ℕ) : ℝ) / 2 ^ P.S
    rw [P.ev_add]
    push_cast
    calc |f x + g x - (P.ev x cA + P.ev x cB) / 2 ^ P.S|
        = |(f x - P.ev x cA / 2 ^ P.S) + (g x - P.ev x cB / 2 ^ P.S)| := by ring_nf
      _ ≤ |f x - P.ev x cA / 2 ^ P.S| + |g x - P.ev x cB / 2 ^ P.S| := abs_add_le _ _
      _ ≤ (A.e : ℝ) / 2 ^ P.S + (B'.e : ℝ) / 2 ^ P.S := add_le_add h1 h2
      _ = ((A.e : ℝ) + B'.e) / 2 ^ P.S := by ring

/-- Adding the constant `±mag·2^-S` encloses `f + κ` for every `κ` within `dq·2^-S` of it. -/
theorem addC_sound {A : TM} {f : X → ℝ} (hA : P.Encl A f) (ng : Bool) (mag dq : ℕ) (κ : ℝ)
    (hκ : |κ - (if ng then -(mag : ℝ) else mag) / 2 ^ P.S| ≤ (dq : ℝ) / 2 ^ P.S)
    (hok : (addC P.c ng mag dq A).ok = true) : P.Encl (addC P.c ng mag dq A) (fun x => f x + κ) := by
  obtain ⟨c, α, hR, hf⟩ := hA
  have hs : A.s + mag < 2 ^ P.B := by
    have : (addC P.c ng mag dq A).ok = (A.ok && Nat.blt (A.s + mag) (2 ^ P.B)) := rfl
    rw [this] at hok
    simp only [Bool.and_eq_true, Nat.blt_eq] at hok
    exact hok.2
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero P.n_pos.ne'
  have hmagK : mag ≤ 2 ^ (P.W * P.n) := by
    have h1 : mag ≤ 2 ^ P.B := by omega
    have h2 : P.B ≤ P.W * P.n := by
      have := P.BW
      have := P.n_pos
      nlinarith
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
  set z : ℤ := if ng then -(mag : ℤ) else (mag : ℤ) with hzd
  have hsz : hz P.W P.n (fun k => if k = 0 then z else 0) = z := by rw [hn']; exact hz_single _ _ _
  have hsp : pk P.W P.n (fun k => if k = 0 then mag else 0) = mag := by rw [hn']; exact pk_single _ _ _
  have hss : sm P.n (fun k => if k = 0 then mag else 0) = mag := by rw [hn']; exact sm_single _ _
  refine ⟨fun k => c k + (if k = 0 then z else 0), fun k => α k + (if k = 0 then mag else 0),
    ⟨?_, ?_, ?_, ?_, hs, ?_⟩, ?_⟩
  · show (((A.v + cond ng (2 ^ (P.W * P.n) - mag) mag) &&& (2 ^ (P.W * P.n) - 1) : ℕ) : ℤ) = _
    have hv := hR.hv
    rw [toZ_mod_mask, hz_add, hsz]
    cases ng
    · simp only [cond_false, hzd]
      push_cast
      rw [Int.add_emod, hv, Int.emod_emod, ← Int.add_emod]
    · simp only [cond_true, hzd, if_true]
      rw [Nat.cast_add, Nat.cast_sub hmagK]
      push_cast
      rw [show (A.v : ℤ) + (2 ^ (P.W * P.n) - (mag : ℤ)) = ((A.v : ℤ) + -(mag : ℤ)) +
          2 ^ (P.W * P.n) * 1 by ring, Int.add_mul_emod_self_left, Int.add_emod, hv, Int.emod_emod,
        ← Int.add_emod]
  · show A.a + mag = _
    rw [← pk_add, hsp, hR.ha]
  · intro k
    by_cases hk : k = 0
    · subst hk
      have h1 := hR.dom 0
      have h2 : |z| ≤ (mag : ℤ) := by
        rw [hzd]
        cases ng <;> simp
      simp only [if_true]
      push_cast
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    · simp only [if_neg hk, add_zero]
      exact hR.dom k
  · show A.s + mag = _
    rw [sm_add, hss, hR.hs]
  · intro k hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [P.h0] at hk
      exact absurd hk (by simp)
    simp only [if_neg hk0, add_zero]
    exact hR.sup k hk
  · intro x hx
    have h1 := hf x hx
    show |f x + κ - P.ev x (fun k => c k + (if k = 0 then z else 0)) / 2 ^ P.S| ≤
      ((A.e + dq : ℕ) : ℝ) / 2 ^ P.S
    rw [P.ev_add, P.ev_single hx]
    have hzr : ((z : ℤ) : ℝ) = (if ng then -(mag : ℝ) else mag) := by
      rw [hzd]; split_ifs <;> push_cast <;> rfl
    rw [hzr]
    push_cast
    calc |f x + κ - (P.ev x c + (if ng then -(mag : ℝ) else mag)) / 2 ^ P.S|
        = |(f x - P.ev x c / 2 ^ P.S) + (κ - (if ng then -(mag : ℝ) else mag) / 2 ^ P.S)| := by ring_nf
      _ ≤ |f x - P.ev x c / 2 ^ P.S| + |κ - (if ng then -(mag : ℝ) else mag) / 2 ^ P.S| := abs_add_le _ _
      _ ≤ (A.e : ℝ) / 2 ^ P.S + (dq : ℝ) / 2 ^ P.S := add_le_add h1 hκ
      _ = ((A.e : ℝ) + dq) / 2 ^ P.S := by ring

/-! ## smul -/

/-- Scalar multiplication encloses `σ f` for every `σ` within `dq·2^-S` of `±q·2^-S`. -/
theorem smul_sound {A : TM} {f : X → ℝ} (hA : P.Encl A f) (ng : Bool) (q dq : ℕ) (σ : ℝ)
    (hσ : |σ - (if ng then -(q : ℝ) else q) / 2 ^ P.S| ≤ (dq : ℝ) / 2 ^ P.S)
    (hok : (smul P.c ng q dq A).ok = true) : P.Encl (smul P.c ng q dq A) (fun x => σ * f x) := by
  obtain ⟨c, α, hR, hf⟩ := hA
  have hokE : (smul P.c ng q dq A).ok =
      (A.ok && Nat.blt q (2 ^ P.B) && Nat.blt (smul P.c ng q dq A).s (2 ^ P.B)) := rfl
  rw [hokE] at hok
  simp only [Bool.and_eq_true, Nat.blt_eq] at hok
  obtain ⟨⟨_, hq⟩, hs⟩ := hok
  have hsA := hR.sB
  set z : ℕ → ℤ := fun k => (q : ℤ) * c k with hzd
  set γ : ℕ → ℕ := fun k => q * α k with hγ
  have hdom : ∀ k, |z k| ≤ (γ k : ℤ) := by
    intro k
    rw [hzd, hγ]
    push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ q)]
    exact mul_le_mul_of_nonneg_left (hR.dom k) (by positivity)
  have hγsum : sm P.n γ = q * A.s := by rw [hγ, sm_mul, hR.hs]
  have hqs : q * A.s < 2 ^ (2 * P.B) := by
    rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hq hsA
  have hγb : ∀ k, k < P.n → γ k < 2 ^ (2 * P.B) := fun k hk => (le_sm γ hk).trans_lt (hγsum ▸ hqs)
  have hz0 : ∀ k, P.kp k = false → z k = 0 := fun k hk => by rw [hzd]; simp only; rw [hR.c_zero hk, mul_zero]
  have hzb : ∀ k, k < P.n → |z k| < 2 ^ (P.W - 1) := by
    intro k hk
    have h1 := hdom k
    have h2 : ((γ k : ℕ) : ℤ) < 2 ^ (P.W - 1) := by exact_mod_cast (hγb k hk).trans_le P.pow2B_le
    linarith
  have hV : ((A.v * q : ℕ) : ℤ) % 2 ^ (P.W * P.n) = hz P.W P.n z % 2 ^ (P.W * P.n) := by
    push_cast
    rw [Int.mul_emod, hR.hv, Int.emod_emod, ← Int.mul_emod, hzd, hz_mul, mul_comm]
  have hv := P.round_signed z hzb (A.v * q) hV
  set c' : ℕ → ℤ := fun k => if P.kp k = true then z k / 2 ^ P.S else 0 with hc'
  set α' : ℕ → ℕ := fun k => if P.kp k = true then (γ k + (2 ^ P.S - 1)) / 2 ^ P.S else 0 with hα'
  have hAa : A.a * q = pk P.W P.n γ := by rw [hR.ha, mul_comm, pk_mul]
  have haR : (smul P.c ng q dq A).a = pk P.W P.n α' := by
    show ((A.a * q + P.c.ceilAdd) &&& P.c.rmask) >>> P.c.S = _
    rw [hAa]
    exact P.round_abs_sup γ hγb
  have hsumR : sm P.n α' ≤ q * A.s := by
    rw [← hγsum]
    refine sm_le (fun k _ => ?_)
    rw [hα']
    simp only
    split_ifs
    · exact ceil_le_self P.S (γ k)
    · exact Nat.zero_le _
  have hsR : (smul P.c ng q dq A).s = sm P.n α' := by
    show (smul P.c ng q dq A).a % (2 ^ P.W - 1) = _
    rw [haR]
    exact pk_mod_pred (by have := P.BW; omega) (by have := P.pow_lt; omega)
  have hdomR : ∀ k, |c' k| ≤ (α' k : ℤ) := fun k => P.dom_round hdom k
  set vR := ((((((A.v * q + P.c.biasP) &&& P.c.maskK) &&& P.c.rmask) >>> P.c.S) + P.c.unb) &&& P.c.maskK)
    with hvR
  have hvRlt : vR ≤ 2 ^ (P.W * P.n) := by
    rw [hvR, P.c_maskK, Nat.and_two_pow_sub_one_eq_mod]
    exact (Nat.mod_lt _ (Nat.two_pow_pos _)).le
  refine ⟨if ng then (fun k => -c' k) else c', α', ⟨?_, haR, ?_, hsR, hsR ▸ hs, ?_⟩, ?_⟩
  · show (((cond ng ((2 ^ (P.W * P.n) - vR) &&& (2 ^ (P.W * P.n) - 1)) vR) : ℕ) : ℤ) = _
    cases ng
    · simp only [cond_false, Bool.false_eq_true, if_false]
      exact hv
    · simp only [cond_true, if_true]
      rw [toZ_mod_mask, Nat.cast_sub hvRlt, hz_neg]
      rw [show ((2 ^ (P.W * P.n) : ℕ) : ℤ) - (vR : ℤ) = -(vR : ℤ) + 2 ^ (P.W * P.n) * 1 by
        push_cast; ring, Int.add_mul_emod_self_left, hv, neg_emod_emod]
  · intro k
    cases ng
    · simpa using hdomR k
    · simp only [if_true]
      rw [abs_neg]
      exact hdomR k
  · intro k hk
    rw [hα']
    simp [hk]
  · intro x hx
    have hD : (0 : ℝ) < 2 ^ P.S := by positivity
    have hF := hf x hx
    have hP := hR.abs_ev_le hx
    have hround := P.ev_round hx z hz0
    have hLe : P.ev x z = (q : ℝ) * P.ev x c := by rw [hzd, P.ev_mul]; push_cast; ring
    have hcd := le_cdiv P.S (q * A.e + dq * (A.s + A.e))
    push_cast at hcd
    show |σ * f x - P.ev x (if ng then (fun k => -c' k) else c') / 2 ^ P.S| ≤
      ((cdiv P.S (q * A.e + dq * (A.s + A.e)) + P.m : ℕ) : ℝ) / 2 ^ P.S
    push_cast
    cases ng
    · simp only [Bool.false_eq_true, if_false] at hσ ⊢
      refine smul_err_real hD hF hP (by simp) hσ (by positivity) ?_ hcd
      rw [← hLe]
      exact hround
    · simp only [if_true] at hσ ⊢
      rw [P.ev_neg, show -P.ev x c' / 2 ^ P.S = (-P.ev x c') / 2 ^ P.S by ring]
      refine smul_err_real hD hF hP (by simp) hσ (by positivity) ?_ hcd
      rw [show -(q : ℝ) * P.ev x c - 2 ^ P.S * -P.ev x c' = -(P.ev x z - 2 ^ P.S * P.ev x c') by
        rw [hLe]; ring, abs_neg]
      exact hround

/-! ## mul -/

theorem dom_map_range {c : ℕ → ℤ} {α : ℕ → ℕ} (h : ∀ k, |c k| ≤ (α k : ℤ)) (ℓ : ℕ) :
    Dom ((List.range ℓ).map c) ((List.range ℓ).map α) := by
  intro k
  rw [getD_map_range, getD_map_range]
  split_ifs
  · exact h k
  · simp

/-- **The product**, truncated to the pattern and rounded. -/
theorem mul_sound {A B' : TM} {f g : X → ℝ} (hA : P.Encl A f) (hB : P.Encl B' g)
    (hok : (mul P.c A B').ok = true) : P.Encl (mul P.c A B') (fun x => f x * g x) := by
  obtain ⟨cA, αA, hRA, hfA⟩ := hA
  obtain ⟨cB, αB, hRB, hfB⟩ := hB
  have hℓn := P.ℓ_le_n
  have hℓ0 := P.ℓ_pos
  -- the coefficients vanish from `ℓ` on
  have hcA0 : ∀ k, P.ℓ ≤ k → cA k = 0 := fun k hk => hRA.c_zero (P.kp_false_of_le hk)
  have hcB0 : ∀ k, P.ℓ ≤ k → cB k = 0 := fun k hk => hRB.c_zero (P.kp_false_of_le hk)
  have hαA0 : ∀ k, P.ℓ ≤ k → αA k = 0 := fun k hk => hRA.sup k (P.kp_false_of_le hk)
  have hαB0 : ∀ k, P.ℓ ≤ k → αB k = 0 := fun k hk => hRB.sup k (P.kp_false_of_le hk)
  -- the lists and their product
  set LA := (List.range P.ℓ).map cA with hLA
  set LB := (List.range P.ℓ).map cB with hLB
  set ΛA := (List.range P.ℓ).map αA with hΛA
  set ΛB := (List.range P.ℓ).map αB with hΛB
  have hlA : LA.length = P.ℓ := by simp [hLA]
  have hlB : LB.length = P.ℓ := by simp [hLB]
  have hlΛA : ΛA.length = P.ℓ := by simp [hΛA]
  have hlΛB : ΛB.length = P.ℓ := by simp [hΛB]
  set zl := convL LA LB with hzl
  set γl := convL ΛA ΛB with hγl
  have hzlen : zl.length ≤ P.n := by
    rw [hzl, length_convL LB (List.ne_nil_of_length_pos (by omega)) LA
      (List.ne_nil_of_length_pos (by omega)), hlA, hlB]
    have := P.hn
    omega
  have hγlen : γl.length ≤ P.n := by
    rw [hγl, length_convL ΛB (List.ne_nil_of_length_pos (by omega)) ΛA
      (List.ne_nil_of_length_pos (by omega)), hlΛA, hlΛB]
    have := P.hn
    omega
  set z : ℕ → ℤ := fun k => zl.getD k 0 with hzd
  set γ : ℕ → ℕ := fun k => γl.getD k 0 with hγ
  have hdom : ∀ k, |z k| ≤ (γ k : ℤ) :=
    Dom.convL (dom_map_range hRB.dom P.ℓ) LA ΛA (by rw [hlA, hlΛA]) (dom_map_range hRA.dom P.ℓ)
  have hγsum : sm P.n γ = A.s * B'.s := by
    rw [hγ, sm_getD γl hγlen, hγl, sum_convL, hRA.hs, hRB.hs, sm_ext hℓn hαA0, sm_ext hℓn hαB0]
    rfl
  have hsA := hRA.sB
  have hsB := hRB.sB
  have hsAB : A.s * B'.s < 2 ^ (2 * P.B) := by
    rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hsA hsB
  have hγb : ∀ k, k < P.n → γ k < 2 ^ (2 * P.B) := fun k hk => (le_sm γ hk).trans_lt (hγsum ▸ hsAB)
  have hγW : ∀ k, k < P.n → γ k < 2 ^ P.W := fun k hk =>
    (hγb k hk).trans_le (Nat.pow_le_pow_right (by norm_num) (by have := P.BW; omega))
  have hzb : ∀ k, k < P.n → |z k| < 2 ^ (P.W - 1) := by
    intro k hk
    have h1 := hdom k
    have h2 : ((γ k : ℕ) : ℤ) < 2 ^ (P.W - 1) := by exact_mod_cast (hγb k hk).trans_le P.pow2B_le
    linarith
  -- signed coefficients
  have hV : ((A.v * B'.v : ℕ) : ℤ) % 2 ^ (P.W * P.n) = hz P.W P.n z % 2 ^ (P.W * P.n) := by
    have e : hz P.W P.n z = hz P.W P.n cA * hz P.W P.n cB := by
      rw [hzd, hz_getD zl hzlen, hzl, horner_convL, hz_ext hℓn hcA0, hz_ext hℓn hcB0]
      rfl
    push_cast
    rw [Int.mul_emod, hRA.hv, hRB.hv, Int.emod_emod, Int.emod_emod, ← Int.mul_emod, e]
  have hv := P.round_signed z hzb (A.v * B'.v) hV
  -- bounds
  have hG : A.a * B'.a = pk P.W P.n γ := by
    rw [hγ, pk_getD γl hγlen, hγl, ofDigits_convL, hRA.ha, hRB.ha, pk_ext hℓn hαA0, pk_ext hℓn hαB0]
    rfl
  set γ' : ℕ → ℕ := fun k => if P.kp k = true then γ k else 0 with hγ'
  have hGk : (A.a * B'.a) &&& P.c.maskWm = pk P.W P.n γ' := by
    rw [hG]; exact P.land_maskWm γ hγW
  set α' : ℕ → ℕ := fun k => if P.kp k = true then (γ k + (2 ^ P.S - 1)) / 2 ^ P.S else 0 with hα'
  have haC : (mul P.c A B').a = pk P.W P.n α' := by
    show ((((A.a * B'.a) &&& P.c.maskWm) + P.c.ceilAdd) &&& P.c.rmask) >>> P.c.S = _
    rw [hGk, P.round_abs_sup γ' (fun k hk => by rw [hγ']; simp only; split_ifs <;> [exact hγb k hk; positivity])]
    refine pk_congr (fun k _ => ?_)
    rw [hγ', hα']
    simp only
    split_ifs <;> rfl
  have hsumC : sm P.n α' ≤ A.s * B'.s := by
    rw [← hγsum]
    refine sm_le (fun k _ => ?_)
    rw [hα']
    simp only
    split_ifs
    · exact ceil_le_self P.S (γ k)
    · exact Nat.zero_le _
  have hsC : (mul P.c A B').s = sm P.n α' := by
    show (mul P.c A B').a % (2 ^ P.W - 1) = _
    rw [haC]
    exact pk_mod_pred (by have := P.BW; omega) (by have := P.pow_lt; omega)
  have hs : (mul P.c A B').s < 2 ^ P.B := by
    have e : (mul P.c A B').ok = (A.ok && B'.ok && Nat.blt (mul P.c A B').s (2 ^ P.B)) := rfl
    rw [e] at hok
    simp only [Bool.and_eq_true, Nat.blt_eq] at hok
    exact hok.2
  -- the mass of the slots off the pattern
  set τ : ℕ → ℕ := fun k => if P.kp k = true then 0 else γ k with hτ
  have htail : ((A.a * B'.a) - ((A.a * B'.a) &&& P.c.maskWm)) % (2 ^ P.W - 1) = sm P.n τ := by
    rw [hGk, hG, pk_sub P.W P.n γ γ' (fun k _ => by rw [hγ']; simp only; split_ifs <;> simp)]
    have e : pk P.W P.n (fun k => γ k - γ' k) = pk P.W P.n τ :=
      pk_congr (fun k _ => by rw [hγ', hτ]; simp only; split_ifs <;> simp)
    rw [e]
    refine pk_mod_pred (by have := P.BW; omega) ?_
    have h1 : sm P.n τ ≤ sm P.n γ := sm_le (fun k _ => by rw [hτ]; simp only; split_ifs <;> simp)
    have := P.pow_lt
    omega
  set c' : ℕ → ℤ := fun k => if P.kp k = true then z k / 2 ^ P.S else 0 with hc'
  refine ⟨c', α', ⟨hv, haC, fun k => P.dom_round hdom k, hsC, hs, fun k hk => by rw [hα']; simp [hk]⟩, ?_⟩
  intro x hx
  have hD : (0 : ℝ) < 2 ^ P.S := by positivity
  have h1 := hfA x hx
  have h2 := hfB x hx
  have hpA := hRA.abs_ev_le hx
  have hpB := hRB.abs_ev_le hx
  have hprod := prod_err hD h1 h2 hpA hpB (by positivity) (by positivity)
  -- the product of the polynomials against the kept part of the product of the coefficients
  set zk : ℕ → ℤ := fun k => if P.kp k = true then z k else 0 with hzk
  have hweak : |P.ev x cA * P.ev x cB - P.ev x zk| ≤ ((sm P.n τ : ℕ) : ℝ) := by
    have hw := evalAt_mul_weak (P.mon x) P.kp (fun k => P.mon_le x hx k) LB ΛB (by rw [hlB, hlΛB])
      (dom_map_range hRB.dom P.ℓ) LA ΛA 0 (by rw [hlA, hlΛA]) (dom_map_range hRA.dom P.ℓ)
      (fun i j hi hj hk => by
        have hi' : P.kp i = true := by
          by_contra hne
          have hfalse : P.kp i = false := by simpa using hne
          apply hi
          rw [hLA, getD_map_range]
          split_ifs
          · exact hRA.c_zero hfalse
          · rfl
        have hj' : P.kp j = true := by
          by_contra hne
          have hfalse : P.kp j = false := by simpa using hne
          apply hj
          rw [hLB, getD_map_range]
          split_ifs
          · exact hRB.c_zero hfalse
          · rfl
        simp only [Nat.zero_add] at hk ⊢
        exact P.mon_mul x hx i j hi' hj' hk)
    have e1 : bil (fun k => if P.kp k = true then P.mon x k else 0) 0 LA LB = P.ev x zk := by
      rw [← evalAt_convL, ← hzl, evalAt_eq_sum _ zl hzlen]
      unfold GPat.ev
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hzk]
      simp only
      split_ifs <;> simp [hzd]
    have e2 : bil (fun k => if P.kp k = true then (0 : ℝ) else 1) 0 (ΛA.map (fun n : ℕ => (n : ℤ)))
        (ΛB.map (fun n : ℕ => (n : ℤ))) = ((sm P.n τ : ℕ) : ℝ) := by
      have hmap : convL (ΛA.map (fun n : ℕ => (n : ℤ))) (ΛB.map (fun n : ℕ => (n : ℤ))) =
          γl.map (fun n : ℕ => (n : ℤ)) := by
        rw [hγl]
        exact (map_convL (Nat.castRingHom ℤ) ΛA ΛB).symm
      rw [← evalAt_convL, hmap, evalAt_eq_sum _ _ (by simpa using hγlen), sm_eq_sum]
      push_cast
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hg : ((γl.map (fun n : ℕ => (n : ℤ))).getD k 0 : ℤ) = ((γ k : ℕ) : ℤ) := by
        rw [hγ]
        simp [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases γl[k]? <;> simp
      rw [hg, hτ]
      simp only
      split_ifs <;> simp
    rw [← P.ev_eq_evalAt x hcA0, ← P.ev_eq_evalAt x hcB0, e1, e2] at hw
    exact hw
  have hround : |P.ev x zk - 2 ^ P.S * P.ev x c'| ≤ (P.m : ℝ) * 2 ^ P.S := by
    have h := P.ev_round hx zk (fun k hk => by rw [hzk]; simp [hk])
    have e : P.ev x (fun k => if P.kp k = true then zk k / 2 ^ P.S else 0) = P.ev x c' :=
      P.ev_congr x (fun k _ => by rw [hzk, hc']; simp only; split_ifs <;> rfl)
    rw [e] at h
    exact h
  have hcd1 := le_cdiv P.S (A.s * B'.e + B'.s * A.e + A.e * B'.e)
  have hcd2 := le_cdiv P.S (sm P.n τ)
  push_cast at hcd1
  show |f x * g x - P.ev x c' / 2 ^ P.S| ≤
    ((cdiv P.S (A.s * B'.e + B'.s * A.e + A.e * B'.e) +
      cdiv P.S (((A.a * B'.a) - ((A.a * B'.a) &&& P.c.maskWm)) % (2 ^ P.W - 1)) + P.m : ℕ) : ℝ) / 2 ^ P.S
  rw [htail]
  push_cast
  exact mul_err_real hD hprod
    (show P.ev x cA * P.ev x cB = P.ev x zk + (P.ev x cA * P.ev x cB - P.ev x zk) by ring) hweak hround hcd1 hcd2

/-! ## Exact magnitudes -/

/-- The two parts of a vector of biased digits by the signs of the coefficients, slot by slot: the first one
has the digits `d - H` of the coefficients that are not negative, the second one the digits `H - d` of the
negative ones. -/
theorem parts_pk (d : ℕ → ℕ) (hd : ∀ k, k < P.n → d k < 2 ^ P.W) (hd0 : ∀ k, P.kp k = false → d k = 0) :
    (pk P.W P.n d &&& (((pk P.W P.n d &&& P.c.hb) >>> (P.W - 1)) * (2 ^ P.W - 1))) -
        (pk P.W P.n d &&& P.c.hb) = pk P.W P.n (fun k => d k - 2 ^ (P.W - 1) * P.q k) ∧
      (P.c.hb - (pk P.W P.n d &&& P.c.hb)) -
        (pk P.W P.n d &&& (P.c.maskWm - ((pk P.W P.n d &&& P.c.hb) >>> (P.W - 1)) * (2 ^ P.W - 1))) =
      pk P.W P.n (fun k => 2 ^ (P.W - 1) * P.q k - d k) := by
  have hW1 := P.W1
  have hHW : 2 ^ (P.W - 1) < 2 ^ P.W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hM1 : 2 ^ P.W - 1 < 2 ^ P.W := by have := Nat.two_pow_pos P.W; omega
  -- the cases of a slot: off the pattern, a coefficient that is not negative, a negative one
  have hcase : ∀ k, k < P.n → (P.q k = 0 ∧ d k = 0) ∨
      (P.q k = 1 ∧ d k / 2 ^ (P.W - 1) = 1 ∧ 2 ^ (P.W - 1) ≤ d k) ∨
      (P.q k = 1 ∧ d k / 2 ^ (P.W - 1) = 0 ∧ d k < 2 ^ (P.W - 1)) := by
    intro k hk
    rcases P.q_cases k with ⟨hq, hkp⟩ | ⟨hq, hkp⟩
    · rcases digit_cases hW1 (hd k hk) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨hq, h1, h2⟩)
      · exact Or.inr (Or.inl ⟨hq, h1, h2⟩)
    · exact Or.inl ⟨hq, hd0 k hkp⟩
  have hhb : P.c.hb = pk P.W P.n (fun k => 2 ^ (P.W - 1) * P.q k) := by rw [P.c_hb, P.mul_pat]
  have hmw : P.c.maskWm = pk P.W P.n (fun k => (2 ^ P.W - 1) * P.q k) := by rw [P.c_maskWm, P.mul_pat]
  have hHq : ∀ k, k < P.n → 2 ^ (P.W - 1) * P.q k < 2 ^ P.W := fun k _ =>
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (P.q_le k)) (by rw [mul_one]; exact hHW)
  -- h = X &&& hb
  have hh : pk P.W P.n d &&& P.c.hb = pk P.W P.n (fun k => 2 ^ (P.W - 1) * (d k / 2 ^ (P.W - 1) * P.q k)) := by
    rw [hhb, pk_land hd hHq]
    refine pk_congr (fun k hk => ?_)
    rcases hcase k hk with ⟨hq, hdk⟩ | ⟨hq, h1, hdk⟩ | ⟨hq, h1, hdk⟩
    · simp only [hq, mul_zero, Nat.and_zero]
    · simp only [hq, mul_one]; exact land_half hW1 (hd k hk)
    · simp only [hq, mul_one]; exact land_half hW1 (hd k hk)
  have hsgn : (pk P.W P.n d &&& P.c.hb) >>> (P.W - 1) = pk P.W P.n (fun k => d k / 2 ^ (P.W - 1) * P.q k) := by
    rw [hh, pk_shift]
  have hpm : ((pk P.W P.n d &&& P.c.hb) >>> (P.W - 1)) * (2 ^ P.W - 1) =
      pk P.W P.n (fun k => (2 ^ P.W - 1) * (d k / 2 ^ (P.W - 1) * P.q k)) := by
    rw [hsgn, mul_comm, pk_mul]
  have hpmlt : ∀ k, k < P.n → (2 ^ P.W - 1) * (d k / 2 ^ (P.W - 1) * P.q k) < 2 ^ P.W := by
    intro k hk
    rcases hcase k hk with ⟨hq, hdk⟩ | ⟨hq, h1, hdk⟩ | ⟨hq, h1, hdk⟩
    · simp only [hq, mul_zero]; positivity
    · simp only [hq, h1, mul_one]; exact hM1
    · simp only [hq, h1, mul_one, mul_zero]; positivity
  have hXpm : pk P.W P.n d &&& pk P.W P.n (fun k => (2 ^ P.W - 1) * (d k / 2 ^ (P.W - 1) * P.q k)) =
      pk P.W P.n (fun k => d k * (d k / 2 ^ (P.W - 1) * P.q k)) := by
    rw [pk_land hd hpmlt]
    refine pk_congr (fun k hk => ?_)
    rcases hcase k hk with ⟨hq, hdk⟩ | ⟨hq, h1, hdk⟩ | ⟨hq, h1, hdk⟩
    · simp only [hq, mul_zero, Nat.and_zero]
    · simp only [hq, h1, mul_one]; exact land_full (hd k hk)
    · simp only [hq, h1, mul_one, mul_zero, Nat.and_zero]
  have hd1 : pk P.W P.n (fun k => d k * (d k / 2 ^ (P.W - 1) * P.q k)) -
      pk P.W P.n (fun k => 2 ^ (P.W - 1) * (d k / 2 ^ (P.W - 1) * P.q k)) =
      pk P.W P.n (fun k => d k * (d k / 2 ^ (P.W - 1) * P.q k) -
        2 ^ (P.W - 1) * (d k / 2 ^ (P.W - 1) * P.q k)) := by
    refine pk_sub _ _ _ _ (fun k hk => ?_)
    rcases hcase k hk with ⟨hq, hdk⟩ | ⟨hq, h1, hdk⟩ | ⟨hq, h1, hdk⟩
    · simp only [hq, mul_zero, le_refl]
    · simp only [hq, h1, mul_one]; exact hdk
    · simp only [hq, h1, mul_one, mul_zero, le_refl]
  have hd2 : pk P.W P.n (fun k => 2 ^ (P.W - 1) * P.q k) -
      pk P.W P.n (fun k => 2 ^ (P.W - 1) * (d k / 2 ^ (P.W - 1) * P.q k)) =
      pk P.W P.n (fun k => 2 ^ (P.W - 1) * P.q k - 2 ^ (P.W - 1) * (d k / 2 ^ (P.W - 1) * P.q k)) := by
    refine pk_sub _ _ _ _ (fun k hk => ?_)
    rcases hcase k hk with ⟨hq, hdk⟩ | ⟨hq, h1, hdk⟩ | ⟨hq, h1, hdk⟩
    · simp only [hq, mul_zero, le_refl]
    · simp only [hq, h1, mul_one, le_refl]
    · simp only [hq, h1, mul_one, mul_zero]; exact Nat.zero_le _
  have hneg : pk P.W P.n (fun k => (2 ^ P.W - 1) * P.q k) -
      pk P.W P.n (fun k => (2 ^ P.W - 1) * (d k / 2 ^ (P.W - 1) * P.q k)) =
      pk P.W P.n (fun k => (2 ^ P.W - 1) * P.q k - (2 ^ P.W - 1) * (d k / 2 ^ (P.W - 1) * P.q k)) := by
    refine pk_sub _ _ _ _ (fun k hk => ?_)
    rcases hcase k hk with ⟨hq, hdk⟩ | ⟨hq, h1, hdk⟩ | ⟨hq, h1, hdk⟩
    · simp only [hq, mul_zero, le_refl]
    · simp only [hq, h1, mul_one, le_refl]
    · simp only [hq, h1, mul_one, mul_zero]; exact Nat.zero_le _
  have hneglt : ∀ k, k < P.n →
      (2 ^ P.W - 1) * P.q k - (2 ^ P.W - 1) * (d k / 2 ^ (P.W - 1) * P.q k) < 2 ^ P.W := by
    intro k _
    refine lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.mul_le_mul_left _ (P.q_le k)) ?_)
    rw [mul_one]; exact hM1
  have hXneg : pk P.W P.n d &&&
      pk P.W P.n (fun k => (2 ^ P.W - 1) * P.q k - (2 ^ P.W - 1) * (d k / 2 ^ (P.W - 1) * P.q k)) =
      pk P.W P.n (fun k => d k * (P.q k - d k / 2 ^ (P.W - 1) * P.q k)) := by
    rw [pk_land hd hneglt]
    refine pk_congr (fun k hk => ?_)
    rcases hcase k hk with ⟨hq, hdk⟩ | ⟨hq, h1, hdk⟩ | ⟨hq, h1, hdk⟩
    · simp only [hdk, Nat.zero_and, zero_mul]
    · simp only [hq, h1, mul_one, Nat.sub_self, Nat.and_zero, mul_zero]
    · simp only [hq, h1, mul_one, mul_zero, Nat.sub_zero]; exact land_full (hd k hk)
  have hd3 : pk P.W P.n (fun k => 2 ^ (P.W - 1) * P.q k - 2 ^ (P.W - 1) * (d k / 2 ^ (P.W - 1) * P.q k)) -
      pk P.W P.n (fun k => d k * (P.q k - d k / 2 ^ (P.W - 1) * P.q k)) =
      pk P.W P.n (fun k => (2 ^ (P.W - 1) * P.q k - 2 ^ (P.W - 1) * (d k / 2 ^ (P.W - 1) * P.q k)) -
        d k * (P.q k - d k / 2 ^ (P.W - 1) * P.q k)) := by
    refine pk_sub _ _ _ _ (fun k hk => ?_)
    rcases hcase k hk with ⟨hq, hdk⟩ | ⟨hq, h1, hdk⟩ | ⟨hq, h1, hdk⟩
    · simp only [hdk, zero_mul]; exact Nat.zero_le _
    · simp only [hq, h1, mul_one, Nat.sub_self, mul_zero, le_refl]
    · simp only [hq, h1, mul_one, mul_zero, Nat.sub_zero]; exact hdk.le
  rw [hpm, hXpm, hmw, hneg, hXneg, hh, hhb, hd1, hd2, hd3]
  constructor
  · refine pk_congr (fun k hk => ?_)
    rcases hcase k hk with ⟨hq, hdk⟩ | ⟨hq, h1, hdk⟩ | ⟨hq, h1, hdk⟩
    · simp [hq, hdk]
    · simp only [hq, h1, mul_one]
    · simp only [hq, h1, mul_one, mul_zero]; omega
  · refine pk_congr (fun k hk => ?_)
    rcases hcase k hk with ⟨hq, hdk⟩ | ⟨hq, h1, hdk⟩ | ⟨hq, h1, hdk⟩
    · simp [hq, hdk]
    · simp only [hq, h1, mul_one, Nat.sub_self, mul_zero]; omega
    · simp only [hq, h1, mul_one, mul_zero, Nat.sub_zero]

/-- The packed magnitudes of a vector of biased digits, slot by slot (`pabs`). -/
theorem pabs_pk (d : ℕ → ℕ) (hd : ∀ k, k < P.n → d k < 2 ^ P.W) (hd0 : ∀ k, P.kp k = false → d k = 0) :
    ((pk P.W P.n d &&& (((pk P.W P.n d &&& P.c.hb) >>> (P.W - 1)) * (2 ^ P.W - 1))) -
        (pk P.W P.n d &&& P.c.hb)) +
      ((P.c.hb - (pk P.W P.n d &&& P.c.hb)) -
        (pk P.W P.n d &&& (P.c.maskWm - ((pk P.W P.n d &&& P.c.hb) >>> (P.W - 1)) * (2 ^ P.W - 1)))) =
    pk P.W P.n (fun k => (d k - 2 ^ (P.W - 1) * P.q k) + (2 ^ (P.W - 1) * P.q k - d k)) := by
  obtain ⟨hA, hB⟩ := P.parts_pk d hd hd0
  rw [hA, hB, pk_add]

variable {P}

/-- The biased digits of a represented model. -/
theorem PRep.biased {T : TM} {c : ℕ → ℤ} {α : ℕ → ℕ} (hR : P.PRep T c α) :
    (T.v + P.c.hb) &&& P.c.maskK =
      pk P.W P.n (fun k => (c k + ((2 ^ (P.W - 1) * P.q k : ℕ) : ℤ)).toNat) ∧
    ∀ k, k < P.n → 0 ≤ c k + ((2 ^ (P.W - 1) * P.q k : ℕ) : ℤ) ∧
      c k + ((2 ^ (P.W - 1) * P.q k : ℕ) : ℤ) < 2 ^ P.W := by
  have hW1 := P.W1
  have hH2 : (2 : ℤ) ^ P.W = 2 * 2 ^ (P.W - 1) := by
    conv_lhs => rw [show P.W = (P.W - 1) + 1 by omega]
    exact pow_succ' 2 (P.W - 1)
  have hnn : ∀ k, k < P.n → 0 ≤ c k + ((2 ^ (P.W - 1) * P.q k : ℕ) : ℤ) ∧
      c k + ((2 ^ (P.W - 1) * P.q k : ℕ) : ℤ) < 2 ^ P.W := by
    intro k hk
    rcases P.q_cases k with ⟨hq, hkp⟩ | ⟨hq, hkp⟩
    · have h1 := abs_lt.mp (hR.c_lt hk)
      have h2 : (2 : ℤ) ^ P.B ≤ 2 ^ (P.W - 1) := pow_le_pow_right₀ (by norm_num) (by have := P.BW; omega)
      rw [hq, mul_one]
      push_cast
      constructor <;> [linarith; (rw [hH2]; linarith)]
    · rw [hq, mul_zero, hR.c_zero hkp]
      simp
  refine ⟨?_, hnn⟩
  rw [P.c_hb, P.mul_pat, P.c_maskK, Nat.and_two_pow_sub_one_eq_mod]
  exact mod_biasedF hW1 (le_refl _) c (fun k => 2 ^ (P.W - 1) * P.q k) hnn T.v (by rw [hR.hv, Int.emod_emod])

/-- `pabs` of a represented model is the packed vector of the exact magnitudes. -/
theorem PRep.pabs_eq {T : TM} {c : ℕ → ℤ} {α : ℕ → ℕ} (hR : P.PRep T c α) :
    pabs P.c T = pk P.W P.n (fun k => (c k).natAbs) := by
  obtain ⟨hbias, hnn⟩ := hR.biased
  set d : ℕ → ℕ := fun k => (c k + ((2 ^ (P.W - 1) * P.q k : ℕ) : ℤ)).toNat with hd
  have hdlt : ∀ k, k < P.n → d k < 2 ^ P.W := by
    intro k hk
    have h1 := hnn k hk
    have e := Int.toNat_of_nonneg h1.1
    have : ((d k : ℕ) : ℤ) < ((2 ^ P.W : ℕ) : ℤ) := by rw [hd, e]; push_cast; push_cast at h1; exact h1.2
    exact_mod_cast this
  have hd0 : ∀ k, P.kp k = false → d k = 0 := by
    intro k hk
    have hq : P.q k = 0 := by
      rcases P.q_cases k with ⟨_, h⟩ | ⟨h, _⟩
      · rw [h] at hk; exact absurd hk (by simp)
      · exact h
    rw [hd]
    simp only
    rw [hR.c_zero hk, hq]
    simp
  have key := P.pabs_pk d hdlt hd0
  rw [← hbias] at key
  refine (show pabs P.c T = _ from key).trans (pk_congr (fun k hk => ?_))
  exact absDigit_offset (c k) (2 ^ (P.W - 1) * P.q k) (hnn k hk).1

/-- The two packed parts of the coefficients of a represented model by their signs. -/
theorem PRep.parts {T : TM} {c : ℕ → ℤ} {α : ℕ → ℕ} (hR : P.PRep T c α) :
    (((T.v + P.c.hb) &&& P.c.maskK) &&&
        (((((T.v + P.c.hb) &&& P.c.maskK) &&& P.c.hb) >>> (P.W - 1)) * (2 ^ P.W - 1))) -
        (((T.v + P.c.hb) &&& P.c.maskK) &&& P.c.hb) = pk P.W P.n (fun k => (c k).toNat) ∧
      (P.c.hb - (((T.v + P.c.hb) &&& P.c.maskK) &&& P.c.hb)) -
        (((T.v + P.c.hb) &&& P.c.maskK) &&&
          (P.c.maskWm - ((((T.v + P.c.hb) &&& P.c.maskK) &&& P.c.hb) >>> (P.W - 1)) * (2 ^ P.W - 1))) =
      pk P.W P.n (fun k => (-c k).toNat) := by
  obtain ⟨hbias, hnn⟩ := hR.biased
  set d : ℕ → ℕ := fun k => (c k + ((2 ^ (P.W - 1) * P.q k : ℕ) : ℤ)).toNat with hd
  have hdlt : ∀ k, k < P.n → d k < 2 ^ P.W := by
    intro k hk
    have h1 := hnn k hk
    have e := Int.toNat_of_nonneg h1.1
    have : ((d k : ℕ) : ℤ) < ((2 ^ P.W : ℕ) : ℤ) := by rw [hd, e]; push_cast; push_cast at h1; exact h1.2
    exact_mod_cast this
  have hd0 : ∀ k, P.kp k = false → d k = 0 := by
    intro k hk
    have hq : P.q k = 0 := by
      rcases P.q_cases k with ⟨_, h⟩ | ⟨h, _⟩
      · rw [h] at hk; exact absurd hk (by simp)
      · exact h
    rw [hd]
    simp only
    rw [hR.c_zero hk, hq]
    simp
  have key := P.parts_pk d hdlt hd0
  rw [← hbias] at key
  refine ⟨key.1.trans (pk_congr (fun k hk => ?_)), key.2.trans (pk_congr (fun k hk => ?_))⟩
  · have h1 := (hnn k hk).1
    rw [hd]
    simp only
    generalize 2 ^ (P.W - 1) * P.q k = h at h1 ⊢
    omega
  · have h1 := (hnn k hk).1
    rw [hd]
    simp only
    generalize 2 ^ (P.W - 1) * P.q k = h at h1 ⊢
    omega

/-- The slot sum of `pabs` is the exact `Σ |c k|`. -/
theorem PRep.ssum_pabs {T : TM} {c : ℕ → ℤ} {α : ℕ → ℕ} (hR : P.PRep T c α) :
    ssum P.c (pabs P.c T) = sm P.n (fun k => (c k).natAbs) := by
  rw [hR.pabs_eq]
  show pk P.W P.n (fun k => (c k).natAbs) % (2 ^ P.W - 1) = _
  have hna : ∀ k, (c k).natAbs ≤ α k := fun k => by
    have := hR.dom k
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have h1 : sm P.n (fun k => (c k).natAbs) ≤ T.s := by
    rw [hR.hs]; exact sm_le (fun k _ => hna k)
  have h2 := hR.sB
  have h3 := P.pow_lt
  have h4 : 2 ^ P.B ≤ 2 ^ (2 * P.B) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact pk_mod_pred (by have := P.BW; omega) (by omega)

variable (P)

theorem refresh_sound {A : TM} {f : X → ℝ} (hA : P.Encl A f) : P.Encl (refresh P.c A) f := by
  obtain ⟨c, α, hR, hf⟩ := hA
  have hna : ∀ k, (c k).natAbs ≤ α k := fun k => by
    have := hR.dom k
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  refine ⟨c, fun k => (c k).natAbs, ⟨hR.hv, hR.pabs_eq, fun k => by rw [Int.abs_eq_natAbs], hR.ssum_pabs,
    ?_, ?_⟩, hf⟩
  · show ssum P.c (pabs P.c A) < 2 ^ P.B
    rw [hR.ssum_pabs]
    exact (sm_le (fun k _ => hna k)).trans_lt (hR.hs ▸ hR.sB)
  · intro k hk
    rw [hR.c_zero hk]
    rfl

/-- The exact range bound `rangeX` bounds `|f|` on `D`. -/
theorem rangeX_sound {T : TM} {f : X → ℝ} (h : P.Encl T f) :
    ∀ x ∈ P.D, |f x| ≤ (rangeX P.c T : ℝ) / 2 ^ P.S := by
  obtain ⟨c, α, hR, hf⟩ := h
  intro x hx
  have hrx : rangeX P.c T = sm P.n (fun k => (c k).natAbs) + T.e := by
    show ssum P.c (pabs P.c T) + T.e = _
    rw [hR.ssum_pabs]
  have h1 := hf x hx
  have hD : (0 : ℝ) < 2 ^ P.S := by positivity
  have hp := P.abs_ev_le_sm hx (c := c) (α := fun k => (c k).natAbs) (fun k => by rw [Int.abs_eq_natAbs])
  have hp' : |P.ev x c / 2 ^ P.S| ≤ ((sm P.n (fun k => (c k).natAbs) : ℕ) : ℝ) / 2 ^ P.S := by
    rw [abs_div, abs_of_pos hD]; exact div_le_div_of_nonneg_right hp hD.le
  rw [hrx]
  push_cast
  calc |f x| ≤ |f x - P.ev x c / 2 ^ P.S| + |P.ev x c / 2 ^ P.S| := by
        have := abs_sub_abs_le_abs_sub (f x) (P.ev x c / 2 ^ P.S); linarith
    _ ≤ (T.e : ℝ) / 2 ^ P.S + ((sm P.n (fun k => (c k).natAbs) : ℕ) : ℝ) / 2 ^ P.S := add_le_add h1 hp'
    _ = _ := by ring

end GPat

end CAP.TaylorModel
