import CAP.TaylorModel.PatSem

/-!
# Taylor models for a pattern of kept slots whose products may leave the pattern

This file and `GPatSound.lean` are `CAP/TaylorModel/Pat.lean`, `PatSound.lean` and parts of `PatSem.lean` of
Lean4CAP with one change. There a pattern `Pat` requires that the monomials of two kept slots `i`, `j` multiply
to the monomial of the slot `i + j`, for every pair. The models in six variables of order two
(`Kepler/Nonlinear/Kernel.lean`) keep 28 slots of 209, and two different products of degree three or four may
fall into the same slot, which is not kept. `GPat` requires the product rule only where the slot `i + j` is
kept. The proof of the product (`GPat.mul_sound`) then bounds the products that leave the pattern by the mass of
the bounds in the slots that are not kept, which is what the kernel code adds to the error; all other proofs
are unchanged. The declarations extend the namespace of the library.

`GPat X` collects the data of the models of a context `mkCtxP` on a set `D` of points of `X`: the parameters of
the context, the kept slots `kp`, and the values `mon x k` of the monomials of the slots at a point. The
monomials are bounded by `1` on `D`, the monomial of the slot `0` is `1`, and the monomials of two kept slots
`i`, `j` multiply to the monomial of the slot `i + j` if this slot is kept.
-/

namespace CAP.TaylorModel

open Nat

/-- The data of the models of a pattern of kept slots on a set of points. -/
structure GPat (X : Type*) where
  /-- the scale `2^-S` -/
  S : ℕ
  /-- the sums of the bounds are below `2^B` -/
  B : ℕ
  /-- the width of a slot -/
  W : ℕ
  /-- the number of slots -/
  n : ℕ
  /-- a bound for the number of kept slots -/
  m : ℕ
  /-- the last kept slot (only stored in the context) -/
  N : ℕ
  /-- the kept slots lie below `ℓ` -/
  ℓ : ℕ
  /-- the kept slots -/
  kp : ℕ → Bool
  /-- the packed pattern -/
  pat : ℕ
  /-- the points -/
  D : Set X
  /-- the monomial of a slot at a point -/
  mon : X → ℕ → ℝ
  B1 : 1 ≤ B
  BW : 2 * B + 2 ≤ W
  SW : S + 1 ≤ W
  hn : 2 * ℓ ≤ n + 1
  hℓ : ∀ k, kp k = true → k < ℓ
  h0 : kp 0 = true
  hpat : pat = pk W n (fun k => cond (kp k) 1 0)
  hm : sm n (fun k => cond (kp k) 1 0) ≤ m
  mon_le : ∀ x ∈ D, ∀ k, |mon x k| ≤ 1
  mon_zero : ∀ x ∈ D, mon x 0 = 1
  mon_mul : ∀ x ∈ D, ∀ i j, kp i = true → kp j = true → kp (i + j) = true → mon x (i + j) = mon x i * mon x j

namespace GPat

variable {X : Type*} (P : GPat X)

/-- The context of the pattern. -/
def c : Ctx := mkCtxP P.S P.B P.W P.n P.m P.N P.pat

/-- `1` on the kept slots and `0` on the others. -/
def q (k : ℕ) : ℕ := cond (P.kp k) 1 0

@[simp] theorem c_S : P.c.S = P.S := rfl
@[simp] theorem c_B : P.c.B = P.B := rfl
@[simp] theorem c_W : P.c.W = P.W := rfl
@[simp] theorem c_m : P.c.m = P.m := rfl
theorem c_maskK : P.c.maskK = 2 ^ (P.W * P.n) - 1 := rfl
theorem c_modW : P.c.modW = 2 ^ P.W - 1 := rfl
theorem c_maskW : P.c.maskW = 2 ^ P.W - 1 := rfl
theorem c_maskWm : P.c.maskWm = (2 ^ P.W - 1) * P.pat := rfl
theorem c_biasP : P.c.biasP = 2 ^ (P.W - 1) * ones P.W P.n := rfl
theorem c_hb : P.c.hb = 2 ^ (P.W - 1) * P.pat := rfl
theorem c_rmask : P.c.rmask = (2 ^ P.W - 2 ^ P.S) * P.pat := rfl
theorem c_ceilAdd : P.c.ceilAdd = (2 ^ P.S - 1) * P.pat := rfl
theorem c_unb : P.c.unb = 2 ^ (P.W * P.n) - 2 ^ (P.W - 1 - P.S) * P.pat := rfl
theorem c_twoK : P.c.twoK = 2 ^ (P.W * P.n) := rfl
@[simp] theorem c_twoB : P.c.twoB = 2 ^ P.B := rfl
@[simp] theorem c_twoS : P.c.twoS = 2 ^ P.S := rfl

theorem W1 : 1 ≤ P.W := by have := P.BW; omega
theorem W0 : 0 < P.W := P.W1
theorem SleW : P.S ≤ P.W := by have := P.SW; omega
theorem ℓ_pos : 0 < P.ℓ := Nat.lt_of_le_of_lt (Nat.zero_le _) (P.hℓ 0 P.h0)
theorem ℓ_le_n : P.ℓ ≤ P.n := by have := P.hn; have := P.ℓ_pos; omega
theorem n_pos : 0 < P.n := Nat.lt_of_lt_of_le P.ℓ_pos P.ℓ_le_n

theorem kp_false_of_le {k : ℕ} (hk : P.ℓ ≤ k) : P.kp k = false := by
  by_contra h
  have := P.hℓ k (by simpa using h)
  omega

theorem q_cases (k : ℕ) : (P.q k = 1 ∧ P.kp k = true) ∨ (P.q k = 0 ∧ P.kp k = false) := by
  unfold q
  cases P.kp k <;> simp

theorem q_le (k : ℕ) : P.q k ≤ 1 := by
  rcases P.q_cases k with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- A multiple of the pattern is the vector with the multiple on the kept slots. -/
theorem mul_pat (d : ℕ) : d * P.pat = pk P.W P.n (fun k => d * P.q k) := by
  rw [P.hpat, pk_mul]
  rfl

theorem two_pow_W : (2 : ℕ) ^ P.W = 2 * 2 ^ (P.W - 1) := CAP.TaylorModel.two_pow_W P.W1

theorem pow2B_le : (2 : ℕ) ^ (2 * P.B) ≤ 2 ^ (P.W - 1) :=
  Nat.pow_le_pow_right (by norm_num) (by have := P.BW; omega)

theorem pow_lt : 2 ^ (2 * P.B) + 2 ^ P.B < 2 ^ P.W - 1 := by
  have h1 : 2 ^ (2 * P.B) ≤ 2 ^ (P.W - 2) := Nat.pow_le_pow_right (by norm_num) (by have := P.BW; omega)
  have h2 : 2 ^ P.B < 2 ^ (2 * P.B) := Nat.pow_lt_pow_right (by norm_num) (by have := P.B1; omega)
  have h3 : 2 ^ P.W = 4 * 2 ^ (P.W - 2) := by
    conv_lhs => rw [show P.W = (P.W - 2) + 2 by have := P.BW; omega]
    rw [pow_add]; ring
  omega

/-! ## The representation and the enclosure -/

/-- `T` encodes the signed coefficients `c k` (scale `2^-S`) with the bounds `α k`, which vanish off the
pattern. -/
structure PRep (T : TM) (c : ℕ → ℤ) (α : ℕ → ℕ) : Prop where
  hv : (T.v : ℤ) = hz P.W P.n c % 2 ^ (P.W * P.n)
  ha : T.a = pk P.W P.n α
  dom : ∀ k, |c k| ≤ (α k : ℤ)
  hs : T.s = sm P.n α
  sB : T.s < 2 ^ P.B
  sup : ∀ k, P.kp k = false → α k = 0

/-- The value of the polynomial with the coefficients `c` at a point. -/
noncomputable def ev (x : X) (c : ℕ → ℤ) : ℝ := ∑ k ∈ Finset.range P.n, (c k : ℝ) * P.mon x k

/-- The enclosure: `|f x - Σ c k 2^-S mon x k| ≤ e 2^-S` on `D`. -/
def Encl (T : TM) (f : X → ℝ) : Prop :=
  ∃ c α, P.PRep T c α ∧ ∀ x ∈ P.D, |f x - P.ev x c / 2 ^ P.S| ≤ (T.e : ℝ) / 2 ^ P.S

variable {P}

theorem PRep.c_zero {T : TM} {c : ℕ → ℤ} {α : ℕ → ℕ} (h : P.PRep T c α) {k : ℕ} (hk : P.kp k = false) :
    c k = 0 := by
  have h1 := h.dom k
  rw [h.sup k hk] at h1
  exact abs_nonpos_iff.mp (by simpa using h1)

theorem PRep.α_le {T : TM} {c : ℕ → ℤ} {α : ℕ → ℕ} (h : P.PRep T c α) {k : ℕ} (hk : k < P.n) : α k ≤ T.s := by
  rw [h.hs]
  exact le_sm α hk

theorem PRep.c_lt {T : TM} {c : ℕ → ℤ} {α : ℕ → ℕ} (h : P.PRep T c α) {k : ℕ} (hk : k < P.n) :
    |c k| < 2 ^ P.B := by
  have h1 := h.dom k
  have h2 : ((α k : ℕ) : ℤ) < 2 ^ P.B := by exact_mod_cast (h.α_le hk).trans_lt h.sB
  linarith

theorem PRep.v_lt {T : TM} {c : ℕ → ℤ} {α : ℕ → ℕ} (h : P.PRep T c α) : T.v < 2 ^ (P.W * P.n) := by
  have h1 := h.hv
  have h2 : hz P.W P.n c % 2 ^ (P.W * P.n) < 2 ^ (P.W * P.n) := Int.emod_lt_of_pos _ (by positivity)
  have : (T.v : ℤ) < ((2 ^ (P.W * P.n) : ℕ) : ℤ) := by rw [h1]; push_cast; exact h2
  exact_mod_cast this

variable (P)

theorem ev_neg (x : X) (c : ℕ → ℤ) : P.ev x (fun k => -c k) = -P.ev x c := by
  unfold ev
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun k _ => by push_cast; ring)

theorem ev_add (x : X) (c d : ℕ → ℤ) : P.ev x (fun k => c k + d k) = P.ev x c + P.ev x d := by
  unfold ev
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by push_cast; ring)

theorem ev_mul (x : X) (q : ℤ) (c : ℕ → ℤ) : P.ev x (fun k => q * c k) = q * P.ev x c := by
  unfold ev
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by push_cast; ring)

theorem ev_congr (x : X) {c d : ℕ → ℤ} (h : ∀ k, k < P.n → c k = d k) : P.ev x c = P.ev x d := by
  unfold ev
  exact Finset.sum_congr rfl (fun k hk => by rw [h k (Finset.mem_range.mp hk)])

theorem ev_single {x : X} (hx : x ∈ P.D) (z : ℤ) : P.ev x (fun k => if k = 0 then z else 0) = z := by
  unfold ev
  rw [Finset.sum_eq_single 0]
  · simp [P.mon_zero x hx]
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_range.mpr P.n_pos) h

/-- The value of coefficients that vanish from `ℓ` on, as the value of their list. -/
theorem ev_eq_evalAt (x : X) {c : ℕ → ℤ} (h0 : ∀ k, P.ℓ ≤ k → c k = 0) :
    P.ev x c = evalAt (P.mon x) 0 ((List.range P.ℓ).map c) := by
  rw [evalAt_range]
  unfold ev
  refine (Finset.sum_subset (Finset.range_subset_range.mpr P.ℓ_le_n) (fun k _ hk => ?_)).symm
  rw [h0 k (not_lt.mp (fun h => hk (Finset.mem_range.mpr h)))]
  simp

theorem abs_ev_le_sm {x : X} (hx : x ∈ P.D) {c : ℕ → ℤ} {α : ℕ → ℕ} (h : ∀ k, |c k| ≤ (α k : ℤ)) :
    |P.ev x c| ≤ ((sm P.n α : ℕ) : ℝ) := by
  unfold ev
  rw [sm_eq_sum, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  rw [abs_mul]
  have h1 : |(c k : ℝ)| ≤ (α k : ℝ) := by exact_mod_cast h k
  calc |(c k : ℝ)| * |P.mon x k| ≤ (α k : ℝ) * 1 :=
        mul_le_mul h1 (P.mon_le x hx k) (abs_nonneg _) (by positivity)
    _ = (α k : ℝ) := mul_one _

variable {P}

theorem PRep.abs_ev_le {T : TM} {c : ℕ → ℤ} {α : ℕ → ℕ} (h : P.PRep T c α) {x : X} (hx : x ∈ P.D) :
    |P.ev x c| ≤ (T.s : ℝ) := by
  rw [h.hs]
  exact P.abs_ev_le_sm hx h.dom

variable (P)

/-! ## The masks, slot by slot -/

theorem ediv_offset {S W : ℕ} (hSW : S + 1 ≤ W) (x : ℤ) :
    (x + 2 ^ (W - 1)) / 2 ^ S = x / 2 ^ S + 2 ^ (W - 1 - S) := by
  have hdvd : (2 : ℤ) ^ S ∣ 2 ^ (W - 1) := pow_dvd_pow 2 (by omega)
  rw [Int.add_ediv_of_dvd_right hdvd]
  congr 1
  rw [show W - 1 = S + (W - 1 - S) by omega, pow_add, Int.mul_ediv_cancel_left _ (by positivity)]
  congr 1
  omega

theorem biasP_eq : P.c.biasP = pk P.W P.n (fun _ => 2 ^ (P.W - 1)) := by
  rw [pk_const P.W0, P.c_biasP]

/-- **Floor rounding of signed coefficients on the kept slots**, through the biased digits. -/
theorem round_signed (z : ℕ → ℤ) (hb : ∀ k, k < P.n → |z k| < 2 ^ (P.W - 1)) (V : ℕ)
    (hV : (V : ℤ) % 2 ^ (P.W * P.n) = hz P.W P.n z % 2 ^ (P.W * P.n)) :
    ((((((V + P.c.biasP) &&& P.c.maskK) &&& P.c.rmask) >>> P.c.S) + P.c.unb) &&& P.c.maskK : ℕ) =
      (hz P.W P.n (fun k => if P.kp k = true then z k / 2 ^ P.S else 0) % 2 ^ (P.W * P.n) : ℤ) := by
  have hW1 := P.W1
  have hSW := P.SW
  have hH2 : (2 : ℤ) ^ P.W = 2 * 2 ^ (P.W - 1) := by
    conv_lhs => rw [show P.W = (P.W - 1) + 1 by omega]
    exact pow_succ' 2 (P.W - 1)
  have hcH : ((2 ^ (P.W - 1) : ℕ) : ℤ) = 2 ^ (P.W - 1) := by push_cast; rfl
  have hz2 : ∀ k, k < P.n → 0 ≤ z k + 2 ^ (P.W - 1) ∧ z k + 2 ^ (P.W - 1) < 2 ^ P.W := by
    intro k hk
    have := abs_lt.mp (hb k hk)
    constructor <;> [linarith; (rw [hH2]; linarith)]
  set d : ℕ → ℕ := fun k => (z k + 2 ^ (P.W - 1)).toNat with hd
  have hdlt : ∀ k, k < P.n → d k < 2 ^ P.W := by
    intro k hk
    have h1 := hz2 k hk
    have e := Int.toNat_of_nonneg h1.1
    have : ((d k : ℕ) : ℤ) < ((2 ^ P.W : ℕ) : ℤ) := by rw [hd, e]; push_cast; exact h1.2
    exact_mod_cast this
  -- the biased digits
  have h1 : (V + P.c.biasP) &&& P.c.maskK = pk P.W P.n d := by
    rw [P.biasP_eq, P.c_maskK, Nat.and_two_pow_sub_one_eq_mod]
    have := mod_biasedF hW1 (le_refl _) z (fun _ => 2 ^ (P.W - 1)) (fun k hk => by
      rw [hcH]; exact hz2 k hk) V hV
    rw [this]
    exact pk_congr (fun k _ => by rw [hd, hcH])
  -- mask and shift
  have hmask : ∀ k, k < P.n → (2 ^ P.W - 2 ^ P.S) * P.q k < 2 ^ P.W := by
    intro k _
    have := P.q_le k
    have h2 := Nat.two_pow_pos P.S
    have h3 := Nat.two_pow_pos P.W
    calc (2 ^ P.W - 2 ^ P.S) * P.q k ≤ (2 ^ P.W - 2 ^ P.S) * 1 := Nat.mul_le_mul_left _ this
      _ < 2 ^ P.W := by omega
  have h2 : (pk P.W P.n d &&& P.c.rmask) >>> P.c.S =
      pk P.W P.n (fun k => if P.kp k = true then d k / 2 ^ P.S else 0) := by
    rw [P.c_rmask, P.mul_pat, pk_land hdlt hmask, P.c_S]
    have e : pk P.W P.n (fun k => d k &&& (2 ^ P.W - 2 ^ P.S) * P.q k) =
        pk P.W P.n (fun k => 2 ^ P.S * (if P.kp k = true then d k / 2 ^ P.S else 0)) := by
      refine pk_congr (fun k hk => ?_)
      rcases P.q_cases k with ⟨hq, hkp⟩ | ⟨hq, hkp⟩
      · rw [hq, mul_one, if_pos hkp, land_round P.SleW (hdlt k hk)]
      · rw [hq, mul_zero, if_neg (by simp [hkp]), Nat.and_zero, mul_zero]
    rw [e, pk_shift]
  -- the digits as offsets of the rounded coefficients
  set c' : ℕ → ℤ := fun k => if P.kp k = true then z k / 2 ^ P.S else 0 with hc'
  have hnn : ∀ k, k < P.n → 0 ≤ c' k + ((2 ^ (P.W - 1 - P.S) * P.q k : ℕ) : ℤ) := by
    intro k hk
    rcases P.q_cases k with ⟨hq, hkp⟩ | ⟨hq, hkp⟩
    · rw [hc']
      simp only [hkp, if_true, hq, mul_one]
      have e := ediv_offset hSW (z k)
      have h0 : 0 ≤ (z k + 2 ^ (P.W - 1)) / 2 ^ P.S := Int.ediv_nonneg (hz2 k hk).1 (by positivity)
      rw [e] at h0
      push_cast
      exact h0
    · rw [hc']
      simp [hkp, hq]
  have h3 : pk P.W P.n (fun k => if P.kp k = true then d k / 2 ^ P.S else 0) =
      pk P.W P.n (fun k => (c' k + ((2 ^ (P.W - 1 - P.S) * P.q k : ℕ) : ℤ)).toNat) := by
    refine pk_congr (fun k hk => ?_)
    rcases P.q_cases k with ⟨hq, hkp⟩ | ⟨hq, hkp⟩
    · rw [hc']
      simp only [hkp, if_true, hq, mul_one]
      rw [hd]
      have := toNat_div_offset hSW (z k) (hz2 k hk).1
      rw [this]
      push_cast
      rfl
    · rw [hc']
      simp [hkp, hq]
  have hcast := cast_pk_offset (W := P.W) c' (fun k => 2 ^ (P.W - 1 - P.S) * P.q k) hnn
  have hle : 2 ^ (P.W - 1 - P.S) * P.pat ≤ 2 ^ (P.W * P.n) := by
    rw [P.mul_pat]
    refine (pk_lt P.W0 (fun k _ => ?_)).le
    have := P.q_le k
    calc 2 ^ (P.W - 1 - P.S) * P.q k ≤ 2 ^ (P.W - 1 - P.S) * 1 := Nat.mul_le_mul_left _ this
      _ < 2 ^ P.W := by rw [mul_one]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [h1, h2, h3, P.c_unb, P.c_maskK, toZ_mod_mask, Nat.cast_add, hcast, Nat.cast_sub hle, ← P.mul_pat]
  push_cast
  rw [show hz P.W P.n c' + 2 ^ (P.W - 1 - P.S) * (P.pat : ℤ) +
        (2 ^ (P.W * P.n) - 2 ^ (P.W - 1 - P.S) * (P.pat : ℤ)) = hz P.W P.n c' + 2 ^ (P.W * P.n) * 1 by ring,
    Int.add_mul_emod_self_left]

/-- The kept slots of a vector. -/
theorem land_maskWm (γ : ℕ → ℕ) (hγ : ∀ k, k < P.n → γ k < 2 ^ P.W) :
    pk P.W P.n γ &&& P.c.maskWm = pk P.W P.n (fun k => if P.kp k = true then γ k else 0) := by
  have hmask : ∀ k, k < P.n → (2 ^ P.W - 1) * P.q k < 2 ^ P.W := by
    intro k _
    have := P.q_le k
    have h3 := Nat.two_pow_pos P.W
    calc (2 ^ P.W - 1) * P.q k ≤ (2 ^ P.W - 1) * 1 := Nat.mul_le_mul_left _ this
      _ < 2 ^ P.W := by omega
  rw [P.c_maskWm, P.mul_pat, pk_land hγ hmask]
  refine pk_congr (fun k hk => ?_)
  rcases P.q_cases k with ⟨hq, hkp⟩ | ⟨hq, hkp⟩
  · rw [hq, mul_one, if_pos hkp, land_full (hγ k hk)]
  · rw [hq, mul_zero, if_neg (by simp [hkp]), Nat.and_zero]

/-- **Ceiling rounding of bounds on the kept slots.** -/
theorem round_abs_sup (γ : ℕ → ℕ) (hγ : ∀ k, k < P.n → γ k < 2 ^ (2 * P.B)) :
    ((pk P.W P.n γ + P.c.ceilAdd) &&& P.c.rmask) >>> P.c.S =
      pk P.W P.n (fun k => if P.kp k = true then (γ k + (2 ^ P.S - 1)) / 2 ^ P.S else 0) := by
  have hmask : ∀ k, k < P.n → (2 ^ P.W - 2 ^ P.S) * P.q k < 2 ^ P.W := by
    intro k _
    have := P.q_le k
    have h2 := Nat.two_pow_pos P.S
    have h3 := Nat.two_pow_pos P.W
    calc (2 ^ P.W - 2 ^ P.S) * P.q k ≤ (2 ^ P.W - 2 ^ P.S) * 1 := Nat.mul_le_mul_left _ this
      _ < 2 ^ P.W := by omega
  have hsum : 2 ^ (2 * P.B) + 2 ^ P.S ≤ 2 ^ P.W := by
    have e1 := P.pow2B_le
    have e2 : 2 ^ P.S ≤ 2 ^ (P.W - 1) := Nat.pow_le_pow_right (by norm_num) (by have := P.SW; omega)
    have e3 := P.two_pow_W
    omega
  have hdig : ∀ k, k < P.n → γ k + (2 ^ P.S - 1) * P.q k < 2 ^ P.W := by
    intro k hk
    have h1 := hγ k hk
    have h2 := P.q_le k
    have h3 : (2 ^ P.S - 1) * P.q k ≤ (2 ^ P.S - 1) * 1 := Nat.mul_le_mul_left _ h2
    have h4 := Nat.two_pow_pos P.S
    omega
  rw [P.c_ceilAdd, P.mul_pat, pk_add, P.c_rmask, P.mul_pat, pk_land hdig hmask, P.c_S]
  have e : pk P.W P.n (fun k => (γ k + (2 ^ P.S - 1) * P.q k) &&& (2 ^ P.W - 2 ^ P.S) * P.q k) =
      pk P.W P.n (fun k => 2 ^ P.S * (if P.kp k = true then (γ k + (2 ^ P.S - 1)) / 2 ^ P.S else 0)) := by
    refine pk_congr (fun k hk => ?_)
    rcases P.q_cases k with ⟨hq, hkp⟩ | ⟨hq, hkp⟩
    · rw [hq, mul_one, mul_one, if_pos hkp]
      exact land_round P.SleW (by have := hdig k hk; rw [hq, mul_one] at this; exact this)
    · rw [hq, mul_zero, mul_zero, if_neg (by simp [hkp]), Nat.and_zero, mul_zero]
  rw [e, pk_shift]

/-- `|⌊z / 2^S⌋| ≤ ⌈γ / 2^S⌉` on the kept slots. -/
theorem dom_round {z : ℕ → ℤ} {γ : ℕ → ℕ} (h : ∀ k, |z k| ≤ (γ k : ℤ)) (k : ℕ) :
    |(if P.kp k = true then z k / 2 ^ P.S else 0 : ℤ)| ≤
      ((if P.kp k = true then (γ k + (2 ^ P.S - 1)) / 2 ^ P.S else 0 : ℕ) : ℤ) := by
  by_cases hkp : P.kp k = true
  · rw [if_pos hkp, if_pos hkp]
    have := abs_ediv_le_ceil (z k) (2 ^ P.S) (Nat.two_pow_pos P.S) (γ k) (h k)
    push_cast at this ⊢
    exact this
  · rw [if_neg hkp, if_neg hkp]
    simp

/-- **The real rounding error**: at most one unit of `2^S` for each kept slot. -/
theorem ev_round {x : X} (hx : x ∈ P.D) (z : ℕ → ℤ) (hz0 : ∀ k, P.kp k = false → z k = 0) :
    |P.ev x z - 2 ^ P.S * P.ev x (fun k => if P.kp k = true then z k / 2 ^ P.S else 0)| ≤
      (P.m : ℝ) * 2 ^ P.S := by
  unfold ev
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hm : ((sm P.n P.q : ℕ) : ℝ) ≤ P.m := by exact_mod_cast P.hm
  have hpt : ∀ k ∈ Finset.range P.n,
      |(z k : ℝ) * P.mon x k -
          2 ^ P.S * (((if P.kp k = true then z k / 2 ^ P.S else 0 : ℤ) : ℝ) * P.mon x k)| ≤
        ((P.q k : ℕ) : ℝ) * 2 ^ P.S := by
    intro k _
    rcases P.q_cases k with ⟨hq, hkp⟩ | ⟨hq, hkp⟩
    · rw [hq, if_pos hkp]
      have hr : ((z k : ℝ) - 2 ^ P.S * ((z k / 2 ^ P.S : ℤ) : ℝ)) = ((z k % 2 ^ P.S : ℤ) : ℝ) := by
        have := Int.mul_ediv_add_emod (z k) (2 ^ P.S)
        have hc : ((2 ^ P.S * (z k / 2 ^ P.S) + z k % 2 ^ P.S : ℤ) : ℝ) = (z k : ℝ) := by rw [this]
        push_cast at hc
        linarith
      have h0 : (0 : ℝ) ≤ ((z k % 2 ^ P.S : ℤ) : ℝ) := by
        exact_mod_cast Int.emod_nonneg (z k) (by positivity)
      have h1 : ((z k % 2 ^ P.S : ℤ) : ℝ) ≤ 2 ^ P.S := by
        have := (Int.emod_lt_of_pos (z k) (show (0 : ℤ) < 2 ^ P.S by positivity)).le
        exact_mod_cast this
      rw [show (z k : ℝ) * P.mon x k - 2 ^ P.S * (((z k / 2 ^ P.S : ℤ) : ℝ) * P.mon x k) =
        ((z k : ℝ) - 2 ^ P.S * ((z k / 2 ^ P.S : ℤ) : ℝ)) * P.mon x k by ring, hr, abs_mul, abs_of_nonneg h0]
      calc ((z k % 2 ^ P.S : ℤ) : ℝ) * |P.mon x k| ≤ 2 ^ P.S * 1 :=
            mul_le_mul h1 (P.mon_le x hx k) (abs_nonneg _) (by positivity)
        _ = ((1 : ℕ) : ℝ) * 2 ^ P.S := by push_cast; ring
    · rw [hq, if_neg (by simp [hkp]), hz0 k hkp]
      simp
  calc ∑ k ∈ Finset.range P.n, |(z k : ℝ) * P.mon x k -
          2 ^ P.S * (((if P.kp k = true then z k / 2 ^ P.S else 0 : ℤ) : ℝ) * P.mon x k)|
      ≤ ∑ k ∈ Finset.range P.n, ((P.q k : ℕ) : ℝ) * 2 ^ P.S := Finset.sum_le_sum hpt
    _ = ((sm P.n P.q : ℕ) : ℝ) * 2 ^ P.S := by rw [sm_eq_sum, Nat.cast_sum, Finset.sum_mul]
    _ ≤ (P.m : ℝ) * 2 ^ P.S := mul_le_mul_of_nonneg_right hm (by positivity)

end GPat

end CAP.TaylorModel
