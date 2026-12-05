module

public import CAP.TaylorModel.SoundMore
public import CAP.TaylorModel.Pattern
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Packed vectors as functions of the slot

For the contexts of a pattern (`mkCtxP`) a vector is a function of the slot `k < n`: `pk W n f` is the packed
number with the digits `f k`, `hz W n c` the value of signed coefficients at `2^W`, and `sm n f` the sum. An
operation with a mask is then an identity for each slot, and a pattern is the function `q k ∈ {0, 1}`.

* lists and functions: `map_range_split`, `map_range_getD`;
* `pk_add`, `pk_sub`, `pk_mul`, `pk_land`, `pk_shift`, `pk_lt`, `pk_mod_pred`, `pk_ext`, `pk_single`;
* `hz_add`, `hz_neg`, `hz_mul`, `hz_ext`, `hz_single`; `sm_add`, `sm_le`, `sm_ext`, `sm_single`, `sm_eq_sum`;
* `cast_pk_offset`, `mod_biasedF`: the digits of a residue plus a bias;
* `evalAt`, the value of a list of coefficients at monomials `u (p + i)`, with `evalAt_convL` for products.
-/

@[expose] public section

namespace CAP.TaylorModel
open Nat

/-! ## Lists that are images of a list of slots -/

theorem horner_map_add {R : Type*} [CommSemiring R] (t : R) (f g : ℕ → R) : ∀ L : List ℕ,
    horner t (L.map (fun k => f k + g k)) = horner t (L.map f) + horner t (L.map g)
  | [] => by simp
  | k :: L => by simp only [List.map_cons, horner_cons, horner_map_add t f g L]; ring

theorem horner_map_mul {R : Type*} [CommSemiring R] (t q : R) (f : ℕ → R) : ∀ L : List ℕ,
    horner t (L.map (fun k => q * f k)) = q * horner t (L.map f)
  | [] => by simp
  | k :: L => by simp only [List.map_cons, horner_cons, horner_map_mul t q f L]; ring

theorem horner_map_neg {R : Type*} [CommRing R] (t : R) (f : ℕ → R) : ∀ L : List ℕ,
    horner t (L.map (fun k => -f k)) = -horner t (L.map f)
  | [] => by simp
  | k :: L => by simp only [List.map_cons, horner_cons, horner_map_neg t f L]; ring

theorem sum_map_add' (f g : ℕ → ℕ) : ∀ L : List ℕ,
    (L.map (fun k => f k + g k)).sum = (L.map f).sum + (L.map g).sum
  | [] => by simp
  | k :: L => by simp only [List.map_cons, List.sum_cons, sum_map_add' f g L]; ring

theorem sum_map_mul' (q : ℕ) (f : ℕ → ℕ) : ∀ L : List ℕ, (L.map (fun k => q * f k)).sum = q * (L.map f).sum
  | [] => by simp
  | k :: L => by simp only [List.map_cons, List.sum_cons, sum_map_mul' q f L]; ring

theorem sum_map_le' (f g : ℕ → ℕ) : ∀ L : List ℕ, (∀ k ∈ L, f k ≤ g k) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => by simp
  | k :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h k (by simp)) (sum_map_le' f g L (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem ofDigits_land_map2 {W : ℕ} (f g : ℕ → ℕ) : ∀ L : List ℕ, (∀ x ∈ L, f x < 2 ^ W) →
    (∀ x ∈ L, g x < 2 ^ W) →
    Nat.ofDigits (2 ^ W) (L.map f) &&& Nat.ofDigits (2 ^ W) (L.map g) =
      Nat.ofDigits (2 ^ W) (L.map (fun x => f x &&& g x))
  | [], _, _ => by simp
  | d :: L, hf, hg => by
    have ih := ofDigits_land_map2 f g L (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, Nat.ofDigits_cons]
    rw [add_comm (f d), add_comm (g d), land_two_pow_mul_add (hf d (by simp)) (hg d (by simp)), ih, add_comm]

theorem cast_ofDigits_offsetF {W : ℕ} (c : ℕ → ℤ) (h : ℕ → ℕ) : ∀ L : List ℕ, (∀ k ∈ L, 0 ≤ c k + h k) →
    ((Nat.ofDigits (2 ^ W) (L.map (fun k => (c k + h k).toNat)) : ℕ) : ℤ) =
      horner (2 ^ W : ℤ) (L.map c) + ((Nat.ofDigits (2 ^ W) (L.map h) : ℕ) : ℤ)
  | [], _ => by simp
  | k :: L, hL => by
    have ih := cast_ofDigits_offsetF (W := W) c h L (fun j hj => hL j (List.mem_cons_of_mem _ hj))
    have hk : 0 ≤ c k + h k := hL k (by simp)
    simp only [List.map_cons, Nat.ofDigits_cons, horner_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [ih, Int.toNat_of_nonneg hk]
    ring

/-- The images of the slots below `n` under a function that is constant from `ℓ` on. -/
theorem map_range_split {α : Type*} (f : ℕ → α) (z0 : α) {ℓ n : ℕ} (hle : ℓ ≤ n) (h : ∀ k, ℓ ≤ k → f k = z0) :
    (List.range n).map f = (List.range ℓ).map f ++ List.replicate (n - ℓ) z0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [List.range_add, List.map_append, List.map_map, Nat.add_sub_cancel_left]
  congr 1
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun b hb => ?_⟩
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
  exact h _ (Nat.le_add_right _ _)

theorem map_range_length_getD {α : Type*} (d : α) : ∀ L : List α,
    (List.range L.length).map (fun k => L.getD k d) = L
  | [] => rfl
  | x :: L => by
    have ih := map_range_length_getD d L
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
    rw [ih]

/-- A list as the images of the slots, with the default beyond its end. -/
theorem map_range_getD {α : Type*} (d : α) (L : List α) {n : ℕ} (h : L.length ≤ n) :
    (List.range n).map (fun k => L.getD k d) = L ++ List.replicate (n - L.length) d := by
  rw [map_range_split (fun k => L.getD k d) d h (fun k hk => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]; rfl),
    map_range_length_getD]

theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) (n k : ℕ) :
    ((List.range n).map f).getD k d = if k < n then f k else d := by
  by_cases hk : k < n
  · rw [if_pos hk, List.getD_eq_getElem?_getD]
    simp [hk]
  · rw [if_neg hk, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hk)]
    rfl

/-! ## Packed vectors -/

/-- The packed vector with the digit `f k` in the slot `k < n`. -/
def pk (W n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.ofDigits (2 ^ W) ((List.range n).map f)

/-- The value of the signed coefficients `c k`, `k < n`, at `2^W`. -/
def hz (W n : ℕ) (c : ℕ → ℤ) : ℤ := horner (2 ^ W : ℤ) ((List.range n).map c)

/-- The sum of `f k` over the slots `k < n`. -/
def sm (n : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range n).map f).sum

theorem pk_congr {W n : ℕ} {f g : ℕ → ℕ} (h : ∀ k, k < n → f k = g k) : pk W n f = pk W n g := by
  unfold pk
  rw [List.map_congr_left (fun k hk => h k (List.mem_range.mp hk))]

theorem pk_add (W n : ℕ) (f g : ℕ → ℕ) : pk W n f + pk W n g = pk W n (fun k => f k + g k) :=
  ofDigits_map_add _ f g _

theorem pk_sub (W n : ℕ) (f g : ℕ → ℕ) (h : ∀ k, k < n → g k ≤ f k) :
    pk W n f - pk W n g = pk W n (fun k => f k - g k) :=
  ofDigits_map_sub _ f g _ (fun k hk => h k (List.mem_range.mp hk))

theorem pk_mul (W n d : ℕ) (f : ℕ → ℕ) : d * pk W n f = pk W n (fun k => d * f k) :=
  (ofDigits_map_mul _ d f _).symm

theorem pk_land {W n : ℕ} {f g : ℕ → ℕ} (hf : ∀ k, k < n → f k < 2 ^ W) (hg : ∀ k, k < n → g k < 2 ^ W) :
    pk W n f &&& pk W n g = pk W n (fun k => f k &&& g k) :=
  ofDigits_land_map2 f g _ (fun k hk => hf k (List.mem_range.mp hk)) (fun k hk => hg k (List.mem_range.mp hk))

theorem pk_shift (W n S : ℕ) (f : ℕ → ℕ) : pk W n (fun k => 2 ^ S * f k) >>> S = pk W n f := by
  rw [← pk_mul, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos S)]

theorem pk_lt {W n : ℕ} (hW : 0 < W) {f : ℕ → ℕ} (hf : ∀ k, k < n → f k < 2 ^ W) : pk W n f < 2 ^ (W * n) := by
  have h := ofDigits_lt_pow hW ((List.range n).map f) (fun d hd => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
    exact hf k (List.mem_range.mp hk))
  rwa [List.length_map, List.length_range] at h

theorem pk_mod_pred {W n : ℕ} (hW : 2 ≤ W) {f : ℕ → ℕ} (h : sm n f < 2 ^ W - 1) :
    pk W n f % (2 ^ W - 1) = sm n f :=
  ofDigits_mod_pred hW _ h

theorem pk_ext {W ℓ n : ℕ} {f : ℕ → ℕ} (hle : ℓ ≤ n) (h : ∀ k, ℓ ≤ k → f k = 0) : pk W n f = pk W ℓ f := by
  unfold pk
  rw [map_range_split f 0 hle h, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, mul_zero, add_zero]

theorem hz_ext {W ℓ n : ℕ} {f : ℕ → ℤ} (hle : ℓ ≤ n) (h : ∀ k, ℓ ≤ k → f k = 0) : hz W n f = hz W ℓ f := by
  unfold hz
  rw [map_range_split f 0 hle h, horner_append_zeros]

theorem sm_ext {ℓ n : ℕ} {f : ℕ → ℕ} (hle : ℓ ≤ n) (h : ∀ k, ℓ ≤ k → f k = 0) : sm n f = sm ℓ f := by
  unfold sm
  rw [map_range_split f 0 hle h, List.sum_append]
  simp

theorem pk_getD {W n : ℕ} (L : List ℕ) (h : L.length ≤ n) : pk W n (fun k => L.getD k 0) = Nat.ofDigits (2 ^ W) L := by
  unfold pk
  rw [map_range_getD 0 L h, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, mul_zero, add_zero]

theorem hz_getD {W n : ℕ} (L : List ℤ) (h : L.length ≤ n) : hz W n (fun k => L.getD k 0) = horner (2 ^ W : ℤ) L := by
  unfold hz
  rw [map_range_getD 0 L h, horner_append_zeros]

theorem sm_getD {n : ℕ} (L : List ℕ) (h : L.length ≤ n) : sm n (fun k => L.getD k 0) = L.sum := by
  unfold sm
  rw [map_range_getD 0 L h, List.sum_append]
  simp

theorem hz_add (W n : ℕ) (f g : ℕ → ℤ) : hz W n (fun k => f k + g k) = hz W n f + hz W n g :=
  horner_map_add _ f g _

theorem hz_neg (W n : ℕ) (f : ℕ → ℤ) : hz W n (fun k => -f k) = -hz W n f :=
  horner_map_neg _ f _

theorem hz_mul (W n : ℕ) (q : ℤ) (f : ℕ → ℤ) : hz W n (fun k => q * f k) = q * hz W n f :=
  horner_map_mul _ q f _

theorem sm_add (n : ℕ) (f g : ℕ → ℕ) : sm n (fun k => f k + g k) = sm n f + sm n g :=
  sum_map_add' f g _

theorem sm_mul (n q : ℕ) (f : ℕ → ℕ) : sm n (fun k => q * f k) = q * sm n f :=
  sum_map_mul' q f _

theorem sm_le {n : ℕ} {f g : ℕ → ℕ} (h : ∀ k, k < n → f k ≤ g k) : sm n f ≤ sm n g :=
  sum_map_le' f g _ (fun k hk => h k (List.mem_range.mp hk))

theorem sm_eq_sum (f : ℕ → ℕ) : ∀ n : ℕ, sm n f = ∑ k ∈ Finset.range n, f k
  | 0 => rfl
  | n + 1 => by
    have ih := sm_eq_sum f n
    unfold sm at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem le_sm {n : ℕ} (f : ℕ → ℕ) {k : ℕ} (hk : k < n) : f k ≤ sm n f := by
  rw [sm_eq_sum]
  exact Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)

/-- The vector with one entry, in the slot `0`. -/
theorem pk_single (W n d : ℕ) : pk W (n + 1) (fun k => if k = 0 then d else 0) = d := by
  rw [pk_ext (ℓ := 1) (by omega) (fun k hk => if_neg (by omega))]
  simp [pk]

theorem hz_single (W n : ℕ) (z : ℤ) : hz W (n + 1) (fun k => if k = 0 then z else 0) = z := by
  rw [hz_ext (ℓ := 1) (by omega) (fun k hk => if_neg (by omega))]
  simp [hz]

theorem sm_single (n d : ℕ) : sm (n + 1) (fun k => if k = 0 then d else 0) = d := by
  rw [sm_ext (ℓ := 1) (by omega) (fun k hk => if_neg (by omega))]
  simp [sm]

/-- The cast of a vector whose digits are signed coefficients plus a bias. -/
theorem cast_pk_offset {W n : ℕ} (c : ℕ → ℤ) (h : ℕ → ℕ) (hn : ∀ k, k < n → 0 ≤ c k + h k) :
    ((pk W n (fun k => (c k + h k).toNat) : ℕ) : ℤ) = hz W n c + ((pk W n h : ℕ) : ℤ) :=
  cast_ofDigits_offsetF c h _ (fun k hk => hn k (List.mem_range.mp hk))

/-- A residue `V` of `Σ cₖ Xᵏ` plus a bias with the digits `hₖ`, reduced modulo `2^K ≥ X^n`: its digits are
`cₖ + hₖ`, if these lie in `[0, X)`. -/
theorem mod_biasedF {W K n : ℕ} (hW : 1 ≤ W) (hK : W * n ≤ K) (c : ℕ → ℤ) (h : ℕ → ℕ)
    (hb : ∀ k, k < n → 0 ≤ c k + h k ∧ c k + h k < 2 ^ W) (V : ℕ)
    (hV : (V : ℤ) % 2 ^ K = hz W n c % 2 ^ K) :
    (V + pk W n h) % 2 ^ K = pk W n (fun k => (c k + h k).toNat) := by
  have hlt : pk W n (fun k => (c k + h k).toNat) < 2 ^ K := by
    refine (pk_lt (by omega) (fun k hk => ?_)).trans_le (Nat.pow_le_pow_right (by norm_num) hK)
    have h1 := hb k hk
    have e := Int.toNat_of_nonneg h1.1
    have : (((c k + h k).toNat : ℕ) : ℤ) < ((2 ^ W : ℕ) : ℤ) := by rw [e]; push_cast; exact h1.2
    exact_mod_cast this
  have hcast := cast_pk_offset (W := W) c h (fun k hk => (hb k hk).1)
  apply Int.ofNat_inj.mp
  have hV' : ((V + pk W n h : ℕ) : ℤ) % 2 ^ K = (hz W n c + ((pk W n h : ℕ) : ℤ)) % 2 ^ K := by
    push_cast
    rw [Int.add_emod, hV, ← Int.add_emod]
  have hlt' : ((pk W n (fun k => (c k + h k).toNat) : ℕ) : ℤ) < 2 ^ K := by exact_mod_cast hlt
  calc (((V + pk W n h) % 2 ^ K : ℕ) : ℤ)
      = ((V + pk W n h : ℕ) : ℤ) % 2 ^ K := by push_cast; rfl
    _ = (hz W n c + ((pk W n h : ℕ) : ℤ)) % 2 ^ K := hV'
    _ = ((pk W n (fun k => (c k + h k).toNat) : ℕ) : ℤ) % 2 ^ K := by rw [hcast]
    _ = _ := Int.emod_eq_of_lt (by positivity) hlt'

/-- The constant vector. -/
theorem pk_const {W : ℕ} (hW : 0 < W) (n d : ℕ) : pk W n (fun _ => d) = d * ones W n := by
  unfold pk
  rw [List.map_const', List.length_range, ofDigits_replicate hW]

/-! ## The value of a list of coefficients at a sequence of monomials -/

/-- `Σ_i L_i u (p + i)` -/
noncomputable def evalAt (u : ℕ → ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | p, c :: L => (c : ℝ) * u p + evalAt u (p + 1) L

@[simp] theorem evalAt_nil (u : ℕ → ℝ) (p : ℕ) : evalAt u p [] = 0 := rfl

@[simp] theorem evalAt_cons (u : ℕ → ℝ) (p : ℕ) (c : ℤ) (L : List ℤ) :
    evalAt u p (c :: L) = (c : ℝ) * u p + evalAt u (p + 1) L := rfl

theorem evalAt_addL (u : ℕ → ℝ) : ∀ (a b : List ℤ) (p : ℕ), evalAt u p (addL a b) = evalAt u p a + evalAt u p b
  | [], b, p => by simp [addL]
  | x :: xs, [], p => by simp [addL]
  | x :: xs, y :: ys, p => by
    simp only [addL, evalAt_cons, evalAt_addL u xs ys (p + 1)]
    push_cast
    ring

theorem evalAt_scaleL (u : ℕ → ℝ) (q : ℤ) : ∀ (a : List ℤ) (p : ℕ), evalAt u p (scaleL q a) = q * evalAt u p a
  | [], p => by simp [scaleL]
  | y :: ys, p => by
    simp only [scaleL, evalAt_cons, evalAt_scaleL u q ys (p + 1)]
    push_cast
    ring

theorem evalAt_append (u : ℕ → ℝ) : ∀ (a b : List ℤ) (p : ℕ),
    evalAt u p (a ++ b) = evalAt u p a + evalAt u (p + a.length) b
  | [], b, p => by simp
  | x :: xs, b, p => by
    simp only [List.cons_append, evalAt_cons, evalAt_append u xs b (p + 1), List.length_cons]
    rw [show p + 1 + xs.length = p + (xs.length + 1) by omega]
    ring

theorem evalAt_replicate_zero (u : ℕ → ℝ) : ∀ (n p : ℕ), evalAt u p (List.replicate n 0) = 0
  | 0, p => rfl
  | n + 1, p => by simp [List.replicate_succ, evalAt_replicate_zero u n (p + 1)]

/-- The value of the coefficients `f k`, `k < n`, as a sum. -/
theorem evalAt_range (u : ℕ → ℝ) (f : ℕ → ℤ) : ∀ n : ℕ,
    evalAt u 0 ((List.range n).map f) = ∑ k ∈ Finset.range n, (f k : ℝ) * u k
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, evalAt_append, evalAt_range u f n, Finset.sum_range_succ]
    simp

/-- The value of a list as a sum over the slots below `n`. -/
theorem evalAt_eq_sum (u : ℕ → ℝ) (L : List ℤ) {n : ℕ} (h : L.length ≤ n) :
    evalAt u 0 L = ∑ k ∈ Finset.range n, ((L.getD k 0 : ℤ) : ℝ) * u k := by
  rw [← evalAt_range, map_range_getD 0 L h, evalAt_append, evalAt_replicate_zero, add_zero]

/-- The bilinear form of a product: `Σ_i a_i Σ_j b_j u (p + i + j)`. -/
noncomputable def bil (u : ℕ → ℝ) : ℕ → List ℤ → List ℤ → ℝ
  | _, [], _ => 0
  | p, x :: xs, b => (x : ℝ) * evalAt u p b + bil u (p + 1) xs b

theorem evalAt_convL (u : ℕ → ℝ) : ∀ (a b : List ℤ) (p : ℕ), evalAt u p (convL a b) = bil u p a b
  | [], b, p => rfl
  | x :: xs, b, p => by
    show evalAt u p (addL (scaleL x b) (0 :: convL xs b)) = (x : ℝ) * evalAt u p b + bil u (p + 1) xs b
    rw [evalAt_addL, evalAt_scaleL, evalAt_cons, evalAt_convL u xs b (p + 1)]
    simp

end CAP.TaylorModel
