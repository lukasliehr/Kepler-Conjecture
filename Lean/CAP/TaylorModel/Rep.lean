module

public import CAP.TaylorModel.Digits

/-!
# The fields of a context, and Horner's rule with trailing zeros

`mk_S`, `mk_B`, `mk_W`, …: the fields of `mkCtx N S B W` (simp lemmas); `horner_append_zeros`.
-/

@[expose] public section

namespace CAP.TaylorModel
open Nat

section Fields
variable (N S B W : ℕ)
@[simp] theorem mk_S : (mkCtx N S B W).S = S := rfl
@[simp] theorem mk_B : (mkCtx N S B W).B = B := rfl
@[simp] theorem mk_W : (mkCtx N S B W).W = W := rfl
@[simp] theorem mk_m : (mkCtx N S B W).m = N + 1 := rfl
@[simp] theorem mk_maskK : (mkCtx N S B W).maskK = 2 ^ (W * (2 * N + 1)) - 1 := rfl
@[simp] theorem mk_modW : (mkCtx N S B W).modW = 2 ^ W - 1 := rfl
@[simp] theorem mk_maskWm : (mkCtx N S B W).maskWm = 2 ^ (W * (N + 1)) - 1 := rfl
@[simp] theorem mk_biasP : (mkCtx N S B W).biasP = 2 ^ (W - 1) * ones W (2 * N + 1) := rfl
@[simp] theorem mk_hb : (mkCtx N S B W).hb = 2 ^ (W - 1) * ones W (N + 1) := rfl
@[simp] theorem mk_rmask : (mkCtx N S B W).rmask = (2 ^ W - 2 ^ S) * ones W (N + 1) := rfl
@[simp] theorem mk_ceilAdd : (mkCtx N S B W).ceilAdd = (2 ^ S - 1) * ones W (N + 1) := rfl
@[simp] theorem mk_unb :
    (mkCtx N S B W).unb = 2 ^ (W * (2 * N + 1)) - 2 ^ (W - 1 - S) * ones W (N + 1) := rfl
@[simp] theorem mk_twoK : (mkCtx N S B W).twoK = 2 ^ (W * (2 * N + 1)) := rfl
@[simp] theorem mk_twoB : (mkCtx N S B W).twoB = 2 ^ B := rfl
@[simp] theorem mk_twoS : (mkCtx N S B W).twoS = 2 ^ S := rfl
end Fields

/-! ## Small list facts -/

theorem horner_append_zeros {R : Type*} [CommSemiring R] (t : R) :
    ∀ (L : List R) (n : ℕ), horner t (L ++ List.replicate n 0) = horner t L
  | [], n => by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.nil_append, horner_nil] at ih
      simp only [List.nil_append, List.replicate_succ, horner_cons, ih, mul_zero, add_zero, horner_nil]
  | c :: L, n => by simp [horner_append_zeros t L n]

end CAP.TaylorModel
