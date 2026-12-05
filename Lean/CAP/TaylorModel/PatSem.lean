module

public import CAP.TaylorModel.PatDigits
public import CAP.TaylorModel.Sem

/-!
# Packed vectors as functions of the slot: one slot, and appended vectors

`pk_zero`, `pk_at`, `sm_at`: the vector with one nonzero slot; `pk_append`: appended vectors; `hz_natCast`: the
signed value of a vector of natural numbers.
-/

@[expose] public section

namespace CAP.TaylorModel
open Nat

/-! ## More on packed vectors -/

theorem pk_append (W n m : ℕ) (f : ℕ → ℕ) :
    pk W (n + m) f = pk W n f + 2 ^ (W * n) * pk W m (fun i => f (n + i)) := by
  unfold pk
  rw [List.range_add, List.map_append, Nat.ofDigits_append, List.length_map, List.length_range, List.map_map,
    pow_mul]
  rfl

theorem pk_zero (W n : ℕ) : pk W n (fun _ => 0) = 0 := by
  rw [pk_ext (ℓ := 0) (Nat.zero_le _) (fun _ _ => rfl)]
  simp [pk]

/-- The vector with one entry, in the slot `sl`. -/
theorem pk_at {W n sl : ℕ} (hsl : sl < n) (d : ℕ) :
    pk W n (fun k => if k = sl then d else 0) = d * 2 ^ (W * sl) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = sl + (m + 1) := ⟨n - sl - 1, by omega⟩
  rw [pk_append]
  have e1 : pk W sl (fun k => if k = sl then d else 0) = 0 := by
    rw [pk_congr (g := fun _ => 0) (fun k hk => if_neg (by omega))]
    exact pk_zero W sl
  have e2 : pk W (m + 1) (fun i => if sl + i = sl then d else 0) = d := by
    rw [pk_congr (g := fun i => if i = 0 then d else 0) (fun i _ => by simp)]
    exact pk_single W m d
  rw [e1, e2]
  ring

theorem sm_at {n sl : ℕ} (hsl : sl < n) (d : ℕ) : sm n (fun k => if k = sl then d else 0) = d := by
  rw [sm_eq_sum, Finset.sum_eq_single sl]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_range.mpr hsl) h

theorem hz_natCast (W n : ℕ) (α : ℕ → ℕ) : hz W n (fun k => (α k : ℤ)) = ((pk W n α : ℕ) : ℤ) := by
  unfold hz pk
  generalize List.range n = L
  induction L with
  | nil => simp
  | cons k L ih =>
    simp only [List.map_cons, horner_cons, Nat.ofDigits_cons, ih]
    push_cast
    ring

end CAP.TaylorModel
