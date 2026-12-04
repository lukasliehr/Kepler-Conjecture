import Kepler.Complete.WalkSpec

/-!
# Completeness of the generation: the tables of candidates are complete

`cands L n` (`Kepler/Tame/Data.lean`, written by `certgen/tamegen.py`) lists the candidates of `n` vertices for a
nonfinal face of length `L`. It is the lexicographic enumeration `gen L (n - 2) 0` of the well formed lists of
items (`cands_eq_gen`, an evaluation in the kernel for the `13 · 4` sizes), and every well formed list of items is
enumerated (`mem_gen`). So `mem_cands`: the number of every well formed list of items is a candidate.
-/

namespace Kepler.Complete

open Kepler.Tame

/-- The well formed lists of `m` items with old vertices above `o`, as numbers, in lexicographic order. -/
def gen (L : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | m + 1, o => (gen L m o).map (fun d => 16 * d) ++
      (List.range' (o + 1) (L - 2 - o)).flatMap (fun o' => (gen L m o').map (fun d => o' + 16 * d))

theorem mem_gen (L : ℕ) : ∀ (its : List ℕ) (o : ℕ), ItemsOK L o its → encode its ∈ gen L its.length o := by
  intro its
  induction its with
  | nil => intro o _; simp [encode, gen]
  | cons it rest ih =>
    intro o h
    unfold ItemsOK at h
    simp only [List.length_cons, gen, encode, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_range']
    by_cases h0 : it = 0
    · rw [if_pos h0] at h
      left
      exact ⟨encode rest, ih o h, by rw [h0]; ring⟩
    · rw [if_neg h0] at h
      obtain ⟨h1, h2, h3⟩ := h
      right
      exact ⟨it, ⟨it - (o + 1), by omega, by omega⟩, encode rest, ih it h3, rfl⟩

set_option maxRecDepth 100000 in
/-- **The tables are the lexicographic enumerations** (an evaluation). -/
theorem cands_eq_gen (L n : ℕ) (hL1 : 3 ≤ L) (hL2 : L ≤ 15) (hn1 : 3 ≤ n) (hn2 : n ≤ 6) :
    cands L n = gen L (n - 2) 0 := by
  interval_cases L <;> interval_cases n <;> decide +kernel

/-- **The number of every well formed list of items is a candidate.** -/
theorem mem_cands {L n : ℕ} (hL1 : 3 ≤ L) (hL2 : L ≤ 15) (hn1 : 3 ≤ n) (hn2 : n ≤ 6) {its : List ℕ}
    (hlen : its.length = n - 2) (hok : ItemsOK L 0 its) : encode its ∈ cands L n := by
  rw [cands_eq_gen L n hL1 hL2 hn1 hn2, ← hlen]
  exact mem_gen L its 0 hok

end Kepler.Complete
