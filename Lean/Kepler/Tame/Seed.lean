import Kepler.Tame.Sound

/-!
# (C2) Tame plane graphs: the seeds, and the number of a graph of the list

* `seed_WF`: the seeds of the four series are well formed (an evaluation).
* `iso_lt`: an isomorphism of a graph with vertices onto "the graph `k` of the list" has `k` below the number
  of the graphs of the list.
-/

namespace Kepler.Tame

open Kepler.LP (frc sel band bor nb nth len BT frc_eq sel_true sel_false)

noncomputable instance (f : Face) : Decidable f.WF := by
  unfold Face.WF
  infer_instance

set_option maxRecDepth 100000 in
/-- The seeds are well formed. -/
theorem seed_WF (M : ℕ) (h1 : 3 ≤ M) (h2 : M ≤ 6) : (seed M).WF M := by
  interval_cases M
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem arch_ge (k : ℕ) (h : ¬ k < 19482) : arch k = 0 := by
  have e : arch k = sel (Nat.blt k 19482) ((archTab.get (Nat.shiftRight k 7)).get k) 0 := rfl
  rw [e, blt_false h, sel_false]

/-- The graph of the list in an isomorphism test of a graph with vertices is one of the 19,482 graphs. -/
theorem iso_lt {s : PG} {k ph : ℕ} (h : isoOK s k ph = true) (hnv : 0 < s.nv) : k < archN := by
  by_contra hk
  have h0 : arch k = 0 := arch_ge k hk
  unfold isoOK at h
  rw [frc_eq, h0] at h
  obtain ⟨h1, _⟩ := band_true h
  have h2 : Nat.land 0 255 = s.nv := (nbeq_iff _ _).mp h1
  have h3 : Nat.land 0 255 = 0 := rfl
  omega

end Kepler.Tame
