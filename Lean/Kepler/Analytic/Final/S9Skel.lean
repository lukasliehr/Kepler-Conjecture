import Kepler.Analytic.Final.S9Split

/-!
# Section 9: the argument of the proof of Theorem `main-estimate`, given the feasibility

`Refutable.not_realized` (`Kepler/LP/Sound.lean`) with the property `RB σ a n` ("the packing realizes the
branch"): it holds for the branch without data (`rb_init`), survives the deductions (`rb_prop`), passes to a
branch of every split (`rb_split`). With the feasibility of the linear program of every realized branch
(`hfeas`, the relations (L1)–(L5) of the text), no realized graph is refuted.
-/

namespace Kepler.S9

open Kepler.LP

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-- **No refuted graph is realized**, given that the linear program of every realized branch is feasible. -/
theorem not_refutable_of_feas (hC : Contravening W) (hR : Realizes W a n σ)
    (hfeas : ∀ b, RB σ a n b → Feasible b) : ¬ Refutable (init a) := by
  intro h
  exact Refutable.not_realized (R := RB σ a n) (fun br hb => rb_prop hR hC hb) hfeas
    (fun b r kids hb hs => rb_split hR hC hb hs) h (rb_init a)

end Kepler.S9

#print axioms Kepler.S9.not_refutable_of_feas
