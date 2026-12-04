import Kepler.Analytic.Final.S9FamAll
import Kepler.Analytic.Final.S9Skel

/-!
# Section 9: the linear programs of a realized graph are feasible

`hfeas`: for a realized branch `br`, the point `zz σ br.faces` lies in the box (`zz_inBox`) and satisfies every row
of the linear program: the rows of the families (L5) (`famRow_holds`) and the rows of `head.mod` (L1)–(L4)
(`headRow_holds`). The three rows `perimZ`, `yapexSupFlat` (the entries `5691615370`, `8673686234`) and `crossdiag`
are the hypothesis `HardRows` here (`S9HardZ.lean`, `S9Pair2.lean` prove them; `S9Final.lean` assembles `hardRows`
and the theorem `lp_not_realized`).
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

/-- The rows `perimZ`, `yapexSupFlat`, `crossdiag` hold at the point of every realized branch. -/
def HardRows (σ : ℕ → R3) (a : List (List ℕ)) (n : ℕ) : Prop :=
  ∀ br : Branch, RB σ a n br → ∀ (h' : Head) (x b : ℕ) (r : Row),
    (h' = .perimZ ∨ h' = .yapexSupFlat ∨ h' = .crossdiag) → headRow h' br x b = some r → r.holds (zz σ br.faces)

/-- **The rows of `head.mod`.** -/
theorem headRow_holds (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    (hard : HardRows σ a n) {br : Branch} (h : RB σ a n br) {h' : Head} {x b : ℕ} {r : Row}
    (hr : headRow h' br x b = some r) : r.holds (zz σ br.faces) := by
  have e1 := hE.e0138; have e2 := hE.e0088; have e3 := hE.e0194
  cases h' with
  | azimSumLo => exact row_azimSum hML e1 e2 e3 hR hC h (Or.inl hr)
  | azimSumHi => exact row_azimSum hML e1 e2 e3 hR hC h (Or.inr hr)
  | rhazimSumLo => exact row_rhazimSum hML e1 e2 e3 hR hC h (Or.inl hr)
  | rhazimSumHi => exact row_rhazimSum hML e1 e2 e3 hR hC h (Or.inr hr)
  | solLo => exact row_face hML e1 e2 e3 hR hC h (Or.inl rfl) hr
  | solHi => exact row_face hML e1 e2 e3 hR hC h (Or.inr (Or.inl rfl)) hr
  | tauLo => exact row_face hML e1 e2 e3 hR hC h (Or.inr (Or.inr (Or.inl rfl))) hr
  | tauHi => exact row_face hML e1 e2 e3 hR hC h (Or.inr (Or.inr (Or.inr rfl))) hr
  | main => exact row_main hML e1 e2 e3 hR hC h hr
  | RHA => exact row_RHA hML e1 e2 e3 hR hC h hr
  | RHB => exact row_RHB hML e1 e2 e3 hR hC h hr
  | RHBLO => exact row_RHBLO hML e1 e2 e3 hR hC h hr
  | RHBHI => exact row_RHBHI hML e1 e2 e3 hR hC h hr
  | yy1 => exact row_yy12 hML e1 e2 e3 hR hC h (Or.inl hr)
  | yy2 => exact row_yy12 hML e1 e2 e3 hR hC h (Or.inr hr)
  | yy3 => exact row_node hML e1 e2 e3 hR hC h (Or.inl rfl) hr
  | yy4 => exact row_node hML e1 e2 e3 hR hC h (Or.inr (Or.inl rfl)) hr
  | yy5 => exact row_node hML e1 e2 e3 hR hC h (Or.inr (Or.inr (Or.inl rfl))) hr
  | yy6 => exact row_node hML e1 e2 e3 hR hC h (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hr
  | yy7 => exact row_node hML e1 e2 e3 hR hC h (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hr
  | yy8 => exact row_yy89 hML e1 e2 e3 hR hC h (Or.inl hr)
  | yy9 => exact row_yy89 hML e1 e2 e3 hR hC h (Or.inr hr)
  | yy10 => exact row_yy10 hML e1 e2 e3 hR hC h hr
  | yy11 => exact row_yy11_12_16 hML e1 e2 e3 hR hC h (Or.inl rfl) hr
  | yy12 => exact row_yy11_12_16 hML e1 e2 e3 hR hC h (Or.inr (Or.inl rfl)) hr
  | yy13 => exact row_yy13_14 hML e1 e2 e3 hR hC h (Or.inl rfl) hr
  | yy14 => exact row_yy13_14 hML e1 e2 e3 hR hC h (Or.inr rfl) hr
  | yy15 => exact row_yy15 hML e1 e2 e3 hR hC h hr
  | yy16 => exact row_yy11_12_16 hML e1 e2 e3 hR hC h (Or.inr (Or.inr rfl)) hr
  | tauStd => exact row_tauStd hML e1 e2 e3 hR hC h hr
  | tauB5h => exact row_tauB hML e1 e2 e3 hR hC h (Or.inl rfl) hr
  | tauB4h => exact row_tauB hML e1 e2 e3 hR hC h (Or.inr (Or.inl rfl)) hr
  | tau5h => exact row_tauB hML e1 e2 e3 hR hC h (Or.inr (Or.inr rfl)) hr
  | perimZ => exact hard br h _ x b r (Or.inl rfl) hr
  | yapexSupFlat => exact hard br h _ x b r (Or.inr (Or.inl rfl)) hr
  | crossdiag => exact hard br h _ x b r (Or.inr (Or.inr rfl)) hr

/-- **The linear program of a realized branch is feasible** ((L1)–(L5) of the text). -/
theorem rb_feasible (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    (hard : HardRows σ a n) {br : Branch} (h : RB σ a n br) : Feasible br := by
  refine ⟨zz σ br.faces, zz_inBox σ br.faces, ?_⟩
  intro id r hr
  cases id with
  | fam f j t => exact famRow_holds hE hML hR hC h hr
  | head h' x b => exact headRow_holds hE hML hR hC hard h hr

/-- **No refuted graph is realized** (given the rows `perimZ`, `yapexSupFlat`, `crossdiag`). -/
theorem lp_not_realized_of_hard (hE : S9Entries) (hML : MainLocal) {W : Finset R3} (hC : Contravening W)
    {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3} (hR : Realizes W a n σ) (hard : HardRows σ a n) :
    ¬ Kepler.LP.Refutable (Kepler.LP.init a) :=
  not_refutable_of_feas hC hR (fun _ hb => rb_feasible hE hML hR hC hard hb)

end Kepler.S9

#print axioms Kepler.S9.lp_not_realized_of_hard
