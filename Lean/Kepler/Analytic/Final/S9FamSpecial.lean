import Kepler.Analytic.Final.S9FamDBase

/-!
# Section 9: the two families that are not entries of the list

* `9563139965D` (`fam86`, darts of quadrilaterals of (Qc)): `τ ≥ 0.467`, Theorem `main-local` (5);
* `4240815464 a` (`fam87`, darts of quadrilaterals of the graph): `τ + 0.7573 ∠ ≥ 1.433`, Lemma `quadtab`.
-/

namespace Kepler.S9

open Kepler.LP GGraph
open scoped Real

variable {W : Finset R3} {a : List (List ℕ)} {n : ℕ} {σ : ℕ → R3}

theorem famRow_86 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 86 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam86) rfl hr
  have hp := h.pf hML hE.e0138 hE.e0088 hE.e0194 hR hC (getElem_mem' hP)
  have hk : P.kind = .diag3 := (isDiag3_iff _).mp hmem
  obtain ⟨hl, -, hτ⟩ := hp.diag3 hk
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  simp only [evalS, fam86, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [dv_tau hP hp, hl]
  push_cast
  linarith

theorem famRow_87 (hE : S9Entries) (hML : MainLocal) (hR : Realizes W a n σ) (hC : Contravening W)
    {br : Branch} (h : RB σ a n br) {j t : ℕ} {r : Row} (hr : famRow br 87 j t = some r) :
    r.holds (zz σ br.faces) := by
  obtain ⟨P, hP, ht, hmem, rfl⟩ := famRow_some (F := fam87) rfl hr
  have hp := h.pf hML hE.e0138 hE.e0088 hE.e0194 hR hC (getElem_mem' hP)
  have hm : P.kind.isFace = true ∧ P.nodes.length = 4 := by
    have : DSet.dart_std4.mem br (dartOf j t P P.nodes.length) = true := hmem
    simp only [DSet.mem, band_eq, Bool.and_eq_true, nbeq, dkind, dk] at this
    exact this
  obtain ⟨hf, hl⟩ := hm
  obtain ⟨hS, hD, -⟩ := hp.face hf
  have hQ := quadTab hML hE.e0120 hE.e0116 hE.e0011 hE.e0042 hE.e0199 hE.e0226 hE.e0096 hE.e0054 hE.e0062
    hE.e0334 hE.e0202 hE.e0049 hE.e0128 hE.e0025 hE.e0123 hE.e0038 hE.e0197
  have hL := hp.lfan
  rw [hl] at hL hD
  have q := (hQ (pp σ P.nodes) hL hS hD (t + 3)).1
  have hc : corner (pp σ P.nodes) P.nodes.length t =
      azim (pp σ P.nodes (t + 3 + 1)) (pp σ P.nodes (t + 3 + 2)) (pp σ P.nodes (t + 3)) := by
    unfold corner
    rw [hl, show t + 3 + 1 = t + P.nodes.length by rw [hl], show t + 3 + 2 = (t + 1) + P.nodes.length by rw [hl],
      pp_add_len, pp_add_len]
  unfold Row.holds
  rw [evalT_symTerms, evalT_symTerms]
  simp only [evalS, fam87, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [dv_azim hP ht hp, dv_tau hP hp, hc, hl]
  push_cast
  linarith

end Kepler.S9
