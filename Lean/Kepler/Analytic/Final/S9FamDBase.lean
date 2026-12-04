import Kepler.Analytic.Final.S9FamKind3

/-!
# Section 9: the rows of the families — unfolding `famRow`
-/

namespace Kepler.S9

open Kepler.LP

/-- The row of a family at a dart. -/
theorem famRow_some {br : Branch} {f j t : ℕ} {F : Fam} (hF : family f = some F) {r : Row}
    (h : famRow br f j t = some r) :
    ∃ P, br.faces[j]? = some P ∧ t < P.nodes.length ∧ F.set.mem br (dartOf j t P P.nodes.length) = true ∧
      r = ⟨symTerms (dartOf j t P P.nodes.length) F.pos, symTerms (dartOf j t P P.nodes.length) F.neg, F.rp, F.rn⟩ := by
  unfold famRow at h
  rw [hF] at h
  dsimp only at h
  rw [withDart_eq] at h
  cases hP : br.faces[j]? with
  | none => rw [hP] at h; simp at h
  | some P =>
    rw [hP] at h
    simp only [Option.elim] at h
    split_ifs at h with ht
    · rw [sel_eq] at h
      split_ifs at h with hm
      · exact ⟨P, rfl, ht, hm, (Option.some.inj h).symm⟩

end Kepler.S9
