import Kepler.Analytic.Local.W6T1
import Kepler.Analytic.Local.P6StrAdd
import Kepler.Analytic.Local.P6StrChord

/-!
# Lemma `6T1` for weakly convex hexagons (Section 7): the planar case and the assembly

**`p6T1w_of`**: `P6T1w` from the entries of `6T1` and `hchord` (`det(v 0, v 2, v 4) > 0` unless all corner
determinants vanish). If all corner determinants vanish the hexagon is planar and `τ ≥ 1` (`ps_planar_one`);
otherwise the slicing `p6s_split6` (`Local/P6StrAdd.lean`) and `p6T1w_one` apply.
-/

namespace Kepler

/-- **Lemma `6T1` for weakly convex hexagons**, given the chord condition. -/
theorem p6T1w_of (h125 : Ineq.Entry0125) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185) (h820 : Ineq.Entry0820)
    (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) (h224 : Ineq.Entry0224) (h135 : Ineq.Entry0135)
    (H : H6Ents)
    (hchord : ∀ v ∈ PG 6 loP hiP6 3.01, ¬ (∀ s, det3 (v s) (v (s + 1)) (v (s + 2)) = 0) →
      0 < det3 (v 0) (v 2) (v 4)) : P6T1w := by
  intro v hv he
  by_cases hpl : ∀ s, det3 (v s) (v (s + 1)) (v (s + 2)) = 0
  · have hh : h0 = 1.26 := rfl
    have := ps_planar_one (k := 6) (lo := loP) (hi := hiP6) (dl := 3.01) (by norm_num) le_rfl
      (fun _ => le_refl _) (fun _ => by show 2 * h0 ≤ 3.01; norm_num [hh]) (fun _ => Or.inl le_rfl) le_rfl hv hpl
    linarith
  · have hc := hchord v hv hpl
    exact p6T1w_one h125 h030 h185 h820 h821 h822 h224 h135 H hv he (p6s_split6 hv hc) hc

/-- **Lemma `6T1` for weakly convex hexagons** (`P6T1w`), from the entries of `6T1`: the chord condition is
`p6s_chord` (`Local/P6StrChord.lean`). -/
theorem p6T1w (h125 : Ineq.Entry0125) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185) (h820 : Ineq.Entry0820)
    (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) (h224 : Ineq.Entry0224) (h135 : Ineq.Entry0135)
    (H : H6Ents) : P6T1w :=
  p6T1w_of h125 h030 h185 h820 h821 h822 h224 h135 H (fun _ hv hnp => p6s_chord hv hnp)

end Kepler

#print axioms Kepler.p6T1w_of
#print axioms Kepler.p6T1w
