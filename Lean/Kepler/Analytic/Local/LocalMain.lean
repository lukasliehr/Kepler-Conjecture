import Kepler.Analytic.Local.HexMain

/-!
# Theorem `main-local` (Section 7): assembly

**`main_local_of_cores`**: `MainLocal` (`Local/Statement.lean`) from the entries and the four systems with all
diagonals `≥ 3.01` that remain after slicing (`Local/CoreProps.lean`): `4M7` (`Q4M7`), `4M8` (`Q4M8`), `5M2`
(`P5M2`) and hexagons (`P6M`). The parts:

* (1): `k = 3` `main_local_tri`, `k = 4` `main_local_quad1`, `k = 5` `p5I1`, `k = 6` `h6I1` (`k < 3` is empty);
* (2): `p5I2`; (3): `p5I3`; (4): `main_local_quad4`; (5): `main_local_quad5`.
-/

namespace Kepler

open Set Filter Topology
open scoped Real RealInnerProductSpace

/-- **Theorem `main-local`** from the entries and the systems `4M7`, `4M8`, `5M2` and hexagons with all diagonals
`≥ 3.01`. -/
theorem main_local_of_cores (h019 : Ineq.Entry0019) (h084 : Ineq.Entry0084) (h100 : Ineq.Entry0100)
    (h809 : Ineq.Entry0809) (h810 : Ineq.Entry0810) (h811 : Ineq.Entry0811) (hc2 : Ineq.Corner2)
    (h036 : Ineq.Entry0036) (h037 : Ineq.Entry0037) (h087 : Ineq.Entry0087) (h107 : Ineq.Entry0107)
    (h220 : Ineq.Entry0220) (h221 : Ineq.Entry0221) (h222 : Ineq.Entry0222) (h057 : Ineq.Entry0057)
    (h095 : Ineq.Entry0095) (h212 : Ineq.Entry0212) (h034 : Ineq.Entry0034) (h203 : Ineq.Entry0203)
    (h083 : Ineq.Entry0083) (h080 : Ineq.Entry0080) (h081 : Ineq.Entry0081) (h078 : Ineq.Entry0078)
    (h079 : Ineq.Entry0079) (h030 : Ineq.Entry0030) (h185 : Ineq.Entry0185) (h820 : Ineq.Entry0820)
    (h821 : Ineq.Entry0821) (h822 : Ineq.Entry0822) (h132 : Ineq.Entry0132) (h065 : Ineq.Entry0065)
    (h092 : Ineq.Entry0092) (hM7 : Q4M7) (hM8 : Q4M8) (hC5 : P5M2) (hC6 : P6M) : MainLocal := by
  have hM6 : Q4M6b := q4M6b h087 h019 h212 h034 h203 h036 h037 h083 h080 h081 h078 h079 h030 h185 h820 h821 h822
  refine ⟨?_, p5I2 h057 h092 hM6 hC5, p5I3 h057 h100 h132 h065 hM6 hM7 hM8 hC5,
    main_local_quad4 h057 h095 h087 h019 h212 h034 h203 h036 h037 h083 h080 h081 h078 h079 h030 h185 h820 h821
      h822, main_local_quad5 h036 h087 h107 h220 h221 h222⟩
  intro x k hL hk hE hD
  have h3 := hL.conv.three
  interval_cases k
  · have e : dLoc 3 = 0 := rfl
    rw [e]
    exact main_local_tri h019 h084 h100 h809 h810 h811 hc2 x hL hE
  · have e : dLoc 4 = 0.206 := rfl
    rw [e]
    exact main_local_quad1 h036 h087 h107 h220 h221 h222 h057 h100 x hL hE hD
  · have e : dLoc 5 = 0.4819 := rfl
    rw [e]
    exact p5I1 h057 h100 h132 hM6 hC5 x hL hE hD
  · have e : dLoc 6 = 0.712 := rfl
    rw [e]
    exact h6I1 h057 h100 h132 h065 hM6 hM7 hM8 hC5 hC6 x hL hE hD

end Kepler

#print axioms Kepler.main_local_of_cores
