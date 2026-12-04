import Kepler.Analytic.Local.P5I
import Kepler.Analytic.Local.P5NGeo

/-!
# `P5NGeoD02` from `p5i_d02` (Section 7)

The statement `P5NGeoD02` of `Local/P5NGeo.lean` is `p5i_d02` (`Local/P5I.lean`) quantified over `m v α β γ δ`.
-/

namespace Kepler

/-- **`P5NGeoD02`**: the distinguished edge `v 3 v 4`, the four edges at the straight vertices of length `2` give
`|v 0 - v 2| ≤ |v 3 - v 4|`. -/
theorem p5i_geoD02 : P5NGeoD02 := fun _ _ _ _ _ _ h e01 e40 e12 e23 => p5i_d02 h e01 e40 e12 e23

end Kepler

#print axioms Kepler.p5i_geoD02
