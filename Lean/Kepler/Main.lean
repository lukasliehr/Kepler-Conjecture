import Kepler.Final
import Kepler.Analytic.Hales.Density

/-!
# The Kepler conjecture

`Kepler.kepler_conjecture` is the Kepler conjecture as stated by Hales (Ann. of Math. 162 (2005), Theorem 1.1;
the statement is `Kepler.KeplerConjectureHales` in `Kepler/StatementHales.lean`). It follows from the quantitative
form `Kepler.kepler : Kepler.KeplerConjecture` (`Kepler/Final.lean`, Theorem 1.1 of the text) by
`Kepler.hales_of_kepler` (`Kepler/Analytic/Hales/`: scaling, and the density `π / √18` of the face-centred cubic
packing).
-/

namespace Kepler

/-- **The Kepler conjecture** (Hales, Ann. of Math. 162 (2005), Theorem 1.1): no packing of congruent balls in
Euclidean three space has density greater than that of the face-centred cubic packing, and this density is
`π / √18`. -/
theorem kepler_conjecture : KeplerConjectureHales := hales_of_kepler kepler

end Kepler

#print axioms Kepler.kepler_conjecture
