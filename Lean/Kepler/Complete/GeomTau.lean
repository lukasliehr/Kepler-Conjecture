import Kepler.Analytic.Annulus.Graph
import Kepler.Complete.GeomDict

/-!
# Completeness of the generation: the weight `τ` is a weight on the faces

`tauF_step`: the weight `Kepler.tauF G d` of the face of a dart (`Annulus/Graph.lean`) does not change along the
facial walk, so it is a weight on the faces of the plane map (`tOf`), as `tameH_of_geom` needs (`hτ`).
-/

namespace Kepler.Complete.Geom

open Kepler Kepler.GGraph

variable {G : GGraph}

/-- **The weight of a face is the same at all its darts.** -/
theorem tauF_step (hG : G.Adm) (d : R3 × R3) (hd : G.E d.1 d.2) : tauF G (G.step d) = tauF G d := by
  unfold tauF
  have hper : G.per (G.step d) = G.per d := per_iter hG hd 1
  have hd1 : G.E (G.step d).1 (G.step d).2 := iter_dart hG hd 1
  have horb : G.orbit (G.step d) = G.orbit d := orbit_iter hG hd 1
  have e1 := sum_walk hG hd1 (fun e => Kepler.rho ‖e.2‖ * G.cornerA e)
  have e2 := sum_walk hG hd (fun e => Kepler.rho ‖e.2‖ * G.cornerA e)
  rw [e1, e2, horb, hper]

end Kepler.Complete.Geom

#print axioms Kepler.Complete.Geom.tauF_step
