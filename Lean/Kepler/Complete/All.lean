import Kepler.Complete.GeomDict
import Kepler.Complete.GeomTau

/-!
# Completeness of the generation of plane graphs: the results

* `Kepler.Complete.PMap.completeness`: a plane map with simple faces of at most `M` vertices (one with `M`,
  `3 ≤ M ≤ 6`) on at most `15` vertices is isomorphic (`Corr`) to a final graph `g` with `Reach M (seed M) g`.
* `Kepler.Complete.PMap.tame_final`: the same for a tame plane map (`TameH`), with `Tame g`: the hypotheses of
  `Kepler.Tame.classification`.
* `Kepler.Complete.Geom.tame_final_geom`: the same for the plane map of an admissible graph (`Kepler.GGraph.Adm`).
* `Kepler.Complete.Geom.tameH_of_geom`: `TameH` for the plane map of an admissible graph from conditions on its
  darts and a weight on the darts that is constant along the faces (`tauF_step`: `Kepler.tauF` is such a weight).
-/

#print axioms Kepler.Complete.PMap.sjct
#print axioms Kepler.Complete.PMap.path_split
#print axioms Kepler.Complete.PMap.hwalk_all
#print axioms Kepler.Complete.cand_eq
#print axioms Kepler.Complete.mem_cands
#print axioms Kepler.Complete.PMap.inv_step
#print axioms Kepler.Complete.PMap.completeness
#print axioms Kepler.Complete.PMap.tame_of_corr
#print axioms Kepler.Complete.PMap.tame_final
#print axioms Kepler.Complete.PMap.nAt_eq_degree
#print axioms Kepler.Complete.Geom.rotCyc_of_adm
#print axioms Kepler.Complete.Geom.conn_of_adm
#print axioms Kepler.Complete.Geom.tame_final_geom
#print axioms Kepler.Complete.Geom.tameH_of_geom
#print axioms Kepler.Complete.Geom.tauF_step
