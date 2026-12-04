# Clusters of the Marchal cells: status — DONE (4 Dec 2026)

```lean
theorem Kepler.Marchal.clusters (V : Set R3) (hV : IsPacking V) (hS : IsSaturated V) : (cellSystem V hV).Clusters
theorem Kepler.Marchal.marchalCells : MarchalCells := marchalCells_of_clusters clusters
```
Both compiled; `#print axioms` (appended to `Marchal/Check.lean`, which now also imports `ClMain`) shows only
`propext, Classical.choice, Quot.sound` for all 31 new entries. `hS` is not used (saturation is not needed here).

## Files (import chain ClLeaf → ClFrame → ClArc → ClSide → ClSort → ClWedge → ClRot → ClData → ClGam → ClMain)
- `ClFrame`: frame along the edge: `Frame.nu t = cos t p + sin t q`, `Frame.sg = det3 e p q` (`sg^2 = 1`), `nu_unique`
  (angle mod 2π), `det3_nu` (= `L r r' sin (c - b) sg`), `dihV_nu` (= `arccos (cos (c - b))`), `wedgeI`,
  `nu_mem_wedgeI`, `arc_of_mem_wedgeA`.
- `ClArc`: `Arc V u0 u1 F p q β d` (`tetra u0 u1 p q` a 3/4-cell, `p` at angle `β`, `q` at `β + d`, `0 < d < π`);
  `Arc.dih_eq` (dih = d), `Arc.eq_of_meet` (open arcs meet mod 2π ⇒ same cell, via `tcone_aedisjoint`),
  `Arc.angle_mem`, `Arc.mem_V`, `arc_of_tet`, `leafPt_of_apex`, `leafPt_of_small4`.
- `ClSide`: `sep_cc3`, `side_cell` (via `leaf_wedge` at a point near the circumcentre), `side_plus`, `side_minus`.
- `ClSort`: `LeafSeq` (leaves sorted by angle, periodic on ℤ), `exists_leafSeq`.
- `ClWedge`: `cell_cases`, `no_leaf_in`, `Is4`, `plus3`/`minus3`, `pm_ne`, `pm_le`, `InW`, `inW_unique`,
  `inW_of_tet`, `inW_eq4`, `inW_eq23`.
- `ClRot`: `leaf_rz`, `leaf_box`, `leaf_pair_bound`, `dih_tetra_frame`, `rot_tet` (IVT), `w23_big` (Wedge23, α < π part).
- `ClData`: `clData Λ` (the `ClusterData`), `leaf_of_leafPt`, `clData_valid`.
- `ClGam`: `sum_wedges`, `gam_eq` (`Γ(e) = Σ g`).
- `ClMain`: `exists_edge_frame`, `clusters`, `marchalCells`.
