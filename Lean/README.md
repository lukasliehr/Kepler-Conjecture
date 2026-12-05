# Lean verification of the Kepler conjecture

This folder is the Lean project (`Kepler`) that verifies the proof of this repository: the analytic part of the
text, and the three computer parts, which are checked by evaluation in the Lean kernel with checkers that are
proved sound. The project depends on Mathlib only; `CAP/` contains the interval arithmetic and the Taylor models
with their soundness proofs, as far as the checkers of (C1) use them.

*Lean verified* means: checked by the Lean kernel down to the axioms `propext`, `Classical.choice` and
`Quot.sound`, without `native_decide` and without `sorry`; large computations are evaluated by the kernel itself
(`decide +kernel`).

**Scope:** the computer-assisted part, (C1) to (C3) (decision of 3 December 2026), then the whole proof (4 December
2026).

## State (5 December 2026)

**Lean verified: the Kepler conjecture**, Theorems 1 and 2 of `Showcase.lean` (the statements with all their
definitions, on the basis of Mathlib), proved in `Showcase_WithProofs.lean`: Theorem 1
`KeplerConjecture.kepler_conjecture`, the form stated by Hales (Ann. of Math. 2005, Theorem 1.1), and Theorem 2
`KeplerConjecture.kepler_conjecture_quantitative`, the quantitative form of the text. In the proof they are
`Kepler.KeplerConjectureHales` (statement `Kepler/StatementHales.lean`, proved by `Kepler.hales_of_kepler`) and
`Kepler.kepler : KeplerConjecture` (`Kepler/Final.lean`; statement `Kepler/Statement.lean`). Both depend only on
`propext`, `Classical.choice`, `Quot.sound`. The analytic part is described
in section "The analytic part", the computer parts in the table below and in their sections.

| Part | State |
|---|---|
| Statement | `Showcase.lean`: Theorems 1 and 2 with their definitions, importing only Mathlib; `Showcase_WithProofs.lean`: the same with the proofs and a test of the axioms (`#guard_msgs`), and `comparator.json` for Comparator. In the proof: `Kepler/StatementHales.lean`: `Kepler.KeplerConjectureHales`, Hales's statement (packings of congruent balls of any radius, upper density, the face-centred cubic packing and its density `π / √18`). **Proved**: `Kepler.hales_of_kepler Kepler.kepler`, Theorem 1 `KeplerConjecture.kepler_conjecture`. `Kepler/Statement.lean`: `Kepler.KeplerConjecture`, the quantitative form (Theorem 1.1 of the text). **Proved**: `Kepler.kepler` (`Kepler/Final.lean`), Theorem 2 `KeplerConjecture.kepler_conjecture_quantitative`. |
| (C1) nonlinear inequalities | **Lean verified**: for each of the 823 statements `Kepler.Ineq.Entry<index>` (the 807 entries of the prepared list and 16 further statements) and for the 5 corner cases `Kepler.Ineq.Corner<c>` a theorem `ineq` (modules `Kepler/Nonlinear/Gen/I<index>`, `CT<c>` on the server), each with the axioms `propext`, `Classical.choice`, `Quot.sound` only. Record: `work/summary_C1.txt` on the server (828 statements, no failure; 37,658 certificate files, 34.5 CPU-h of kernel time). |
| (C2) tame graphs | **Lean verified, for the graphs of the generation**: `Kepler.Tame.classification` (`Kepler/Tame/Claim.lean`): a tame final graph that arises from the seed of a series `M = 3, 4, 5, 6` by the steps of the generation is isomorphic to one of the 19,482 graphs of the list. Axioms: the three standard ones. Record: `work/summary_C2.txt` on the server (9.4 million graphs of the search, 1,174 modules, no failure, 19.2 CPU-h of kernel time). The completeness of the generation (every tame plane graph arises in it), which the text cites, is Lean verified separately (`Kepler.Complete.PMap.completeness`, section "The analytic part"). |
| (C3) linear programs | **Lean verified**: `Kepler.LP.lp_claim` (`Kepler/LP/Claim.lean`): every one of the 19,482 graphs of the list is refuted (Computation `comp:lp` of the text). Axioms: the three standard ones. 35,606 infeasible linear programs, 1.8 CPU-h of kernel time. |
| (C2) and (C3) | **Lean verified**: `Kepler.Tame.tame_refuted` (`Kepler/Tame/Refuted.lean`): a tame final graph of the generation is isomorphic to a graph whose linear programs are refuted. Axioms: the three standard ones. |
| Analytic part | **Lean verified** (section "The analytic part"; final assembly `Kepler/Final.lean`). |

Kernel time of the three parts: 55.5 CPU-h. The modules were compiled with `scripts/build.py` (one `lean` process
a module); a build with lake has not been run. The generated modules (`Kepler/Nonlinear/Gen`, `Kepler/LP/Gen`,
`Kepler/Tame/Gen`, about 3.6 million lines) are not committed: `certgen/*.py` writes them on the server (section
"Build").

Not part of (C1) in Lean, and not needed: the bookkeeping of `prepcheck.py` (the 23,237 cases of Flyspeck's list
cover the entries; the Lean statements are about the entries themselves). The program `ox3q1h.py` of Section 5 of
the text is replaced by a decision tree in Lean (`Kepler/Analytic/Cells/Open*.lean`). The theorems of (C1) are in
one module per statement; `Kepler/Final.lean` imports the 757 entries and the 4 corner cases that the proof uses.

## How the analytic part uses the computer parts

The analytic part uses the computer parts through these statements; `Kepler/Final.lean` discharges them with the
theorems of the kernel runs.

* (C1): import `Kepler.Ineq.Statements` (it needs Mathlib and `Kepler/Nonlinear/MatanReal.lean`,
  `AtanReal.lean` only). The functions are those of Flyspeck's list in the variables `x_i = y_i²`: for instance
  `dihatn_x` is the dihedral angle in its arc tangent form, and the equality with the geometric quantity is
  part of the analytic work (Lemma `CM` and Section 5 of the text). `hminus` is the number
  `1.2317544220903043901` of Section 1.
* (C3): `Kepler/LP/Sound.lean` (it needs Mathlib and the files `Basic` to `Check` of `Kepler/LP`):
  `Refutable`, `Feasible`, `Refutable.not_realized`. Section 9 (`S9.lp_not_realized`) shows, for the property "a
  contravening packing realizes the branch": the deductions of `propagate` hold, one branch of every
  applicable rule of `applySplit` is realized, and the point of the packing satisfies every row of `rowAt`
  (the relations (L1) to (L5) of Section 9; all numbers are those of `lpmodel.py` times `cD`).
* (C2): `Kepler/Tame/Claim.lean` (`classification`) and `Refuted.lean` (`tame_refuted`). The analytic part
  shows that the plane graph of a contravening packing is, up to an isomorphism, a final graph `g` with
  `Reach M (seed M) g` (the completeness of the generation, for the choice of face and vertex of
  `Kepler/Tame/Basic.lean`: `Kepler/Complete/`), and that it is `Tame` (Theorem `tame` of the text; the constants of `Tame` are at
  most those of the text). `isoOK` then gives the graph of the list, and `archNum` its list of faces, for which
  (C3) speaks.

## The analytic part (4 and 5 December 2026)

The top of the proof is `Kepler/Analytic/Main.lean`: **`kepler_of_main : MainEstimate → NegligibleG →
KeplerConjecture`** (Lean verified, three axioms). The two hypotheses are the two halves of the text:

* `MainEstimate` (Theorem `main-estimate`: `𝓛(V, v) ≤ 12`), Sections 6 to 9 with (C1) to (C3);
* `NegligibleG` (Theorem `G`: the function `G` of Lemma `accounting` is negligible), Sections 4 and 5 with (C1).

Rows marked "given …" or "with the hypotheses" state theorems with hypotheses. Each such hypothesis is proved in
another row, and `Kepler/Final.lean` puts them together.

| File | Contents | State |
|---|---|---|
| `Kepler/Analytic/Reduction.lean` | Section 3: saturated packings (Zorn), Lemma `count` (1), Voronoi cells, Lemma `reduction` (`density_bound_of_G`), `kepler_of_G` | Lean verified |
| `Kepler/Analytic/Constants.lean` | `h₀`, `L`, bounds for `σ₀`, `τ₀ > 0`, `m₂ > 0`, `8 m₁ - 96 m₂ = 4 √2` | Lean verified |
| `Kepler/Analytic/Main.lean` | `MainEstimate`, `NegligibleG`, Lemma `accounting` (1), `kepler_of_main` | Lean verified |
| `Kepler/Analytic/Geom/Simplex.lean` | Section 2: coordinates, `Δ = 4 det²`, the identities of Lemma `CM`, the dihedral angle and `dihV_eq_dihatn` | Lean verified (Lemma `CM` (1), (3); the rest of Section 2 in the rows below, as far as the proof uses it) |
| `Kepler/Analytic/Geom/Cyl.lean` | orthonormal frames; cylindrical coordinates preserve volume; polar coordinates; the volume of an angular wedge of the unit ball is `(2/3)·(angle)` | Lean verified |
| `Kepler/Analytic/Geom/Azim.lean` | cross product; the azimuth `azim v u w ∈ [0, 2π)`; `azim ∈ (0, π)` iff `det(v, u, w) > 0` (`azim_pos_lt_pi_iff`); then it is the dihedral angle (`azim_eq_dihV`); additivity mod `2π` (`azim_add`) | Lean verified |
| `Kepler/Analytic/Annulus/Basic.lean` | Section 6: packings in `𝔹`, Lemma `reduce-annulus` (`main_of_annulus`), Lemma `segment-triangle`, Lemma `planar` | Lean verified |
| `Kepler/Analytic/Graph/Rot.lean` | admissible graphs; the rotation system (`nxt`, `prv`); the angles at a node add up to `2π` (`angle_sum`) | Lean verified |
| `Kepler/Analytic/Graph/Empty.lean` | Lemma `empty-triangle`, in the form needed for the fans (`ETHyp.empty_triangle`) | Lean verified |
| `Kepler/Analytic/Graph/Walk.lean` | darts, facial walks (`walk_of_dart`), statement (F) of the proof of Lemma `faces` (`Walk.fan`) | Lean verified |
| `Kepler/Analytic/Graph/Face.lean` | convexity of a face, the face as the union of its fan, no edge in its interior, its area `Σ∠ − (k−2)π` (`Walk.solid_wcone`) | Lean verified |
| `Kepler/Analytic/Graph/Cover.lean` | the faces (orbits of darts); disjoint interiors (`fint_disjoint`); they cover `ℝ³` (`cover`); their solid angles add up to `4π` (`sum_solid`); Euler's formula (`euler`) | Lean verified |
| `Kepler/Analytic/Graph/Conn.lean` | Admissible graphs are connected (`GGraph.connected`, from Euler's formula for the pieces) | Lean verified |
| `Kepler/Analytic/Graph/Orbit.lean` | The rotation at a node is one cycle (`GGraph.rot_one_cycle`) | Lean verified |
| `Kepler/Analytic/Annulus/Graph.lean` | the plane graph of a packing (`pgraph`, Lemma `planar`: `pgraph_pre`); the weight `τ`; Lemma `target` (`target`) | Lean verified |
| `Kepler/Analytic/Annulus/Disks.lean` | Lemma `disks` (`disks`), the angle between two points of a packing (`angle_ge_gdisk`) | Lean verified |
| `Kepler/Analytic/Geom/PolyArea.lean` | volumes in cylindrical coordinates for regions depending on the angle; Lemma `poly-area` (`poly_area`, cone form) | Lean verified |
| `Kepler/Analytic/Annulus/Caps.lean` | Computation `alin` from the entries of (C1) (`alin1`, `alin2`, `alin3`); the caps of a packing (`cap_strict`, `cap_contain`); saturated packings (`exists_saturatedB`) | Lean verified |
| `Kepler/Analytic/Geom/ConvPoly.lean`, `Polar.lean` | Lemma `girard`: the area of a convex spherical polygon (`ConvPoly.solid_wcone`) and its perimeter `≤ 2π` (`ConvPoly.perimeter_le`) | Lean verified |
| `Kepler/Analytic/Annulus/Hull.lean` | The 1-skeleton of a convex hull containing `0` in its interior is an admissible graph (`hull_adm`); normal cones (`ncone_eq`, `sum_solid_ncone`); degrees (`three_le_deg`, `sum_deg_le`) | Lean verified |
| `Kepler/Analytic/Annulus/Count.lean` | Lemma `13-15` (`lemma1315`): counting caps on the sphere (`cap_count`) with Computation `alin` | Lean verified |
| `Kepler/Analytic/Tame/FaceSize.lean` | Lemma `face-size` (`face_size`) | Lean verified |
| `Kepler/Analytic/Tame/Corner.lean` | The faces as local fans (`face_lfan`); Computation `azim` (`tri_corner`, `big_corner`); the triangle bounds of Computation `table` (`tri_table`) | Lean verified |
| `Kepler/Analytic/Tame/NodeLP.lean` | The node bounds of Computation `table` (`node_lp`): the minimum of `Σ τ` at a node of each type, by dual certificates (generated by `certgen/nodelp/gen.py`) | Lean verified |
| `Kepler/Analytic/Tame/Nodes.lean` | Lemma `node-types` (`deg_bounds`); the node bounds of Computation `table` at the nodes of the plane graph (`node_bounds`, given `MainLocal` and `QuadTab`) | Lean verified (with the hypotheses) |
| `Kepler/Analytic/Tame/Arctan.lean` | For Lemma `quadtab`: Lemma `CM` (3) as an arc tangent criterion (`dihatn_lt_arctan_sqrt`, `pi_sub_dihatn_lt_arctan_sqrt`) and the eight constants `arctan √b < c` of the text | Lean verified |
| `Kepler/Analytic/Tame/QuadTab.lean` | Lemma `quadtab` (`quadTab`): the two inequalities at the corners of quadrilaterals, from the entries of (C1), given `MainLocal` | Lean verified (with the hypothesis) |
| `Kepler/Analytic/Tame/Sum.lean` | Theorem `tame` (4), the total weight: `τ₀ < 1.541` (`tau0_lt`) and `Σ_F τ(F) < 1.541` for a contravening packing (`sum_tau_lt`) | Lean verified |
| `Kepler/Analytic/Tame/CrossDiag.lean` | The inequality `crossdiag` of Section 9 (`crossdiag_core`): entries `1085358243`, `crossdiag delta` and Lemma `CM` (4) | Lean verified |
| `Kepler/Complete/*.lean` (20 files, `Complete/PLAN.md`) | The completeness of the generation of tame plane graphs (`PMap.completeness`, `PMap.tame_final`): plane maps, a Jordan curve theorem (`sjct`), the step of the generation at the level of the map, the candidate tables (`mem_cands`), the simulation; from an admissible graph (`Geom.pmapOf`, `Geom.tame_final_geom`, `Geom.tameH_of_geom`) | Lean verified |
| `Kepler/Analytic/Final/TameLink.lean` | Theorem `tame` for the plane map (`contravening_tameH`, weights `10⁴ τ`, `bOf_le`, `node_sum_le`) and the tame final graph of the generation (`contravening_final`) | Lean verified (given `MainLocal`) |
| `Kepler/Analytic/Final/Glue*.lean` | From the classification to Section 9 (`realizes_of_final`): what `isoOK` and `archNum` mean (`GlueKey`), the mirror image of a contravening packing (`GlueMirror`), the faces of the plane map as facial walks, the realization `Realizes` of the list graph (with `listOK` for the list graphs) | Lean verified |
| `Kepler/Analytic/Final/S9*.lean` (45 files; generators `certgen/s9/`) | Section 9: `S9.lp_not_realized` (realization of the branches, deductions, splits, all rows of the linear programs from (C1)) | Lean verified (given `MainLocal`) |
| `Kepler/Analytic/Final/Realize.lean` | The interface of Section 9: a packing realizes a graph of the list (`Realizes`) | definition |
| `Kepler/Analytic/Cells/*.lean` (`Cells/PLAN.md`, generators `Cells/gen/`) | Sections 4–5 from the hypothesis `MarchalCells` (the cell decomposition): Theorem `G`, Theorem `cluster`, the cluster claims from (C1) (`negligibleG_of_entries`, `negligibleG_of`, `kepler_of_cells`) | Lean verified (given `MarchalCells`, `ClaimsOpen`) |
| `Kepler/Analytic/Marchal/*.lean` (52 files, `Check.lean` prints the axioms of 78 results) | **Section 4**: the Marchal cells (`Defs`), Lemma `sqrt2`, the volume of a tetrahedron, the cells overlap in measure zero (`cells_aedisjoint`, Rogers decomposition, power functions), vertex sets, `cells_sub_closedBall`, covering for 3- and 4-cells (`cap_sub_triCone4`), measurability and finiteness, the angle sums (`sol_sum`, `dih_sum`), `cellSystem`, `shapes`, `marchalCells_of_clusters`; the cluster data (`Cl*.lean`): the dihedral angles around a short edge sum to 2π (`dih_sum_eq`), the contributions of the cells (`contrib_3`, `contrib_4`), the leaves sorted by their angle about the edge, Lemma `wedges` (`ClWedge`), Lemma `23cell` (`ClRot`, rotation and the intermediate value theorem), the cluster data and Γ(e) = Σ g (`ClData`, `ClGam`), `clusters`, **`marchalCells : MarchalCells`** | Lean verified |
| `Kepler/Final.lean`, `Kepler/Tame/RefutedOK.lean` | **The final assembly**: **`kepler : KeplerConjecture`** (three axioms), via `kepler_of_geo : P5NGeoD02 → P5NGeo01' → P5NGeo23 → KeplerConjecture`, `kepler_of_R2 : P5TwoR2 → KeplerConjecture`, `kepler_of_last2 : P5TwoR2 → P6sIIrest → KeplerConjecture`, `kepler_of_str : P5str → P6str → KeplerConjecture`, `kepler_of_open7 : Q4M7 → P5str → P6str → KeplerConjecture` and `kepler_of_main_local : MainLocal → KeplerConjecture` (with `Marchal.marchalCells`, `q4M6b`, `m78_q4M8`, `p6T1`, `main_local_of_open5` and 87 more entry modules), `kepler_of_local_cells : MainLocal → MarchalCells → KeplerConjecture` (and `kepler_of_open` with `Cells.ClaimsOpen`), with all entries of (C1) (757 modules `Nonlinear/Gen/I*`), (C2) and (C3) discharged; `tame_refuted_ok` (with `listOK`, `Tame/Gen/LinkOK*.lean` generated by `certgen/tamegen.py linkok`). Built in `Kepler-Verification/Lean` (the copy with the generated modules); `scripts/sync.sh` now copies with `rsync -rlc` so that local file times cannot make the generated modules stale | **Lean verified** |
| `Kepler/Analytic/Cells/Open*.lean` (generator `Cells/gen/gen_q13.py`) | The four claims of Section 5 from (C1): `claimTSK3_of`, `claimTSK4_of`, `claimQ8_of`, `claimQ13_of`, `claimsOpen_of`; Eriksson's formula `sol_eriksson` | Lean verified |
| `Kepler/Analytic/Geom/Slice.lean` | Slicing a convex polygon along a diagonal: the pieces are convex (`ConvPoly.sub`, `ConvPoly.chord_pos`) and `τ` is additive (`tauP_split`) | Lean verified |
| `Kepler/Analytic/Local/TriTau.lean` | `τ` of a convex triangle is the function `τ_tri` of the list at its simplex (`ConvPoly.tri_tau_eq`) | Lean verified |
| `Kepler/Analytic/Local/Lateral.lean`, `Tri.lean` | Theorem `main-local` (1) for triangles (`main_local_tri`, `tau_tri_nonneg`): the lateral motions (`latG_hasDerivAt`: the derivative is `num1 / (2√Δ (16 - x₄) x₄)`, `lat_ge_min`, `lat_min_ends`), the corners from the entries of (C1) | Lean verified |
| `Kepler/Analytic/Local/SCS.lean` | Stable constraint systems: the compact sets `𝔹_s` (closure of the strictly convex polygons within the constraints), `τ` with dihedral angles and its continuity, existence of minimizers (`SCS.exists_min`) | Lean verified |
| `Kepler/Analytic/Local/Outer.lean` | Outer simplices: `τ = φ(z) + √Δ · tau_residual` (`outer_tau_eq`), from the acute and obtuse branches of the dihedral angle (`dihatn_pos_branch`, `dihatn_neg_branch`) | Lean verified |
| `Kepler/Analytic/Local/Quad*.lean` | Theorem `main-local` for quadrilaterals: parts (5) and (1) (`main_local_quad5`, `main_local_quad1`); Lemma 4T3 (`q4_T3`, `QuadCayley`, `QuadT3`); part (4) (`main_local_quad4`, straight vertices in `QuadStr*`, `QuadRefl`, the geometric lemma `q4G` in `QuadGProof.lean`) | Lean verified |
| `Kepler/Analytic/Local/{QuadM6b,PentBasic,CoreProps,QuadMore,PentMain,HexMain,LocalMain}.lean` | Pentagons and hexagons by slicing; `main_local_of_cores : … → MainLocal` from the four core systems `Q4M7`, `Q4M8`, `P5M2`, `P6M` (`CoreProps.lean`) | Lean verified (given the four cores) |
| `Kepler/Analytic/Local/{PolyGen,PolyLat,PolyMin,PolyStr,P5Cut,P5Red,P6Red,MainLocalRed}.lean`, `Hex6T1Stmt.lean` | The reductions `5M2 ⇒ 5T1` and `6I1 ⇒ 6T1` by minimization: compact systems of `k`-gons (`PG`), minimizers of `τ`, lateral motions at any vertex (`pg_edge_min`, `pg_ext`), the slices at a diagonal `3.01`; `main_local_of_open : … → Q4M7 → Q4M8 → P6T1 → P5str → P5e → P6str → MainLocal`. `P5str`, `P6str` (straight vertices at a minimizer) and `P5e` (the distinguished edge `3.01` at a minimizer of `5M2`, Lemma `lateral motions` (3)) are stated in `PolyStr.lean` | Lean verified (given the six claims) |
| `Kepler/Analytic/Local/Hex6T1*.lean` (generator `certgen/hex6t1/gen6t1.py`) | Lemma `6T1` (`p6T1 : P6T1`, a hexagon with all edges 2 and all diagonals ≥ 3.01 has τ ≥ 0.712) from 43 entries of (C1): the central triangle and three outer simplices, the five regimes of the outer simplices (`h6_outer`, with the minimum of τ_d over the apex norm), 𝒜(C) > 0 by Eriksson's formula (`h6_eulerA_pos`), the 35 entries `7550003505 a b c` (generated, with the six permutations). The text's step (c) also needs Δ > 0 at the apex norm 2 (`h6_D0_pos`), which the text now states | Lean verified |
| `Kepler/Analytic/Local/{PStrBase,PStr5*,P5Two*,P5R1*,P6Str*}.lean` | Straight vertices at the minimizers of 5M2 and of the hexagons: shared lemmas (`ps_cone`, `ps_tau_remove`, `ps_planar_one`), `p5One_ent : P5One` (one straight vertex; slices, radial contraction, lateral motions, ear rotations, projections), `p5two_of` with `p5twoR1 : P5TwoR1` (two adjacent straight vertices are impossible), `p6s_P6str : P6str` (Case I `p6s_caseI`, a diagonal 3.01; Case II `p6s_IIsep`, `p6s_IIrest`: every minimizer with all diagonals > 3.01 has all edges 2, then 6T1 for weakly convex hexagons) | Lean verified (`P5TwoR2`: `p5n_R2`, files `P5N*.lean`, with the geometric facts `p5i_geoD02` (`P5I*.lean`), `p5g_01'`, `p5g_23` (`P5G*.lean`)) |
| `Kepler/Analytic/Local/{W6T1Stmt,W6T1A,W6T1,W6T1M,P6StrAdd,P6StrChord}.lean` | **`p6T1w : P6T1w`**: Lemma `6T1` for weakly convex hexagons (straight vertices allowed; needed for `P6str`): flat outer simplices are in the regimes 0 or 4 (`w6_outer`), every outer simplex has τ ≥ −σ₀ (Girard), the slicing with the dihedral angles (`p6s_split6`), `det(v 0, v 2, v 4) > 0` unless the hexagon is planar (`p6s_chord`; the planar case has τ ≥ 1), 𝒜(C) > 0 and the 35 entries as in `p6T1` | Lean verified |
| `Kepler/Analytic/Local/Lat134.lean` | Entry `6843920790`: `τ_tri` increases with a moving edge up to 3.01 when the fixed edge and the diagonal project to `[2.38, √15.53]` (`lat134_mono`), for Lemma `lateral motions` (3) | Lean verified |
| `Kepler/Analytic/Local/{M78Base,M78Cop,M78Str,M78M8}.lean` | **`m78_q4M8 : Q4M8`** (from 5 entries and `Q4M6b`): the systems 4M7, 4M8 as compact sets (`lo7`, `hi7`, `lo8`, `hi8`), `τ` under shifts and the reflection, the terminal triangles `3T1`, `3T7`, entry `2171548893` (`m78_short_diag`), two opposite vertices are not both straight (`m78_no_opp`), a straight vertex at a minimizer (`m78_str3`, the argument of 4M6 for general bounds), and the case analysis of 4M8 | Lean verified |
| `Kepler/Analytic/Local/M7*.lean` (`M7Base`, `M7Cop`, `M7M6c`, `M7Lat`, `M7LatS`, `M7Str`, `M7Main`) | **`m7_q4M7 : Q4M7`** (22 entries): 4M6 on the whole closed set (`m7_q4M6c`), the reflection exchanging the two long edges, `v 0` and `v 2` not both straight (`m7_no_opp`), lateral motions of `v 0` keeping `v 2` straight (entries `1834976363`, `6843920790`: `m7_extS`, `m7_lat684S`), straight vertices at a minimizer (`m7_str`), and the case analysis. The text's transfer of an edge `2h₀` to 4M6 needs 4M6 on the closed set (the edge intervals are not nested), and for 4M7 two edges 3.01 are excluded by Lemma `lateral motions` (3), not sliced into 3T7 | Lean verified |
| `Kepler/Analytic/Local/{P5eRot,P5eProof,P5eMain}.lean` | **`p5e : P5e`** (entries `6843920790`, `6459846571`): at a minimizer of 5M2 the distinguished edge is not 3.01 (the ear turned rigidly about an axis, Lemma `lateral motions` (3)); `main_local_of_open5 : … → Q4M7 → Q4M8 → P6T1 → P5str → P6str → MainLocal` | Lean verified |
| `Kepler/Analytic/Local/{Outer5T,T5Entries,T5Table,T5Comb,T5Angle,T5Main}.lean` | Lemma `5T1` (`p5T1 : P5T1`, a pentagon with all edges 2 and all diagonals ≥ 3.01 has τ ≥ 0.616) from 22 entries of (C1): Ptolemy's inequality gives a vertex with both diagonals ≤ 3.237, slicing into two outer simplices and a middle one, τ > τ_d for outer simplices (`outer_taud_lt`), the minimum of τ_d over the apex norm (`taud_min`), one outer simplex has Δ ≥ 20 (`t5_angle`), the table of the text (`t5_comb`) | Lean verified |
| `Kepler/Analytic/Local/Statement.lean` | The statement of Theorem `main-local` (`MainLocal`) | statement only |
| `Kepler/Analytic/Annulus/Contra.lean` | Lemma `contravening` from Lemma `13-15` (`exists_contravening`); `kepler_of_parts`: `KeplerConjecture` from `Lemma1315`, `NoContravening` and `NegligibleG` | Lean verified |
| `Kepler/Analytic/Hales/{Scale,Fcc,Density}.lean`, `Showcase_WithProofs.lean` | Hales's statement (Corollary 1.2 of the text): scaling and translation (`ballDensity_scale`, `packingDensity_le_of_kepler`); the face-centred cubic packing is a packing (`fcc_isBallPacking`); the box `[0, √2) × [0, √2) × [0, 2√2)` tiles space under `fcc 1` (`fcc_cover`, `fcc_cell_unique`), so `vol B(y, ρ - 4) ≤ 4√2 N(y, ρ) ≤ vol B(y, ρ + 4)`; the density of `fcc R` tends to `π / √18` (`fcc_tendsto`); `hales_of_kepler : KeplerConjecture → KeplerConjectureHales`; Theorems 1 and 2 of the showcase, **`KeplerConjecture.kepler_conjecture`** and **`KeplerConjecture.kepler_conjecture_quantitative`** | **Lean verified** |
| `Kepler/Analytic/Geom/Girard.lean` | `solid K = 3 vol(K ∩ B(0,1))`; the solid angle of the dihedral wedge of a simplex is `2 dihV` (`solid_wedgeA`); **Girard's formula** for a trihedral cone (`solid_triCone`, Lemma `CM` (5)) | Lean verified |

Nothing remains for `KeplerConjecture`. `Kepler.kepler` (`Kepler/Final.lean`) proves it by `Kepler.kepler_of_parts`
from `Lemma1315` (`Final.lemma1315_ok`), `NoContravening` (`Final.noContravening`, from `MainLocal`) and
`NegligibleG` (`negligibleG_of_entries`, with `Marchal.marchalCells`). All three are proved, and the generated
modules discharge the entries of (C1), (C2) and (C3).

## (C1) Nonlinear inequalities

An entry of the list is `∀ x ∈ B: f₁(x) < 0 ∨ … ∨ f_m(x) < 0` for a box `B ⊂ ℝ⁶`. The certificate of an entry
is a tree of bisections of `B`; every leaf names a disjunct. The kernel evaluates the disjunct on the box of
the leaf in Taylor-model arithmetic of order two in six variables and tests that it is negative.

| File | Contents |
|---|---|
| `CAP/Core`, `CAP/Interval`, `CAP/TaylorModel` | packed natural numbers, the series of the cosine and of `sin x / x`, and packed Taylor models with their soundness for every semantics (`Sem`): the parts of an interval and Taylor-model library that the checker uses (24 files) |
| `Kepler/Nonlinear/Kernel.lean` | kernel code: the operations on models, the test of a leaf, boxes, trees, constants, programs |
| `Kepler/Nonlinear/Ext.lean`, `ExtSound.lean`, `MatanReal.lean` | sine, cosine (the series `sinTM`, `cosTM` of `CAP/TaylorModel/Trig.lean`) and `matan` (its series on `[-1/8, 1/8]`, and `atan √u / √u`), extended programs, their soundness |
| `Kepler/Nonlinear/KernelRfl.lean`, `Tree.lean`, `Parts.lean` | equality by reduction in the kernel; the test of a tree from the tests of its parts (`check_split` for small trees, `check_of_leaves` for large ones: the kernel computes the boxes of the parts) |
| `GPat.lean`, `GPatSound.lean`, `GPatSem.lean`, `Six.lean` | the models of the pattern of kept slots, as a semantics (`CAP/TaylorModel/Sem.lean`) |
| `OpSound.lean`, `AtanReal.lean`, `AtanConst.lean`, `AtanSound.lean`, `ProgSound.lean`, `Entry.lean` | soundness of the operations, of programs, and the theorem of an entry (`entry_sound`) |
| `Expr.lean`, `Validate.lean` | expressions in the functions of the list (`RExpr`); `validate`: a program computes an expression (tested in the kernel), `validate_sound` |
| `Link.lean` | from the theorem of the checker to the statement of an entry: the named number, the box (`domOK`), the bodies (`entry_statement`) |
| `Diff.lean`, `CornerValues.lean` | the corner cases: derivatives of expressions (`hasDerivAt_eval`), the corner of a box (`corner_le`), and the five values at the corners (proved by hand) |
| `Kepler/Ineq/Functions.lean`, `Statements.lean`, `Kepler/Nonlinear/Lib.lean` | written by `certgen/linkgen.py`: the functions, the statements, and the expressions of the functions with their proof |
| `Diag.lean` | evaluation of a certificate by `#eval` (a tool of the search) |
| `certgen/ineqgen.py` | the entries as programs, and the modules of an entry: `P` (constants, programs, tests), `B` (the two forms of the programs agree), `C` (tests of parts of the tree), `D` (groups of parts, for large trees), `T` (the tree), `S` (the inequality for the programs) |
| `certgen/linkgen.py` | the functions and the statements; the module `I<index>` of an entry: `ineq : Kepler.Ineq.Entry<index>` |
| `certgen/cornergen.py`, `mkextra.py` | the corner cases (modules `CD`, `K`, `CT`); the further statements (`extra_table.txt`, `corner_table.txt`) |
| `certgen/nlsearch.c` | the search for the trees (floating point, not a checker) |
| `certgen/validate.py`, `selftest.py` | numerical tests of the generator (not proofs) |
| `scripts/build.py`, `sync.sh`, `summary.py`, `phase_T.sh`, `phase_I.sh`, `phase_C.sh`, `rerun.sh` | compilation without lake, with a guard for the memory; the phases of the run; the whole run on one machine |

**How an entry is proved.** (1) `S<index>.sound`: at every point of the box of the checker the value
`progVal` of some program is negative. (2) `I<index>.vals`: every program computes the body of the list
(`validate`, in the kernel). (3) `I<index>.dom_ok`: the box of the checker contains the box of the list.
(4) `ineq`: the statement in the functions of the list.

**How a corner case is proved.** The body `f` vanishes at a corner of its box. `F` is `f` without calls. For
every variable the derivative `F.diff k` has the sign of the flag on the box, and every condition of
`F.obls` (a square root of a positive number, a denominator that is not zero) holds on the box: these are
137 statements of the ordinary kind (each a single leaf). `corner_le` gives `F ≤ F(corner)`, and
`CornerValues.lean` gives the value `0` at the corner.

**Measured** (worldstream, Lean 4.33.0). All trees: 4,539,074 leaves in 37,658 certificate files, 34.5 CPU-h
of kernel time (the cost table of `nlsearch.c` had predicted 37.3 CPU-h), no certificate failed. The statement
of an entry (modules `S` and `I`) takes 3 to 6 s and 3.5 to 4 GB (the import of Mathlib).

## (C3) Linear programs

**Statement** (`Kepler/LP/Sound.lean`, `Claim.lean`). A branch of a graph is a list of faces (pieces) with
their kinds and the classes of nodes and edges (`Branch`). Its linear program is the set of the rows
`rowAt br id` for all row names `id`, with the bounds of the variables; `Feasible br`: some real point of the
box satisfies all rows. `Refutable br`: the branch has a finite tree of branches, by the deductions
(`propagate`) and the split rules (`applySplit`), every leaf of which is contradictory or not feasible.
`lp_claim`: `Refutable (init g)` for every graph `g` of the list `Gen.archive`. `Refutable.not_realized` is
the form in which the analytic part uses it.

| File | Contents |
|---|---|
| `Kepler/LP/Basic.lean`, `Data.lean` | branches, variables, rows; the constants and the 120 inequality families of `body.mod` as natural numbers times the common denominator (`Data.lean` is written by `certgen/lpgen.py data`) |
| `Model.lean` | the rows of a branch: `lpmodel.py` (`build`), with the rows `crossdiag` in every branch |
| `Branch.lean` | `init`, `propagate`, `applySplit`: `lpbranch.py` |
| `Check.lean` | the test of a leaf (`farkas`): the rows of the certificate are added up with their multipliers as packed numbers, then the maximum over the box is compared with the right side; the test of a tree (`checkT`); `Checked g` |
| `Sound.lean` | `farkas_sound` (a branch that passes the test is not feasible), `refutable_of_checked` |
| `Claim.lean` | `lp_claim` |
| `RowTest.lean` | a test, not a part of the proof (written by `lpgen.py rowtest`): on 7 branches that have rows of all 156 kinds, every one of the 7,964 rows of `lpmodel.build` equals the row of `rowAt` with its name, and `rowAt` has no other rows |
| `certgen/lpgen.py` | the certificates of `Certificates/LinearPrograms/certs` as Lean modules: a row is named instead of numbered, a large tree is cut into parts of at most 6 leaves |

**Measured.** 19,482 graphs, 35,606 leaves with 6,150,124 rows, 22,813 theorems in 96 modules: 1.83 CPU-h,
at most 1 GB a process. The theorems of a module are elaborated one after the other
(`set_option Elab.async false`); otherwise the memory of the kernel adds up over a module.

**The model in Lean and in Python.** The Lean statement is about the Lean model. That it is the model of
`lpmodel.py` is tested, not proved (`RowTest.lean`); the certificates were found for the rows of `lpmodel.py`
and pass for the rows of Lean.

## (C2) Tame graphs

**Statement** (`Kepler/Tame/Claim.lean`, `Refuted.lean`). The generation of plane graphs is that of
`tamegen.c` (Nipkow, Bauer, Schultz): a partial plane graph (`PG`) has final and nonfinal faces; the first
shortest nonfinal face is filled at its first vertex with the most faces by a new final face of 3 to `M`
vertices, in all valid ways (`cand`). `Reach M (seed M) g`: the graph `g` arises from the seed of the series
`M` by such steps. `Tame g` (`TameDef.lean`): Definition `tame` of the text for a final graph, with the
constants of the list of Flyspeck. `classification`: a tame final graph that arises from the seed of a series
`M = 3, 4, 5, 6` is isomorphic (`isoOK`: a bijection of the vertices that maps the faces onto the faces, up
to rotation, with or without a reflection) to one of the 19,482 graphs of the list. `tame_refuted`: this
graph of the list is a graph of the linear programs, and it is refuted there ((C2) and (C3) together).

**The search** (`Basic.lean`, `Check.lean`). The kernel repeats the generation from the four seeds, and every
graph of the tree carries a tag that the kernel checks: a vertex without an admissible completion (`killOK`);
a set of vertices whose gains reach the target (`boundOK`, and `skipOK` for all candidates of a size); for a
final graph: fewer than 13 vertices, a dual solution of its weight program (`dualOK`), or an isomorphism onto
a graph of the list (`isoOK`). `Explored M s`: the tree below `s` is covered in this way.

| File | Contents |
|---|---|
| `Kepler/Tame/Basic.lean` | partial plane graphs, the seed, the choice of face and vertex, a candidate |
| `Archive.lean`, `Data.lean` | written by `certgen/tamegen.py data`: the 19,482 graphs of the list as numbers (in the order and with the faces of `Kepler.LP.Gen.archive`), the tables of gains and of candidates |
| `Check.lean` | the tests, the walk (`explore`), `Explored`, `explored_of_checkP` (the walk is correct with respect to `Explored`) |
| `Lemmas.lean`, `Step.lean`, `Count.lean` | the kernel code in terms of lists; what a step does (`cand_spec`); the data of a vertex; the loop of the bound (`setGain_spec`) |
| `GainTable.lean` | the table of gains is right (`tab_sound`): an evaluation of all entries against all later types of a vertex |
| `Reach.lean` | well formed graphs; below a graph its final faces persist, a vertex without nonfinal faces keeps its faces, the number of faces at a vertex does not decrease (`reach_facts`) |
| `Weights.lean`, `TameDef.lean`, `Dual.lean` | weights of faces; `Tame`; a final graph with a dual solution is not tame (`dual_sound`) |
| `Sound.lean` | `kill_sound`, `bound_core`, `skip_sound`, and `explored_sound`: every tame final graph below an explored graph is isomorphic to a graph of the list |
| `Seed.lean`, `Claim.lean` | the seeds are well formed; `classification` |
| `ArchNum.lean`, `Refuted.lean` | the number of a graph given by its faces; `tame_refuted` |
| `certgen/tamegen.py` | the search with the tags, the dual solutions (exact simplex), the isomorphisms (canonical forms), a replay of every part of a certificate, the modules; `tamedbg.py`: one statement for every tag of a part |

**The search in numbers.** It is the search of `explore/lean_feasibility/tame/tame_ref.py` without the
normalization of the seed (so no symmetry argument is needed): 29,145, 806,783, 7,355,017 and 1,206,573
graphs for `M = 3, 4, 5, 6` (9,397,518 in all), 569,957 final graphs: 358,172 isomorphisms onto the list,
4,230 dual solutions, 207,555 graphs with fewer than 13 vertices; 14.7 million vertices without a completion,
18.2 million bounds, 8.4 million bounds for a size. The certificates are 183,931 theorems in 1,174 modules
(429 MB): 19.2 CPU-h of kernel time, at most 1 GB a process (the tree above the units of the series 5:
2.3 GB). The link to the graphs of the linear programs (`Gen/Link*.lean`, 19,482 evaluations): 0.5 CPU-h.

**What (C2) does not contain.** The completeness of the generation: every tame plane graph is isomorphic to a
final graph that arises from a seed, for the choice of face and vertex of `Basic.lean` (the first shortest
nonfinal face, its first vertex with the most faces). The text cites the completeness theorem of the Isabelle
development of Nipkow, Bauer and Schultz, which is stated for their choice (the vertex of least height); that
the choice does not matter is part of that theory and not proved here. `Tame` has the conditions of Definition
`tame` on the numbers of vertices and faces at a vertex and on the weights; the shape of the graph is the
business of the generation. The completeness is Lean verified separately, for the choice of `Basic.lean`
(`Kepler.Complete.PMap.completeness`, `Kepler/Complete/`), so the proof does not need the Isabelle theorem.

## Runs

On the server (`Kepler-Verification/Lean`), 3 December 2026:

1. (C1) `scripts/phase_T.sh`, `phase_I.sh`, `phase_C.sh`: ended 18:40. All certificate files passed. The trees
   of the entries 107 and 197 first failed to compile (the code generator ran out of its limit on a tree of
   one megabyte; it is `noncomputable` now) and were rebuilt (`work/build_T4.log`). `work/summary_C1.txt`.
2. (C3) `scripts/phase_LP.sh`: ended 18:21, `work/build_LP.log`, no failure.
3. (C2) `scripts/phase_tame.sh`: started 18:45. The kernel rejected two parts of the first run. Every single
   tag of such a part passes (`certgen/tamedbg.py`); the defect was in the format of the certificate: a tag
   "the sizes from `n` on are skipped" of a graph was read as a tag of the last graph below it when that graph
   has no candidate of the size `n`. `tamegen.py` now writes such a skip candidate by candidate (17 places in
   9.4 million graphs) and replays every part with a mirror of the walk of Lean before it writes it. Restarted
   at 19:07 for the changed modules (`TAME_KEEP=1`), ended 21:28: no failure (`work/build_tame.log`; first
   run: `work/build_tame_run1.log`). `scripts/phase_tame_final.sh` then built `Kepler.Tame.Refuted` and wrote
   `work/summary_C2.txt`. One module (`U5_09_0003`) was being compiled when the first run was stopped and has
   no line in the logs; it was compiled again separately and the result is identical byte for byte.

Defects that the runs found and that are repaired: `build.py` read only the first 20 kB of the imports of a
module; the elaborator ran out of its limit when joining the parts of large trees (`Parts.lean` now); the code
generator on large literals (above); the ambiguous tag of (C2) (above). No certificate of (C1) or (C3) was
wrong.

## Build

On a machine with the toolchain of `lean-toolchain` (elan), Python 3 and xz, from a checkout of the repository:

```
cd Lean
lake exe cache get               # the compiled files of Mathlib, at the revision of lake-manifest.json
bash scripts/rerun.sh            # everything below, with JOBS compilations at a time (default: all processors)
```

`scripts/rerun.sh` runs these steps (`scripts/build.py` compiles without lake and writes into `build/`):

```
python3 certgen/mkextra.py                               # extra_table.txt, corner_table.txt
python3 certgen/ineqgen.py probs work                    # (C1): the problems of the search
tar xJf certs/nl_trees.tar.xz -C work                    # (C1): the trees (or certgen/search_all.sh work p0
                                                         #   -maxnodes 200000, the search with nlsearch.c)
bash scripts/phase_T.sh; bash scripts/phase_I.sh         # (C1): modules, kernel run, statements
python3 certgen/cornergen.py probs work                  # (C1): the statements of the corner cases
bash scripts/phase_C.sh                                  # (C1): the corner cases
python3 certgen/lpgen.py data Kepler/LP/Data.lean        # (C3): the data of the model
bash scripts/phase_LP.sh                                 # (C3): modules from the certificates, kernel run
python3 certgen/tamegen.py data Kepler/Tame              # (C2): the list as numbers, the tables
bash scripts/phase_tame.sh                               # (C2): the search, its modules, kernel run
python3 certgen/tamegen.py all Kepler/Tame/Gen           # (C2): the module that collects the four series
python3 certgen/tamegen.py link Kepler/Tame/Gen          # (C2), (C3): the graphs of the list are those of (C3)
bash scripts/phase_tame_final.sh                         # `Kepler.Tame.Refuted`, work/summary_C2.txt
python3 certgen/tamegen.py linkok Kepler/Tame/Gen        # the list graphs pass `listOK` (Tame/Gen/LinkOK*.lean)
python3 scripts/build.py Showcase Showcase_WithProofs    # the analytic part, `Kepler.kepler`, Theorems 1 and 2
```

On the server of the runs the phases ran under `../run16` (a set of 16 processors and a cap on the memory, which
the scripts use unless `KEPLER_RUN` is set) with the numbers of jobs written in them.

Modules with many kernel theorems are compiled with one thread (`LEAN_NUM_THREADS=1`) and
`set_option Elab.async false`: the memory of a kernel evaluation is then returned before the next one.

`lakefile.toml` and `lake-manifest.json` fix the revision of Mathlib, the only dependency.
