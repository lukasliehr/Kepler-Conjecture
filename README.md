# The Kepler conjecture

This repository contains a condensed, self-contained proof of the Kepler conjecture, in the
revised form of Hales's proof developed in the Flyspeck project, together with independent
computer certificates for its computational part.  The folder [Lean](Lean) is a Lean 4
formalization of the whole proof: `Kepler.kepler : KeplerConjecture` is checked by the Lean kernel
down to the three standard axioms (see [Lean verification status](#lean-verification-status)).

![The twelve balls that touch a ball in the face-centred cubic packing, radially projected to the sphere: a plane graph with 8 triangles and 6 squares.](Visualization/fcc_contact_graph.svg)

## The theorem

A *packing* is a set $V\subset\mathbb{R}^3$ with $\lvert u-v\rvert\ge 2$ for all distinct
$u,v\in V$: the centres of non-overlapping balls of radius $1$.  For $r>0$ let $\delta(V,r)$ be
the fraction of the ball $B(0,r)$ covered by the balls of radius $1$ centred at $V$.

**Theorem (Kepler conjecture).** For every packing $V$ there is a constant $c=c(V)$ such that

```math
\delta(V,r)\le\frac{\pi}{\sqrt{18}}+\frac{c}{r}\qquad\text{for all }r\ge1 .
```

In particular no packing is denser than the face-centred cubic packing, whose density is
$\pi/\sqrt{18}$.

## The proof

The proof is in [AnalyticArguments/kepler.pdf](AnalyticArguments/kepler.pdf) (43 pages,
source [AnalyticArguments/kepler.tex](AnalyticArguments/kepler.tex)).  It follows Hales's proof
in the form of *Dense Sphere Packings* and the Flyspeck project, with Marchal's cell
decomposition:

1. **Reduction to finitely many balls** (Sections 3–5).  Space is cut into Marchal cells; cell and
   cluster inequalities reduce the density bound to the *main estimate*
   $\sum_{w}L(\lvert w-v\rvert/2)\le 12$ for the neighbours $w$ of a ball $v$.
2. **Contravening packings** (Section 6).  A counterexample gives a packing of 13 to 15 points in
   an annulus whose radial projection is a plane graph with convex faces and total weight
   $\sum_F\tau(F)<1.541$.
3. **Local estimates** (Sections 7–8).  Lower bounds for $\tau$ on faces with up to six vertices,
   and at the nodes, make the graph *tame*.
4. **Finite search** (Sections 8–9).  The tame graphs are enumerated (19,482 up to isomorphism),
   and for each of them a tree of linear programs is infeasible.

Every step is proved in the text except three explicit computations, (C1)–(C3), which are
established by the certificates of this repository.  Statements that combine several entries of
the inequality list are derived from the entries in the text (Sections 5, 8 and 9).

## The certificates

| Item | Statement | Size | Checked by |
| --- | --- | --- | --- |
| (C1) [Nonlinear inequalities](Certificates/NonlinearInequalities) | 23,237 cases of the Flyspeck inequality list, 11 sharp cases and 3 auxiliary computations, each a statement $\forall x\in B: f_1(x)<0\vee\cdots$ on a box | 546 certificate files, 62 MB; 1.46·10⁹ boxes | `nlcheck` (C, interval arithmetic with outward rounding); `prepcheck.py`, `ox3q1h.py` |
| (C2) [Tame graphs](Certificates/TameGraphs) | every tame plane graph is one of 19,482 explicit graphs; the node bounds of the tameness definition | 19,482 canonical codes | `tamegen`, `archcanon`, `archcheck` (C); `nodelp.py` (exact) |
| (C3) [Linear programs](Certificates/LinearPrograms) | for each of the 19,482 graphs, every branch of a case tree has an infeasible linear program | 35,606 LPs, 10,221 splits, 23 MB | `lpcheck.py` (exact rational Farkas certificates); `lpfamcheck.py` |

All programs were written for this project; the checkers share no code with Flyspeck.  The input
data — the inequality list, the archive of tame graphs and the linear programming model — are
taken from the Flyspeck repository (commit `32948714`, MIT licence, see
[Certificates/FLYSPECK_LICENSE.txt](Certificates/FLYSPECK_LICENSE.txt)).

## Lean verification status

The folder [Lean](Lean) is a Lean 4 formalization of the proof.  *Lean verified*
means: proved in Lean (Mathlib) and checked by the Lean kernel down to the three standard axioms
`propext`, `Classical.choice`, `Quot.sound`, with no `sorry` and no `native_decide`; the large
computations are evaluated by the kernel itself (`decide +kernel`).  Details, file lists and
measurements: [Lean/README.md](Lean/README.md).

**The Kepler conjecture is Lean verified.**  Its statement is
[Lean/Kepler/Statement.lean](Lean/Kepler/Statement.lean) (`Kepler.KeplerConjecture`, Theorem 1.1 of the text: for
every packing `V` of unit balls there is a constant `c` with `density V r ≤ π / √18 + c / r` for all `r ≥ 1`), and

```lean
theorem Kepler.kepler : KeplerConjecture
```

([Lean/Kepler/Final.lean](Lean/Kepler/Final.lean)) depends only on `propext`, `Classical.choice`, `Quot.sound`
(`#print axioms Kepler.kepler`).  It is built on the server of the runs in `Kepler-Verification/Lean`, the copy with
the generated certificate modules of (C1), (C2), (C3) (`scripts/sync.sh`, then `python3 scripts/build.py
Kepler.Final`).  Where the formalization had to go beyond the text, this is recorded in the table below and in
[Lean/README.md](Lean/README.md) (mainly Section 7: the minimizers with straight vertices, which the text treats only
briefly, and a few missing side conditions).

What has to be trusted is the Lean kernel and the statement: the definitions `IsPacking`, `density` and
`KeplerConjecture` of [Lean/Kepler/Statement.lean](Lean/Kepler/Statement.lean), on Mathlib's Euclidean space,
Lebesgue measure and balls.  The C and Python checkers of [Certificates](Certificates) are not used, since the kernel
evaluates the certificates itself.  The statement measures the density by volume, as Theorem 1.1 of the text does.
The formal statement of Flyspeck (HOL Light, 2014) counts centres instead,
$\lvert V\cap B(0,r)\rvert\le\pi r^3/\sqrt{18}+c\,r^2$.  The two forms are equivalent: the balls near the sphere of
radius $r$ change both sides by $O(r^2)$.

| Part of the proof | Lean status |
| --- | --- |
| (C1) nonlinear inequalities | **Lean verified**: the 823 statements of the prepared list and the 5 corner cases of the sharp inequalities, each a theorem (statements: [Lean/Kepler/Ineq/Statements.lean](Lean/Kepler/Ineq/Statements.lean)); 34.5 CPU-hours of kernel time. Not in Lean, and not needed: the bookkeeping that Flyspeck's 23,237 cases cover the entries (the Lean statements are the entries themselves). The computation of `ox3q1h.py` (Section 5) is a decision tree in Lean (row Sections 4–5). |
| (C2) tame graphs | **Lean verified for the graphs of the generation**: a tame graph produced by the plane-graph generation from one of the four seeds is isomorphic to one of the 19,482 listed graphs (`Kepler.Tame.classification`); 19.2 CPU-hours. That every tame plane graph is produced by the generation is Lean verified as well (`Kepler.Complete.PMap.completeness`), and so are the node bounds of `nodelp.py` (`Kepler.node_lp`). |
| (C3) linear programs | **Lean verified**: every one of the 19,482 graphs is refuted by its tree of linear programs (`Kepler.LP.lp_claim`); 1.8 CPU-hours.  (C2) and (C3) combined: `Kepler.Tame.tame_refuted`. |
| Section 3: reduction to a local inequality | **Lean verified**: the Kepler conjecture follows from a negligible fcc-compatible function on every saturated packing (Lemma `reduction`, `Kepler.kepler_of_G`), hence from the main estimate and the negligibility of `G` (`Kepler.kepler_of_main`). Lemma `count` (1) here, Lemma `count` (2) with Section 5 (`card_shell_le`). |
| Section 2: geometry of simplices, angles, spherical polygons | **Lean verified** as far as the proof uses it: Δ = 144 vol² and the dihedral angle equals the arctan formula `dihatn_x` of the list (Lemma `CM` (1), (3), `Kepler.dihV_eq_dihatn`); volumes in cylindrical coordinates; the solid angle of a dihedral wedge is twice its angle (`Kepler.solid_wedgeA`); Girard's formula for a trihedral cone (`Kepler.solid_triCone`); azimuth angles with their additivity and their relation to dihedral angles (`Kepler.azim_eq_dihV`, `Kepler.azim_add`). Lemma `poly-area` in cone form (`Kepler.poly_area`; proved by an integral in cylindrical coordinates and a layer-cake estimate instead of right spherical triangles and Jensen); spherical polygons as faces of plane graphs (Section 6 row). Lemma `girard` for convex spherical polygons: area Σ∠ − (k−2)π (`Kepler.ConvPoly.solid_wcone`) and perimeter ≤ 2π via the polar polygon (`Kepler.ConvPoly.perimeter_le`). Lemma `CM` (4) is proved where it is used (Computation `azim`, `crossdiag`, Lemma `5T1`). |
| Sections 4–5: Marchal cells, cell and cluster inequalities | **Lean verified**: Theorem `G` from Theorem `cluster` (Lemma `accounting` (2), Lemma `count` (2)), Lemma `2cell`, Theorem `cluster` (1), (2) with the case analysis of 5.6 (the configurations C₅,₃ and C₆,₃, which the computation of Step 1 does not exclude, are treated separately), and the cluster claims (Q1)–(Q7), (Q9)–(Q12) from the entries of (C1): `Kepler.negligibleG_of_entries : MarchalCells → Cells.EntriesQ → Cells.ClaimsOpen → NegligibleG`. **Section 4 is Lean verified** (`Lean/Kepler/Analytic/Marchal/`): the cells, Lemma `sqrt2` (`Kepler.Marchal.sqrt2_tet`), the volume of a tetrahedron, the cells overlap in measure zero (`Kepler.Marchal.cells_aedisjoint`), their vertex sets, the covering near a vertex, measurability and finiteness, the angle sums, the cell system of every packing (`Kepler.Marchal.cellSystem`), Lemma `gamma-formulas` (`Kepler.Marchal.shapes`), Lemmas `wedges` and `23cell` and the cluster data (`Kepler.Marchal.clusters`): **`Kepler.Marchal.marchalCells : MarchalCells`**. The four claims `TSKAJXY` (3 and 4 cells), (Q8), (Q13) are Lean verified from their entries (`Kepler.Cells.claimsOpen_of`; Eriksson's formula `Kepler.Cells.sol_eriksson`; the coverage of `ox3q1h.py` as a decision tree in Lean). |
| Section 6: the annulus, contravening packings, the plane graph | Lean verified: Lemma `reduce-annulus` (`Kepler.main_of_annulus`), Lemma `segment-triangle`, Lemma `planar` (`Kepler.pgraph_pre`); for admissible graphs: the rotation system, Lemma `empty-triangle` (`Kepler.ETHyp.empty_triangle`), Lemma `faces` (facial walks, their fans, convex faces with area Σ∠ − (k−2)π, disjoint interiors, covering of the sphere, angle sums 2π, Euler's formula `Kepler.GGraph.euler`); the weight τ and Lemma `target` (`Kepler.target`); Lemma `contravening` from Lemma `13-15` (`Kepler.exists_contravening`; the extremal packing minimizes a repulsion instead of the lexicographic choice of the text). Lemma `disks` (`Kepler.disks`, `Kepler.angle_ge_gdisk`). Lemma `13-15` (`Kepler.lemma1315`, from the entries of (C1) for Computation `alin`): the hull of the polar dual is an admissible graph, its normal cones contain the caps, Lemma `poly-area` and Euler's formula give `4π ≥ Σ reg(a_w, k_w)`. Section 6 is complete. |
| Section 7: the main estimate for faces | **Lean verified**: Theorem `main-local` for strictly convex local fans (statement `Kepler.MainLocal`; proved by `Kepler.main_local_of_open5` with all its hypotheses, assembled in `Lean/Kepler/Final.lean`); the faces of the plane graph are such local fans (`Kepler.face_lfan`); `τ` is additive under slicing (`Kepler.tauP_split`); part (1) for triangles (`Kepler.main_local_tri`, with the lateral motions of Computation `deform`: `Kepler.latG_hasDerivAt`); for quadrilaterals parts (5) and (1) (`Kepler.main_local_quad5`, `Kepler.main_local_quad1`: minimizers on a compact set of convex quadrilaterals, lateral motions, 4T1, 4T2), Lemma `4T3` (`Kepler.q4_T3`, with the five-point Cayley–Menger quadratic `Kepler.q4_cayley`), and part (4) (`Kepler.main_local_quad4`, with the straight vertices of 4M6 by a geometric lemma `Kepler.q4G` instead of the computations cited in the text) — **Theorem `main-local` for quadrilaterals is complete**. For pentagons and hexagons all cases with a diagonal ≤ 3.01 (slicing into smaller systems, 4M2–4M5, 5M1, 3T3–3T6): `Kepler.main_local_of_cores : … → MainLocal`, from the four core systems with all diagonals > 3.01 (`Kepler.Q4M7`, `Kepler.Q4M8`, `Kepler.P5M2`, `Kepler.P6M`). The terminal system `5T1` is Lean verified (`Kepler.p5T1`, from 22 entries: Ptolemy's inequality, slicing, τ > τ_d for the outer simplices, the table of the text). The reductions of the pentagon and hexagon cores to 5T1 and 6T1 by minimization are Lean verified: `Kepler.main_local_of_open : … → Q4M7 → Q4M8 → P6T1 → P5str → P5e → P6str → MainLocal`. Lemma `6T1` is Lean verified (`Kepler.p6T1`, from 43 entries: the central triangle and three outer simplices, the five regimes, Eriksson's formula for 𝒜 > 0, the 35 entries `7550003505 a b c`). The quadrilateral cores `4M8` (`Kepler.m78_q4M8`, with the straight vertices at a minimizer) and `P5e` (`Kepler.p5e`, Lemma `lateral motions` (3) for 5M2) are Lean verified: `Kepler.main_local_of_open5 : … → Q4M7 → Q4M8 → P6T1 → P5str → P6str → MainLocal`. The quadrilateral core `4M7` is Lean verified (`Kepler.m7_q4M7`, 22 entries; it needs 4M6 on the whole closed set, `Kepler.m7_q4M6c`, since a minimizer may have a straight vertex): **Theorem `main-local` for quadrilaterals is complete with all its cores**. Straight vertices at the minimizers (`P5str`, `P6str`): proved (one straight vertex `Kepler.p5One_ent`; two straight vertices of a pentagon `Kepler.p5twoR1`, `Kepler.p5n_R2` with the geometric facts `Kepler.p5i_geoD02`, `Kepler.p5g_01'`, `Kepler.p5g_23`; the hexagons: `Kepler.p6s_P6str`, with the hexagon cases with a diagonal 3.01 and with one or two opposite straight vertices `Kepler.p6s_caseI`, `Kepler.p6s_IIsep`; 6T1 for weakly convex hexagons `Kepler.p6T1w`). The text treats straight vertices only briefly (Lemma `straight vertices`); in particular it has no argument for two straight vertices of a pentagon. |
| Sections 8–9: tameness, the linear relations, link to (C1)–(C3) | **Lean verified** (with Theorem `main-local` of Section 7): Lemma `face-size` (`Kepler.face_size`); Computation `azim` from the entries of (C1) (`Kepler.tri_corner`, `Kepler.big_corner`, with Lemma `CM` (4) for the diagonal); the bounds of Computation `table` for triangles (`Kepler.tri_table`); the node bounds of Computation `table` (`Kepler.node_lp`, the computation of `nodelp.py` by dual certificates) and their application at the nodes of the plane graph (`Kepler.node_bounds`, given Theorem `main-local` and Lemma `quadtab`); Lemma `node-types` (`Kepler.deg_bounds`). Lemma `quadtab` (`Kepler.quadTab`, from the entries of (C1) and Theorem `main-local` (1)). **Theorem `tame`** for the plane map of a contravening packing (`Kepler.contravening_tameH`) and the link to (C2): a contravening packing gives a tame final graph of the generation (`Kepler.contravening_final`). **Section 9** (`Kepler.S9.lp_not_realized`): a contravening packing realizes no graph of the list whose linear programs are refuted — the realization of the branches, the deductions and splits of (C3), and all rows (L1)–(L5) at the geometric point, the 121 inequality families from their entries of (C1) (generated by `Lean/certgen/s9/`); and the link from the classification (`Kepler.realizes_of_final`: `isoOK`, `archNum`, the mirror image). The final assembly (`Kepler.kepler_of_open`, `Lean/Kepler/Final.lean`): with `Kepler.Tame.tame_refuted_ok` (`tame_refuted` plus the bounds `listOK` of the list graphs, kernel-checked in `Kepler/Tame/Gen/LinkOK*.lean`, written by `certgen/tamegen.py linkok`). Lean verified in addition: **the completeness of the generation** (`Kepler.Complete.PMap.completeness`, `tame_final`, `Kepler.Complete.Geom.tame_final_geom`): every tame plane map with at most 15 vertices arises in the generation, with a Jordan curve theorem for plane maps (`sjct`); with `Kepler.Tame.classification` and `Kepler.Tame.tame_refuted` this covers all tame plane graphs. |

## Repository layout

| Path | Contents |
| --- | --- |
| [AnalyticArguments](AnalyticArguments) | The proof (TeX and PDF): all arguments, the precise statements of the computations, and the derivations of the combined statements from the inequality list. |
| [Certificates](Certificates) | Programs, input data, certificates and results of the three computations (C1)–(C3), one folder each, with READMEs describing formats and reruns. |
| [Visualization](Visualization) | The figure above and the program that writes it. |
| [Lean](Lean) | The Lean 4 project: the formalization of the whole proof (`Kepler.kepler`), the checkers in the Lean kernel for (C1)–(C3) with their soundness proofs, and the generators of the kernel certificates. |

## Reproducing

The text compiles with `pdflatex` (run twice in `AnalyticArguments/`).  The certificates were
produced and checked on a Linux server with at most 16 cores and 30 GB of memory; each folder's
README gives the commands.  Checking alone takes about 53 CPU hours for (C1) (about 6 hours on
16 cores), about 1.5 hours on 16 cores for the generation in (C2), and a few hours for (C3).
The C programs need only a C compiler and `libm`; the Python checkers need Python 3 and its
standard library.
