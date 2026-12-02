# AnalyticArguments

The proof of the Kepler conjecture.

| File | Contents |
| --- | --- |
| [kepler.pdf](kepler.pdf), [kepler.tex](kepler.tex) | The complete proof: the analytic arguments, the precise statements of the three computations (C1)–(C3), and the derivations of the statements that combine several entries of the inequality list. |
| [sections](sections) | The ten sections of `kepler.tex`. |

| Section | Contents |
| --- | --- |
| 1 Introduction | The theorem, the structure of the proof, the computations (C1)–(C3), constants. |
| 2 Geometry | Cayley–Menger formulas, dihedral and solid angles, spherical polygons. |
| 3 Reduction | From the density to fcc-compatible functions. |
| 4 Marchal cells | The cell decomposition and the functional $\gamma$. |
| 5 Cell and cluster inequalities | The accounting, the cluster inequality, and (Section 5.8) the derivation of Computations `tskajxy` and `cluster` from the entries of the list. |
| 6 Annulus | Contravening packings and their plane graph; a self-contained proof that its faces are convex polygons (Lemma `faces`). |
| 7 Local estimates | Lower bounds for the weight $\tau$ of faces with 3 to 6 vertices, reduced to terminal computations. |
| 8 Tame graphs | Tameness of the graph, the node bounds (Lemma `quadtab`, program `nodelp.py`), the classification. |
| 9 Linear programs | Pieces, linear relations, branching, the infeasibility of all branches. |
| 10 Certificates | How the computations were done and checked. |

Compile with `pdflatex kepler.tex` (twice).
