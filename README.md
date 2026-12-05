# The Kepler conjecture

This repository contains a condensed, self-contained proof of the Kepler conjecture, in the
revised form of Hales's proof developed in the Flyspeck project, together with independent
computer certificates for its computational part.  The folder [Lean](Lean) is a Lean 4
formalization of the whole proof: the Kepler conjecture, in the form stated by Hales, is checked by the
Lean kernel down to the three standard axioms (details in [STATUS.md](STATUS.md)).

![The twelve balls that touch a ball in the face-centred cubic packing, radially projected to the sphere: a plane graph with 8 triangles and 6 squares.](Visualization/fcc_contact_graph.svg)

## The theorem

Hales, *A proof of the Kepler conjecture*, Ann. of Math. 162 (2005), Theorem 1.1:

> **The Kepler conjecture.** No packing of congruent balls in Euclidean three space has density greater
> than that of the face-centered cubic packing.  This density is $\pi/\sqrt{18}\approx 0.74$.

Precisely: a packing of congruent balls of radius $R>0$ is given by the set $V\subset\mathbb{R}^3$ of their
centres, with $\lvert u-v\rvert\ge 2R$ for all distinct $u,v\in V$.  Its density in the ball $B(x,r)$ is the
fraction $\delta_R(V,x,r)$ of $B(x,r)$ covered by the balls $B(v,R)$, $v\in V$, and the density of the packing
is the upper limit $\limsup_{r\to\infty}\delta_R(V,x,r)$.  The face-centred cubic packing has the centres
$R\sqrt2\,\{(a,b,c)\in\mathbb{Z}^3 : a+b+c\text{ even}\}$, and its density in $B(x,r)$ tends to $\pi/\sqrt{18}$.
The theorem says that every packing has density at most $\pi/\sqrt{18}$, for every radius $R$ and every centre $x$.

## The Lean theorem

This statement is Lean verified: `Kepler.kepler_conjecture` ([Lean/Kepler/Main.lean](Lean/Kepler/Main.lean))
is checked by the Lean kernel and depends only on the three standard axioms (`#print axioms
Kepler.kepler_conjecture` gives `[propext, Classical.choice, Quot.sound]`).  The statement, from
[Lean/Kepler/StatementHales.lean](Lean/Kepler/StatementHales.lean), with `R3 = EuclideanSpace ℝ (Fin 3)` and
`volume` the Lebesgue measure:

```lean
/-- A packing of congruent balls of radius `R`, given by the set `V` of their centres: any two centres have
distance at least `2R`, that is, the open balls `B(v, R)`, `v ∈ V`, are disjoint. -/
def IsBallPacking (R : ℝ) (V : Set R3) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, u ≠ v → 2 * R ≤ dist u v

/-- The density of the packing in the ball `B(x, r)`. -/
noncomputable def ballDensity (R : ℝ) (V : Set R3) (x : R3) (r : ℝ) : ℝ :=
  (volume (ball x r ∩ ⋃ v ∈ V, ball v R)).toReal / (volume (ball x r)).toReal

/-- The density of the packing: the upper limit of its density in `B(x, r)` as `r → ∞`. -/
noncomputable def packingDensity (R : ℝ) (V : Set R3) (x : R3) : ℝ :=
  limsup (ballDensity R V x) atTop

/-- The face-centred cubic packing: the centres `R √2 (a, b, c)` with `a, b, c ∈ ℤ` and `a + b + c` even. -/
def fcc (R : ℝ) : Set R3 :=
  {p | ∃ a b c : ℤ, Even (a + b + c) ∧ p = (R * Real.sqrt 2) • WithLp.toLp 2 ![(a : ℝ), b, c]}

/-- **The Kepler conjecture** as stated by Hales. -/
def KeplerConjectureHales : Prop :=
  (∀ R : ℝ, 0 < R → IsBallPacking R (fcc R)) ∧
  (∀ R : ℝ, 0 < R → ∀ x : R3, Tendsto (ballDensity R (fcc R) x) atTop (𝓝 (Real.pi / Real.sqrt 18))) ∧
  (∀ R : ℝ, 0 < R → ∀ V : Set R3, IsBallPacking R V → ∀ x : R3,
    packingDensity R V x ≤ packingDensity R (fcc R) x)

theorem Kepler.kepler_conjecture : KeplerConjectureHales
```

The three parts say: the face-centred cubic arrangement is a packing; its density in `B(x, r)` tends to
`π / √18`; and no packing of congruent balls has a larger density, for every radius `R` and every centre `x`.
The values of `ballDensity` lie in `[0, 1]`, so `limsup` is the usual upper limit.

The text proves the theorem in the quantitative form of Hales and the Flyspeck project (Theorem 1.1 of the
text): for unit balls and $x=0$ there is a constant $c=c(V)$ such that
$\delta_1(V,0,r)\le\pi/\sqrt{18}+c/r$ for all $r\ge1$.  This form is Lean verified as well,
`Kepler.kepler : KeplerConjecture` ([Lean/Kepler/Statement.lean](Lean/Kepler/Statement.lean),
[Lean/Kepler/Final.lean](Lean/Kepler/Final.lean)).  Hales's statement follows from it by scaling and by
counting the points of the face-centred cubic lattice in a ball (`Kepler.hales_of_kepler`, Corollary 1.2 of the
text).

What is verified, part by part, and what has to be trusted: [STATUS.md](STATUS.md).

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

## Repository layout

| Path | Contents |
| --- | --- |
| [AnalyticArguments](AnalyticArguments) | The proof (TeX and PDF): all arguments, the precise statements of the computations, and the derivations of the combined statements from the inequality list. |
| [Certificates](Certificates) | Programs, input data, certificates and results of the three computations (C1)–(C3), one folder each, with READMEs describing formats and reruns. |
| [Visualization](Visualization) | The figure above and the program that writes it. |
| [STATUS.md](STATUS.md) | What the Lean formalization verifies, part by part of the proof. |
| [Lean](Lean) | The Lean 4 project: the formalization of the whole proof (`Kepler.kepler`), the checkers in the Lean kernel for (C1)–(C3) with their soundness proofs, and the generators of the kernel certificates. |

## Reproducing

The text compiles with `pdflatex` (run twice in `AnalyticArguments/`).  The certificates were
produced and checked on a Linux server with at most 16 cores and 30 GB of memory; each folder's
README gives the commands.  Checking alone takes about 53 CPU hours for (C1) (about 6 hours on
16 cores), about 1.5 hours on 16 cores for the generation in (C2), and a few hours for (C3).
The C programs need only a C compiler and `libm`; the Python checkers need Python 3 and its
standard library.
