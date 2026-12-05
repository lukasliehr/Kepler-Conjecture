# The Kepler conjecture

This repository contains a formalization in Lean 4 of Hales's proof of the Kepler conjecture developed in the
Flyspeck project, together with independent computer certificates for its computational part, computed with
programs written in C and Python.

![A pyramid of 55 balls of the face-centred cubic packing, rotating about its vertical axis: five square layers of 25, 16, 9, 4 and 1 balls, every ball of an upper layer resting in the hollow between four balls of the layer below.](Visualization/fcc-pyramid.svg)

## The theorem

**Theorem 1** (Hales, *A proof of the Kepler conjecture*, Ann. of Math. 162 (2005)). No packing of congruent balls
in Euclidean three space has density greater than that of the face-centered cubic packing.  This density is
$\pi/\sqrt{18}\approx 0.74$.

**Theorem 2** (Hales, *Dense Sphere Packings: A Blueprint for Formal Proofs*, Cambridge University Press (2012)).
For every packing of unit balls in Euclidean three space there is a constant $c$ such that for all $r\ge1$ the
balls cover at most the fraction $\pi/\sqrt{18}+c/r$ of the ball of radius $r$ about the origin.

<table><tr><td>

**Dependencies:** The proofs of Theorems 1 and 2 in
[Lean/Showcase_WithProofs.lean](Lean/Showcase_WithProofs.lean) compile and depend only on `propext`,
`Classical.choice` and `Quot.sound`.

</td></tr></table>

## The Lean theorems

`kepler_conjecture` and `kepler_conjecture_quantitative` are the Lean formulations of Theorems 1 and 2.  The
following declarations are from [Lean/Showcase.lean](Lean/Showcase.lean), which contains all definitions that the
statements use and imports only Mathlib.

```lean
/-- Three-dimensional Euclidean space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A packing of congruent balls of radius `R`, given by the set `V` of their centres: distinct centres have
distance at least `2R`, so the open balls `B(v, R)`, `v ∈ V`, are disjoint. -/
def IsBallPacking (R : ℝ) (V : Set R3) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, u ≠ v → 2 * R ≤ dist u v

/-- The density of the packing in the ball `B(x, r)`: the fraction of the volume of `B(x, r)` that the balls
`B(v, R)`, `v ∈ V`, cover. Here `volume` is the Lebesgue measure and `ball x r` is the open ball. -/
def ballDensity (R : ℝ) (V : Set R3) (x : R3) (r : ℝ) : ℝ :=
  (volume (ball x r ∩ ⋃ v ∈ V, ball v R)).toReal / (volume (ball x r)).toReal

/-- The density of the packing: the upper limit of its density in `B(x, r)` as `r → ∞`. The values of
`ballDensity` lie in `[0, 1]`, so `limsup` is the usual upper limit. -/
def packingDensity (R : ℝ) (V : Set R3) (x : R3) : ℝ :=
  limsup (ballDensity R V x) atTop

/-- The face-centred cubic packing of balls of radius `R`: the centres `R √2 (a, b, c)` with `a, b, c ∈ ℤ` and
`a + b + c` even. Here `!₂[x, y, z]` is the point of `R3` with coordinates `(x, y, z)`. -/
def fcc (R : ℝ) : Set R3 :=
  {p | ∃ a b c : ℤ, Even (a + b + c) ∧ p = (R * √2) • !₂[(a : ℝ), b, c]}

/-- **Theorem 1** (Hales, *A proof of the Kepler conjecture*, Ann. of Math. 162 (2005)). -/
theorem kepler_conjecture :
    (∀ R : ℝ, 0 < R → IsBallPacking R (fcc R)) ∧
    (∀ R : ℝ, 0 < R → ∀ x : R3, Tendsto (ballDensity R (fcc R) x) atTop (𝓝 (π / √18))) ∧
    (∀ R : ℝ, 0 < R → ∀ V : Set R3, IsBallPacking R V → ∀ x : R3,
      packingDensity R V x ≤ packingDensity R (fcc R) x)

/-- **Theorem 2** (Hales, *Dense Sphere Packings: A Blueprint for Formal Proofs*, Cambridge University Press
(2012)). -/
theorem kepler_conjecture_quantitative :
    ∀ V : Set R3, IsBallPacking 1 V →
      ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r → ballDensity 1 V 0 r ≤ π / √18 + c / r
```

Theorem 2 is the form in which the text proves the Kepler conjecture (Theorem 1.1 of the text).  It is the
stronger statement: Theorem 1 follows from it by scaling and by counting the points of the face-centred cubic
lattice in a ball (Corollary 1.2 of the text).

- [Lean/Showcase.lean](Lean/Showcase.lean): the definitions and the statements of Theorems 1 and 2, with `sorry`
  in place of the proofs.  Mathlib is its only import.
- [Lean/Showcase_WithProofs.lean](Lean/Showcase_WithProofs.lean): the same definitions and the same statements
  with the complete proofs, followed by a test of their axioms.  Lean checks there that the statements are, by
  definition, those of the proof, `Kepler.KeplerConjectureHales` and `Kepler.KeplerConjecture`.
- [Lean/comparator.json](Lean/comparator.json): Comparator configuration for the two theorems and their
  definitions in the two showcase files.

What is verified, part by part, and what has to be trusted: [STATUS.md](STATUS.md).

## The proof

The proof is in [AnalyticArguments/kepler.pdf](AnalyticArguments/kepler.pdf) (50 pages,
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
| [Visualization](Visualization) | The animation above, an SVG file of 54 kB, and the program that writes it. |
| [STATUS.md](STATUS.md) | What the Lean formalization verifies, part by part of the proof. |
| [Lean](Lean) | The Lean 4 project: the showcase files with Theorems 1 and 2, the formalization of the whole proof, the checkers in the Lean kernel for (C1)–(C3) with their soundness proofs, and the generators of the kernel certificates. |

## Reproducing

The text compiles with `pdflatex` (run twice in `AnalyticArguments/`).  The certificates were
produced and checked on a Linux server with at most 16 cores and 30 GB of memory; each folder's
README gives the commands.  Checking alone takes about 53 CPU hours for (C1) (about 6 hours on
16 cores), about 1.5 hours on 16 cores for the generation in (C2), and a few hours for (C3).
The C programs need only a C compiler and `libm`; the Python checkers need Python 3 and its
standard library.
