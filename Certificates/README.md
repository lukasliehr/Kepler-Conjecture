# Certificates for the computer-assisted part of `kepler.pdf`

The proof in `kepler.tex` uses a computer at exactly three places (Section 1.3 of the text,
items (C1)–(C3)).  Each item has its own folder with programs, input data, certificates and
results.  All programs were written for this project; the input data (inequality list, archive
of tame graphs, linear programming model) come from the Flyspeck repository
<https://github.com/flyspeck/flyspeck> (MIT licence).

| item | folder | statement in the text | verified by |
|------|--------|-----------------------|-------------|
| (C1) nonlinear inequalities | [`NonlinearInequalities/`](NonlinearInequalities) | every Computation labelled by a Flyspeck identifier | `nlcheck` (C, interval arithmetic), `prepcheck.py`, `ox3q1h.py` |
| (C2) tame graphs | [`TameGraphs/`](TameGraphs) | Computations `classification`, `table` (Section 8) | `tamegen`, `archcanon`, `archcheck` (C), `nodelp.py` |
| (C3) linear programs | [`LinearPrograms/`](LinearPrograms) | Computation `lp` (Section 9) | `lpcheck.py` (Python, exact rationals), `lpfamcheck.py` |

## Status

* **(C1)** done.  All 23,237 cases of the prepared list are verified by `nlcheck`, and so are the
  11 sharp cases and the computations `crossdiag delta`, `fixed delta` and `outer signs`.  The
  checker accepts all 546 certificate files.  The search examined 1.46e9 boxes in about 171 CPU
  hours, counting discarded first attempts.  Compressed, the certificates take 62 MB.
  `prepcheck.py` confirms that the verified cases of each of the 807 identifiers prove its entry
  (body on base box), and `ox3q1h.py` checks the 46 records used in the cluster inequality.
* **(C2)** done: the generator finds 8 + 1,142 + 15,961 + 2,371 = 19,482 tame graphs (seed faces
  with 3, 4, 5, 6 vertices).  All of them are in the Flyspeck archive, and they are exactly the
  archive graphs that satisfy the conditions of the text.  `nodelp.py` verifies the node bounds
  b(p,q) and the other node statements of Computation `table` exactly.
* **(C3)** done: `lpcheck.py` verifies exact Farkas certificates for all 19,482 graphs: 35,606
  LPs at the leaves of case trees with 10,221 splits in total, and no failures.
  `lpfamcheck.py` confirms that each of the 121 inequality families of the LP model is the entry
  of the list with its identifier (or one of the statements derived in the text).

## Scope

The text quotes the entries of the inequality list by identifier, in the form of
`NonlinearInequalities/prep/prep_table.txt.xz` (identifier, base box, body).  Statements of the text that
combine several entries (Sections 5, 8 and 9: TSKAJXY, the cluster items, the quadrilateral
inequalities, the node bounds) are derived there from the entries.  The bodies use the function
names of Flyspeck (`azure/flyspeck-nat/definitions.hl`), which `ineqfront.py` translates into
expression trees; for instance gamma_4 appears as `vol + 8 m1 - sum_e chi(y_e) dih_e` (Section 10
of the text).  That an entry's body is the function named in the text is checked by reading, not
by a program.

## Running the programs

Everything was compiled and run on a Linux server with at most 16 cores (`taskset -c 0-15`) and
well under 30 GB of memory.  The C compiler used was the clang of the Lean toolchain:

```
T=$HOME/.elan/toolchains/leanprover--lean4---v4.33.0
$T/bin/clang -O2 -ffp-contract=off -fno-fast-math -isystem $T/include/clang <file>.c -o <prog> -lm
```

Any C99 compiler works; `-ffp-contract=off` and `-fno-fast-math` keep the IEEE semantics on which
the outward rounding of `nlcheck` relies.  Each folder's README gives the commands.
