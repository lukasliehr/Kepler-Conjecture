# (C3) Linear programs

## Programs (`src/`)
* `lpmodel.py`: builds the linear program of a graph and a branch, as rows `a.z >= b` with exact
  rational coefficients and a box for the variables.  It transcribes `flyspeck_model/head.mod`
  (index sets and basic constraints) by hand and parses the 121 inequality families of
  `flyspeck_model/body.mod` automatically.  pi, sol0, sqrt 8 and rho(2.18) are replaced by
  rational enclosures in the valid direction; `check_constants()` verifies the enclosures with
  60-digit arithmetic.  Not used: the family `3862621143 revised`.
  The head constraint `crossdiag` (Section 9 of the text) is added only for graphs whose
  certificate is marked `crossdiag`.  The families `4240815464 a` and `9563139965D` are Lemma
  quadtab and Theorem main-local(5) of the text, and every other family carries the identifier
  of an entry of the verified list (checked by `lpfamcheck.py`; head constraints `5691615370` and
  `8673686234` are entries as well).
* `lpbranch.py`: archive reader, initial branch, the split rules `F` (face alternatives),
  `T` (triangle small/big), `N` (node at 2.18), `M` (node at 2.36), `E` (edge at 2.25), the
  deductions (`propagate`), and the exact Farkas test `check_leaf`.
* `lpsolve.c`: floating point simplex.  It only proposes multipliers or a feasible point.
* `lpdriver.py`: depth-first search for the certificate of one graph.
* `lprun.py`: runs `lpdriver` on a list of graphs, split across workers.
* `lpcheck.py`: **the checker**.  It uses only `lpmodel.py`, `lpbranch.py` and Python's
  `fractions`.
* `lpfamcheck.py`: compares each of the 121 families of `body.mod` with the entry of the list that
  carries its identifier (bodies taken from `../NonlinearInequalities/prep/prep_table.txt.xz`), as exact linear
  forms over Q(pi, sol0, sqrt8).  Result (`results/lpfamcheck_output.txt`): 83 families agree
  exactly, 32 agree after exchanging the two neighbours of the corner (y2<->y3, y5<->y6, the entry's
  box being symmetric), 3 agree with the first alternative of an entry whose second alternative
  (perimeter < 6.25) is excluded by the kind of the family, and 3 are not list entries:
  `4240815464 a` (Lemma quadtab of the text), `9563139965D` (Theorem main-local(5)) and
  `3862621143 revised` (not used).  No failures.  The families with a fixed diagonal
  (y4 = 2.52, sqrt 8 or 3) are justified in Section 9 of the text with the computations
  `../NonlinearInequalities/cdelta/fdelta.*` and `cdelta.*`.

## Certificate format (`certs/*.cert.xz`)
For each graph, in preorder:
```
G <archive hash>
S <rule>                 split; then the certificates of the children in order
L <row>:<multiplier> ...  leaf: integer Farkas multipliers of the rows of lpmodel.build
X                        leaf: the deductions give a contradiction
```

## Results
* `data/tame_hashes.txt`: the 19,482 graphs (archive hashes), taken from
  `../TameGraphs/results/arch_check.txt`; `data/lp_pNN.txt`: the 16 parts.
* `results/search_logs.txt`: logs of the search runs (`index hash OK/FAIL lps= time=`; the
  counts include feasible intermediate LPs; FAIL lines are attempts later superseded).
* `results/lpcheck_output.txt`, `results/summary.txt`: the checker output.

**Result.**  `lpcheck.py` accepts the certificates of all 19,482 graphs (`results/summary.txt`).
They contain 35,606 infeasible LPs (leaves) and 10,221 splits.  18,722 graphs need a single LP;
the largest tree, for 223336279535, has 3,168 LPs.  Five graphs (75641658977, 154005963125,
223336279535, 65974205892, 34970074286) are certified with the extra constraint `crossdiag`,
marked in their `G` line.  The certificates take 23 MB compressed (`certs/lp_pNN.cert.xz`, with
hash lists `data/lp_pNN.txt`).

## Rerun (Linux server, 16 cores)
```
$CLANG -O2 src/lpsolve.c -o work/lpsolve
cd work && for w in $(seq 0 15); do (nohup taskset -c 0-15 nice -n 5 python3 ../src/lprun.py \
   ARCHIVE ../flyspeck_model/body.mod tame_hashes.txt 16 $w lp &); done
python3 ../src/assemble.py tame_hashes.txt 16 final/lp lp*_w*.cert   # one block per graph
for p in $(seq -w 0 15); do python3 ../src/lpcheck.py ARCHIVE ../flyspeck_model/body.mod \
   final/lp_p$p.txt final/lp_p$p.cert > final/lp_p$p.chk & done
# the five hard graphs need LP_CROSSDIAG=1 when running lprun.py
```
where ARCHIVE is `../TameGraphs/data/string_archive_flyspeck.txt`.
