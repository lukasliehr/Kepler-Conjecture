# (C1) Nonlinear inequalities

## Programs (`src/`)
* `ia.h`: interval arithmetic with outward rounding.  Every IEEE operation is widened by one ulp
  (`nextafter`).  `atan`, `sin` and `cos` are computed from series with explicit remainder bounds;
  no libm transcendental function is used.  The enclosure of pi is
  `[0x1.921fb54442d18p+1, 0x1.921fb54442d19p+1]`.
* `ineqfront.py`: front end.  It parses Flyspeck's prepared inequality list
  (`azure/ineqs.txt`), builds expression DAGs from the function library of
  `azure/flyspeck-nat/definitions.hl`, and writes problem files.  Rational constants are
  enclosed exactly, irrational ones as interval nodes, and domains are rounded outward.
* `nlcheck.c`: branch and bound with second-order interval automatic differentiation and Taylor
  bounds.  Rules: `L` (a disjunct is < 0, or <= 0 if non-strict, on the box), `D` (drop disjuncts
  that are >= 0 on the box), `M` (all remaining disjuncts are monotone in a variable: fix it at
  the worst end), `S` (bisect).  Corner mode, for problems whose id contains `corner f1..f6`,
  proves the sign of every partial derivative on the box (rules `G`, `S`); see the sharp
  inequalities below.  (The flags are read from the last occurrence of `corner ` in the id, since
  the name `QZECFIC wt0 corner` itself contains the word; this is the only change from the binary
  that produced the main certificates, and no id of the 23,237 cases contains `corner`.)
  Centred mode (set `NLCF=1` when proving; the certificate header is `CF` instead of `C`, and
  the checker follows the header): the enclosure of every node over a box is intersected with
  `g(c) + sum_i dg/dx_i(B) [-r_i, r_i]`.  It is needed for cases where naive evaluation of a
  polynomial such as Delta makes a square root undefined on large boxes.
  Usage: `nlcheck prove probs cert [maxbox]` writes the certificate; `nlcheck check probs cert`
  re-derives every decision from the certificate.
* `split_probs.py`, `run_all.sh`: split the problem file into chunks of 50 and run them in
  parallel.
* `sharp_extract.py`: extracts the case terms of Flyspeck's `azure/flyspeck-nat/sharp_ineqs.hl`.
* `prepcheck.py`: checks the bookkeeping of the prepared list: for each of the 807 identifiers the
  cases have one body and one base box, and their boxes are the leaves of a complete binary tree of
  bisections of the base box; for the 49 identifiers cut into pieces at the points where a weight
  changes its formula, the pieces form a grid partition.  So the verified cases of an identifier
  prove its entry (body on base box).  Output: `prep/prep_report.txt` (no failures) and the table
  `prep/prep_table.txt.xz` (identifier | cases | base box | body), used by the text and by
  `ox3q1h.py` and `../LinearPrograms/src/lpfamcheck.py`.
* `ox3q1h.py`: checks the 46 records of the entries `OXLZLEZ 6346351218 i n` (item (Q13) of
  Computation `cluster`, Section 5 of the text): matching coefficients of the four cell
  inequalities and the combination inequality of each record, and coverage of the configuration
  space by the record boxes (2240 elementary cells).  Output: `prep/ox3q1h_output.txt`.
* `check_all.sh`, `finish.sh`: run `nlcheck check` on all certificate files in parallel, and pack
  the certificates, logs and results.

## The sharp inequalities (`sharp/`)
Five inequalities are sharp: they hold with equality at a point.  They are not part of the
23,237 cases.  The text uses `OMKYNLT 3336871894`, `TSKAJXY-RIBCYXU sharp`,
`TSKAJXY-IYOUOBF sharp v2` and `QZECFIC wt0 corner` (3-cells over nearly equilateral triangles,
Section 5); `GRKIBMP B V2` is Lemma `2cell` of the text.  `sharp/sharp.prob` holds 11 problems:
5 corner cases (monotone towards a point where the function is exactly 0, by the identities in
Section 10 of the text) and 6 ordinary cases.  All 11 are proved and checked (`sharp/sharp.cert`,
`sharp/sharp.log`).

## Data and results
* `data/ineqs.txt.xz`: Flyspeck's prepared list `azure/ineqs.txt` (23,237 cases).
* `data/all.prob.xz`: the 23,237 problems, compressed (written by `ineqfront.py` from it).
* `certs/c*.cert.xz`: 546 certificate files.  465 are chunks of 50 problems; the 5 slowest chunks
  were cut at their last complete certificate (`split_tail.py`), and their remaining 81 problems
  are single-problem files `c004NN_tMM`.  The matching problem files are in
  `data/chunk_problems.tar.xz`.
* `logs/c*.log`: prover output per problem (`OK index id boxes= time=`).
* `results/summary.txt`, `results/check_output.txt`: totals and the output of `nlcheck check`
  for every certificate file.
* `sharp/`: the sharp inequalities.  `cdelta/`: the computations `crossdiag delta` and
  `fixed delta` (Delta > 0 at the fixed diagonal lengths 3, 2.52 and sqrt 8 of the LP families,
  Section 9) and `outer signs` (Section 7: signs of Delta4 for the outer triangles of 5T1/6T1).
* `prep/`: output of `prepcheck.py` and `ox3q1h.py`.

## Status
Done.  All 23,237 cases and the 11 sharp cases are verified, and `nlcheck check` accepts all 546
certificate files with no failures (`results/`).  `results/check_output.txt` is the output of a
final re-check of all 546 files with the binary built from the present `src/nlcheck.c` (which
differs from the one that produced them only in the parsing of `corner` flags, see above): it
accepts all 23,237 problems, with the same box counts as the first check.  Checking visits 1.01e9
boxes and takes about 53 CPU hours (about 6 hours on 16 cores).  The search examined 1.46e9 boxes
in about 171 CPU hours, counting discarded first attempts.  Most early certificates use the plain
evaluation (header `C`); those produced after the improvements of the prover use the centred
mode (header `CF`).

## Rerun (Linux server, 16 cores)
```
xz -dc data/ineqs.txt.xz > work/ineqs.txt && python3 src/ineqfront.py azure work/ineqs.txt work/all.prob
$CLANG -O2 -ffp-contract=off -fno-fast-math src/nlcheck.c -o work/nlcheck -lm
cd work && python3 ../src/split_probs.py all.prob chunks 50
nohup taskset -c 0-15 nice -n 5 ../src/run_all.sh chunks 16 &
for c in chunks/c*.prob; do ./nlcheck check $c ${c%.prob}.cert; done
```
