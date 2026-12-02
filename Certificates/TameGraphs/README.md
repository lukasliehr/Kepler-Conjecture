# (C2) Classification of tame plane graphs

## Programs (`src/`)
* `tamegen.c`: exhaustive generation of plane graphs.  It follows the Isabelle definitions
  of Nipkow–Bauer–Schultz (`Seed`, `next_plane`, `generatePolygon`, `enumerator`, `subdivFace`).
  It prunes by node count (> 15), degree (> 7), completed-node types and a lower bound for the
  admissible weight.  Every finished graph is tested with the exact weight LP (accepted below
  tgt + 1e-7) and printed by its canonical code.
  Usage: `tamegen p depth nworkers worker`, where p = 0,1,2,3 gives seed faces with 3,4,5,6
  vertices.
* `tamecommon.h`: constants (d and b tables of the Flyspeck archive, tgt = 1.541), the dense
  simplex for the weight LP, and the canonical code (BFS over darts and both orientations).
* `archcanon.c`: canonical codes of the graphs of the Flyspeck archive.
* `archcheck.c`: exact check of the tame conditions (degrees, node types, weight LP) for every
  archive graph.
* `nodelp.py`: the node bounds of Computation `table` (Section 8 of the text).  For every
  angle-feasible node type it minimizes the sum of the face weights subject to the angle bounds,
  the triangle and quadrilateral inequalities and d(k), exactly in Q(pi) (separable convex
  piecewise-linear objective, greedy filling), for every choice of the triangle alternatives.
  It confirms the table b(p,q), the bound 0.63 for type (5,0,1) and the excluded types
  (`results/nodelp_output.txt`, no failures).

## Data and results
* `data/string_archive_flyspeck.txt`: the Flyspeck archive (19,715 graphs).
* `results/all_tame.txt`: canonical codes of the 19,482 generated tame graphs.
* `results/archive_codes.txt`: canonical codes of the archive graphs.
* `results/arch_check.txt`: per archive graph, `hash n=.. maxf=.. deg=0/1 type=0/1 weight=..`.
  19,482 graphs pass all conditions; the other 233 violate the weight condition.
* `results/series*_stats.txt`: search nodes and tame graphs per seed size: 3.1e5, 7.1e7, 4.3e8
  and 1.3e8 nodes; 8, 1,142, 15,961 and 2,371 graphs.

## Result
The generated list and the archive graphs that pass the exact check are the same set of 19,482
graphs up to orientation-preserving or orientation-reversing isomorphism.  This is Computation
`classification` of the text.

## Rerun
```
cd work && for p in 0 1 2 3; do ../results/run_series.sh $p 6 16; done   # ~1.5 h on 16 cores
cat s*_w*.txt | sort -u > all_tame.txt
./archcanon ../data/string_archive_flyspeck.txt > archive_codes.txt
./archcheck ../data/string_archive_flyspeck.txt > arch_check.txt
```
