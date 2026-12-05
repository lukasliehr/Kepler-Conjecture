#!/usr/bin/env bash
# rerun.sh : the Lean verification from a fresh checkout, on one machine.  The modules of the certificates of
# (C1), (C2) and (C3) are written again from the data of the repository and compiled, then the analytic part and
# Theorems 1 and 2 (`Showcase_WithProofs.lean`, which tests their axioms with `#guard_msgs`), then the remaining
# modules of the repository.
#
#   cd Lean && lake exe cache get && bash scripts/rerun.sh
#
# Needs the toolchain of `lean-toolchain`, the compiled files of Mathlib (`lake exe cache get`), Python 3 and xz.
# JOBS: the number of compilations at a time (default: the number of processors); RESERVE: the memory in GB that
# the compilations leave free (default 4).  Log: work/rerun.log; time and memory of every compilation:
# build/times.txt; the results of the three parts: work/summary_C1.txt, work/build_LP.log, work/summary_C2.txt.
set -euo pipefail
cd "$(dirname "$0")/.."
export KEPLER_RUN="" KEPLER_REPO="${KEPLER_REPO:-$(cd .. && pwd)}"
export JOBS="${JOBS:-$(nproc)}" RESERVE="${RESERVE:-4}"
mkdir -p work
step() { echo "$(date '+%F %T')  $*" | tee -a work/rerun.log; }
step "start: $(nproc) processors, $(free -g | awk '/^Mem:/ {print $2}') GB of memory, JOBS=$JOBS, RESERVE=$RESERVE"
step "$(lean --version)"

step "(C1) the problems of the list, and the trees of certs/nl_trees.tar.xz"
python3 certgen/mkextra.py > work/gen_extra.log 2>&1
python3 certgen/ineqgen.py probs work > work/gen_probs.log 2>&1
tar xJf certs/nl_trees.tar.xz -C work
step "(C1) the modules of the entries and their trees (phase_T.sh)"
bash scripts/phase_T.sh
step "(C1) the statements of the entries (phase_I.sh)"
bash scripts/phase_I.sh
step "(C1) the corner cases of the sharp inequalities (phase_C.sh)"
python3 certgen/cornergen.py probs work > work/gen_corner_probs.log 2>&1
bash scripts/phase_C.sh

step "(C3) the linear programs (phase_LP.sh)"
python3 certgen/lpgen.py data Kepler/LP/Data.lean > work/gen_LP_data.log 2>&1
bash scripts/phase_LP.sh

step "(C2) the tame graphs (phase_tame.sh, phase_tame_final.sh)"
python3 certgen/tamegen.py data Kepler/Tame > work/gen_tame_data.log 2>&1
bash scripts/phase_tame.sh
python3 certgen/tamegen.py all Kepler/Tame/Gen > work/gen_tame_all.log 2>&1
python3 certgen/tamegen.py link Kepler/Tame/Gen > work/gen_tame_link.log 2>&1
bash scripts/phase_tame_final.sh
python3 certgen/tamegen.py linkok Kepler/Tame/Gen > work/gen_tame_linkok.log 2>&1

step "the analytic part and Theorems 1 and 2"
if ! python3 scripts/build.py -j "$JOBS" -k --reserve "$RESERVE" --jobmem 3 --stagger 0.2 Showcase Showcase_WithProofs \
    > work/build_showcase.log 2>&1; then
  step "FAILED: see work/build_showcase.log"; exit 1
fi
step "the remaining modules of the repository"
python3 scripts/build.py -j "$JOBS" -k --reserve "$RESERVE" --jobmem 3 --stagger 0.2 > work/build_rest.log 2>&1 \
  || step "modules outside the proof failed: see work/build_rest.log"

step "the axioms"
printf 'import Showcase_WithProofs\n#print axioms KeplerConjecture.kepler_conjecture\n#print axioms KeplerConjecture.kepler_conjecture_quantitative\n#print axioms Kepler.kepler\n' > work/Axioms.lean
LEAN_PATH="$(python3 -c 'import sys; sys.path.insert(0, "scripts"); import build; print(build.lean_path())')" \
  lean work/Axioms.lean 2>&1 | tee -a work/rerun.log
python3 - <<'EOF' | tee -a work/rerun.log
import re
cpu, n = 0.0, 0
for line in open('build/times.txt'):
    m = re.search(r' user=([\d.]+) ', line)
    if m: cpu += float(m.group(1)); n += 1
print('%d compilations, %.1f CPU-hours' % (n, cpu / 3600))
EOF
step "done"
