#!/usr/bin/env bash
# phase_I.sh : after phase_T.sh: write the functions of the list, the statements and the modules
# I<index>; compile them (with the modules S<index>); print the axioms; write work/summary_C1.txt.
cd "$(dirname "$0")/.."
while pgrep -f "phase_[T].sh" > /dev/null; do sleep 30; done
export KEPLER_REPO="${KEPLER_REPO:-$(cd .. && pwd)}"
python3 certgen/linkgen.py lib . > work/gen_I.log 2>&1
python3 certgen/linkgen.py entries Kepler/Nonlinear/Gen all >> work/gen_I.log 2>&1
${KEPLER_RUN-../run16} python3 scripts/build.py -j "${JOBS:-3}" -k --reserve "${RESERVE:-9}" --jobmem 4 --stagger 0.5 --prefix Kepler.Nonlinear.Gen.I > work/build_I.log 2>&1
${KEPLER_RUN-../run16} python3 scripts/build.py -j 1 Kepler.Nonlinear.Audit >> work/build_I.log 2>&1
python3 scripts/summary.py > work/summary_C1.txt 2>&1
date >> work/summary_C1.txt
