#!/usr/bin/env bash
# phase_C.sh : after phase_T.sh and phase_I.sh: the corner cases of the sharp inequalities (the
# statements of their derivatives and conditions, and the five theorems), then work/summary_C1.txt again.
cd "$(dirname "$0")/.."
while pgrep -f "phase_[TI].sh" > /dev/null; do sleep 30; done
export KEPLER_REPO="${KEPLER_REPO:-$(cd .. && pwd)}"
python3 certgen/cornergen.py lean work Kepler/Nonlinear/Gen > work/gen_C.log 2>&1
${KEPLER_RUN-../run16} python3 scripts/build.py -j "${JOBS:-3}" -k --reserve "${RESERVE:-9}" --jobmem 4 --stagger 0.5 --prefix Kepler.Nonlinear.Gen.CT > work/build_CT.log 2>&1
python3 scripts/summary.py > work/summary_C1.txt 2>&1
date >> work/summary_C1.txt
