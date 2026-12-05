#!/usr/bin/env bash
# phase_tame_final.sh : after phase_tame.sh and the build of the link modules: the classification
# (`Kepler.Tame.Claim`) and the statement with the linear programs (`Kepler.Tame.Refuted`); work/summary_C2.txt
cd "$(dirname "$0")/.."
while pgrep -f "phase_tam[e].sh" > /dev/null; do sleep 30; done
while pgrep -f "Kepler.Tame.Gen.LinkAl[l]" > /dev/null; do sleep 10; done
LEAN_NUM_THREADS=1 ${KEPLER_RUN-../run16} python3 scripts/build.py -j "${JOBS:-4}" -k --reserve "${RESERVE:-10}" --jobmem 4 Kepler.Tame.Refuted > work/build_tame_final.log 2>&1
python3 scripts/summary_tame.py > work/summary_C2.txt 2>&1
date >> work/summary_C2.txt
