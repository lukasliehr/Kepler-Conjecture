#!/usr/bin/env bash
# phase_tame.sh : write the modules of the search for the tame plane graphs (C2) and check them
# in the kernel.  The series M = 3, 4, 5, 6 are cut into units at the depths below; 16 writers each.
# Logs: work/gen_tame_*.log, work/build_tame.log
cd "$(dirname "$0")/.."
export KEPLER_REPO="${KEPLER_REPO:-$(cd .. && pwd)}"
export TAME_CACHE="$PWD/work"
# TAME_KEEP=1: the modules are written again and only the changed ones are compiled again
if [ -z "${TAME_KEEP:-}" ]; then rm -rf Kepler/Tame/Gen build/Kepler/Tame/Gen; fi
mkdir -p Kepler/Tame/Gen work
depth() { case "$1" in 3) echo 4;; 4) echo 5;; 5) echo 5;; 6) echo 3;; esac; }
python3 certgen/tamegen.py certs 3 "$(depth 3)" Kepler/Tame/Gen 0 16 > work/gen_tame_3_0.log 2>&1   # also fills the cache
n=0
for M in 4 6 5 3; do
  for W in $(seq 0 15); do
    if [ "$M" = 3 ] && [ "$W" = 0 ]; then continue; fi
    python3 certgen/tamegen.py certs "$M" "$(depth "$M")" Kepler/Tame/Gen "$W" 16 > "work/gen_tame_${M}_$W.log" 2>&1 &
    n=$((n + 1)); if (( n % 12 == 0 )); then wait; fi
  done
done
wait
for M in 3 4 5 6; do python3 certgen/tamegen.py top "$M" "$(depth "$M")" Kepler/Tame/Gen > "work/gen_tame_top$M.log" 2>&1; done
LEAN_NUM_THREADS=1 ${KEPLER_RUN-../run16} python3 scripts/build.py -j "${JOBS:-12}" -k --reserve "${RESERVE:-10}" --jobmem 1.2 --stagger 0.3 --prefix Kepler.Tame > work/build_tame.log 2>&1
date >> work/build_tame.log
