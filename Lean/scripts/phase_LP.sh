#!/usr/bin/env bash
# phase_LP.sh : write the modules of the linear programs (C3) of all graphs from the certificates
# of Certificates/LinearPrograms, and check them in the kernel.  Logs: work/gen_LP_*.log, work/build_LP.log
cd "$(dirname "$0")/.."
export KEPLER_REPO="${KEPLER_REPO:-$(cd .. && pwd)}"
rm -rf Kepler/LP/Gen build/Kepler/LP/Gen; mkdir -p Kepler/LP/Gen work
N=19482; R=16; step=$(( (N + R - 1) / R ))
for r in $(seq 0 $((R - 1))); do
  python3 certgen/lpgen.py certs Kepler/LP/Gen $((r * step)) $(((r + 1) * step)) "$(printf %02d "$r")" > "work/gen_LP_$r.log" 2>&1 &
  if (( (r + 1) % 8 == 0 )); then wait; fi
done
wait
python3 certgen/lpgen.py all Kepler/LP/Gen > work/gen_LP_all.log 2>&1
LEAN_NUM_THREADS=1 ${KEPLER_RUN-../run16} python3 scripts/build.py -j "${JOBS:-8}" -k --reserve "${RESERVE:-10}" --jobmem 1.2 --stagger 0.3 --prefix Kepler.LP > work/build_LP.log 2>&1
date >> work/build_LP.log
