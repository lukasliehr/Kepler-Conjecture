#!/usr/bin/env bash
# after_run.sh : on the server, after the kernel run of the trees has ended: write the statements of the entries
# (S modules), compile them and the audit of the axioms, and write work/summary_C1.txt.
cd "$(dirname "$0")/.."
while pgrep -f "build.p[y] -j 8 -k --reserve 10" > /dev/null; do sleep 60; done
export KEPLER_REPO="${KEPLER_REPO:-$HOME/Kepler-Verification/Hales}"
python3 certgen/ineqgen.py lean work all Kepler/Nonlinear/Gen 32 4000 > work/gen_S.log 2>&1
../run16 python3 scripts/build.py -j 6 -k --reserve 10 --jobmem 3.5 --stagger 0.3 --prefix Kepler.Nonlinear.Gen.S > work/build_S.log 2>&1
../run16 python3 scripts/build.py -j 1 Kepler.Nonlinear.Audit >> work/build_S.log 2>&1
python3 scripts/summary.py > work/summary_C1.txt 2>&1
date >> work/summary_C1.txt
