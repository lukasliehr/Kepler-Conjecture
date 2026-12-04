#!/usr/bin/env bash
# after_run2.sh : on the server, after the kernel run of the trees of the first 789 entries has ended: write the
# modules of all entries (the five large entries and the thirteen entries with sines, cosines or matan included),
# the library of the functions and the statements; check the remaining trees; compile the statements; write
# work/summary_C1.txt.
cd "$(dirname "$0")/.."
while pgrep -f "build.p[y] -j 8 -k --reserve 10 --jobmem 1.5 --stagger 0.15 --prefix Kepler.Nonlinear.Gen.T" > /dev/null; do sleep 30; done
export KEPLER_REPO="${KEPLER_REPO:-$HOME/Kepler-Verification/Hales}"
python3 certgen/ineqgen.py lean work all Kepler/Nonlinear/Gen 32 4000 > work/gen_S.log 2>&1
python3 certgen/linkgen.py lib Kepler/Nonlinear/Lib.lean >> work/gen_S.log 2>&1
python3 certgen/linkgen.py entries Kepler/Nonlinear/Gen all >> work/gen_S.log 2>&1
../run16 python3 scripts/build.py -j 8 -k --reserve 10 --jobmem 1.5 --stagger 0.15 --prefix Kepler.Nonlinear.Gen.T > work/build_T2.log 2>&1
../run16 python3 scripts/build.py -j 3 -k --reserve 9 --jobmem 4 --stagger 0.5 --prefix Kepler.Nonlinear.Gen.I > work/build_I.log 2>&1
../run16 python3 scripts/build.py -j 1 Kepler.Nonlinear.Audit >> work/build_I.log 2>&1
python3 scripts/summary.py > work/summary_C1.txt 2>&1
date >> work/summary_C1.txt
