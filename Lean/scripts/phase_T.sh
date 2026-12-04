#!/usr/bin/env bash
# phase_T.sh : on the server: write the modules of all entries from the trees in work/certs, and check all
# trees that are not checked yet (certificate files, groups of parts, trees).  Log: work/build_T3.log
cd "$(dirname "$0")/.."
export KEPLER_REPO="${KEPLER_REPO:-$HOME/Kepler-Verification/Hales}"
python3 certgen/ineqgen.py lean work all Kepler/Nonlinear/Gen 32 4000 > work/gen_T3.log 2>&1
../run16 python3 scripts/build.py -j 8 -k --reserve 10 --jobmem 1.5 --stagger 0.15 --prefix Kepler.Nonlinear.Gen.T > work/build_T3.log 2>&1
date >> work/build_T3.log
