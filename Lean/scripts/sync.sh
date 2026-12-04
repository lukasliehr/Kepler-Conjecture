#!/usr/bin/env bash
# sync.sh [DIR] : copy the Lean project to the server of the runs, into Kepler-Verification/DIR (default Lean; no
# deletion there; build/, work/ and the generated modules of the server are not touched).  `LeanDev` is the copy
# for work on the proofs while a run uses `Lean`.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
dir="${1:-Lean}"
# -rlc (not -a): compare by checksum and do not copy modification times; with -a, local times newer than the
# server's oleans (e.g. after a git checkout) would make build.py recompile the generated modules.
rsync -e 'ssh -o BatchMode=yes' -rlc --exclude build --exclude work --exclude .lake --exclude 'Kepler/Nonlinear/Gen' "$here/" "worldstream:Kepler-Verification/$dir/"
