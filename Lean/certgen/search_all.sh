#!/usr/bin/env bash
# search_all.sh WORK TAG [nlsearch options] : the search on every problem file of WORK/probs with 16 processes;
# the trees go to WORK/certs_TAG/P<index>.cert
set -euo pipefail
WORK="$1"; TAG="$2"; shift 2
here="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$WORK/certs_$TAG"
export WORK TAG here OPTS="$*"
one() { "$here/nlsearch" "$WORK/probs/$1.prob" $OPTS > "$WORK/certs_$TAG/$1.cert" 2> "$WORK/certs_$TAG/$1.err" || true; }
export -f one
ls "$WORK/probs" | sed 's/.prob//' | xargs -P "${JOBS:-16}" -I{} bash -c 'one {}'
cat "$WORK"/certs_"$TAG"/*.cert | awk '/^C/ { n++; if ($6 == "OK") { ok++; lv += $3; nd += $4; ms += $5 } else f++ } END { printf "entries %d ok %d fail %d leaves %d nodes %d kernel %.2f CPU-h\n", n, ok, f, lv, nd, ms / 3.6e6 }'
