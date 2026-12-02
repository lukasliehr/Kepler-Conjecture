#!/bin/bash
# run_all.sh <chunkdir> <ncores>  -- prove every chunk, writing <chunk>.cert and <chunk>.log
D=$1; NC=${2:-16}
cd "$D" || exit 1
ls c*.prob | sed 's/\.prob$//' | xargs -P "$NC" -I{} sh -c '[ -f {}.done ] || { NLCF=1 ../nlcheck prove {}.prob {}.cert 50000000 > {}.log 2>&1; touch {}.done; }'
