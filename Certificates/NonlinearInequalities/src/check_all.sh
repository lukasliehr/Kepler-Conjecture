#!/bin/bash
# check_all.sh chunkdir nproc : re-checks every finished chunk certificate (writes c*.chk)
cd "$1"
ls c*.done 2>/dev/null | sed "s/.done$//" | while read c; do [ -f $c.chk ] || echo $c; done | \
  nice -n 10 xargs -P "$2" -I{} sh -c "../nlcheck check {}.prob {}.cert > {}.chk.tmp 2>&1; mv {}.chk.tmp {}.chk"
