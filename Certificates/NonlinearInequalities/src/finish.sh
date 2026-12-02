#!/bin/bash
# finish.sh: after the nonlinear run, re-check all chunk certificates and pack the results.
cd "$(dirname "$0")/../work"
until [ $(for p in chunks/c*.prob; do [ -f ${p%.prob}.done ] || echo x; done | wc -l) -eq 0 ]; do sleep 300; done
while pgrep -f "[c]heck_all.sh" > /dev/null; do sleep 60; done
taskset -c 0-15 nice -n 5 ../src/check_all.sh chunks 16
mkdir -p pack/certs pack/logs
for c in chunks/c*.cert; do xz -6 -c $c > pack/certs/$(basename $c).xz; done
cp chunks/c*.log pack/logs/ ; cat chunks/c*.chk > pack/check_output.txt
xz -6 -c all.prob > pack/all.prob.xz
{ echo "cases: $(cat chunks/*.log | grep -c "^OK ") OK, $(cat chunks/*.log | grep -c "^FAIL ") FAIL (of 23237)"
  echo "boxes: $(cat chunks/*.log | grep "^OK " | sed "s/.*boxes=\([0-9]*\).*/\1/" | awk "{s+=\$1} END {print s}")"
  echo "cpu seconds: $(cat chunks/*.log | grep "^OK " | sed "s/.*time=\([0-9.]*\).*/\1/" | awk "{s+=\$1} END {print s}")"
  echo "checker: $(grep -h SUMMARY pack/check_output.txt | awk "{split(\$3,a,\"=\"); f+=a[2]} END {print NR \" chunks, \" f \" failures\"}")"
  echo "failed cases:"; grep -h "^FAIL" chunks/*.log; } > pack/summary.txt
touch pack/DONE
