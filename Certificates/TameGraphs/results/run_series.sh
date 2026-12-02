#!/bin/bash
# run_series.sh p depth nworkers
p=$1; d=$2; W=$3
for w in $(seq 0 $((W-1))); do
  ( ./tamegen $p $d $W $w > s${p}_w$w.txt 2> s${p}_w$w.log; touch s${p}_w$w.done ) &
done
wait
