#!/bin/bash
# Runs the package's replay.py unchanged; stops its process group if MemAvailable < 1.2 GiB.
P=/root/.elan/toolchains/leanprover--lean4---v4.37.0-rc1
W=/dev/shm/palomar
cd $W/replay
date -u +%s > $W/run.start
setsid python3 -IB replay.py --prefix $P --exports $W/exports --logs $W/run --negative > $W/replay.out 2>&1 &
pid=$!
min=999999999
while kill -0 $pid 2>/dev/null; do
  a=$(awk '/MemAvailable/{print $2}' /proc/meminfo)
  [ "$a" -lt "$min" ] && min=$a
  if [ "$a" -lt 1258291 ]; then kill -TERM -- -$pid; echo "STOPPED low memory $a kB" >> $W/watch.log; fi
  echo "$(date -u +%s) $a" >> $W/mem.tsv
  sleep 2
done
wait $pid; echo "rc=$?" >> $W/replay.out
echo "min_MemAvailable_kB=$min" >> $W/watch.log
date -u +%s > $W/run.end
