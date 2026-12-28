#!/bin/bash
# Runs the package's replay.py unchanged as the ordinary user palomar (README: "Radi kao obični korisnik").
# Stops palomar's processes if MemAvailable < 1.2 GiB.
W=/dev/shm/palomar
cd $W/replay
date -u +%s > $W/u/run.start
setsid runuser -u palomar -- python3 -IB replay.py --prefix $W/lean-rc1 --conron $W/u/con-ron \
  --exports $W/exports --logs $W/u/run --negative > $W/u/replay.out 2>&1 &
pid=$!
min=999999999
while kill -0 $pid 2>/dev/null; do
  a=$(awk '/MemAvailable/{print $2}' /proc/meminfo)
  [ "$a" -lt "$min" ] && min=$a
  if [ "$a" -lt 1258291 ]; then pkill -TERM -u palomar; echo "STOPPED low memory $a kB" >> $W/u/watch.log; fi
  echo "$(date -u +%s) $a" >> $W/u/mem.tsv
  sleep 2
done
wait $pid; echo "rc=$?" >> $W/u/replay.out
echo "min_MemAvailable_kB=$min" >> $W/u/watch.log
date -u +%s > $W/u/run.end
