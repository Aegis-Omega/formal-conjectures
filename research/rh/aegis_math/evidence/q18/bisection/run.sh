#!/bin/bash
S=/tmp/claude-0/s/355941116924/scratchpad
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:/usr/bin:/bin LEAN_NUM_THREADS=1
unset LEAN_SRC_PATH LEAN_SYSROOT; export LEAN_PATH=$(cat $S/w8/LEAN_PATH); ulimit -s unlimited
cd $S/probe
for i in "$@"; do
  $S/l4l/ram/second/Probe Lib.PadicComparison.Primitive.PeriodCoefficients New.Variety.tiltTheory $i > p$i.out 2>&1 &
  pid=$!; peak=0; t=0
  while kill -0 $pid 2>/dev/null; do
    r=$(awk '/VmRSS/{print $2}' /proc/$pid/status 2>/dev/null); r=${r:-0}; [ $r -gt $peak ] && peak=$r
    if [ $r -gt 9000000 ] || [ $t -gt 300 ]; then kill -9 $pid; echo "KILLED rss=$r t=$t" >> p$i.out; fi
    sleep 2; t=$((t+2))
  done
  echo "piece $i peakKB=$peak t=$t :: $(grep -E 'PIECE_OK|WHOLE|KILLED|ERROR' p$i.out | head -2 | cut -c1-150 | tr '\n' ' ')"
done
