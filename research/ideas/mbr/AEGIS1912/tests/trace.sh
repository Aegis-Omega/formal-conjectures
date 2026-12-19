#!/bin/bash
set -euo pipefail
umask 077
mode=$1
log=logs/trace-$mode.log
a=(lean --trust=0 -j1 --tstack=65536 -DwarningAsError=true --run Trace.lean "$mode")
sha256sum Trace.lean >"$log"
echo "${a[@]}" >>"$log"
r=0
"${a[@]}" >>"$log" 2>&1 || r=$?
echo RC=$r >>"$log"; tail -15 "$log"
exit $r
