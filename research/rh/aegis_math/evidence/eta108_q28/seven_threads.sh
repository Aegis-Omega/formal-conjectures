#!/usr/bin/env bash
# Recompile AegisEtaSevenV1 from the same source and objects under different thread settings.
# Writes only into /dev/shm/q28w/sevenexp; out/ is not touched.
set -uo pipefail
W=/dev/shm/q28w; X=$W/sevenexp; rm -rf $X; mkdir -p $X
export PATH=/root/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin:$PATH
export LEAN_PATH="$W/out:$W/mobj" MIMALLOC_PURGE_DELAY=15
ulimit -s 524288
rest=(--tstack=400000 -DwarningAsError=true -DautoImplicit=false)
cd $W/src
run(){ local name=$1 th=$2; shift 2; mkdir -p $X/$name
  if [ -n "$th" ]; then env LEAN_NUM_THREADS=$th lean "$@" -o $X/$name/AegisEtaSevenV1.olean AegisEtaSevenV1.lean > $X/$name/log 2>&1
  else env -u LEAN_NUM_THREADS lean "$@" -o $X/$name/AegisEtaSevenV1.olean AegisEtaSevenV1.lean > $X/$name/log 2>&1; fi
  echo "$name rc=$? $(sha256sum $X/$name/AegisEtaSevenV1.olean 2>/dev/null | cut -c1-16)"; }
run recorded_t1_a 1 --trust=0 -j1 "${rest[@]}"
run recorded_t1_b 1 --trust=0 -j1 "${rest[@]}"
run threads_unset_j1 "" --trust=0 -j1 "${rest[@]}"
run threads4_j4 4 --trust=0 -j4 "${rest[@]}"
run threads_unset_noj "" --trust=0 "${rest[@]}"
echo "recorded cdef2b74491e8a9a  earlier local 287bf0fb"
