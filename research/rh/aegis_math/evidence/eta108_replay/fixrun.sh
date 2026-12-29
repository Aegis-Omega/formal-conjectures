#!/usr/bin/env bash
# Separate variant: one added import in AegisBrauerSeriesV1; the 21 affected modules, compile.py flags.
set -uo pipefail
source /tmp/claude-0/s/684569232018/eta437/env.sh
F=$S/eta437/fix
export LEAN_PATH="$F/out:$R/out:$MATHLIB_OBJ"
cd $F/src
while read -r n; do
  t=--tstack=400000; [ "$n" = AegisEtaFactorsV1 ] && t=--tstack=65536
  p=${n//.//}
  mkdir -p "$F/out/$(dirname $p)"
  lean --trust=0 -j1 $t -DwarningAsError=true -DautoImplicit=false -o "$F/out/$p.olean" "$p.lean" > "$F/logs/$n.lean.log" 2>&1; rc=$?
  echo "$n LEAN_RC=$rc"
  [ $rc = 0 ] || { echo "STOP at $n"; head -5 "$F/logs/$n.lean.log"; exit 1; }
  leanchecker -v "$n" > "$F/logs/$n.check.log" 2>&1; c=$?
  echo "$n CHECK_RC=$c"
  [ $c = 0 ] || { echo "STOP at $n (checker)"; tail -3 "$F/logs/$n.check.log"; exit 1; }
done < $F/order.txt
echo FIX_DONE
