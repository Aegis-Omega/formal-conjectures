#!/usr/bin/env bash
# usage: replay.sh FC OUT TARGET   (FC = formal-conjectures checkout at 0663bb96…, OUT = empty olean dir)
# needs: lean 4.33.1 on PATH, LEAN_PATH = OUT:<mathlib .lake/build/lib/lean and deps>:<toolchain lib/lean>
# Compiles the import closure of TARGET (manifests/closure_TARGET.json, or closure_interface.json) in order with
# lean --trust=0, stops at the first failure, then runs leanchecker TARGET.
set -u; FC=$1; OUT=$2; T=$3; K=$(cd "$(dirname "$0")" && pwd)
M=$K/manifests/closure_$T.json; [ -f "$M" ] || M=$K/manifests/closure_interface.json
mkdir -p "$OUT"; export LEAN_PATH="$OUT:${LEAN_PATH:-}"
python3 - "$M" "$FC" "$K" <<'PY' > "$OUT/order.tsv"
import json,sys
m,fc,k=sys.argv[1:]
for r in json.load(open(m))['build_order']:
    p=r['path']; f=(fc+'/'+p) if r['kind']=='pin' else (k+'/'+p)
    print(r['module'],f,r['source_sha256'],sep='\t')
PY
while IFS=$'\t' read -r mod f sh; do
  got=$(sha256sum "$f" | cut -c1-64); [ "$got" = "$sh" ] || { echo "SHA MISMATCH $mod $f"; exit 2; }
  [ -s "$OUT/$mod.olean" ] && continue
  s=$SECONDS; lean --trust=0 -R "$(dirname "$f")" -o "$OUT/$mod.olean" "$f" > "$OUT/$mod.log" 2>&1; r=$?
  echo "$mod rc=$r $((SECONDS-s))s"; [ $r -eq 0 ] || { tail -20 "$OUT/$mod.log"; exit 1; }
done < "$OUT/order.tsv"
leanchecker "$T"; echo "leanchecker $T exit=$?"
