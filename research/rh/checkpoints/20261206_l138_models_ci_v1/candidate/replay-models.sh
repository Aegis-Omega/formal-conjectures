#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 3 ]]; then
  echo 'Usage: replay-models.sh CHECKPOINT EXISTING_OLEANS NEW_OUTPUT_DIR' >&2
  exit 2
fi
for x in lean leanchecker python3 timeout; do
  command -v "$x" >/dev/null || { echo "BLOCKED: missing $x" >&2; exit 127; }
done
version=$(lean --version)
[[ "$version" == *4.33.1* ]] || { echo "BLOCKED: expected Lean 4.33.1, got $version" >&2; exit 2; }
source_dir=$(cd "$(dirname "$0")" && pwd)
checkpoint=$(cd "$1" && pwd)
existing=$(cd "$2" && pwd)
# Do not reuse or overwrite a previous build or its evidence.
mkdir "$3"
output=$(cd "$3" && pwd)
mkdir "$output/olean" "$output/logs"
export LEAN_PATH="$output/olean:$existing${LEAN_PATH:+:$LEAN_PATH}"
printf '%s\n' "$version" > "$output/logs/toolchain.log"
# Fail early on missing prebuilt dependencies rather than starting a full regeneration.
for m in CvSL138CentreReflectionV1 CvSL138AllowanceNearClosedV1 CvSL138AllowanceNearDenomV1 CvSL138AllowanceRangeV1; do
  found=0
  IFS=: read -ra paths <<< "$LEAN_PATH"
  for d in "${paths[@]}"; do
    [[ -f "$d/$m.olean" ]] && { found=1; break; }
  done
  (( found == 1 )) || { echo "BLOCKED: missing prebuilt $m.olean" >&2; exit 2; }
done
python3 "$source_dir/generate_models.py" --checkpoint "$checkpoint" --out "$output/src" \
  --cache-block "${L138_CACHE_BLOCK:-4}" --row-block "${L138_ROW_BLOCK:-32}" > "$output/logs/generator.log" 2>&1 || { cat "$output/logs/generator.log" >&2; exit 1; }
run_logged() {
  local log=$1 label=$2 rc=0
  shift 2
  (ulimit -v 12582912; timeout 120s "$@") > "$log" 2>&1 || rc=$?
  printf '%s exit=%s\n' "$label" "$rc" >> "$log"
  if (( rc != 0 )); then cat "$log" >&2; fi
  return "$rc"
}
while IFS= read -r module; do
  run_logged "$output/logs/$module.lean.log" 'lean --trust=0' \
    lean --threads=1 --tstack=65536 --trust=0 -R "$output/src" \
    -o "$output/olean/$module.olean" "$output/src/$module.lean"
  run_logged "$output/logs/$module.leanchecker.log" leanchecker leanchecker "$module"
done < "$output/src/replay-order.txt"
python3 - "$output" <<'PY'
import json,re,sys
from pathlib import Path
p=Path(sys.argv[1])
final=p/'logs/CvSL138AllowanceModelsClosedV1.lean.log'
log=final.read_text()
allowed={'propext','Classical.choice','Quot.sound'}
checks={}
for theorem in ('nearModelSum_eq','farModelSum_eq','allowance_ok'):
    pattern=r"'AEGIS\.CvSL138ModelSumsV1\."+theorem+r"' depends on axioms: \[([^\]]*)\]"
    match=re.search(pattern,log)
    if match:
        axioms={x.strip() for x in match.group(1).split(',') if x.strip()}
    elif re.search(r"'AEGIS\.CvSL138ModelSumsV1\."+theorem+r"' does not depend on any axioms",log):
        axioms=set()
    else:
        raise SystemExit('BLOCKED: missing axiom report for '+theorem)
    if not axioms<=allowed: raise SystemExit('BLOCKED: unexpected axioms '+str(axioms))
    checks[theorem]=sorted(axioms)
# Individual runs already fail-closed; verify evidence files are present.
modules=(p/'src/replay-order.txt').read_text().splitlines()
for m in modules:
    for kind,label in [('lean','lean --trust=0'),('leanchecker','leanchecker')]:
        if not (p/'logs'/f'{m}.{kind}.log').read_text().endswith(label+' exit=0\n'):
            raise SystemExit('BLOCKED: failed or incomplete replay '+m)
receipt={'lean_kernel_status':'PASS','leanchecker_status':'PASS','modules':len(modules),'axioms':checks,'CentreIntervals':'OPEN'}
(p/'kernel-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
PY
