#!/usr/bin/env bash
# Full kernel replay of the Krein reflective certificate (2199 cells, RHKreinAllCellsV1).
# Not RH. AUTHORITY_EFFECT = NONE: this only rebuilds and kernel-checks what the repo states.
#
#   krein_replay.sh prepare AEGIS_CLONE OUT   gate + regenerate sources + materialize the closure
#   krein_replay.sh provider                  build the pinned, patched Li provider (.li-provider)
#
# Building is done with build_closure.py (see the workflow for the sharded order).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; root="$(cd "$here/../.." && pwd)"

case "${1:-}" in
prepare)
  aegis="$(realpath "$2")"; out="$(realpath -m "$3")"
  rm -rf "$out"; mkdir -p "$out/gen"
  python3 "$here/resolve_closure.py" gate
  python3 "$here/resolve_closure.py" verify-bases --aegis "$aegis"
  (cd "$root/research/rh/krein_reflective_v1/tools" &&
     python3 genbatch2.py val2A.json val2B.json 15 2199 10 "$out/gen")
  python3 - "$root" "$out/gen" <<'PY'
import json, pathlib, re, sys
root, gen = map(pathlib.Path, sys.argv[1:])
expected = [f'RHKreinCellBatch{i:04d}' for i in range(15, 2199, 10)]
assert [b[0] for b in json.loads((gen / 'batches.json').read_text())] == expected
final = (root / 'research/rh/krein_reflective_v1/RHKreinAllCellsV1.lean').read_text()
assert re.findall(r'^import (RHKreinCellBatch\d{4})$', final, re.M) == expected, 'AllCells imports != generated batches'
print('GENERATED batches=219 (match RHKreinAllCellsV1 imports)')
PY
  python3 "$root/research/rh/krein_reflective_v1/tools/genassembly.py" "$out/allcells.lean"
  cmp "$out/allcells.lean" "$root/research/rh/krein_reflective_v1/RHKreinAllCellsV1.lean"
  (cd "$root/research/rh/m8_kernel_v1/cell15_direct" &&
     EXPLICIT_CORRECTION="$root/AEGISOverlay/RHKreinExplicitCorrectionV1.lean" \
       python3 gen.py "$out/gen/RHKreinFifteenthCellDirectCorrectionV1.lean")
  echo "0d3845e40e1079b395cec3b172d33f5ca1b966315513c1ebcb19262fc09cf82f  $out/gen/RHKreinFifteenthCellDirectCorrectionV1.lean" | sha256sum -c -
  python3 "$here/resolve_closure.py" closure RHKreinAllCellsV1 \
    --out "$out/src" --generated-dir "$out/gen" --aegis "$aegis"
  ;;
provider)
  # One home: run the provider step exactly as rh-snowflake-log23-globalization-v1.yml defines it.
  python3 - "$root/.github/workflows/rh-snowflake-log23-globalization-v1.yml" > "$root/.provider-build.sh" <<'PY'
import sys
text = open(sys.argv[1]).read(); key = '      - name: Build exact LiCriterion provider for Krein closure\n'
assert text.count(key) == 1
step = text.split(key, 1)[1].split('      - name:', 1)[0]
body = step.split('        run: |\n', 1)[1]
out = []
for line in body.splitlines():
    if line and not line.startswith('          '): break
    out.append(line[10:])
print('\n'.join(out).rstrip())
PY
  (cd "$root" && bash -euo pipefail .provider-build.sh)
  ;;
*) echo "usage: $0 prepare AEGIS_CLONE OUT | provider" >&2; exit 2 ;;
esac
