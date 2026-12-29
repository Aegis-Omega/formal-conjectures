#!/usr/bin/env bash
# Tail of replay.sh from overlay.py on, unchanged, with the one-import variant objects of the 21 modules first on LEAN_PATH.
set -euo pipefail
source /tmp/claude-0/s/684569232018/eta437/env.sh
export LEAN_PATH="$S/eta437/fix/out:$LEAN_PATH"
python3 -I overlay.py
# The archived graphs refer first to the exact pin, then to the alternate proof.
while read -r name; do
  if [ "$name" = AuditOverlay ]; then export LEAN_PATH="$PWD/correction:$LEAN_PATH"; fi
  lean --trust=0 -j1 --tstack=400000 -DwarningAsError=true -DautoImplicit=false "$name.lean" > "$name.log"
  python3 -I paths.py "$name"
  python3 -I - "$name" <<'PY'
import sys,json,pathlib as pl
n=sys.argv[1]
before=json.load(open('evidence/'+n+'.json'))
after=json.load(open(n+'.json'))
assert set(before)==set(after)
for k,z in before.items():
    for j in ('constants','axioms','sortedNamesSha256','sensitive','rootOwner'):
        assert z[j]==after[k][j],(k,j)
assert not ('sorryAx' in pl.Path(n+'.log').read_text())
print(n,'PASS',len(before))
PY
done < <(cat audits; echo AuditOverlay)


echo PHASE_C_DONE
