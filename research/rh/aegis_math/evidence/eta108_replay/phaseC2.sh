#!/usr/bin/env bash
# Remaining audits of replay.sh (same lean and paths.py commands); differences are listed, not asserted.
set -uo pipefail
source /tmp/claude-0/s/684569232018/eta437/env.sh
export LEAN_PATH="$S/eta437/fix/out:$LEAN_PATH"
for name in AuditMasks AuditArtin AuditOverlay; do
  if [ "$name" = AuditOverlay ]; then export LEAN_PATH="$PWD/correction:$LEAN_PATH"; fi
  lean --trust=0 -j1 --tstack=400000 -DwarningAsError=true -DautoImplicit=false "$name.lean" > "$name.log"; echo "$name LEAN_RC=$?"
  python3 -I paths.py "$name" > "$name.paths.out" 2>&1; echo "$name PATHS_RC=$?"
done
