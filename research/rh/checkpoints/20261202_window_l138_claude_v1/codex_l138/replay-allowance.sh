#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 2 ]]; then
  echo "Usage: $0 EXISTING_OLEANS OUTPUT_DIR" >&2
  exit 2
fi

sources=$(cd "$(dirname "$0")" && pwd)
existing=$(cd "$1" && pwd)
mkdir -p "$2/src" "$2/olean" "$2/logs" "$2/axioms"
output=$(cd "$2" && pwd)
export LEAN_PATH="$output/olean:$existing${LEAN_PATH:+:$LEAN_PATH}"

run_logged() {
  local log=$1
  local label=$2
  shift 2
  local rc=0
  (ulimit -v 12582912; timeout 120s "$@") > "$log" 2>&1 || rc=$?
  printf '%s exit=%s\n' "$label" "$rc" >> "$log"
  if (( rc != 0 )); then
    cat "$log"
  fi
  return "$rc"
}

while IFS= read -r module; do
  cp "$sources/allowance/$module.lean.src" "$output/src/$module.lean"
  run_logged "$output/logs/$module.lean.log" 'lean --trust=0' \
    lean --threads=1 --tstack=65536 --trust=0 -R "$output/src" \
    -o "$output/olean/$module.olean" "$output/src/$module.lean"
  run_logged "$output/logs/$module.leanchecker.log" leanchecker leanchecker "$module"
done < "$sources/allowance/replay-order.txt"

cp "$sources/allowance/L138AllowanceAxioms.lean.src" "$output/src/L138AllowanceAxioms.lean"
run_logged "$output/axioms/allowance.log" 'lean --trust=0' \
  lean --threads=1 --tstack=65536 --trust=0 "$output/src/L138AllowanceAxioms.lean"
python3 "$sources/scan_axioms.py" "$output/axioms" --files 1 --count 1136
