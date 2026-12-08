#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if [[ $# -eq 0 ]]; then
  targets=()
  while IFS= read -r module; do
    targets+=("+${module}:olean")
  done < IMPORTS.txt
  lake build "${targets[@]}"
  exec lake env bash ./replay.sh --use-lean-path
elif [[ $# -ne 1 || "$1" != --use-lean-path ]]; then
  printf 'Usage: bash replay.sh [--use-lean-path]\n' >&2
  exit 2
fi

version=$(lean --version)
case "$version" in
  *"version 4.33.1,"*"commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6"*) ;;
  *) printf 'Expected Lean 4.33.1 at 819816b2, got %s\n' "$version" >&2; exit 2 ;;
esac
printf '%s\n' "$version"
module=RHGaussianMeshBoundV1
output="$PWD/.replay"
mkdir -p "$output/olean"
export LEAN_PATH="$output/olean${LEAN_PATH:+:$LEAN_PATH}"

rc=0
lean --trust=0 -o "$output/olean/$module.olean" "$module.lean" > "$output/compile.log" 2>&1 || rc=$?
printf 'lean --trust=0 exit=%d\n' "$rc" >> "$output/compile.log"
cat "$output/compile.log"
if (( rc != 0 )); then exit "$rc"; fi

leanchecker "$module" > "$output/leanchecker.log" 2>&1 || rc=$?
printf 'leanchecker exit=%d\n' "$rc" >> "$output/leanchecker.log"
cat "$output/leanchecker.log"
exit "$rc"
