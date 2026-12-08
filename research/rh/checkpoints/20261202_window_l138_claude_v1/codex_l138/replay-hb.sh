#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 2 ]]; then
  echo "Usage: $0 EXISTING_OLEANS OUTPUT_DIR" >&2
  exit 2
fi

sources=$(cd "$(dirname "$0")" && pwd)
existing=$(cd "$1" && pwd)
mkdir -p "$2/src" "$2/olean" "$2/logs"
output=$(cd "$2" && pwd)
export LEAN_PATH="$output/olean:$existing${LEAN_PATH:+:$LEAN_PATH}"

build() {
  local source=$1
  local module
  module=$(basename "$source" .lean.src)
  cp "$sources/$source" "$output/src/$module.lean"
  local rc=0
  lean --threads=1 --trust=0 -R "$output/src" -o "$output/olean/$module.olean" \
    "$output/src/$module.lean" > "$output/logs/$module.lean.log" 2>&1 || rc=$?
  printf 'lean --trust=0 exit=%s\n' "$rc" >> "$output/logs/$module.lean.log"
  cat "$output/logs/$module.lean.log"
  if (( rc != 0 )); then
    return "$rc"
  fi
  leanchecker "$module" > "$output/logs/$module.leanchecker.log" 2>&1 || rc=$?
  printf 'leanchecker exit=%s\n' "$rc" >> "$output/logs/$module.leanchecker.log"
  cat "$output/logs/$module.leanchecker.log"
  return "$rc"
}

build hb/CvSL138ChecksV1.lean.src
build hb/CvSL138MarginV1.lean.src
build hb/CvSL138MatrixMarginV1.lean.src
build hb/CvSL138CentreReflectionV1.lean.src
build codex_patches/CvSL138ActualGapV1.lean.src
build hb/CvSL138HBV1.lean.src
