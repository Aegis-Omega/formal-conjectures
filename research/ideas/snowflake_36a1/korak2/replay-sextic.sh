#!/usr/bin/env bash
set -euo pipefail
source_dir="$(cd "$(dirname "$0")" && pwd)"
: "${LEAN_PATH:?Provide the pinned Mathlib build and dependency search path}"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
output_dir="$(mktemp -d)"
trap 'rm -rf -- "$output_dir"' EXIT
cp "$source_dir/../HasseSnowflakeCurve.lean.src" "$output_dir/HasseSnowflakeCurve.lean"
cp "$source_dir"/Sextic*.lean "$output_dir/"
cd "$output_dir"
export LEAN_PATH="$output_dir:$LEAN_PATH"

run() {
  local status=0 start="$SECONDS"
  printf '+ %s\n' "$*"
  "$@" || status=$?
  printf 'rc=%s elapsed_seconds=%s\n' "$status" "$((SECONDS-start))"
  return "$status"
}

run lean --version
sha256sum -- *.lean
for module in HasseSnowflakeCurve SexticTraceV1 SexticCheck{1..5} SexticTraceTableV1 SexticCharacterBitsV1; do
  run lean --trust=0 -j 1 -DwarningAsError=true -o "$module.olean" "$module.lean"
  run leanchecker "$module"
done
