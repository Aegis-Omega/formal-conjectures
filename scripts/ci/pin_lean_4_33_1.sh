#!/usr/bin/env bash
# Pin the checkout to Lean v4.33.1 / Mathlib 0df444a for RH replay workflows.
# The repository moved to v4.34.1; these replays certify sources built on v4.33.1.
# Only lean-toolchain, the Mathlib rev in lakefile.toml and lake-manifest.json change.
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$root"
echo 'leanprover/lean4:v4.33.1' > lean-toolchain
sed -i 's/^rev = "v4\.[0-9.]*"$/rev = "v4.33.1"/' lakefile.toml
grep -Fqx 'rev = "v4.33.1"' lakefile.toml
cp ci/lean-4.33.1/lake-manifest.json lake-manifest.json
grep -Fq 0df444a360eaa60ab8c11dca51a86af692955474 lake-manifest.json
echo PINNED_LEAN=v4.33.1
