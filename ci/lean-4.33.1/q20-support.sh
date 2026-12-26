#!/usr/bin/env bash
# Assemble only the 4.33.1 support build in an empty scratch directory.
# Keep the checkout and all previously compiled arithmetic overlays intact.
set -euo pipefail
root=$PWD
stage=$1
test -d "$stage"
test -z "$(ls -A "$stage")"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.33.1
sub=FormalConjecturesUtil/AegisQ20
check_tree() {
    test -z "$(find "$sub" ! -type d ! -type f -print -quit)"
    find "$sub" -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum | cut -d' ' -f1
}
current=$(check_tree)
test "$current" = "9aa62957a3e0e240f4e6ae2fc5c24f0fbc9af33e69da7e7aa6fd5bad47e1cab5"
cp -a lakefile.toml lake-manifest.json lean-toolchain \
   FormalConjecturesUtil.lean FormalConjecturesUtil \
   FormalConjecturesForMathlib.lean FormalConjecturesForMathlib "$stage/"
cd "$stage"
test "$(check_tree)" = "$current"
# No .olean, workflow or problem target is part of this patch.
patch="$root/ci/lean-4.33.1/q20-source.patch"
printf '%s  %s\n' '7eb928be18b434093fd3ba3c41b5f8fd67b5ce0db42de5440aa30e98a4c9fb7c' "$patch" | sha256sum -c -
git apply --no-index --check "$patch"
git apply --no-index "$patch"
compat=$(check_tree)
test "$compat" = "d66b7f4edb5cfda329f3d6c58add13c04b90ee1c9c5f8dfbe9cfa911af938c1c"
test "$(find "$sub" -type f -name '*.lean' | wc -l)" = 855
# Use the same disposable runner's 4.33.1 packages and build output.
ln -s "$root/.lake" .lake
printf 'Q20_CURRENT_SOURCE_SHA256=%s\nQ20_COMPAT_SOURCE_SHA256=%s\n' "$current" "$compat"
