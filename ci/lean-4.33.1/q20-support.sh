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
test "$current" = "d91478c7926b55f5ea6fc8983060e45c609fab4dc5f2a7b1a66ad17a5ebe02dd"
cp -a lakefile.toml lake-manifest.json lean-toolchain \
   FormalConjecturesUtil.lean FormalConjecturesUtil \
   FormalConjecturesForMathlib.lean FormalConjecturesForMathlib "$stage/"
cd "$stage"
test "$(check_tree)" = "$current"
# No .olean, workflow or problem target is part of this patch.
patch="$root/ci/lean-4.33.1/q20-source.patch"
printf '%s  %s\n' 'f18afc3cf3ad80449a2514b63982cb9c0501b09035a2181dc16870dd4c454bb4' "$patch" | sha256sum -c -
git apply --no-index --check "$patch"
git apply --no-index "$patch"
compat=$(check_tree)
test "$compat" = "7b86faa4768f94a98b6e075947bf050e9b61743ff483a8b601abda7989b8c8d8"
test "$(find "$sub" -type f -name '*.lean' | wc -l)" = 873
# Use the same disposable runner's 4.33.1 packages and build output.
ln -s "$root/.lake" .lake
printf 'Q20_CURRENT_SOURCE_SHA256=%s\nQ20_COMPAT_SOURCE_SHA256=%s\n' "$current" "$compat"
