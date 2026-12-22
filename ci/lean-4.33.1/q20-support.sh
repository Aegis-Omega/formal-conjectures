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
test "$current" = "d2b54b0af1b20eb360695480c8936a3b9561cc0186b3540066398780c697140e"
cp -a lakefile.toml lake-manifest.json lean-toolchain \
   FormalConjecturesUtil.lean FormalConjecturesUtil \
   FormalConjecturesForMathlib.lean FormalConjecturesForMathlib "$stage/"
cd "$stage"
test "$(check_tree)" = "$current"
# No .olean, workflow or problem target is part of this patch.
patch="$root/ci/lean-4.33.1/q20-source.patch"
printf '%s  %s\n' '581942536108f46cc66182676f7eb6aeb71979d4484951127cbde9ff49720f83' "$patch" | sha256sum -c -
git apply --no-index --check "$patch"
git apply --no-index "$patch"
compat=$(check_tree)
test "$compat" = "4ad4629cffcc0be9290f8792837571ddbeca6ca02c77d28d350d002753a9b529"
test "$(find "$sub" -type f -name '*.lean' | wc -l)" = 854
# Use the same disposable runner's 4.33.1 packages and build output.
ln -s "$root/.lake" .lake
printf 'Q20_CURRENT_SOURCE_SHA256=%s\nQ20_COMPAT_SOURCE_SHA256=%s\n' "$current" "$compat"
