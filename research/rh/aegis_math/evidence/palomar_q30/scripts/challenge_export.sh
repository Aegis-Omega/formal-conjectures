#!/bin/bash
# Compile the package's Challenge.lean against the local, clean Mathlib 31ce06ea build (read-only)
# with the pinned Lean 4.37.0-rc1, then export it with the pinned leanexport.
set -o pipefail
P=/root/.elan/toolchains/leanprover--lean4---v4.37.0-rc1
C=/dev/shm/palomar/chal
source /tmp/claude-0/s/364382829702/scratchpad/q30tools/leanpath.env
export LEAN_PATH="$C/out:$LEAN_PATH" PATH="$P/bin:/usr/bin:/bin" LEAN_NUM_THREADS=1 LC_ALL=C.UTF-8
mkdir -p $C/out && cd $C
s=$(date +%s); $P/bin/lean --trust=0 -j1 --tstack=400000 -DautoImplicit=false -DrelaxedAutoImplicit=false -o $C/out/Challenge.olean Challenge.lean > compile.log 2>&1; echo "compile rc=$? $(( $(date +%s)-s ))s" | tee compile.rc
s=$(date +%s); $P/bin/leanexport Challenge -- Quot Quot.mk Quot.lift Quot.ind AegisSubmission.rh AegisSubmission.grh AegisSubmission.dirichlet_strip AegisSubmission.erh AegisSubmission.joint propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam > $C/Challenge-own.ndjson 2> export.err; echo "export rc=$? $(( $(date +%s)-s ))s" | tee export.rc
sha256sum $C/Challenge-own.ndjson; wc -lc < $C/Challenge-own.ndjson
