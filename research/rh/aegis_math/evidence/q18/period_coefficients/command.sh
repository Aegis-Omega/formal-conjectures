#!/bin/bash
# Exact invocation used on 2026-12-21 (Claude session, local container). Not re-run.
S=/tmp/claude-0/s/355941116924/scratchpad
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:/usr/bin:/bin LEAN_NUM_THREADS=1
unset LEAN_SRC_PATH LEAN_SYSROOT
export LEAN_PATH=$(cat $S/w8/LEAN_PATH)   # split aobj : w7 aobj : rebuilt ext (obj796) : packages
ulimit -s unlimited
cd $S/l4l
$S/l4l/ram/second/PerModuleNC check Lib.PadicComparison.Primitive.PeriodCoefficients > nc.out 2> nc.err; echo RC=$? > nc.rc
# Build of PerModuleNC (Lean4Lean pin 8a3735aa + checker.diff), from src2/:
#   for each of the 18 Lean4Lean modules in import order:
#     lean --trust=0 -j1 --tstack=65536 -o obj2/<M>.olean -c ir2/<M>.c <M>.lean ; leanc -O3 -DNDEBUG -c ir2/<M>.c -o ir2/<M>.o
#   lean --trust=0 -j1 --tstack=65536 -c PerModuleNC.c PerModuleNC.lean
#   leanc -leanshared -O3 -DNDEBUG -Wl,-rpath,$TOOLCHAIN/lib/lean PerModuleNC.c <18 Lean4Lean .o> <9 Batteries .o> \
#     -lInit_shared -lleanshared_2 -lleanshared_1 -lleanshared -o PerModuleNC
