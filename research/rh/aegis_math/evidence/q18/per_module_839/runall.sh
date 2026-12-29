#!/bin/bash
S=/tmp/claude-0/s/355941116924/scratchpad
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:/usr/bin:/bin LEAN_NUM_THREADS=1
unset LEAN_SRC_PATH LEAN_SYSROOT; export LEAN_PATH=$(cat $S/w8/LEAN_PATH); ulimit -s unlimited
cd $S/l4l; mkdir -p pm
one() { m=$1; $S/l4l/ram/second/PerModule check $m > pm/$m.out 2> pm/$m.err; rc=$?; if [ $rc = 0 ] && grep -q "^L4L_MODULE_OK $m " pm/$m.out; then echo "OK $m $(grep -o 'added=[0-9]*' pm/$m.out)"; else echo "FAIL $m rc=$rc"; fi; }
export -f one; export S
xargs -a mods.txt -P 2 -I{} bash -c 'one {}' > pm_result.txt
awk '{print $1}' pm_result.txt | sort | uniq -c
