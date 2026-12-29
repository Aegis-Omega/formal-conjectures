#!/usr/bin/env bash
# Copies of AegisEtaSevenV1.lean with one extra import line, compiled outside out/; then the
# structural hashes and direct dependencies of AegisERH.EtaRay108.same (ProbeSame.lean),
# for the plain local object and for each variant.
set -uo pipefail
W=/dev/shm/q28w; X=$W/sevenvariants; T=$(dirname "$(readlink -f "$0")"); rm -rf $X; mkdir -p $X
export PATH=/root/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin:$PATH LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=15
ulimit -s 524288
flags=(--trust=0 -j1 --tstack=400000 -DwarningAsError=true -DautoImplicit=false)
probe(){ (cd $X && LEAN_PATH=$1 lean --trust=0 -j1 --tstack=400000 $T/ProbeSame.lean > $2 2>&1; echo "probe $(basename $2) rc=$?"); }
probe "$W/out:$W/mobj" $X/local.out
for imp in Mathlib.Algebra.Order.Star.Real Mathlib.NumberTheory.LSeries.Dirichlet; do
  d=$X/$imp; mkdir -p $d/src $d/obj
  python3 -I -c "import sys;t=open(sys.argv[1]).read();o='import AegisEtaWeightsV1\n';assert t.count(o)==1;open(sys.argv[2],'w').write(t.replace(o,o+'import '+sys.argv[3]+'\n'))" $W/src/AegisEtaSevenV1.lean $d/src/AegisEtaSevenV1.lean $imp
  (cd $d/src && LEAN_PATH=$W/out:$W/mobj lean "${flags[@]}" -o $d/obj/AegisEtaSevenV1.olean AegisEtaSevenV1.lean > $d/compile.log 2>&1; echo "compile with $imp rc=$?")
  probe "$d/obj:$W/out:$W/mobj" $X/$imp.out
done
(cd $X && LEAN_PATH=$W/out:$W/mobj lean --trust=0 -j1 --tstack=400000 $T/Probe7.lean > probe7.out 2>&1; echo "Probe7 rc=$?")
(cd $X && LEAN_PATH=$W/out:$W/mobj lean --trust=0 -j1 $T/ProbeDir.lean > probedir.out 2>&1; echo "ProbeDir rc=$?")
