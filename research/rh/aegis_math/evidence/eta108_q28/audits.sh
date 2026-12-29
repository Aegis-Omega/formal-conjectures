#!/usr/bin/env bash
# Review runs for AEGIS-Q27-AuditEta-diff and AEGIS-AuditEta-59 on the rebuilt objects.
# Each step records its exit status; nothing is written into the packages or into out/.
set -uo pipefail
S=/tmp/claude-0/s/364382829702/scratchpad; W=/dev/shm/q28w; A=$W/audit
B=$S/dl/eta108/x; DD=$S/dl/auditdiff/x; D59=$S/dl/audit59/x
export PATH=/root/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin:$PATH
export LEAN_PATH="$W/out:$W/mobj" LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=15
ulimit -s 524288
args=(--trust=0 -j1 --tstack=400000 -DwarningAsError=true -DautoImplicit=false)
step(){ local d=$1 n=$2; shift 2; local t=$SECONDS rc=0; (cd "$d" && "$@") > "$d/$n.log" 2>&1 || rc=$?; echo $rc > "$d/$n.rc"; echo "$(date +%T) $n rc=$rc $((SECONDS-t))s" | tee -a $A/steps.txt; }
mkdir -p $A/{eta-base,eta-trace,joint,bagua,userbase,negctl,ctlbase}; : > $A/steps.txt
ln -sfn $W/out $A/userbase/out
cp $B/AuditEta.lean $B/paths.py $A/eta-base/; cp $DD/AuditEtaTrace.lean $A/eta-trace/
cp $DD/AuditJoint272.lean $A/joint/; cp $DD/AuditBagua16.lean $A/bagua/
step $A/eta-base AuditEta lean "${args[@]}" AuditEta.lean
step $A/eta-base paths python3 -I paths.py AuditEta
step $A/eta-trace AuditEtaTrace lean "${args[@]}" AuditEtaTrace.lean
step $A receipt python3 -I $D59/receipt.py eta-base/AuditEta.json --out delta-eta.json
step $A compare-eta python3 -I $DD/compare.py eta-base/AuditEta.tsv --base userbase --out rubovi-eta.json --limit 10
step $A compare-eta-fp python3 -I $DD/compare.py eta-trace/AuditEta.tsv --fp eta-trace/AuditEta.fp --base userbase --out rubovi-eta-fp.json --limit 10
step $A tsv-same cmp eta-base/AuditEta.tsv eta-trace/AuditEta.tsv
step $A/joint AuditJoint272 lean "${args[@]}" AuditJoint272.lean
step $A compare-joint python3 -I $DD/compare.py joint/AuditJoint272.tsv --fp joint/AuditJoint272.fp --base userbase --out rubovi-joint.json --limit 10
step $A/bagua AuditBagua16 lean "${args[@]}" AuditBagua16.lean
step $A compare-bagua python3 -I $DD/compare.py bagua/AuditBagua16.tsv --fp bagua/AuditBagua16.fp --base userbase --out rubovi-bagua.json --limit 10
# negative control of AuditEta-59, on the original base sources and the rebuilt objects
ln -sfn $B/src $A/ctlbase/src; ln -sfn $W/out $A/ctlbase/out; cp $B/AuditEta.lean $B/paths.py $A/ctlbase/
step $A/negctl proof_control env MATHLIB_OBJ=$W/mobj bash $D59/proof_control.sh $A/ctlbase
step $A/negctl ctl-receipt python3 -I $D59/receipt.py edge/AuditEta.json
step $A/negctl ctl-compare python3 -I $DD/compare.py edge/AuditEta.tsv --limit 2
echo END | tee -a $A/steps.txt
