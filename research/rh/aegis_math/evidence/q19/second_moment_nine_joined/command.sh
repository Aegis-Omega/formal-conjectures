export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:/usr/bin:/bin LEAN_NUM_THREADS=1
unset LEAN_SRC_PATH LEAN_SYSROOT; export LEAN_PATH=$(cat lean_path.txt)
lean --trust=0 -DautoImplicit=false -DmaxHeartbeats=4000000 SecondMomentNineJoined.lean > out.txt 2>&1; echo RC=$? > rc.txt
