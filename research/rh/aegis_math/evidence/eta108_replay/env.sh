S=/tmp/claude-0/s/684569232018; R=$S/eta437/replay
TC=/root/.elan/toolchains/leanprover--lean4---v4.37.0-rc1
export PATH=$S/eta437/bin:$TC/bin:$PATH LEAN_SYSROOT=$TC MATHLIB_OBJ=$S/eta437/mathlib_obj
export TAU_SRC=$R/tau LEAN_PATH="$R/out:$S/eta437/mathlib_obj" LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=15
ulimit -s 524288
cd $R
