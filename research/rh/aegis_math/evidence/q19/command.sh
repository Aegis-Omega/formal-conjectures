#!/usr/bin/env bash
# Commands as run in the Claude session (Lean 4.33.1, Mathlib 0df444a3, Split env built from
# formal-conjectures @ 8db0e4268ab2edd998ae19913cd6e8ed160664e6). LEAN_PATH: see cover/run.txt.
export LEAN_NUM_THREADS=1; unset LEAN_SRC_PATH LEAN_SYSROOT
lean --trust=0 -DautoImplicit=false -DmaxHeartbeats=4000000 cover/CoverCodim.lean
lean --trust=0 -DautoImplicit=false -DmaxHeartbeats=4000000 sixth/SixthCodim.lean
# dependency scans (metaprograms, no kernel claim; default trust level)
lean deps/Deps.lean
lean deps/DepsCodim.lean
lean --trust=0 -DautoImplicit=false -DmaxHeartbeats=4000000 n_le_pow/NLePow.lean
lean --trust=0 -DautoImplicit=false -DmaxHeartbeats=4000000 level_lower/LevelLower.lean
lean --trust=0 -DautoImplicit=false -DmaxHeartbeats=4000000 second_moment/SecondMomentLower.lean
# probes (default trust, diagnostics only): second_moment/probes/{Diag1,Diag4,Diag5,Coef1,Coef15,Coef2}.lean
lean -DautoImplicit=false -DmaxHeartbeats=4000000 second_moment/probes/<name>.lean
lean --trust=0 -DautoImplicit=false exp_slack/ExpSlack.lean
