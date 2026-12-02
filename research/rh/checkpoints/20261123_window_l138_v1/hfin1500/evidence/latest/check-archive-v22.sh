#!/usr/bin/env bash
set -euo pipefail
work=/workspace/scratch/rh-hfin-1500
rel=research/rh/checkpoints/20261123_window_l138_v1/hfin1500
export PATH="$HOME/.elan/bin:$PATH"
cd /workspace/aegis-rh-replay/research/rh/aegis_rh_weil
[[ $(git -C "$work/repo" rev-parse HEAD) == 0663bb96d81a59348246972ee519c86f25f34047 ]]
[[ $(lean --githash) == 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 ]]
[[ $(git -C .lake/packages/mathlib rev-parse HEAD) == 0df444a360eaa60ab8c11dca51a86af692955474 ]]
export LEAN_PATH="$work/lib:/workspace/scratch/rh-near-far-20261129/lib:$(lake env printenv LEAN_PATH)"
export PATH="$(lean --print-prefix)/bin:$PATH"
cd "$(dirname "$0")"
mkdir -p oleans
export LEAN_PATH="$PWD/oleans:$LEAN_PATH"
timeout 75s lean --trust=0 --threads=1 -o oleans/HfinPackedArchiveV22.olean HfinPackedArchiveV22.lean
printf "lean --trust=0 HfinPackedArchiveV22 [exit 0]\n"
timeout 75s leanchecker HfinPackedArchiveV22
printf "leanchecker HfinPackedArchiveV22 [exit 0]\n"
