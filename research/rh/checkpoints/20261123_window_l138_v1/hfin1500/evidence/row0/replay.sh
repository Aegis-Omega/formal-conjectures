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
printf '%s  %s\n' 320eb4511d7f85adb7121c5e3ee817f468c2003fddbe6292914c4ad35e82812b "$work/dropbox/package.zip" | sha256sum -c -
cd "$work/repo/$rel"
lean --trust=0 --threads=1 -o "$work/lib/Hfin1500PackedSound.olean" Hfin1500PackedSound.lean
printf 'lean --trust=0 Hfin1500PackedSound [exit 0]\n'
leanchecker Hfin1500PackedSound
printf 'leanchecker Hfin1500PackedSound [exit 0]\n'
cd "$(dirname "$0")"
lean --trust=0 --threads=1 --memory=14000 -o "$work/lib/Hfin1500PackedPilot.olean" Hfin1500PackedPilot.lean
printf 'lean --trust=0 Hfin1500PackedPilot [exit 0]\n'
leanchecker Hfin1500PackedPilot
printf 'leanchecker Hfin1500PackedPilot [exit 0]\n'
