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
out=$(cd "$(dirname "$0")" && pwd)
cd "$out"
mkdir -p oleans logs
export LEAN_PATH="$out/oleans:$LEAN_PATH"
compile() {
  local mod=$1
  if [[ -f "oleans/$mod.olean" && -f "logs/$mod.sha256" ]] &&
      sha256sum --check --status "logs/$mod.sha256"; then
    return
  fi
  local start=$SECONDS
  lean --trust=0 --threads=1 -o "oleans/$mod.olean" "$mod.lean" > "logs/$mod.log" 2>&1
  leanchecker "$mod" >> "logs/$mod.log" 2>&1
  sha256sum "$mod.lean" "oleans/$mod.olean" > "logs/$mod.sha256"
  printf '%s [lean 0, leanchecker 0] %ss\n' "$mod" "$((SECONDS-start))"
}
compile HfinRowOneCore
batch=()
for file in HfinRowOneBlock*.lean; do
  compile "${file%.lean}" &
  batch+=("$!")
  if [[ ${#batch[@]} == 3 ]]; then
    for pid in "${batch[@]}"; do wait "$pid"; done
    batch=()
  fi
done
for pid in "${batch[@]}"; do wait "$pid"; done
compile HfinRowOne
