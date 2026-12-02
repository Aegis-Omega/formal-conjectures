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
r=$(cd "$(dirname "$0")" && pwd)
cd "$r"
mkdir -p oleans logs
export LEAN_PATH="$r/oleans:$LEAN_PATH"
a=$(cat /workspace/shared/rh-replay/gram-v2-exact-run.path)/regenerated
printf '%s  %s\n' \
  876520105b5e10ce8a3088ee5a4d8e6dde76b535e7f34eb59e58986f90712398 "$a/rr43_data.pkl" \
  73801bd26650f0422c3f7a3b42c4519493d8acf631c8720edab3570f3a0555e8 "$a/cert43_96.pkl" \
  | sha256sum -c -
for source in HfinPackedRow*.lean; do
  m=${source%.lean}
  if [[ -f "logs/$m.sha256" ]] && sha256sum --check --status "logs/$m.sha256"; then continue; fi
  start=$SECONDS
  lean --trust=0 --threads=4 -o "oleans/$m.olean" "$source" > "logs/$m.log" 2>&1
  printf '%s compile [exit 0] %ss\n' "$m" "$((SECONDS-start))"
  start=$SECONDS
  leanchecker "$m" >> "logs/$m.log" 2>&1
  printf '%s leanchecker [exit 0] %ss\n' "$m" "$((SECONDS-start))"
  sha256sum "$source" "oleans/$m.olean" "logs/$m.log" "$a/rr43_data.pkl" "$a/cert43_96.pkl" "$work/lib/Hfin1500PackedSound.olean" > "logs/$m.sha256"
done
