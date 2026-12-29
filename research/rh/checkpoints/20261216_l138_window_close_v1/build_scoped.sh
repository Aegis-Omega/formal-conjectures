#!/usr/bin/env bash
# Usage: build_scoped.sh MODULE_LIST_FILE JOBS
# Runs ci_build.py close/src close/out JOBS MODULE_LIST_FILE inside a memory-capped systemd scope,
# with 16G of swap on the runner and a memory heartbeat every 2 min (also kept in close/heartbeat.log).
# Runs 49847730477, 49886931337 and 49971020121 lost their runner to memory starvation; run
# 49978710522 showed why: one CvSDiagL138D* module peaks at ~10.5 GB.
# Run 49984563469 lost 5 of 40 shard runners: late D modules peak at ~14 GB RSS, which with
# MemoryMax=RAM-2G starved the runner itself. The scope now leaves 3G of RAM to the runner and
# may use up to 8G of swap.
set -euo pipefail
list=$1 jobs=$2
sudo fallocate -l 16G /mnt/l138.swap && sudo chmod 600 /mnt/l138.swap
sudo mkswap /mnt/l138.swap >/dev/null && sudo swapon /mnt/l138.swap && free -g
export LEAN_PATH="$(paste -sd: prebuilt.txt):$PWD/.li-provider/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
ram_mb=$(awk '/MemTotal/{print int($2/1024)}' /proc/meminfo)
(while sleep 120; do echo "[mem $(date -u +%T)] $(free -m | awk '/Mem|Swap/{printf "%s used=%s ", $1, $3}')";
   ps -o rss=,args= -C lean,leanchecker | awk '{printf "  rss=%dMB %s\n", $1/1024, $NF}' || true;
 done) 2>&1 | tee -a close/heartbeat.log &
sudo systemd-run --scope --quiet -p MemoryMax=$((ram_mb - 3072))M -p MemorySwapMax=8G \
  sudo -u "$(id -un)" env PATH="$PATH" LEAN_PATH="$LEAN_PATH" HOME="$HOME" \
  CI_BUILD_TIMEOUT="${CI_BUILD_TIMEOUT:-3600s}" \
  python3 -I "$CK/ci_build.py" close/src close/out "$jobs" "$list"
