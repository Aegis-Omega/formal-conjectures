#!/usr/bin/env bash
# check.py (unchanged) over every compiled module except MaximalUnramified, in three parallel shards.
set -uo pipefail
source /tmp/claude-0/s/684569232018/eta437/env.sh
E=$S/eta437
grep -Fxv 'TauCeti.NumberTheory.ClassFieldTheory.Brauer.MaximalUnramified' modules | grep -Fxv -f $E/bad.txt > $E/unpatched.txt
echo "modules to check: $(wc -l < $E/unpatched.txt)"
for k in 0 1 2; do awk -v k=$k 'NR%3==k' $E/unpatched.txt > $E/shard$k.txt; done
for k in 0 1 2; do
  ( mapfile -t m < $E/shard$k.txt; python3 -I check.py "${m[@]}" > $E/check$k.out 2>&1; echo "RC=$?" >> $E/check$k.out ) &
done
wait
grep -H '^RC=' $E/check*.out
