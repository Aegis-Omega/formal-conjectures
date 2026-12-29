S=/tmp/claude-0/-home-user/5add41bc-219b-5e43-8af9-fa8032db80c5/scratchpad; K=$S/krein53; G=$K/pin
export PATH=$HOME/.elan/bin:$PATH
MP=$(for p in $S/wt/fc/.lake/packages/*; do printf '%s:' "$p/.lake/build/lib/lean"; done)
export LEAN_PATH="$G/.lake/build/lib/lean:${MP}$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/lib/lean"
cd $G; mkdir -p evidence-trigram $K/stage
i=0
while IFS=$'\t' read -r name src blob; do
  i=$((i+1)); rel=${name//.//}.olean; out=.lake/build/lib/lean/$rel; mkdir -p "$(dirname "$out")"
  [ "$(git hash-object "$src")" = "$blob" ] || { echo "SOURCE_DRIFT $name" >> $K/trigram_run.log; exit 2; }
  [ -s "$out" ] && grep -q "^$name rc=0" $K/trigram_run.log 2>/dev/null && continue
  f=$src
  s=$SECONDS; lean --trust=0 -o "$out" "$f" > evidence-trigram/module-$(printf %03d $i).log 2>&1; r=$?
  echo "$name rc=$r $((SECONDS-s))s [$i/145]" >> $K/trigram_run.log
  [ $r -ne 0 ] && { echo "FIRST_LEAN_FAILURE $name $src" >> $K/trigram_run.log; exit 1; }
done < $K/ordered-modules.tsv
echo DONE >> $K/trigram_run.log
