#!/usr/bin/env bash
# Steps of replay.sh up to compile.py, same commands; JOBS=3.
set -euo pipefail
source /tmp/claude-0/s/684569232018/eta437/env.sh
sha256sum -c SHA256SUMS > /dev/null
python3 -I verify.py
tar -xJf tau-source.tar.xz --no-same-owner
lean --version | grep -F 0b77e12952ad39077d80d8bd6b66d601f225c321
(cd "$MATHLIB_OBJ" && sha256sum -c - < "$R/evidence/objhashes" > /dev/null)
echo OBJHASHES_OK
mkdir -p out logs
mapfile -t goals < roots
JOBS=3 python3 -I compile.py "${goals[@]}"
echo COMPILE_DONE
