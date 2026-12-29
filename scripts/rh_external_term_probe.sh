#!/usr/bin/env bash
# Copyright 2026 The Formal Conjectures Authors.
# SPDX-License-Identifier: Apache-2.0
# Check the Q20 term against Mathlib's RiemannHypothesis while the official
# file stays the upstream bytes. The gate's exit status decides the step.
set -euo pipefail
EVIDENCE="$1"
TARGET="FormalConjectures/Millennium/RiemannHypothesis.lean"
TERM="AegisOmega.fixed_riemannHypothesis"
MODULE="FormalConjecturesUtil.AegisQ20.AegisFixedRiemannV1"
GATE=(python3 scripts/rh_official_target_gate.py --source "$TARGET"
      --external-term "$TERM" --external-module "$MODULE")
mkdir -p "$EVIDENCE"

"${GATE[@]}" --receipt "$EVIDENCE/external-receipt.json" \
  --write-external-probe "$EVIDENCE/RHExternalTermProbe.lean"
lake build "$MODULE"

set +e
lake env lean --trust=0 "$EVIDENCE/RHExternalTermProbe.lean" > "$EVIDENCE/external-probe.log" 2>&1
lean_rc=$?
lake env leanchecker "$MODULE" > "$EVIDENCE/external-kernel.log" 2>&1
checker_rc=$?
set -e
cat "$EVIDENCE/external-probe.log" "$EVIDENCE/external-kernel.log"
if [ "$checker_rc" -eq 0 ]; then
  echo 'RH_KERNEL_REPLAY=PASS' >> "$EVIDENCE/external-kernel.log"
fi

"${GATE[@]}" --receipt "$EVIDENCE/external-receipt.json" \
  --log "$EVIDENCE/external-probe.log" --lean-exit "$lean_rc" \
  --axioms-log "$EVIDENCE/external-kernel.log"
