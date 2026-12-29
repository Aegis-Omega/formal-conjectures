# Next steps (state at 2026-12-02, head of this branch)

Kernel-checked locally (`--trust=0`, `leanchecker`, standard axioms):
`window_13_16_of_checks : CentreIntervals → checkAllowance = true → (13/8 window)` (`hb_replay/`), on top of
the 123-module build of `codex_l138/` (`build_order.tsv`, patches in `codex_l138/claude_patches/`) and Codex's
`CvSL138ChecksV1`, `CvSL138ActualGapV1`, `CvSL138HBV1` from PR #101 (`7b98eb3`).

Open, exactly two inputs:
1. `CvSL138ChecksV1.CentreIntervals` (719 × 719 cells; 258 840 with `lowerForm_symm`). Plan: compute shared
   caches once (moments and `farDiag` per mode, `normNear` per row, `nearDenom`) as checked blocks, then check
   cells in row blocks over the caches. Cell (0,1) reported closed by Codex (not yet on #101).
2. `CvSL138AllowanceEvalV1.checkAllowance = true` (Codex: remaining `nearModelSum`, `farModelSum`, `nearErrorSum`).

Rebuild from scratch: pin checkout, `replay.sh` for this checkpoint's closures, then `codex_l138/build_order.tsv`
in order with `lean --trust=0` (sources `.lean.src`; `PIN:` paths on the pin), then `codex_l138/replay-hb.sh` from
#101, then `hb_replay/CvSWindowL138OfChecksV1.lean`. Peak memory per module ≤ ~12 GB; run serially.
The 13/8 window is NOT closed. Not RH.
