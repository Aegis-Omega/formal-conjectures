# L138 Gram checkpoint at NP = 1500

This checkpoint extends AEGIS commit `0663bb96d81a59348246972ee519c86f25f34047`.
The original replay used Lean 4.33.1
(`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.

- `Hfin1500CorrectionCap.lean` proves the correction allowance in
  `scaledP_le_gap` from the stated low-frequency tau and diagonal box bounds.
- `evidence/row0`, `evidence/row1`, and `evidence/latest` preserve the
  checked residual rows 0 through 3. The next unchecked row is 4.
- `evidence/latest/HfinPackedArchiveV22.lean` checks the six correction
  vector entries used at matrix coefficient (2, 2).
- `evidence/exact` contains the saved integer matrix, proposed factor,
  outward dyadic boxes, exact external verifier, and its receipt.

The high-row and tail estimates, the full packed Lean check, and the
coefficient-wise equality of the saved matrix with `archiveP` remain
open in this checkpoint. Files named `Open*` and diagnostic probes
with errors in their archived logs preserve the literal open goals.

## Replay evidence

The shell scripts in `evidence` retain the original workspace paths.
Running them in another checkout requires mapping those paths and
providing the pinned Lean dependencies and imported modules on
`LEAN_PATH`. The original source and log hashes are preserved.
The compiled Lean cache is local to the original workspace.
The external exact check is separate from the Lean checks.
