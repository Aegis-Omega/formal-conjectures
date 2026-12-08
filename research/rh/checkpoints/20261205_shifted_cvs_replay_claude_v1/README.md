# Shifted CvS / Bagua-central candidates: local replay of the CvS part (2026-12-05)

Pin `0663bb96d81a59348246972ee519c86f25f34047`, Lean 4.33.1, Mathlib `0df444a`.
Local `lean --trust=0` + `leanchecker`, not CI. **Not RH. The 13/8 window is not closed.**

Inputs: `AEGIS-RH-fixed-detector-shifted-cvs-candidate.zip` (sha256 `3da8503d42b9d6f3d168e28b87cf35f9b81e5fa7bd0d5ec8b4d05bd58300b3f1`),
`AEGIS-RH-bagua-central-candidate.zip` (sha256 `6a4f7b74d8008923baa16764a1a97284cccd303ca7aeabd2d159f4aaa0461dc3`).
Both marked themselves UNCOMPILED / BLOCKED_BEFORE_LEAN.

| module | as supplied | after `claude-fixes-shifted.diff` |
|---|---|---|
| `CvSShiftedTauV1` | fails: `Unknown identifier sourceS` (`shiftedEntry_off` uses `sorryAx`) | rc=0, leanchecker 0; fix: `open AEGIS.CvSArchLorentzV1` |
| `CvSShiftedTrendV1` | fails: 6 proof errors, 6× `sorryAx` | rc=0, leanchecker 0; statements unchanged, proofs repaired |
| `CvSCentralSignedContractionV1` | not reached | rc=0, leanchecker 0, unchanged |

All `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]` (see `logs/*.fixed.log`).
Compiled WITHOUT `-DwarningAsError`: `CvSShiftedTauV1` keeps 5 `<;>` linter warnings
(lines 79, 169, 177, 180, 187), `CvSShiftedTrendV1` 2 warnings; the candidates' own `replay.sh` would fail on them.

Not replayed: `RHRealDetectorBaguaFixedGapV1`, `RHRealDetectorCvSShiftBridgeV1`,
`RHRealDetectorBaguaCentralSchurV1` (need `RHRealDetectorScalarV1`, `RHRealDetectorPrimeLowerV1`,
not in the uploads, Dropbox, or `AEGIS-window-canonical-and-l138-20261129.zip`).
Even then, `rh_of_eventual_shifted_symbol_upper` reduces RH to an OPEN eventual subexponential
upper bound on the shifted symbol; none of these modules supplies it.

Sources are stored as `.lean.src` (outside the build).
