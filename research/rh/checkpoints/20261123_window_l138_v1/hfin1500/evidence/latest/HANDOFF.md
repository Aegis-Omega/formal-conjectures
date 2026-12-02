# L138 · NP 1500 · correction and packed rows

The baseline is recorded in pins-and-inputs.txt. Do not rebuild trace or rerun packed rows 0 and 1. This batch reuses the saved Pint, q=96 factor and analytic scale from Hfin1500GapComparison.

- ProbeCorrectionParity.lean reproduces why correction_energy alone does not prove the dyadic error bound.
- Hfin1500CorrectionCap.correctionError_le_capIn closes exactly the correction premise of scaledP_le_gap from the existing four low-box hypotheses. It splits the two numerator perturbations, cancels each normalization against its own squared norm, and sums the two half-budget bounds. The cap is unchanged.
- Packed rows 2 and 3 each use 30 blocks of 24 columns (last block shorter). Compiler and checker return 0 and source, olean and log receipts are in logs. The next unchecked packed row is 4. Run check.sh from this directory to verify receipts and skip retained modules.
- OpenHfin1500GapAfterCorrection.lean gives the high-row bound as the first remaining analytic goal and the Gram2 tail bound as the second. This does not include the separate obligation to match every archiveP coefficient to the stored Pint and assemble all packed rows.

Direct evaluation of archiveP at (2,2) reached the 65 s limit (RC 124).
Chunking the input literals reduced table-only elaboration from 28.073 s to 7.346 s.
The chunked full-entry evaluation reached 14,521,080 KiB RSS and was stopped (RC 143).
HfinPackedArchiveV22 separately proves the six archiveV entries for modes 0 and 1 on
frequencies -358, -357 and -356 from those exact chunked inputs.
The next untested coefficient step is to checkpoint the high-divisor sums for this
three-frequency stencil, then combine Z and the six verified V values against the
unchanged Pint literal at (2,2).
