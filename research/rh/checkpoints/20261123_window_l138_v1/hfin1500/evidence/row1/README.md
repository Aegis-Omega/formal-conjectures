# Hfin NP=1500 · row 1 checkpoint

AEGIS pin 0663bb96d81a59348246972ee519c86f25f34047, Lean 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Pint SHA-256 876520105b5e10ce8a3088ee5a4d8e6dde76b535e7f34eb59e58986f90712398 and cert43_96.pkl SHA-256 73801bd26650f0422c3f7a3b42c4519493d8acf631c8720edab3570f3a0555e8 were checked before extracting literals.

Row 1 means the second row, using zero-based indices. Because L[1,k] = 0 for k > 1 in the stored triangular factor, each Gram entry uses exactly the two available products. The exporter reads the matrix and factor without reconstructing the matrix. Each Lean block derives its intervals directly from the literal Pint row and the two congruence exponents. The 30 elaborated modules cover columns 0..718. HfinRowOne combines them and proves that the residual is 53573966123742146, below 66684703906832391.

To replay in the existing workspace, run bash check.sh in this directory. Each block and the aggregate keep their Lean source, .olean, verification log and SHA-256 receipt. Unchanged checkpoints are reused. The active LEAN_PATH and pins are set in check.sh. Row 0 is outside this build.

The timings compare separate launches with the proof profiler. The pickle read, hash and decode took 0.516 s. The representative import-only launch took 5.408 s, the block 00 launch took 4.942 s and leanchecker on that block took 7.902 s. The actual 30 proof type checks took 1.734 s in total, with median 56.65 ms. These measurements apply to the two-product row 1 and do not estimate the cost of a dense factor row.

The diff adds the exact archive-form arithmetic, the bound scaledP_le_gap at its analytic scale and the scalar caps. The probe applies lowForm_with_cap and caps_fit and leaves the three analytic goals in hfin-1500-gap-open.log. Those goals concern the numerator error, higher rows and the tail. Coefficientwise Lean equality of archiveP with the saved Pint and the remaining packed rows are also pending.
