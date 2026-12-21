# Q18 evidence (Lean4Lean, `split` @ 8db0e426)

Logs copied from the Claude session of 2026-12-21; nothing here was re-run.

* `period_coefficients/`: the single module `Lib.PadicComparison.Primitive.PeriodCoefficients`, checked by Lean4Lean pin 8a3735aa with the one-line change in `checker.diff` (`whnfCoreCache` not written). stdout, stderr, exit code, command, inputs and hashes.
* `per_module_839/`: the per-module run with the unmodified pin over the 840 non-base modules (839 OK, incl. `AegisSplitRiemannV1 added=3`; the 840th killed by memory). `pm_logs.tar.gz` holds every per-module stdout/stderr; `pm_logs.sha256` lists their hashes.
* `bisection/`: the diagnosis that located the memory blow-up in `whnfCoreCache` (probe source, runner, per-piece logs), the `Skip` replay variant (71/72 with `tiltTheory` on the native kernel), and the verbose pin log up to the kill.

This is not a replay of all 218465 declarations by the unmodified Lean4Lean. `MANIFEST.sha256` covers every file in this directory.
