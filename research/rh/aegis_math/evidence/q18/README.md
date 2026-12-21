# Q18 evidence (Lean4Lean, `split` @ 8db0e426)

Logs copied from the Claude session of 2026-12-21; nothing here was re-run.

* `period_coefficients/`: the single module `Lib.PadicComparison.Primitive.PeriodCoefficients`, checked by Lean4Lean pin 8a3735aa with the one-line change in `checker.diff` (`whnfCoreCache` not written). stdout, stderr, exit code, command, inputs and hashes.
* `per_module_839/`: the per-module run with the unmodified pin over the 840 non-base modules (839 OK, incl. `AegisSplitRiemannV1 added=3`; the 840th killed by memory). `pm_logs.tar.gz` holds every per-module stdout/stderr; `pm_logs.sha256` lists their hashes.
* `bisection/`: the diagnosis that located the memory blow-up in `whnfCoreCache` (probe source, runner, per-piece logs), the `Skip` replay variant (71/72 with `tiltTheory` on the native kernel), and the verbose pin log up to the kill.

This is not a replay of all 218465 declarations by the unmodified Lean4Lean. `MANIFEST.sha256` covers every file in this directory.

## Source bytes used for the recorded runs

The [archived manifest](https://github.com/Aegis-Omega/formal-conjectures/blob/0b883e7b7c0c6a91a84d37d56eb332e8060bd6c2/research/rh/aegis_math/evidence/q18/MANIFEST.sha256) pins the original inputs. The Lean files here add the standard repository header and a blank line. The bytes following that prefix are unchanged, including any existing attribution. The historical hashes, line numbers and output logs refer to the original inputs. Use the linked commit to reproduce those runs. The adjacent manifest checks this checkout.
