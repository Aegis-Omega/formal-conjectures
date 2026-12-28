# ETA108-03: fixed Eta108 package (fix1) and its clean-copy kernel replay

## What was wrong

ETA108-02 replayed `AEGIS-Bagua-Eta108-Artin-437-2812.zip` (SHA-256
`a10cbe0ef9be88f28821c1a8a6ba752e60d73aed72477b28c5102f81ca4b7ccd`) at Lean 4.37.0-rc1.
As shipped, `src/AegisBrauerSeriesV1.lean` does not compile:
`Unknown constant ArithmeticFunction.one_eq_delta`. The constant is in
`Mathlib.NumberTheory.LSeries.Dirichlet`, which the file never imports.

The package's records for this module and for `AegisEtaSevenV1` are stale.
Their compile keys are equal to the keys that a fresh run computes, so the objects were reused.
The cause is that `compile.py` keys a module on its source and on the objects of its
direct imports only. When an import further up is narrowed, the downstream record stays valid
for the key even though a fresh compile of the shipped source fails.

## The fix

One line, in `AegisBrauerSeriesV1.diff`:

    import AegisBrauerPrimesV1
    +import Mathlib.NumberTheory.LSeries.Dirichlet

Then the package's own tools regenerated the evidence. `CHANGES.tsv` lists the
10 files that differ from the original, with both SHA-256 values. `README.md` of the package
gained a section "Popravka fix1". Four modules changed key or object:
`AegisEtaSevenV1`, `AegisEtaResiduesV1`, `AegisBrauerSeriesV1` and `AegisBrauerFiniteV1`.
Types, axioms and root modules are unchanged. Five audited roots changed their counts,
as recorded in ETA108-02: exact_conductor 74,298, coefficient 83,370,
conductor_and_coefficients 125,091, eta108_psi 125,092 and negative_coefficient 125,098.
These are the five roots that go through `AegisERH.EtaRay108.same` and now see
`Real.instStarOrderedRing`. Three of them are also in AuditOverlay.

The fixed package is here as a delta. `package-delta/` holds the 10 changed files at their
package paths. To rebuild it, unpack the original zip into a new empty directory and copy
`package-delta/` over it. Then `sha256sum -c SHA256SUMS` passes for all 166 files, and the tree is
identical to the replayed one (checked). The zipped form, `AEGIS-Bagua-Eta108-Artin-437-2812-fix1.zip`,
has SHA-256 `46959d3245d681949b80349bf7f33878a6234f99d5351f06c88192c725db57af`, 9,440,679 bytes and
167 entries in the original order, with the original date and mode.

## Clean-copy replay

The fix1 zip was unpacked into a new empty directory and replayed with its own `replay.sh`
(read before running):

    MATHLIB_OBJ=<Mathlib 31ce06ea objects> JOBS=3 bash replay.sh

Toolchain: Lean 4.37.0-rc1, commit 0b77e12952ad39077d80d8bd6b66d601f225c321.
Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 objects from cache.mathlib.org.
Started 14:16:13 UTC, ended 16:23:01 UTC on 2026-12-28. Full log: `replay.log`.

| Step | Result |
|---|---|
| `verify.py` on the package | 2,215 compiler records and 2,214 checker records verified |
| Compile from source | `PASS 2215 reused 0 skipped 0 failed []` |
| `leanchecker` per module | 2,214/2,214 RC 0. The target `TauCeti...Brauer.MaximalUnramified` has no checker record, as in the original package |
| AuditEta / AuditMasks / AuditArtin / AuditOverlay | PASS 59 / PASS 16 / PASS 76 / PASS 65 |
| Exit | `REPLAY_RC=0` |

`objects-compare.txt` compares the replay's own records with the package's
`evidence/logs.json`: 2,215/2,215 modules have the same object, key, parts and compiler output,
and 2,214 checker runs have RC 0 on that same object.

Evidence kind: `lean_kernel` (fresh compile and leanchecker on this host, standard Lean kernel;
the audits report only `propext`, `Classical.choice` and `Quot.sound`). No second kernel was used.

## What this does not change

The package proves its conditional statements. `after_dirichlet` still assumes
`DirichletLZerosOnLine`, and `after_abelian` still assumes its residual bound.
JOIN-REVIEW-01 in HANDOFF records where the Join package supplies those inputs from Moving.

`AEGIS-Eta108-Join-437-2812` reuses the original, stale records of `AegisBrauerSeriesV1`
(object `03523dd3...`) and `AegisEtaSevenV1` (object `cdef2b74...`). A source replay of the
Join package needs this fix1 base.
