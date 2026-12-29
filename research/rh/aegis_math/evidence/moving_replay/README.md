# MOVING-02: local kernel replay of AEGIS-Moving-2812

Lean 4.34.1 replay from source of `AEGIS-Moving-2812.zip`
(`f5ebd4a96a4c826e196309acc5d2dd0b09096e67960feb7821863bd5c5e7a791`) on its base
`AEGIS-Inert-9239-2812.zip` (`7b0872a1dabb83f05aaad80169f140d155d222e9814baca4029700f95779aa73`).
The packages and their stored receipts are described in MOVING-RECEIPTS-01
(`../moving_receipts/README.md`). One container, no CI.

## Setup

`environment.txt`: official Lean 4.34.1 `5045d0056413266e57c625dcd7c365b10e377c52`,
`leanchecker` `ccef1bfe…` and `libleanshared.so` `6b30cc96…` (the hashes pinned in the package's
`bind/fresh.py`). Mathlib `d13f23b7` from cache.mathlib.org (`lake exe cache get`), in a checkout of
formal-conjectures `57cf1da9` whose `lean-toolchain` and `lake-manifest.json` equal the package's.

## Driver

The package's `replay.py --preflight` passes its plan, `verify.py`, the compiler hashes, the project
pins and all 492 external object fingerprints, then stops: `bind/fresh.py` requires Linux cgroup v2,
and this host has cgroup v1 only. `moving_par.py` (this directory) runs the same steps as
`replay.py --out`, with three differences:

1. no cgroup v2: `leanchecker -v --fresh MovingRoot` runs under a /proc VmRSS watcher with a
   13 GiB cap, with the same command, environment and pinned hashes as `fresh.py`, and the input
   seal is taken before and after;
2. modules compile three at a time in DAG order, each with the package's own command line
   (`lean --trust=0 -j1 --tstack=400000 -DautoImplicit=false -DrelaxedAutoImplicit=false`, plus
   `-DwarningAsError=true` outside OAI);
3. `--resume`: a container restart at 16:53 UTC stopped the first run at 797/1,107 compiled
   (`run-segment1.log`). The second run (`run-segment2.log`) kept a module only if its RC file
   said 0 and its object hash equalled the package's `receipt/build.json` record (797 kept), and
   compiled the other 310 (`compile-seconds.json`).

## Results

`DRIVER_RC=0` at 17:19 UTC.

| Step | Result |
|---|---|
| Plan, `verify.py --base` | DAG and 1,107 source hashes match; PASS |
| Compile | 1,107/1,107 RC 0; `objects.tsv`: 0 of 1,107 objects differ from `receipt/build.json` |
| `leanchecker -v` on the 16 records | 16 × RC 0 (`logs/*.check.*`) |
| Inert bind (`logs/bind-base.log`) | `STATEMENT_EQUAL 52601 mismatch=0`; `REBIND` of `Inert.detected_channel` 87,168 (58 parts), `Inert.inert_zero_exclusion` 124,061 (83), `Inert.inert_riemannHypothesis` 124,087 (84), each `external_imports=0 deltas=0` |
| Moving bind (`logs/export.log`) | `STATEMENT_EQUAL 60341 mismatch=0`, `RELATIVE_BEFORE_RH true`, `PREFIX_TERMS_EQUAL 124087 parts=84 mismatch=0`, `REBIND AegisOmega.Moving.joint 136765 external_imports=0 parts=93 deltas=0` |
| Closed parts | 93; `cone/BOUND.sha256` equals the package's, input seal `cacd5a514a17ce256f94883060a87a7e6498b33f76f324023acc27f44ea918a2` |
| `leanchecker -v --fresh MovingRoot` (`cone/fresh.json`) | RC 0 in 384 s, peak observed RSS 1,368,899,584 B, seal unchanged after (the package's record: RC 0, 255 s, 1,340,776 KiB) |
| Negative control (`logs/negative.log`) | `RootMismatch` gives `joint` the proof `inert_riemannHypothesis`; the kernel rejects it: "declaration type mismatch, 'AegisOmega.Moving.joint' has type RiemannHypothesis but it is expected to have type AegisSpec.All"; RC 1 as required |

`compare.tsv`: `BOUND.sha256`, `parts.tsv`, `fresh.log`, `proof-edges.tsv` and `proof-owners.tsv`
are byte-identical to the package's `receipt/graph/` files (the last two after `xz -d`), and
`MathlibStatement.olean` equals `ref.sha256`. Only the zstd-compressed `MovingPiece*.olean.zst`
files differ in bytes from `compressed.sha256`; the parts checked are the decompressed ones, which
match `BOUND.sha256`.

## Kind

lean_kernel, local replay. The kernel accepted `AegisOmega.Moving.joint : AegisSpec.All`, where
`All := _root_.RiemannHypothesis ∧ Lines` (MOVING-RECEIPTS-01), from source, with the axioms
`Classical.choice`, `Quot.sound` and `propext`. The closure includes the 21,462 OpenAI declarations
recorded in MOVING-RECEIPTS-01; the roles are as in JOIN-REVIEW-01. Kinds are not promoted.

## Files

`moving_par.py`, `run-segment1.log`, `run-segment2.log`, `objects.tsv` (module, recorded object,
replayed object), `compile-seconds.json`, `compare.tsv`, `environment.txt`; `logs/`: checker,
bind, statement, export and control logs with their RC files; `cone/`: `BOUND.sha256`,
`parts.tsv`, `fresh.json`, `fresh.log`. The per-module compile logs and the objects are not
included.
