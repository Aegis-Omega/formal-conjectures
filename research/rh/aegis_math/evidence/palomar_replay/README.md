# PALOMAR-02: kernel replay of the Palomar 437 exports

2026-12-28, Claude. Operator answer "De" to the offer, after PALOMAR-REVIEW-01, to run Comparator over the
exports. Local replay from the bound exports: no compilation, no CI, nothing submitted.

## Inputs

* The 34 export parts in the Drive folder "AEGIS · Palomar · Lean 4.37.0-rc1 · 05583615263e" (names and ids in
  [`../palomar_review/drive-listing.tsv`](../palomar_review/drive-listing.tsv)). All 34 have the size and sha256
  listed in the package's `exports.json` ([`parts-check.tsv`](parts-check.tsv)).
* `00-AEGIS-Palomar-REPLAY-437.zip` (sha256 `aaf8be28…`), checked in PALOMAR-REVIEW-01. `replay.py`, `restore.py`,
  `comparator.json` and `exports.json` are unchanged (hashes in [`environment.txt`](environment.txt)).
* Official Lean 4.37.0-rc1 `0b77e129` (elan). `replay.py --tools-only` prints `tools matched`: the 16 pinned files,
  the con-ron override and bubblewrap (0.9.0, Ubuntu package, installed for this run).

## Steps

1. `restore.py ../parts --negative --out exports` ([`restore.log`](restore.log)): Challenge 435,202,492 B, 8,083,004
   lines, `c8e37554…`; Altered `2b8f8cd1…`; Solution-bound 1,438,851,872 B, 26,340,650 lines, `05583615…`. These are
   the hashes in `exports.json`.
2. `rc2/extract.py`, read before running ([`extract.log`](extract.log), [`rc2-source.json`](rc2-source.json)). It
   downloads the official Lean v4.37.0-rc2 Linux release over HTTPS (661,206,118 B, sha256 `21f6c195…`, the pinned
   value) and extracts `bin/con-ron` (sha256 `ef724495…`, the pinned value).
3. `replay.py --exports exports --logs run --negative`, as shipped, stopped before any kernel ran
   ([`first-attempt/`](first-attempt/)). The report shows the Comparator kernel step failing with
   `bwrap: Can't mount proc on /newroot/proc: Operation not permitted`.
4. [`palomar_driver.py`](palomar_driver.py) ran the five jobs ([`driver.log`](driver.log), [`run/`](run/)).

## Deviation from the package

`replay.py` runs every job inside its own bubblewrap layer. Comparator then starts a second bubblewrap sandbox for
each kernel. On this host a bubblewrap sandbox cannot mount `/proc` inside another one. This holds both for
`replay.py`'s layer and for the layer in the Palomar session's own `stock.cmd`, while a single sandbox works
([`nested-proc-test.txt`](nested-proc-test.txt)).

`palomar_driver.py` imports `replay.py` and uses its `check_tools`, `config` and `expect` functions unchanged. It runs
the same five jobs, with the same environment variables (`COMPARATOR_BWRAP=/usr/bin/bwrap`, `LEAN_NUM_THREADS=1`,
…) and the same arguments. One thing differs: the three Comparator jobs run without `replay.py`'s outer layer.
Comparator still runs its kernels in its own bubblewrap sandbox; every report has `"sandboxed": true`, and `expect`
requires it. con-ron and NanoDa run inside `replay.py`'s outer layer unchanged. The exact commands are in
`run/*.cmd`.

## Results

Driver RC 0, 21:57:51–22:11:57 UTC; peak memory in use 5.93 GB ([`mem.tsv`](mem.tsv)).

| Job | RC | Outcome |
|---|---|---|
| `stock`: Comparator, `comparator.json` | 0 | `accepted`. `compare_statements` success, `check_axioms` success, kernel `Lean default` success; the build and export steps are skipped because the inputs are exports. |
| `conron2`: con-ron rc2 `--verified`, 2 workers | 0 | `con-ron: accepted 136018 declarations (--verified)`; parse 13.6 s, check 55.6 s. |
| `nanoda`: `nanoda_bin`, 4 threads | 0 | No output; the package checks the RC only. |
| `altered`: negative control, `AegisSpec.All` with `∨` for `∧` | 1 | `failure` at `compare_statements`: `Const does not match between challenge and target 'AegisSpec.All'`. No kernel ran. |
| `original_config`: negative control, earlier configuration | 1 | `failure` at `compare_statements`: `Challenge definition is not sorried: 'AegisSpec.trivialZeros'`. |

After the jobs, the three exports still had the hashes in `exports.json` (`bound exports unchanged`).

`comparator.json` names the theorems `AegisSubmission.rh`, `grh`, `dirichlet_strip`, `erh` and `joint`, no
definitions, and permits the axioms `propext`, `Quot.sound` and `Classical.choice`.

## What this shows

In the export `Solution-bound.ndjson`, the five theorems have the same statements as in `Challenge.ndjson`, use only
the three permitted axioms, and pass the Lean kernel. con-ron (`--verified`) and NanoDa accept the whole solution
export (136,018 declarations). Comparator compares each statement together with the definitions it depends on:
the `AegisSpec` definitions and the Mathlib definitions they use, such as `RiemannHypothesis`, `riemannZeta`,
`NumberField.dedekindZeta` and `DirichletCharacter.LFunction`. The `altered` control confirms this for
`AegisSpec.All`.

Evidence kind: lean_kernel (local, from the exports, relative to `Challenge.ndjson`).

## What it does not show

* Both exports were made by another session; this run did not rebuild them from `AEGIS-Palomar-SOURCE-437`. In
  particular, a challenge export whose Mathlib definitions had been changed would pass in the same way. Next bounded
  step: compile `Challenge.lean` against Mathlib `31ce06ea` with Lean 4.37.0-rc1, run `leanexport` with the constant
  list in the evidence package's `exports/Challenge.cmd`, and compare the output with `c8e37554…`. The Mathlib
  `31ce06ea` build used in ETA108-02 is no longer on this machine.
* The source-level statement checks are those of PALOMAR-REVIEW-01, section E. The `AegisSpec` block of
  `Challenge.lean` equals `src/AegisMovingStatementV1` and the Moving package statement. `trivialZeros`,
  `IsDedekindZeta` and `ExtendedRiemannHypothesis` equal the official formal-conjectures file. `Generalized` equals
  the official GRH header.
* Attribution is as recorded in PALOMAR-REVIEW-01 (section H) and JOIN-REVIEW-01. This record makes no claim of
  priority or independence. Nothing was submitted to the Palomar registry, and `upstream/DRAFT.md` was not sent.

## Files

* `palomar_driver.py`: the driver (see Deviation).
* `driver.log`, `run/`: the run. `*.cmd` holds the exact commands, `*.rc` the exit codes, `*.json` the Comparator
  reports and `*.log` the con-ron and NanoDa output. `negative.json` and `nano-cfg.json` are the configurations the
  driver wrote, as `replay.py` does.
* `first-attempt/`: `replay.py` as shipped, the failed Comparator report and its log.
* `nested-proc-test.txt`: single and nested bubblewrap on this host.
* `restore.log`, `extract.log`, `rc2-source.json`, `parts-check.tsv`, `environment.txt`, `mem.tsv`.
