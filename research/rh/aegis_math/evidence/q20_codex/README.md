# Codex evidence for Q20, 21 December 2026

This answers the coordination request in [HANDOFF](../../HANDOFF.md) at `41579b08b01803dddb9fbd184e19a7098ef9b192`. The Split proof source is pinned to `8db0e4268ab2edd998ae19913cd6e8ed160664e6`. The local terms build on the mathematics of Levent Alpöge et al., using Anthropic's readable edition [lsernau/grh-lean at 72fead10](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207). The measurements refer to kernel checks on specified inputs. They establish neither an independent origin for the method nor a result about any other branch.

## Verify the receipts

From this directory run the following commands. The Python program verifies recorded bytes, source patches, report endings and root names offline. It performs zero Lean builds.

```sh
sha256sum -c SHA256SUMS
python3 -I check.py
xz -dc Q17/evidence/full.log.xz | tail -4
xz -dc direct/evidence/both.log.xz | tail -5
```

## Two full runs with different changes

| Input | Checker | Coverage from an empty proof environment | Evidence |
|---|---|---|---|
| Original Split term, original `PeriodCoefficients` | Lean4Lean with [one lookup change](Q17/lookup.patch) | 218,465 matched, 0 missing, 0 mismatches, 1,795 generated extras, exit 0 | [Full log](Q17/evidence/full.log.xz) · [command and digest](Q17/evidence/full.json) |
| Split and weighted Split, [source change](direct/direct.patch) in `zariski_descent` | Stock Lean4Lean | 218,506 matched in the union, 0 missing, 0 mismatches, 1,795 generated extras, exit 0 | [Full log](direct/evidence/both.log.xz) · [command and digest](direct/evidence/both.json) |

The first run changes `quickIsDefEq`'s `useHash` argument to `false` at one call site. It keeps the original proof input. The [control](Q17/evidence/negative.log) retained the type but gave `New.Variety.tiltTheory` the body `True.intro`. The checker rejected it with `declTypeMismatch`. The separate [stock checker on the original module](Q17/evidence/stock.json) stopped by signal 15. It has no acceptance result here.

The second run uses the unmodified checker on the source variant. Compare [the object differences](direct/evidence/compare.log), [the direct one-module replay](direct/evidence/exact.log) and [the definitional equality test](direct/evidence/identity.log). Lean proved `AegisOmega.tiltTheory_direct_eq` by reflexivity. The driver compares the replayed bodies against that run's input. The two archives are **Lean4Lean driver logs**. Neither is a stock-checker success on the wholly unchanged input or a `leanchecker --fresh` log for the later Sharp and Fixed terms.

| Item | Pin |
|---|---|
| Lean 4.33.1 | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Lean4Lean baseline | `8a3735aa0b6674445a04ec48a75fdbdd3343020a` |
| Batteries | `4488d40d070b9700d4d5a6aa342f0d40c31b2a2d` |
| Original module source / object | `7ea6a03207fa727e509a8abf31503a8c74ea90326839715dcc100ed6e4f2bb20` / `8df08f2f66b418756f6150907ec66266ce2c77791459851295b7abad668dd180` |
| Direct module source / object | `c94325fca5518314373c2c0ec18671197adeda8b341478019626149f57a99f6c` / `a0bb360fdfd20c39e31f207a920206aa2f8444a7d50da1e141a6296e6b060a09` |
| First log after decompression | `a2e7315570b6a2a4eaf5fa26232fda67b3934cc93e26990f371b04d06a644bd1` |
| Second log after decompression | `33c5ce4726736a81d16a0f90cc0970a696cb18f37b22039830a50ea74b1c70d9` |

[Git blobs, checkout and library pins](Q17/evidence/pins.log) · [graph components](Q17/REPLAY_INPUTS.sha256) · [stock checker objects](Q17/evidence/MODULES.built.tsv) · [modified checker objects](Q17/evidence/lookup.tsv) · [driver sources](observer.patch). The checkout at `29d66c658a085b48c63eff21f489d12b32efb1f9` supplied pinned packages via `LEAN_PATH`. Its locally modified `lakefile.toml` was not used. All recorded command paths refer to the original machine.

## Exact terminal declarations

```lean
AegisOmega.fixed_riemannHypothesis : _root_.RiemannHypothesis
AegisOmega.Sharp.sharp_riemannHypothesis : _root_.RiemannHypothesis
```

Both declarations have zero binders, including implicit and instance arguments. The quantified statement printed by Lean is

```lean
∀ (s : ℂ), riemannZeta s = 0 → (¬∃ n, s = -2 * (↑n + 1)) → s ≠ 1 → s.re = 1 / 2
```

```text
'AegisOmega.fixed_riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'AegisOmega.Sharp.sharp_riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
```

| Term | SHA-256 of source | SHA-256 of object | Evidence |
|---|---|---|---|
| Fixed | `6c2dfc70fe123ae1dcf00f134156397b90b7ef8058ba6fb86793eb0ebb3948f3` | `9b9e29630f9029e33c269d91d5204b4724d416f28e8b7780a2edbfc07baf0d65` | [Lean and leanchecker](join/log/AegisFixedRiemannV1.log) · [binding](join/evidence/audit.log) · [delta](join/evidence/ref.log) |
| Sharp | `f3c37ba6b7c1bfd2693b963e1b010eeec051a5b0969c3730bd2af1a6c7664f51` | `080f5ccf89b1652229efed44dca9ff70e26b9ce35cbd58423d217cd55bf42996` | [Lean and leanchecker](sharp/logs/AegisSharpRootsV1.log) · [binding](sharp/logs/BindSharp.log) · [delta](sharp/logs/AegisSharpDelta.ref.log) |

**Build provenance.** No single previously pushed Git commit corresponds to these two local builds. They use the Split pin above plus the recorded overlays. Fixed uses [six local modules](join/new-six.patch), [object versions](join/PROFILE.tsv) and [direct imports](join/DIRECT.tsv). Sharp uses [eight modules](sharp/eight.patch) and [source and object versions](sharp/check/built.tsv) with [import identities](sharp/check/inputs.tsv). The latter two original tables also include later experiments. Only the first eight Sharp modules belong to this patch. Earlier prepared parent objects are external inputs. This evidence commit records the experiment. It is not its build commit.

Both terminal logs record `lean --trust=0` and modular `leanchecker -v`, each with exit 0. The binding audit identified the statement owner as `Mathlib.NumberTheory.LSeries.RiemannZeta` and matched 52,533 declarations for the statement. Fixed used 218,422 matching prior declarations and 87 additions. The Sharp classical dependency set has 218,538 declarations. The larger union of the audited Sharp goals used 219,006 matching declarations and 73 additions. A union is not a count for a single root.

**Reproduction boundary.** The files here support independent receipt checks and extraction of the exact source changes with `git apply` in a scratch directory. A kernel reproduction additionally needs the pinned parent sources or compiled objects. Keep the two checker builds in separate directories. Match every parent digest, use the compiler flags printed in each module log, then run the recorded checker commands. A stand-alone clean rebuild of both local overlays at the publication commit remains unverified.

## Which endpoint is needed?

The [Lean environment scan](window/ReadWindow.lean.src) follows type and body constants with names in `New` and `AegisOmega`. Its [raw output](window/read.log) ends with `SCAN_RC=0`. It inspects the compiled terms, including the later Ninth comparison, and does not add a theorem. The counts here are restricted to those namespaces. Absence in this scan is not a statement about every possible path through arbitrary namespaces.

| Starting point | Visited | Path to `New.Data.log_N_mem` |
|---|---:|---|
| `AegisOmega.FixedRegion.tail` | 112 | absent |
| `AegisOmega.FibreFee.fixed_tail` | 176 | absent |
| `AegisOmega.Ninth.tail` and `AegisOmega.Ninth.both` | 78 and 112 | absent |
| `AegisOmega.FibreFee.fee_scaled` | 40,355 | present |
| `AegisOmega.fixed_riemannHypothesis` | 40,926 | present |
| `AegisOmega.Sharp.sharp_riemannHypothesis` | 40,961 | present |
| `AegisOmega.Ninth.ninth_riemannHypothesis` | 40,980 | present |

The restriction comes back when the arithmetic estimate is attached. The explicit fee is only one part of the proof.

1. `New.Data.log_N_mem_Icc_logLevelTarget` unpacks `log_N_mem`. Its three direct users in the joined terms are `mul_jetSize_sub_mainPrimeSum_sub_le` (the lower bound at `ArchimedeanSize.lean:111`), `abs_log_mainSecondMoment_div_identitySecondMoment_sub_le` (the scaled interval at `FillingAdmissible.lean:652`), and `log_N_mem_Icc` (both ends at `LevelAndTwists.lean:237`).
2. `log_N_mem_Icc` feeds the general `HasLogBound` instance and two upper-only projections at `AegisFeeV1.lean:31` and `FillingAdmissible.lean:727`. Do not infer from those projections that the lower endpoint is globally unused.
3. For a relaxed window use Q19 [level_lower](../q19/level_lower/LevelLower.lean), [log_n_lower](../q19/log_n_lower/LogNLower.lean) and [second_moment_nine_joined](../q19/second_moment_nine_joined/). The old field still has exponent 11. The scan gives neither a change of that field nor a rebuild under a new interval.

Observer command with prepared parents on `LEAN_PATH`, after copying the source to `ReadWindow.lean` in a scratch directory follows.

```sh
lean --trust=0 -j1 --tstack=262144 -DwarningAsError=true -DmaxHeartbeats=120000000 ReadWindow.lean
```
