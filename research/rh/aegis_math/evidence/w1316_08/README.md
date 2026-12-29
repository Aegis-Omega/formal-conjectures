# W1316-08: kernel replay of `AEGIS.MeasuredWindow.Transport.arithmetic_wide`

Local replay, 2026-12-23, Lean 4.33.1 (commit `819816b2`), Mathlib `0df444a3`. No CI run.

```lean
theorem arithmetic_wide {L : ℝ} (hL : L ≤ 13/16 + 1/(2*10^12)) :
    WindowArithmeticNonpositiveV1 L
```

`#print axioms` (in `TransportWindow.log`): `arithmetic_wide`, `window_transport`,
`transport_arithmetic_gap`, `packet_transport`, `mira53_window`, `gap_rough`, `gap_wide` all
depend on [propext, Classical.choice, Quot.sound] only.

This reaches windows up to 13/16 + 5·10⁻¹³. RH needs every window above 13/16 (W1316-02), so this
is NOT RH.

## Environment

* 1018 modules (`ORDER.txt`) compiled here from source with `lean --trust=0 --tstack=65536`,
  `LEAN_NUM_THREADS=1`, in dependency order with at most two workers (one after the first OOM): 1018 of 1018 RC 0 (`STATUS.txt`, last
  status per module; `logs.tar.gz`). OOM retries are recorded in `STATUS.txt`.
* `ORIGIN.tsv` gives the origin and sha256 of every source (all 1018 sources:
  `cd src; find . -name '*.lean' | sort | xargs sha256sum | sha256sum` = `6125f214bf66e3c80bbefd25b3b7d577ef25bb590ab92525e8ca710692ee668b`;
  `TransportWindow.lean` `4bece2ec…3a2089`):
  * `zip:` = the `proof/` tree of the Drive package `AEGIS-nastavak-1812.zip`
    (sha256 `a1d41c384103b0949ae14f8f24899f22d8d49bf713daab481322ef40badaabaf`), 215 modules,
    `TransportWindow` among them;
  * `c5fa:` = commit `c5fa2ebc105e376f7835573c1cf38e68980d4c70` of this repository
    (branch `claude/prime-only-rh-derivation-b8tazu`), checkpoint
    `research/rh/checkpoints/20261202_window_l138_claude_v1`;
  * `manifest:` and `blob:` = git blobs named by the checkpoint manifests, sha256 checked against
    them;
  * `ai2` = `CvSL138AnalyticInputsV1`, `CvSWindowL138ProbeV1` from Drive;
  * `extra:` = git blobs of branch `claude/prime-only-rh-derivation-b8tazu`:
    `CvSL138CentreJoinV1` (`a177c973`) and `CvSL138CentreUpperBaseV1` (`6a6be94c`) from
    `research/rh/checkpoints/20261216_l138_centre_ci_v1/`, `CvSL138ModelCacheV1` (`151c38aa`) from
    `research/rh/checkpoints/20261206_l138_models_ci_v1/candidate/`;
  * `quirky-babbage:427326eb` = git blob `427326eb` of
    `codex_l138/hb/CvSL138ChecksV1.lean.src` (branches `codex/l138-hb`, `claude/quirky-babbage-cnneem`;
    the file is not in commit `c5fa2ebc`). Not a swap: no other version was compiled.
* One source swap: `CvSL138ActualGapV1` uses `codex_l138/codex_patches/CvSL138ActualGapV1.lean.src`
  (sha256 `853d239a…e17e32b`), as in the earlier `hb_replay`. The `codex_l138/lean/` version
  (sha256 `596bbf25…`) fails here with RC 1.
* 865 more objects were NOT compiled here: the L138 certificate modules `CvSL138CentreUpper*` (269),
  `CvSL138CentreIntervalsV1`, `CvSL138ModelCheck*` (546), `CvSL138Model{Near,Far}Sum*` (46),
  `CvSL138ModelRowsV1`, `CvSL138ModelCacheChecksV1`, `CvSL138AllowanceModelsClosedV2`.
  Their `.olean` files are sha256-equal (`ci_oleans.sha256`, `CI_OLEANS.tsv`) to release assets of
  this repository, and each release asset matches its GitHub digest (`RELEASES.tsv`):
  * 595 from `l138-models-run-47645691140-shard-*` (the directory also holds
    `CvSL138ModelCacheDataV1`, same release, not imported); each has `leanchecker exit=0` in the
    `.leanchecker.log` shipped next to it, and the final receipt (`models-kernel-receipt.json`)
    reports `lean_trust0` and `leanchecker` PASS for 868 modules;
  * 270 equal to `CENTRE_FINAL_OLEANS.sha256` from `l138-centre-run-49840303685-final`, whose job
    checked `leanchecker exit=0` for all 269 centre modules before compiling
    `CvSL138CentreIntervalsV1` (`centre-kernel-receipt.json`).
  These objects were kernel-checked by those CI runs, not again here: a local `leanchecker` costs
  about 460 s per module (865 modules), so it was not repeated.
  Both runs built commits whose `lean-toolchain` and `lake-manifest.json` pin Lean 4.33.1 and Mathlib
  `0df444a3` (run 47645691140 at `0f63645b`, run 49840303685 at `05242179`), and their workflows
  `test` the Mathlib commit after `lake exe cache get`. Mathlib's own `.olean` files come from the
  Mathlib cache, here and in CI, and were not re-checked.
* Consistency of the mixed environment: the CI objects import only themselves, Mathlib and three
  modules built here (`CvSL138CentreJoinV1`, `CvSL138CentreUpperBaseV1`, `CvSL138ModelCacheV1`).
  All 377 modules of the closure of those three were compared with the oleans of the same releases:
  376 are byte-identical; `CvSL138GramFormV1` differs in bytes but has the same imports and the same
  26 constants with identical types and identical non-theorem values (`gramform_const_diff.txt`,
  tool `ConstDiff.lean.txt`), so only proofs of propositions differ. Its 22 theorems are referenced
  only by modules compiled here; the one reference from a CI object is to the definition `form`
  (from `CvSL138CentreIntervalsV1`), which is identical (`gramform_refs.txt`, tool
  `GramRefs.lean.txt`).
* Third-party input: 27 modules of the Drive package (`Hadamard.*`, `Lc.*`,
  `FunctionsOfOneComplexVariable.*`, Hadamard factorization and Li criterion; copyright Nicholas
  Bulka, Apache 2.0) are in the import closure of `TransportWindow`. Compared with
  `nicholasbulka/li-criterion-rh-equivalence-lean` at `35df682f`: 26 are byte-identical;
  `Hadamard/General/Factorization.lean` differs only by the three proof lines that
  `.github/actions/l138-close-setup` patches (`ite_eq_right`/`ite_eq_left` to `if_neg`/`simp`).
* What the statement means: the definitions in the type of `arithmetic_wide`, unfolded
  transitively (5189 constants), come from Mathlib and three AEGIS modules only,
  `WeilCriterionCompactSmoothV1`, `WeilLogCoordinateIsometryV21`, `WeilWindowExhaustionV1`
  (`defcone.txt`, tool `DefCone.lean.txt`), byte-identical to `AegisRH/PR606/` and
  `AegisRH/SmallWindow/` on this branch.
* No module imports `New.*` or any Alpöge module; no source contains `sorry`, `admit`,
  `native_decide`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `run_cmd`, `elab`,
  `macro`, `syntax`, `initialize`, `#eval` or `set_option debug.` outside comments; two modules
  (`CvSL138IntegerCheckV1`, `CvSL138BoxDataV1`) `import Lean` and use none of these.

## Classification

lean_kernel for the declarations above, with the scope just stated: 1018 modules checked here,
865 objects checked by the named CI runs and bound by sha256. Inputs: Mathlib and the Hadamard / Li
criterion modules of Nicholas Bulka named above; no Alpöge input. RH is not claimed.
