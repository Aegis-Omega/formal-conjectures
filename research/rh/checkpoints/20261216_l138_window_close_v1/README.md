# L138 window close (v1)

Status: **PENDING** until `.github/workflows/rh-l138-window-close-v1.yml` passes.

Target: `AEGIS.CvSWindowL138ClosedV1.window_13_16` in `CvSWindowL138ClosedV1.lean`:

```lean
window_13_16_of_checks centreIntervals allowance_ok :
  ∀ g, WeilMomentConditionsV1 g → ∀ r a, HalfWidthAt g r a → 2 * r ≤ 13/8 →
    0 ≤ (∑' ρ, WeilZeroIndexSummandV1 (WeilAutocorrelationV1 g) ρ).re
```

Inputs:

| piece | where it was proved | reused here as |
|---|---|---|
| `centreIntervals` (`CvSL138CentreIntervalsV1`) | centre CI runs 49767942307 (base + 40 shards) and 49840303685 (final) | `.olean`, sha256 = that final's `OLEANS.sha256` |
| `allowance_ok` (`CvSL138AllowanceModelsClosedV2`) | models CI run 47645691140 | `restored/` of the centre base, sha256 = that run's `OLEANS.sha256` (868 objects) |
| `window_13_16_of_checks`, hB chain, interface, Diag/Tau | `20261202_window_l138_claude_v1` (local replay) | **compiled here** from pinned sources |

`resolve_close.py` walks imports from the target. A module with a reused
object stops the walk; every other module gets its source from (in order) the
target/`hb_replay`/`codex_patches` overrides, `codex_l138/hb`, `codex_l138/build_order.tsv`
(codex tree `140181eb`), then the `closure_*.json` manifests of
`20261202_window_l138_claude_v1` (pin `0663bb96`, sha256-checked). Locally
(with the reused object names only) it selects 503 modules to build. Li
provider `35df682f` (`Lc`, `Hadamard`) is built with the same recipe as the
other RH workflows (Mathlib redirected to `0df444a3`, three `Factorization.lean` fixes).

Every built module: `lean --threads=1 --tstack=65536 --trust=0`, then
`leanchecker` (via `20261216_l138_centre_ci_v1/ci_build.py`); the receipt
requires only `propext`, `Classical.choice`, `Quot.sound` in every axiom report.

Trust boundary: the reused objects were produced on GitHub-hosted runners by
the workflow runs named above; they are bound by sha256, not rebuilt. The Li
provider is built with `lake build` (not `--trust=0`).

Scope: half-width ≤ 13/16 only. Windows above 13/16 (`hLarge`) are open. Not RH.

## Result (run 49997652890, head `470ebf56`)

**window_13_16 kernel-checked; hLarge/RH OPEN.**

- Release `l138-close-run-49997652890-final`: `kernel-receipt.json` with
  `lean_trust0: PASS`, `leanchecker: PASS`, `built_modules: 503`,
  `axiom_reports: 928`, `nonstandard: 0`. Axioms of `window_13_16`:
  [propext, Classical.choice, Quot.sound].
- 503/503 `*.lean.log` end in `lean --trust=0 exit=0` and 503/503
  `*.leanchecker.log` end in `leanchecker exit=0` (checked on the downloaded
  `close.tar.gz`). `CvSWindowL138ClosedV1.olean` sha256 `9efb36ae…3a3952`.
- Provenance: 380 modules reused from run 49978710522. The 118 CvSDiagL138D*
  modules came from the 40 diagonal shards (34 shards compiled in run 49984563469
  and republished, 6 compiled in this run). The 5 top modules were compiled in
  this run's close job.
- Known receipt defect: `diagonal_modules_from_shards_of_this_run: 152` also
  counts the 34 "shard N compiled in run …" provenance lines in `diag_shards.txt`.
  The real count is 118 (all listed in `diag_shards.txt`).
- Scope: half-width ≤ 13/16 only; `hLarge` (windows above 13/16) and RH remain OPEN.
