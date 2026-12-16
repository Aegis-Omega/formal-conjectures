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
