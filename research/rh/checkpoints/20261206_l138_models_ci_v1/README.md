# L138 allowance models — sharded CI kernel replay (v1)

Status: **PENDING** until the `final` job of
`.github/workflows/rh-l138-models-sharded-v1.yml` passes. CentreIntervals
(13/8 window) stays **OPEN** regardless of the result.

## What is replayed

- `candidate/` — the supplied L138 allowance model candidate (generator,
  `CvSL138ModelCacheV1`, `CvSL138ModelRowsV1`, supplied README, receipts).
- The generator is re-run in CI against the PR #101 checkpoint at
  `140181ebc48fa66fd12911cee10fa95622a0f12a`; output must match
  `generated.sha256` (599 files, identical to the local generation).
- `base-order.txt` — the 271-module non-Mathlib dependency closure, compiled
  from the #101 sources in CI (not taken from any prebuilt `.olean`).
- 546 `CvSL138ModelCheck*` modules (one `decide +kernel` each), split over 24
  shards; then the 49 sum/closure modules, ending in
  `CvSL138AllowanceModelsClosedV1`.

Every module: `lean --threads=1 --tstack=65536 --trust=0`, then
`leanchecker`. Final gate: `allowance_ok`, `nearModelSum_eq`,
`farModelSum_eq` may only depend on `propext`, `Classical.choice`,
`Quot.sound`.

## Why CI

Locally, one ModelCheck module costs 5–8 min of kernel evaluation (plus the
same again for `leanchecker`); 3 jobs gave ~10 modules/hour, so the full
replay would take ~2.5 days. The local run reached 23/597 (all rc=0) before
the container restarted. The supplied replay script also used a 120 s
per-module timeout, which the ModelCheck modules exceed; `ci_build.py` uses
3600 s.

## Trust boundary

Shard and final jobs import oleans produced by earlier jobs of the same
workflow run (per-job prerelease assets). The claim is therefore "replayed on GitHub-hosted
runners from pinned sources", not a local replay. Olean hashes are recorded in
`final.tar.gz` (`OLEANS.sha256`) of the prerelease
`l138-models-run-<run_id>-final`.

## Run 2 fix: `fix/CvSL138AllowanceModelsClosedV2.lean`
Run 1 `final` aborted (`Stack overflow detected`); a local big-stack run showed the
generated `nearModelSum_eq` / `farModelSum_eq` (`simpa only [...]`) hitting
`maximum recursion depth`. V2 is hand-written, same imports and the same
`decide +kernel` block sums, with the two closing steps done by
`funext` + `unfold` + `rw` + `rfl`. It replaces the generated V1 (last in
replay order, imported by nothing) in the `final` job. Local check with the CI
flags (`lean --threads=1 --tstack=65536 --trust=0`, then `leanchecker`) against
run 1's base and shard oleans: rc=0, axioms [propext, Classical.choice, Quot.sound]
for `nearModelSum_eq`, `farModelSum_eq`, `allowance_ok`. CentreIntervals stays OPEN.
