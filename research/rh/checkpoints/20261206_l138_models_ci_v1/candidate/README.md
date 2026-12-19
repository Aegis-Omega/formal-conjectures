# L138 allowance continuation (candidate, not kernel-verified)

Base PR: https://github.com/Aegis-Omega/formal-conjectures/pull/101
HEAD: `140181ebc48fa66fd12911cee10fa95622a0f12a` (confirmed 2026-12-05).
Checkpoint: `research/rh/checkpoints/20261202_window_l138_claude_v1`.
The newer base PR #100 HEAD `650eee8853ced1ef4fda2c76b6f08c09db07c37e`
is 3 commits ahead of the earlier base SHA `1f3b5d28e46b04247472a85ae1329441e3d559e6`.
Its added NEXT.md and hb_replay confirm the conditional window interface; the shifted-CvS
checkpoint is a separate research result, not a discharge of these allowance equalities.
No rebasing, commits, branches, pushes, or remote mutations performed.

## Proof route

1. `CvSL138ModelCacheV1.cached_eq`: generic transfer of checked entries from modes -360..0
   to the whole band. Reflect the original quantities before compressing. The odd caches
   are nearNumer true, moment 0, moment 2. The even caches are nearNumer false, moment 1,
   farDiag. This avoids imposing false symmetry on the pivot-0/pivot-1 compression.
2. `generate_models.py`: reads and checks ten pinned Git blob IDs, decodes the existing
   `tauChunks`/`diagChunks` tables (no changed boxes), computes all six half caches and
   the exact 719 near and far compressed row intervals. Both denominator witnesses and
   both expected totals must match. It emits literal Lean data and bounded kernel checks
   for every cache entry and sum block. Python provides witnesses only, not a proof oracle.
3. `CvSL138ModelRowsV1`: rewrites the original evaluator with checked caches; preserves
   all fixed-point multiplication and division order. In particular, near model uses
   `Iv.mul P u u`, not `Iv.square P u` (which clamps the lower endpoint).
4. Generated `CvSL138AllowanceModelsClosedV1`: combines exact block sums and uses
   `allowance_ok_of_models nearModelSum_eq farModelSum_eq`. Intended exported names:
   `AEGIS.CvSL138ModelSumsV1.nearModelSum_eq`, `farModelSum_eq`, `allowance_ok`.
5. `CentreIntervals` is untouched. Even a successful allowance replay is not a closed
   13/16 window or proof of RH.

## Replay in the existing pinned build environment

Place the four source files from the patch under `codex_l138/models/` in the local
checkpoint checkout. The patch is additive, and needs no new branch. The pre-existing
checkpoint, allowance and reflection oleans must be on LEAN_PATH (plus pinned Mathlib).
Use the already verified build and its paths; do not launch an unrelated full rebuild.

```bash
cd research/rh/checkpoints/20261202_window_l138_claude_v1
bash codex_l138/models/replay-models.sh "$PWD" /absolute/path/to/existing/oleans /absolute/path/to/new-model-output
```

The destination must not exist. Existing evidence is never overwritten. The replay
checks Lean 4.33.1, runs serially with `--trust=0`, runs leanchecker on each generated
module, enforces 120 s / 12 GiB per process, and requires all three final axiom reports
with only `propext`, `Classical.choice`, `Quot.sound` allowed. If a block exceeds the
resource bound, retry in a new output directory with smaller `L138_CACHE_BLOCK` or
`L138_ROW_BLOCK`; do not weaken the obligations. Defaults are 4 and 32, respectively.
The module source is generated rather than committed as hundreds of repetitive files.

For numeric witness generation without Lean:

```bash
python3 codex_l138/models/generate_models.py --checkpoint "$PWD" --out /absolute/path/to/new-generated-source
```

Only a successful replay may create `kernel-receipt.json` with PASS. Numeric generation
writes a separate receipt marked NOT_RUN for the kernel. Never interpret it as proof.

## Evidence from this session

- `numerical-receipt.json`: actual PR #101 box data was independently evaluated using
  exact BigInt arithmetic in the connector environment. Both model intervals matched
  the existing numerals exactly. Samples of the centre cache and both denominators matched.
- `local-self-test.log`: local Python full-dimension synthetic fixture, rounding,
  reflection spot checks, the real pinned denominator witnesses (independent of box
  values), generation coverage, and forbidden proof-token scan passed. This is not a
  test of the Python generator against the actual pinned box bytes in this container.
- Python syntax, shell syntax, JSON parse and patch-application checks were performed.
- `local-replay.log`: blocked with exit 127, missing Lean. No Lean, Lake, checkpoint
  oleans or repository checkout were available in this container. Direct git remote
  read failed DNS resolution. The generator has not been executed locally on the full
  actual checkpoint source, and the new Lean declarations are NOT elaborated or kernel checked.
- The proof source is a candidate. Any elaboration mismatch or resource failure must be
  fixed on the real build, not bypassed with assumptions or replaced targets.

## Separate unresolved obligation

`AEGIS.CvSL138ChecksV1.CentreIntervals`, for all 719 x 719 entries of the original
lowerForm against the matrix witness. The cache lemmas may be reused in the centre
interval replay, but no new membership proof is made here. The later base's NEXT.md
counts 258840 independent cells using symmetry. Preserve the original bounds and hashes.
