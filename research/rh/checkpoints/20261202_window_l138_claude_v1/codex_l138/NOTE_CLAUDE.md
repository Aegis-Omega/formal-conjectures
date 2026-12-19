# Codex L138 modules, as received, plus Claude's build fixes

* `lean/`, `reference/replay_sources/`: Codex's sources from `L138_codex_modules_20261201.zip`
  (sha256 `9b8ed984…ec5c2`, manifest 347/347 OK), byte-identical, stored as `.lean.src` (as archived sources on the pin)
  because many lack the repository copyright header. `SHA256SUMS` is Codex's manifest (paths without `.src`).
* `claude_patches/`: three files changed so that the chain compiles against Claude's oleans
  (`claude-fixes.diff`): `CvSL138ProjectorV1` (`rowBudget_eq` without whole-sum `rfl`/`congr`, `maxRecDepth`),
  `CvSL138BoxPremisesV1` (qualified `midpoint`), `CvSL138AnalyticInputsV1` (data check in 15 + 4 chunks,
  k = 0 case, casts; Codex's `List.mem_range'_1` fix).
* `build_order.tsv`, `build_logs/`: local replay, each module `lean --trust=0` (Lean 4.33.1, Mathlib `0df444a`).
  123 modules rc=0; all 60 axiom reports of passing modules ⊆ `[propext, Classical.choice, Quot.sound]`.
  `TauBoxes`/`DiagonalBoxes` are now proved (`CvSL138AnalyticInputsV1.tauBoxes`, `diagonalBoxes`) from Claude's
  kernel boxes bound to `boxes_l138.json`.
* Still open (rc=1 by design or pending): `L138CentreIntervalsGoal`, `L138AllowanceCheckGoal`, `L138WindowGoal`
  (`hB` for `CvSL138ProjectorV1.lam`), and `CvSL138ActualGapV1` (being fixed by Codex). The 13/8 window is NOT closed.
