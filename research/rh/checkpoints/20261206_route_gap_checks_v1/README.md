# Route gap checks (v1) — both remaining goals reduce to the Weil sign

Status: two small Lean modules, compiled locally with
`lean --trust=0 -DwarningAsError=true` and checked with `leanchecker <Module>`
(both rc=0; leanchecker prints nothing on success). `#print axioms` reports only
`propext`, `Classical.choice`, `Quot.sound` (see `logs/`).

**This does not prove RH and does not close the 13/8 window.** It records, in
Lean, that each of the two current routes still needs control of the signed
prime term; neither remaining goal is weaker than the Weil sign it is meant to
deliver.

## RHFineGoalIsWeilSignV1.lean (fine-partition route, pin 0663bb96)

- `remaining_goal_iff`: given the Gram expansion
  `Re W = (∑ i, ∑ j, B (gs i) (gs j)).re`, the remaining goal
  `actualMixedDefect n gs ≤ (5671/3200) * ∑ energy` is *equivalent* to
  `Re W ≤ ∑ i, (Re B ii + (5671/3200) * energy i)`.
- `remaining_goal_implies_weil_sign`: with the diagonal bounds
  `Re B ii + (5671/3200) * energy i ≤ 0`, the goal gives `Re W ≤ 0`.

So the goal is the Weil sign plus diagonal slack, not an independent lemma.
(The uniform version is already refuted on the branch by `not_uniformFineMixedBudget`.)

Imports only `AEGISOverlay.RHActualUniversalFineGramV1` from the pin build.

## RHCanonicalRouteGapV1.lean (canonical macro route)

- `canonical_weil_upper`: `Re W ≤ P + N + (24/7) E − R`
  (= `canonical_macro_arithmetic_upper_bound d`).
- `canonical_route_closes_if`: `P + N + (24/7) E ≤ R → Re W ≤ 0`.
- `canonical_route_with_proven_reserve`: with the proven reserve
  `R ≥ (1/10) E`, it suffices that `P + N ≤ −(233/70) E`.
- `far_price_over_margin`: `(24/7)/(1/10) = 240/7`, i.e. the far price is
  34.3× the proven diagonal margin.

### Provenance of the imported canonical modules

`RHCanonicalFarSignedBoundV1` and `RHCanonicalBlockBudgetV1` are **not** on this
branch. They come from the recovered bundle
`AEGIS-window-canonical-and-l138-20261129` (canon.zip, sha256
`320eb4511d7f85adb7121c5e3ee817f468c2003fddbe6292914c4ad35e82812b`), whose
`replay/replay-receipt.json` reports 267/267 modules, none failed, source head
`0663bb96`. Source sha256:

- `RHCanonicalFarSignedBoundV1.lean` `59a3b9335d25df3546add56601da519b36b830a73e10d3b450a3933a097ea264`
- `RHCanonicalBlockBudgetV1.lean` `89a5ab022ce4fc598c2a1cf771e89997ff99aa06b31a9486a836f5c1bf88d085`

This module was compiled against that bundle's `replay/oleans` (prepended to
the pin `LEAN_PATH`), not against oleans rebuilt here from source. Its result
is therefore only as strong as that bundle's replay.

## Reproduce

```bash
# fine route: LEAN_PATH = pin build (AEGISOverlay) + Mathlib
lean --trust=0 -DwarningAsError=true RHFineGoalIsWeilSignV1.lean -o RHFineGoalIsWeilSignV1.olean
leanchecker RHFineGoalIsWeilSignV1   # with the .olean's dir on LEAN_PATH
# canonical route: LEAN_PATH = <bundle>/replay/oleans : pin build : Mathlib
lean --trust=0 -DwarningAsError=true RHCanonicalRouteGapV1.lean -o RHCanonicalRouteGapV1.olean
leanchecker RHCanonicalRouteGapV1
```

Toolchain: Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
