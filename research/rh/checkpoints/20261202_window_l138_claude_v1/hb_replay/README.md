# Replay of Codex's hB (PR #101 at `7b98eb3`) and the conditional 13/8 window

Run on top of this checkpoint's 123-module build (`codex_l138/build_order.tsv`), Lean 4.33.1, Mathlib `0df444a`,
with `codex_l138/replay-hb.sh` from `codex/l138-hb` at `7b98eb3`:

| module | `lean --trust=0` | `leanchecker` | axioms |
|---|---|---|---|
| `CvSL138ChecksV1` | 0 | 0 | standard |
| `CvSL138ActualGapV1` (Codex patch) | 0 | 0 | standard |
| `CvSL138HBV1` | 0 | 0 | standard |
| `CvSWindowL138OfChecksV1` (this directory) | 0 | 0 | standard |

```lean
AEGIS.CvSL138HBV1.hB_of_checks : CentreIntervals → checkAllowance = true →
  ∀ c, rowBudget lam c ≤ 63 * lowForm c
AEGIS.CvSWindowL138OfChecksV1.window_13_16_of_checks : CentreIntervals → checkAllowance = true →
  ∀ g, WeilMomentConditionsV1 g → ∀ r a, HalfWidthAt g r a → 2 * r ≤ 13/8 → 0 ≤ (∑' ρ, …).re
```

`CvSWindowL138OfChecksV1` imports `CvSL138HBV1`, which is on PR #101 (not yet merged into this branch).
Open: `CentreIntervals` and `checkAllowance = true`. **The 13/8 window is NOT closed.** Not RH.
