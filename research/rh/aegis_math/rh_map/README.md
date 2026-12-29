# Map of the AEGIS RH work in `research/rh`, `AegisRH` and `AEGISOverlay`

Built 2026-12-22 by Claude on PR #92 at `8c356750`. Counts come from `survey.py` (text scan:
files, lines, `theorem`/`lemma` declarations, imports, headers). Statements are quoted from the
Lean sources. No module here was replayed by this session; the "workflows" column counts the
workflow files in `.github/workflows` that name the directory.

## Size

| Body | Lean files | Lean lines | Theorems | Alpöge/grh-lean headers | Imports of `AegisQ20` (grh-lean) |
|---|---|---|---|---|---|
| `research/rh` + `AegisRH` | 905 | ≈ 164,200 | ≈ 9,550 | 8 (`aegis_math`, `aegis_rh_weil` only) | only in `aegis_math`, `aegis_rh_weil` |
| `AEGISOverlay` | 117 | ≈ 31,400 | — | 0 | 0 |
| `FormalConjecturesUtil/AegisQ20/Aegis*` | 58 | ≈ 10,100 | — | 58 (AEGIS on top of grh-lean) | yes |

Besides Lean, `research/rh` holds about 1,440 other files (source snapshots `aegis_source_*`,
checkpoint logs and receipts, JSON manifests). The text scan finds no `sorry`, `admit`, `axiom` or
`native_decide` in the Lean code of these directories (mentions in docstrings excluded).

## Directions

| Directory | Lean files | Lines | Workflows | What it states (from the sources) |
|---|---|---|---|---|
| `consolidated_v1` | 6 | 999 | 5 | `rh_iff_all_windows`: `RiemannHypothesis ↔ ∀ L > 0, WindowArithmeticNonpositiveV1 L`. `windows_below_21_40`: the window condition for `0 ≤ L < 21/40`. `rh_iff_windows_from_21_40`: RH ⇔ the windows `L ≥ 21/40`. Nine zeros on the line with `14 ≤ t ≤ 48.9`. Its docstring: "That statement is the one open step; nothing here proves it." |
| `krein_reflective_v1` | 237 | 20,473 | 4 | the order-19 Krein certificate at `L = 4/5`: 2,199 cells, one `decide +kernel` each (`checkCell_sound`) |
| `krein_L105_v1` | 13 | 2,543 | 4 | `RHWindowL105FinalV1`: `window_lt_21_40` and `rh_of_windows_from_21_40` |
| `krein_ring_v1`, `m8_kernel_v1` | 31 | 6,748 | 8 | the Krein–zeta bridge (`zero_quadratic_eq_scertM`), Feshbach/Schur step, exact LDLᵀ checker, cell compositions |
| `feshbach_lean_v1` | 125 | 36,309 | 6 | CvS transport and Schur interfaces for larger windows; its README: "They certify no window family or unconditional RH theorem." |
| `checkpoints` | 159 | 27,990 | 11 | window exhaustions `L32`, `L43`, `L65`, `L118`; `riemannHypothesis_of_strictWeilSign`; `riemannHypothesis_of_one_fine_mixed_budget_43_10_per_packet` (RH from a per-packet budget hypothesis) |
| `critical_line_v1` | 23 | 2,539 | 4 | `Λ(1/2+it)` real; Riemann's theta formula; zeros on the line from certified sign changes |
| `AegisRH/PR606` | 209 | 45,694 | 7 | the Weil criterion chain (`WeilRHImpliesFinalSignV11`, `RHRestrictedWeilCriterionV13`, `RHMillenniumGateV10`: `UniversalZeroQuadraticNonnegativeV10 → RiemannHypothesis`) |
| `AegisRH/SmallWindow` | 3 | 400 | — | `riemannHypothesis_of_above_693_over_2000_v1`: RH from the windows `L > 693/2000` |
| `AegisRH/Overlay`, `SignedFour` | 21 | 5,280 | 2 | joins over the PR606 chain |
| `aegis_math` | 64 | 13,174 | — | the ZL line (real zeros of Dirichlet L-functions) and the grh-lean evidence |
| `aegis_rh_weil` | 2 | 109 | — | a bridge to Alpöge (`AegisAlpogeBridgeV1`) |

## Reading

* This is a second route to RH, separate from `AegisFixedRiemannV1`. It goes through the Weil
  explicit formula, does not import grh-lean, and carries no Alpöge header. In its own words, it
  reduces RH to one statement: `WindowArithmeticNonpositiveV1 L` for every `L ≥ 21/40`. It proves
  the windows `L < 21/40`.
* The open step is the windows `L ≥ 21/40`, for all `L` at once. `feshbach_lean_v1` and the
  later checkpoints build interfaces toward larger windows, under stated hypotheses (budgets,
  enclosures, basis bounds).
* What this map does not establish: (i) no kernel replay by this session; the statements are
  read from the sources; (ii) independence was checked by text (headers, imports of `AegisQ20`).
  It was not checked on the declaration level as in `../alpoge_map`. `AEGISOverlay`
  (117 files) is imported by these directories and was scanned the same way. RH is not declared
  proved here.

## Reproduce

`python3 survey.py <repo root> survey.json`, run from the repository root.
