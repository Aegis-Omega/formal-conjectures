# The 13/8 window (half-width 13/16): trace, τ, diagonal and outer-row side — kernel checked, Gram side OPEN

Pin `0663bb96d81a59348246972ee519c86f25f34047`, Lean 4.33.1 (`819816b2e0a3`), Mathlib `0df444a`.
Local kernel replay (`lean --trust=0`, `leanchecker`), not run in CI. **The 13/8 window is NOT closed. Not RH.**

## Kernel-checked (all `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`)

| piece | declaration |
|---|---|
| trace premises (`s`, `hcert`, `hR`, `hT ≤ 21/50`) | `CvSTracePremisesL138V1.trace_premises_L138` |
| `κ ≥ 63`, gap | `CvSTraceKappaL138V1.kappa_ge_63`, `gap_pos` |
| τ boxes `1 ≤ k ≤ 8000` | `CvSTau2L138AllV1.tau_mem_all` |
| τ in the final table `boxes_l138.json` (sha256 `f052da94…`), all 1500 k | `CvSTauFinalL138V1.tau_mem_final` |
| diagonal `cvsEntry M (13/8) n n`, `\|n\| ≤ 360`, in the same table | `CvSDiagL138V1.diag_mem_v2` (`cvsEntry_diag_eq`, `diagCheck_sound`) |
| control box `cvsEntry 5 (13/8) 1 1` | `CvSDiagL138ControlV1.control_n1` |
| outer-row distance sum `Σ 1/(m−n)² ≤ 15.3356` (1 643 880 pairs) | `CvSOuterRowSumL138V1.outer_sum_le` |
| outer-row perturbation under a τ change | `CvSOuterRowPerturbL138V1.outer_perturb_le` |
| conditional window, Gram premises explicit | `CvSWindowL138InterfaceV1.window_13_16_of_gram`, `window_13_16_of_hB` |

`binding/check_table_binding.py` re-checks that the Lean data equal `binding/boxes_l138.json` number for number.
The window theorem is used through `CvSSharpMomentWindowV1` (statement text-identical to the pin's
`CvSActualMomentWindowJoin2V1`, whose import closure is not available): canonical import UNKNOWN.

## Open

`hB : ∀ c, rowBudget lam c ≤ 63 * lowForm c` (equivalently `hfin` and `hlow` on the same `Brow`): matrix-interval
membership of `lowerForm`, `checkAllowance = true`, and binding of `outer_sum_le` to the actual `capOut`.

## Replay

`bash replay.sh FC OUT <target>` (FC = checkout of the pin; `LEAN_PATH` with Mathlib `0df444a`), targets
`CvSWindowL138InterfaceV1`, `CvSTauFinalL138V1`, `CvSDiagL138V1`, `CvSOuterRowPerturbL138V1`. Each source is
SHA-checked against `manifests/closure_<target>.json`. `INTERFACE.md`, `HANDOFF_L138.md`: details.
`krein_trigram_replay/`: an independent local replay of the existing 2/5 trigram window (145/145 modules).
