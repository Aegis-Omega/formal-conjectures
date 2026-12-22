# Left-closedness of the Weil windows — partial (W1316-04)

Local `lean --trust=0`, Lean 4.33.1, Mathlib `0df444a3`. Every theorem below uses only
`[propext, Classical.choice, Quot.sound]`. No CI run.

| File | Result |
|---|---|
| `LeftClosedReductionV1.lean` | `leftClosedAt_of_approx`: `WindowApproxAt Ls → LeftClosedAt Ls` (closed half-line limit, same argument as `RHCertifiedApproximationV1.arithmetic_nonpositive_of_certified_limit`); `first_fall_closed_of_approx`. Built against the W1316-02 environment (`WeilWindowExhaustionV1`). |
| `ArchBoundV1.lean` | Pointwise bounds of `WeilArchimedeanIntegrandV1`: `≤ 2K + S` on `(1, ∞)` for a `K`-Lipschitz, `S`-bounded function; `≤ 3S/((x-1)(x+1))` beyond the support. Mathlib + `WeilCriterionCompactSmoothV1` only. |
| `ExplicitContinuityV1.lean` | `tendsto_explicitRightSide`: along a sequence with one support window `[R⁻¹, R]` (`R ≥ 2`), one sup bound, one Lipschitz constant and pointwise convergence, `WeilExplicitRightSideV1` converges (finite prime sum; dominated convergence with bound `C·x⁻²`). |

OPEN (not proved here): `WindowApproxAt Ls` itself. Planned construction: the existing moment-killer
(`research/rh/moment_killer_v1`, `exists_momentKiller_packet`, `exists_moment_preserving_dilation`)
gives tests `g_s` in window `s·Ls` with both moments zero and `g_1 = g`; what remains is that the
autocorrelations of `g_s`, `s → 1⁻`, satisfy the hypotheses of `tendsto_explicitRightSide`.
