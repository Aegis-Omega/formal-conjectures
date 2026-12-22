# Left-closedness of the Weil windows — partial (W1316-04)

Local `lean --trust=0`, Lean 4.33.1, Mathlib `0df444a3`. Every theorem below uses only
`[propext, Classical.choice, Quot.sound]`. No CI run.

| File | Result |
|---|---|
| `LeftClosedReductionV1.lean` | `leftClosedAt_of_approx`: `WindowApproxAt Ls → LeftClosedAt Ls` (closed half-line limit, same argument as `RHCertifiedApproximationV1.arithmetic_nonpositive_of_certified_limit`); `first_fall_closed_of_approx`. Built against the W1316-02 environment (`WeilWindowExhaustionV1`). |
| `ArchBoundV1.lean` | Pointwise bounds of `WeilArchimedeanIntegrandV1`: `≤ 2K + S` on `(1, ∞)` for a `K`-Lipschitz, `S`-bounded function; `≤ 3S/((x-1)(x+1))` beyond the support. Mathlib + `WeilCriterionCompactSmoothV1` only. |
| `ExplicitContinuityV1.lean` | `tendsto_explicitRightSide`: along a sequence with one support window `[R⁻¹, R]` (`R ≥ 2`), one sup bound, one Lipschitz constant and pointwise convergence, `WeilExplicitRightSideV1` converges (finite prime sum; dominated convergence with bound `C·x⁻²`). |
| `AutocorrelationBoundsV1.lean` | For `AC h x = ∫ y in Ioi 0, h (x*y) * star (h y)` (definitionally `WeilAutocorrelationV1 g` for `h = g.1`): support in `[α/β, β/α]`, sup bound `S²(β-α)`, Lipschitz constant `K·S·β·(β-α)`, continuity, and pointwise convergence (dominated) when `h` has support `[α, β]`, bound `S`, Lipschitz `K`. |
| `AutocorrelationContinuityV1.lean` | `tendsto_explicit_AC`: tests with a common support `[α, β] ⊂ (0,∞)`, bound, Lipschitz constant and pointwise limit ⇒ the explicit side of their autocorrelations converges. |
| `DilationBoundsV1.lean` | `momentKiller (u ↦ ψ (u/s)) = dil ψ s` (explicit form); for `ψ` vanishing outside `[a, b]`, `a ≤ 0 ≤ b`, and `s ∈ [1/2, 1]`: `dil ψ s` vanishes outside `[a, b]` with one sup bound and one Lipschitz constant (`dil_uniform`); `dil ψ (s n) → momentKiller ψ` as `s n → 1`; `mulPacket` keeps the bound and is Lipschitz with constant `L·e^{-a}`. |
| `DilationConvergenceV1.lean` | `tendsto_explicit_dilated`: for the complex tests `g_s = mulPacket (dil ψr s) + mulPacket (dil ψi s)·I`, `s n ∈ [1/2,1]`, `s n → 1`, the explicit side of `AC g_{s n}` converges to the explicit side of `AC g_1`. |

OPEN (not proved here): the assembly of `WindowApproxAt Ls`: package `g_s` as `WeilCompactSmoothGV1` with
both moments zero (moment-killer moments transported by `integral_inv_mul_comp_log`,
`integral_comp_log`), show `LogWindowContainsV1 g_s (s·Ls)`, and identify `g_1` with `g` via
`exists_momentKiller_packet`. The analytic convergence is proved (`tendsto_explicit_dilated`).
