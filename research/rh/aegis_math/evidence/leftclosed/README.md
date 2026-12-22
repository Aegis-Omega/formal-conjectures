# Left-closedness of the Weil windows (W1316-04 … W1316-07)

Local `lean --trust=0`, Lean 4.33.1, Mathlib `0df444a3`. Every theorem below uses only
`[propext, Classical.choice, Quot.sound]`. No CI run. All logs here are from one environment
built only from Mathlib and the #92 sources listed in `ENV_SOURCES.txt` (27-module chain to
`WeilWindowExhaustionV1`, the moment-killer modules, `WindowFirstFallV1`).

| File | Result |
|---|---|
| `LeftClosedReductionV1.lean` | `leftClosedAt_of_approx`: `WindowApproxAt Ls → LeftClosedAt Ls` (closed half-line limit, same argument as `RHCertifiedApproximationV1.arithmetic_nonpositive_of_certified_limit`); `first_fall_closed_of_approx`. Built against the W1316-02 environment (`WeilWindowExhaustionV1`). |
| `ArchBoundV1.lean` | Pointwise bounds of `WeilArchimedeanIntegrandV1`: `≤ 2K + S` on `(1, ∞)` for a `K`-Lipschitz, `S`-bounded function; `≤ 3S/((x-1)(x+1))` beyond the support. Mathlib + `WeilCriterionCompactSmoothV1` only. |
| `ExplicitContinuityV1.lean` | `tendsto_explicitRightSide`: along a sequence with one support window `[R⁻¹, R]` (`R ≥ 2`), one sup bound, one Lipschitz constant and pointwise convergence, `WeilExplicitRightSideV1` converges (finite prime sum; dominated convergence with bound `C·x⁻²`). |
| `AutocorrelationBoundsV1.lean` | For `AC h x = ∫ y in Ioi 0, h (x*y) * star (h y)` (definitionally `WeilAutocorrelationV1 g` for `h = g.1`): support in `[α/β, β/α]`, sup bound `S²(β-α)`, Lipschitz constant `K·S·β·(β-α)`, continuity, and pointwise convergence (dominated) when `h` has support `[α, β]`, bound `S`, Lipschitz `K`. |
| `AutocorrelationContinuityV1.lean` | `tendsto_explicit_AC`: tests with a common support `[α, β] ⊂ (0,∞)`, bound, Lipschitz constant and pointwise limit ⇒ the explicit side of their autocorrelations converges. |
| `DilationBoundsV1.lean` | `momentKiller (u ↦ ψ (u/s)) = dil ψ s` (explicit form); for `ψ` vanishing outside `[a, b]`, `a ≤ 0 ≤ b`, and `s ∈ [1/2, 1]`: `dil ψ s` vanishes outside `[a, b]` with one sup bound and one Lipschitz constant (`dil_uniform`); `dil ψ (s n) → momentKiller ψ` as `s n → 1`; `mulPacket` keeps the bound and is Lipschitz with constant `L·e^{-a}`. |
| `DilationConvergenceV1.lean` | `tendsto_explicit_dilated`: for the complex tests `g_s = mulPacket (dil ψr s) + mulPacket (dil ψi s)·I`, `s n ∈ [1/2,1]`, `s n → 1`, the explicit side of `AC g_{s n}` converges to the explicit side of `AC g_1`. |

| `WindowApproxV1.lean` | **`windowApprox : ∀ Ls, WindowApproxAt Ls`**: an admissible test `g` of window `Ls > 0` is approximated by the moment-zero tests `g_{s_n}` (moment-killer dilations of `g` itself, `s_n = 1 - 1/(n+2)`) in windows `s_n·Ls < Ls`, with convergence of the arithmetic side; `Ls ≤ 0` is the empty window. **`leftClosedAt_all : ∀ Ls, LeftClosedAt Ls`**. `first_fall_attained`: from any good window `L0`, either all windows hold or there is a largest good window `Ls ≥ L0` and every window above it fails. |

STATUS: left-closedness is proved for every window. With W1316-02 (`L0 = 13/16`) this gives:
RH ⇔ all windows hold; otherwise the set of good windows is exactly `(-∞, Ls]` for one
`Ls ≥ 13/16`. NOT proved: any window above 13/16 (equivalent to RH). Not checked: joining this
environment with the W1316-02 environment in one kernel run.
