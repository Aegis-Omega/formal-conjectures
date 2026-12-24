# Lemma R, steps R1 to R4 (right-openness of the Weil windows without a uniform margin)

Local `lean --trust=0`, Lean 4.33.1, Mathlib `0df444a3` (the pin of this branch). The modules import
Mathlib and each other only: no `New.*`, no Alpöge module, no other AEGIS module. `#print axioms` for every theorem:
`[propext, Classical.choice, Quot.sound]`. `leanchecker` RC 0 for every module. No `sorry`.
No CI run. Independent check (2026-12-23, a separate Claude session, its own report, logs in that
session's scratch only): `sha256sum -c SOURCES.sha256` OK; all four modules `lean --trust=0` RC 0
and `leanchecker --fresh` RC 0 with the same axioms, on this pin AND on the pin of `main` (Lean
4.34.1, Mathlib `d13f23b7`), sources unchanged.

| File | Result |
|---|---|
| `StripMassV1.lean` | `strip_le_defect`, `strip_le_defect_left`: if `g` vanishes beyond the edge `M`, its `L²` mass in a strip of width `δ` at the edge is at most `∫ ‖g (v ± h) - g v‖²` for every `h ≥ δ`. `mass_mul_log_le`: averaged with weight `dh/h` over `[δ, 1]`, mass · `log δ⁻¹` ≤ `∫_δ^1 φ h / h`. |
| `AveragedTranslationV1.lean` | Log coordinates, `G` continuous with compact support. `ac_sub_le`: `‖ac G (u + a) - ac G u‖ ≤ t/2 · defect G a + 1/(2t) · ∫ ‖G‖²` for every `t > 0`. `integral_defect_comp_le`: `∫_ε^η φ (u r) / r dr ≤ ∫_0^1 φ a / a da` for `u > 0`, `u η ≤ 1`, `φ ≥ 0`. `exists_le_of_log_average`: if `∫_ε^η D r / r ≤ K < B · log (η/ε)` then `D r ≤ B` for some `r ∈ [ε, η]`. |
| `ArchDilationV1.lean` | Archimedean energy in log coordinates, `archE G = ∫_{w>0} κ w · defect G w`, `κ w = e^{-w/2}/(1 - e^{-2w}) = e^{w/2}/(2 sinh w)`. `defect_dil`: `defect (G (·/s)) u = s · defect G (u/s)`. `archE_dil`: `archE (G (·/s)) = s · ∫_{w>0} s κ(s w) · defect G w`. `kernel_diff_le`: `s κ(s w) - κ w ≤ (1-s) · Bk w` for `1/2 ≤ s ≤ 1`, `w > 0`, with `Bk w = e^{-w/4}(w/2 + 1/2) + (1+w)(1+2w) e^{-3w/2}/w` (only `e^t ≥ 1 + t` is used). `archE_dil_le`: `archE (G (·/s)) - s · archE G ≤ s (1-s) ∫_{w>0} Bk w · defect G w`, one-sided, under three integrability hypotheses stated explicitly. |
| `MomentKillV1.lean` | Mathlib only. `mom c G = ∫ G v · e^{c v}`; the two Weil moments of `g` are `mom (±1/2) G` for `G v = g (e^v) e^{v/2}` (paper identification; Lean: `MomentBridgeV1`). `mom_dil`: `mom c (G (·/s)) = s · mom (c s) G`. `mom_dil_le`: if `G` vanishes for `\|v\| > M` and `mom c G = 0`, then `‖mom c (G (·/s))‖ ≤ s (1-s) · \|c\| M e^{\|c\| M} · ∫ ‖G‖` for `0 < s ≤ 1`. `exists_biorthogonal`: for every `r > 0`, smooth `φp`, `φm` with compact support in `(-r, r)` and `∫ φ e^{±v/2}` equal to the identity matrix (two `ContDiffBump`s at `±r/2`). `kill_moments`: `G - mom (1/2) G · φp - mom (-1/2) G · φm` has both moments zero. `norm_kill_sub_le`: pointwise size of that correction. `dil_kill`: contraction then correction, both moments zero, both coefficients at most `s (1-s) (M/2) e^{M/2} ∫ ‖G‖`. |
| `MomentBridgeV1.lean` | Imports `MomentKillV1` only. `logLift g t = e^{t/2} g (e^t)` (same body as `WeilLogCoordinateIsometryV21.logLift`). `integral_Ioi_eq_integral_exp`: `∫_{x>0} f x = ∫ e^v f (e^v)` for every `f : ℝ → ℂ` (Bochner, no integrability hypothesis). `mom_half_logLift`: `mom (1/2) (logLift g) = ∫_{x>0} g x`. `mom_neg_half_logLift`: `mom (-1/2) (logLift g) = ∫_{x>0} g x / x`. `weilMoments_iff_mom`: the body of `WeilMomentConditionsV1 g`, stated verbatim, holds iff both moments of `logLift g` vanish. Same checks on both pins (4.33.1 `0df444a3` and 4.34.1 `d13f23b7`). Not yet linked to the repo definitions by import (a one-line `rfl` wrapper, needs the repo build). |
| `MomentBridgeRepoV1.lean` | Imports `MomentBridgeV1`, `WeilLogCoordinateIsometryV21`, `WeilCriterionCompactSmoothV1`. `logLift_eq`: `WeilLogCoordinateIsometryV21.logLift g = MomentBridgeV1.logLift g` (`rfl`). `weilMomentConditions_iff_mom`: for `g : WeilCompactSmoothGV1`, `WeilMomentConditionsV1 g ↔ mom (-1/2) (logLift g.1) = 0 ∧ mom (1/2) (logLift g.1) = 0`, with the repository `logLift`. Its 9 repository imports are byte-identical to `AegisRH/PR606/` on this branch (`MomentBridgeRepoV1.closure.tsv`); their objects are those compiled with `lean --trust=0` in W1316-08. |

## Role in Lemma R (paper; not in Lean)

Lemma R (target): with `N(g)² = ‖g‖₂² + ∫_0^1 defect g h / h dh` and `λ(L) = inf Q / N²` over the
moment-zero tests of window `L`, `λ(L) > 0` implies `WindowArithmeticNonpositiveV1 (L + ε)` for some
`ε > 0`. With `leftClosedAt_all` (W1316-07) and W1316-02 this gives: if every good window has a strict
margin (not a uniform one), RH holds. R1 handles the new prime powers at the window edge, R2 the
movement of the prime points under the dilation, R3 the archimedean term (`Bk w ≈ 3/(2w)` near `0`, so
the error is `O(1-s)` times the log-energy). Not yet done: the identification of `archE` and `ac` with
`WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)` through `G v = g (e^v) e^{v/2}` (paper:
`f(e^u) = e^{-u/2} ac G u`, prime term `Λ(m) m^{-1/2} · 2 Re ac G (log m)`, archimedean term
`-archE G + c · ‖G‖²`). R4 restores the two moment conditions after the contraction at cost `O(1-s)`. OPEN: R5 (assembly against `WeilExplicitRightSideV1`), R6 (real induction).
The premise of R6 is RH-strength. RH is not claimed.

## Review by the independent session (reading, not Lean)

Confirmed: `L` in `LogWindowContainsV1` is the half support; the hypotheses of R1 to R4 are
satisfiable and not vacuous; `archE_dil_le` points in the direction the right-openness step needs
(`s·Q(G) = Q(G_s) - [archE G_s - s·archE G] + [P(G_s) - s·P(G)]`); `mom (±1/2)` are exactly the two
Weil moments for `G = logLift g`; `φp`, `φm` and the contraction stay in `WeilCompactSmoothGV1` when
written as `x^{-1/2}·φ(log x)`. OPEN, all for R5: the identity of `WeilExplicitRightSideV1
(WeilAutocorrelationV1 g)` with `-archE G + c·‖G‖² - Σ Λ(m) m^{-1/2}·2 Re ac G (log m)` (constant and
sign to be derived); the Lean link for the class (the moments are done: `MomentBridgeV1`, on the repository types `MomentBridgeRepoV1`); `|Q(G)| ≤ C(L)·N²`;
`|ac G u|² ≤ m_R·m_L` near the window edge; the averaging interval must be `[ε/L, √ε]`, not
`[ε, √ε]`. R6 and the premise `λ(L) > 0` (RH-strength) remain open.


## Local re-check of `MomentBridgeV1` and the wrapper (2026-12-24, this session)

`MomentBridgeV1.lean` (sha256 `11187b39…`, as sent and as on the branch): `lean --trust=0` RC 0,
`leanchecker` RC 0, the same four axiom lines, Lean 4.33.1 + Mathlib `0df444a3`.
`MomentBridgeRepoV1.lean`: `lean --trust=0` RC 0 (`MomentBridgeRepoV1.log`), `leanchecker` RC 0
(`MomentBridgeRepoV1.leanchecker.log`), axioms [propext, Classical.choice, Quot.sound]. The class
link for the corrected tests (`φp`, `φm` and the contraction as members of `WeilCompactSmoothGV1`)
is still OPEN.
