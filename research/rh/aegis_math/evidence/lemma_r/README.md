# Lemma R, steps R1 to R5 (right-openness of the Weil windows without a uniform margin), and the dyadic three-point atoms

Local `lean --trust=0`, Lean 4.33.1, Mathlib `0df444a3` (the pin of this branch). R1 to R4 and
`MomentBridgeV1` import Mathlib and each other only: no `New.*`, no Alpöge module, no other AEGIS module.
`MomentBridgeRepoV1`, the R5 modules and the five dyadic modules also import repository modules (listed in the closure tables; no `New.*`). `#print axioms` for every theorem:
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
| `ExplicitLogV1.lean` | R5a. Imports `ArchDilationV1`, `WeilWidthArchIntegralV27`, `WeilAutocorrelationRealityV1`. For `g : WeilCompactSmoothGV1`, `G = logLift g.1`: `ac G u = logCorrelationV25 g u` (`rfl`); `re_ac`: `Re ac G u = energy g - defect G u / 2`; `primeTerm_re`: `Re WeilPrimeTermV1 (WeilAutocorrelationV1 g) n = 2 Λ(n+1) (n+1)^{-1/2} Re ac G (log (n+1))`; `arch_integrand_eq`: for `u > 0`, `widthArchLogIntegrandV26 g u = energy g · k0 u - κ u · defect G u` with `k0 u = 2e^u/((e^{u/2}+1)(e^u+1)) = (e^{u/2}-1)/sinh u`; `integrableOn_kappa_defect`; `integral_k0`: `∫_{u>0} k0 = log 2 + π/2`. `explicit_re_eq'`: `Re WeilExplicitRightSideV1 (WeilAutocorrelationV1 g) = Re WeilPrimeSumV1 (WeilAutocorrelationV1 g) + (log 8π + γ + π/2) · energy g - archE G`. No moment condition, no window. |
| `ExplicitBoundV1.lean` | R5b, R5c. Imports `ExplicitLogV1`, `WeilWindowExhaustionV1`. `Q L G = archE G - c1 · E G - Σ_{n < ⌊e^{2L}⌋₊} 2 Λ(n+1) (n+1)^{-1/2} Re ac G (log (n+1))`, `c1 = log 8π + γ + π/2`, `E G = ∫ ‖G‖²`. `explicit_window`: if `LogWindowContainsV1 g L`, then `Re WeilExplicitRightSideV1 (WeilAutocorrelationV1 g) = -Q L (logLift g.1)` (the prime terms beyond `2L` vanish). `Q_abs_le`: `|Q L G| ≤ CL L · N2 G` with `N2 G = E G + ∫_{(0,1]} defect G h / h`, `CL L = 12 + c1 + Σ_{n < ⌊e^{2L}⌋₊} 2 Λ(n+1) (n+1)^{-1/2}`, for every `g` (`integrableOn_defect_div`: `N2` is finite). `norm_ac_sq_le`: for `G` continuous with compact support, `support G ⊆ [-L, L]`, `u ≤ 2L`: `‖ac G u‖² ≤ (∫_{u-L}^{L} ‖G‖²) · (∫_{-L}^{L-u} ‖G‖²)`; `norm_logCorrelation_sq_le`: the same for `logCorrelationV25 g u`. |
| `ClassLinkV1.lean` | R5d. Imports `ExplicitBoundV1`, `MomentBridgeRepoV1`. `ofLog φ`: the repository test `x ↦ x^{-1/2} φ(log x)` (`0` for `x ≤ 0`) for smooth `φ : ℝ → ℂ` vanishing for `\|u\| ≥ R`; `logLift_ofLog`: `logLift (ofLog φ).1 = φ`; `ofLog_moments`, `ofLog_window`. `window_iff`: `WindowArithmeticNonpositiveV1 L ↔ ∀ φ` smooth with `tsupport φ ⊆ [-L, L]`, `mom (-1/2) φ = 0`, `mom (1/2) φ = 0`: `0 ≤ Q L φ`. `dil_admissible`: `v ↦ φ (v/s)` is smooth with support in `[-sL, sL]` (`s > 0`). `kill_admissible`: `kill G φp φm` (R4) is smooth with support in `[-L, L]` when `G`, `φp`, `φm` are. |
| `DyadicAtomTowerV1.lean` | Imports `ClassLinkV1`, `CvSAtomInversionV1`. Log coordinates, `sh φ k v = φ (v - k log 2)`, `tower N b φ = Σ_{k ∈ [-N, N]} b k · sh φ k`, `atom φ = φ/2 - φ(· - log 2)/4 - φ(· + log 2)/4` (the stencil of `CvSAtomInversionV1.momentAtom`). `tower_eq_atomTower`: if `Σ b = 0` and `Σ k b k = 0`, the tower equals `Σ_i alpha N b (i+1) · sh (atom φ) (i+1-N)`, with `alpha`, `shift_sum`, `dsum_*` of `CvSAtomInversionV1` used as imported. `mom_tr`: `mom c (φ (· - d)) = e^{c d} mom c φ`. `mom_atom`: `mom c (atom φ) = -sinh²(c log 2 / 2) · mom c φ`; `integral_atom`, `first_moment_atom`: integral and first moment `0`. `atom_test`: for a moment-zero repository test `g` of window `L`, `atom (logLift g.1)` is the log-lift of a moment-zero repository test of window `L + log 2`. |
| `DyadicWeilAtomV1.lean` | Imports `ClassLinkV1` only (it repeats `sh`, `tower`, `mom_tr`, `integrable_tr_mul` and `sum_Icc_eq_range`). Weil atom `watom φ = φ (· - log 2) + φ (· + log 2) - w0 φ`, `w0 = 2^{1/2} + 2^{-1/2}`. `mom_watom`: `mom c (watom φ) = (2^c + 2^{-c} - w0) · mom c φ`, zero at `c = ±1/2`. `watom_test`: for every smooth `φ` with `tsupport φ ⊆ [-L, L]`, without a moment hypothesis, `watom φ` is the log-lift of a moment-zero repository test of window `L + log 2`; `watom_logLift_test`: the same for `logLift g.1` of any repository test. `mom_tower`: `mom c (tower N b φ) = (Σ_k b k 2^{c k}) · mom c φ`. `tower_test`: if `Σ_k b k 2^{k/2} = 0` and `Σ_k b k 2^{-k/2} = 0`, the tower of any such `φ` is the log-lift of a moment-zero repository test of window `L + N log 2`. `tower_eq_watomTower` (`1 ≤ N`, same two conditions): the tower equals `Σ_i dsumW (i+1) · sh (watom φ) (i+1-N)`, `dsumW p = Σ_{j<p} V(p-j) b (j-N)`, `V n = (2^{n/2} - 2^{-n/2})/(2^{1/2} - 2^{-1/2})`; the analogue of `atom_sum` of `CvSAtomInversionV1` at the two Weil moments. |
| `DyadicTowerBridgeV1.lean` | Imports `RHDyadicTowerV13`, `DyadicWeilAtomV1`. `packetSum_apply`: `packetSum z gs` is the pointwise sum `Σ z i · gs i`. `logLift_towerPacket`: `logLift (towerPacket N g z).1 t = Σ_{i ≤ N} z i · logLift g.1 (t - i log 2)`; `logLift_towerPacket_eq_tower`: it is `DyadicWeilAtomV1.tower N (ext N z) (logLift g.1)`, `ext` = `z` on `[0, N]`, `0` elsewhere. `mom_towerPacket`: `mom c (logLift (towerPacket N g z).1) = S c z · mom c (logLift g.1)`, `S c z = Σ_i z i 2^{c i}`, for every repository test `g`. `towerPacket_moments_iff`: `WeilMomentConditionsV1 (towerPacket N g z) ↔ S(-1/2) z · mom (-1/2) (logLift g.1) = 0 ∧ S(1/2) z · mom (1/2) (logLift g.1) = 0`; `towerPacket_moments_of_symbol`: `S(±1/2) z = 0` gives the moment conditions for every `g`. `towerPacket_eq_watomTower` (`1 ≤ N`, `S(±1/2) z = 0`): `logLift (towerPacket N g z).1 = watomTower N (ext N z) (logLift g.1)`. |
| `DyadicTowerSignV1.lean` | Imports `DyadicTowerBridgeV1`. `separated_arch_norm_le`: for packets with log-supports separated by at least `1/2`, `‖WeilArchimedeanIntegralV1 (mixed p q)‖ ≤ 2 E · (width of the difference interval)`, no moment condition (kernel `e^{-u/2}/(1 - e^{-2u}) ≤ 2` for `u ≥ 1/2`, `kernel_le_two`). `gap_arch_norm_le`: at half-width `r` and gap `k log 2`, `‖arch‖ ≤ 8 r · energy g`. `gap_B_norm_bound_free`, `translates_cross_free`, `tower_coercive_free`: the cross ceiling and the coercive bound of `RHDyadicWindowV13`/`RHDyadicTowerV13` without `WeilMomentConditionsV1 g`, for `r ≤ 1/1024`. `tower_arithmetic_nonpositive_free`: `Re WeilExplicitRightSideV1 (WeilAutocorrelationV1 (towerPacket N g z)) ≤ 0` for every `g` of half-width `2^{-m}`, `m ≥ max 10 (N+2)`, every `z`. `dyadic_tower_of_moments`: zero side `≥ 0` when the tower is moment-zero; `dyadic_tower_symbol`: for every such `g` when `S(±1/2) z = 0`. `zW = (1, -w0, 1)`, `symbol_zW_half`, `symbol_zW_neg_half`; `logLift_towerPacket_zW`: `logLift (towerPacket 2 g zW).1 t = watom (logLift g.1) (t - log 2)`; `weil_atom_zero_side`: zero side `≥ 0` for the Weil atom of every `g` of half-width `2^{-10}`. |
| `DyadicCombSignV1.lean` | Imports `DyadicTowerSignV1`. `comb N g z = Σ_{i ≤ N} z i · T_{i log 2} (g i)` with different repository tests `g i`, all of half-width `2^{-m}` about one centre `a`. `norm_logCross_le_t`: `‖logCross p q u‖ ≤ (t E p + E q / t)/2` for every `t > 0`. `comb_cross_le`: `‖B (T_{d1} p) (T_{d2} q)‖ ≤ cgap k · (t E p + E q / t)/2`, `d2 - d1 = k log 2`, half-width `r ≤ 1/1024` with the single-sample condition, every `t > 0`, no moment condition. `gram_re_le_w`: `gram_re_le` with an energy `E i` per packet (`t = ‖z i‖/‖z j‖` per pair): `Re B(packetSum z gs, ·) ≤ -(D - S) Σ ‖z i‖² E i`. `comb_arithmetic_nonpositive`: `Re W(comb N g z) ≤ 0` for `m ≥ max 10 (N+2)`, every `g`, `z`. `mom_comb`, `comb_moments_iff`: the comb is moment-zero iff `Σ_i z i 2^{∓i/2} mom (∓1/2) (logLift (g i).1) = 0`. `comb_zero_side`: then its zero side is `≥ 0`. |

## Role in Lemma R (paper; not in Lean)

Lemma R (target): with `N(g)² = ‖g‖₂² + ∫_0^1 defect g h / h dh` and `λ(L) = inf Q / N²` over the
moment-zero tests of window `L`, `λ(L) > 0` implies `WindowArithmeticNonpositiveV1 (L + ε)` for some
`ε > 0`. With `leftClosedAt_all` (W1316-07) and W1316-02 this gives: if every good window has a strict
margin (not a uniform one), RH holds. R1 handles the new prime powers at the window edge, R2 the
movement of the prime points under the dilation, R3 the archimedean term (`Bk w ≈ 3/(2w)` near `0`, so
the error is `O(1-s)` times the log-energy). Done in R5 (see "R5 in Lean"; the sign of the prime sum is `+`): the identification of `archE` and `ac` with
`WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)` through `G v = g (e^v) e^{v/2}` (paper:
`f(e^u) = e^{-u/2} ac G u`, prime term `Λ(m) m^{-1/2} · 2 Re ac G (log m)`, archimedean term
`-archE G + c · ‖G‖²`). R4 restores the two moment conditions after the contraction at cost `O(1-s)`. R5 (assembly against
`WeilExplicitRightSideV1`) is now in Lean (section below). OPEN: R6 (real induction).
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


## R5 in Lean (2026-12-24, this session)

`ExplicitLogV1`, `ExplicitBoundV1`, `ClassLinkV1`: `lean --trust=0` RC 0 (`*.log`), `leanchecker` RC 0
(`*.leanchecker.log`), axioms [propext, Classical.choice, Quot.sound] for every printed theorem, no
`sorry`, Lean 4.33.1 + Mathlib `0df444a3`. `leanchecker` was run without `--fresh`: it replays the
declarations of these three modules; the objects they import (R1 to R4, the W1316-08 repository
objects, the Mathlib cache) are not re-checked by it. Their 27 repository imports (`R5.closure.tsv`) are the
objects compiled with `lean --trust=0` in W1316-08; 26 sources are byte-identical to `AegisRH/PR606/`
or `AegisRH/SmallWindow/` on this branch, and `WeilThreeBlockTranslatedPacketsV22` (source from the
Drive zip, W1316-08 `ORIGIN.tsv`) differs from `AegisRH/PR606/` only by the missing final newline.
Replay from the pushed blobs (commit `497c87a8`, `sha256sum -c` OK, fresh output directory, same
R1 to R4 objects): `lean --trust=0` and `leanchecker` RC 0, logs identical to those here, `.olean`
files byte-identical to the first build.

Constant and sign, derived in Lean: `Re WeilExplicitRightSideV1 (WeilAutocorrelationV1 g) =
Σ Λ(m) m^{-1/2} · 2 Re ac G (log m) + (log 8π + γ + π/2) · ‖G‖² - archE G`. The prime sum enters with
`+` (the earlier paper guess had `-`), so `WindowArithmeticNonpositiveV1 L` is `Q L ≥ 0` on the smooth
moment-zero profiles of window `L` (`window_iff`), with `Q = archE - c1 ‖G‖² - P`.

The class link (OPEN in LR-03) is closed for every smooth profile: `ofLog` makes any smooth
`φ` with support in `[-L, L]` the log-lift of a repository test of window `L`, so the contraction
and the corrected contraction of R4 (`dil_admissible`, `kill_admissible`, with `φp`, `φm` from
`exists_biorthogonal`) are admissible once their supports are in the window.

R5e (paper, no Lean change): `exists_le_of_log_average` and `integral_defect_comp_le` are stated for
any `0 < ε ≤ η` (and `u η ≤ 1`), so the corrected interval `[ε/L, √ε]` is an instance; its conditions
`ε/L ≤ √ε` and `u √ε ≤ 1` are to be checked where R6 uses it.

Next Lean step (not done): discharge the three integrability hypotheses of `archE_dil_le` for
`G = logLift g.1`. `h1` is `integrableOn_kappa_defect`; `h3` should follow from `Bk w ≤ C/w` on `(0,1]`,
exponential decay of `Bk` beyond `1`, `defect ≤ 4‖G‖²` and `integrableOn_defect_div`; `h2` from
`h1` for the contraction (an `ofLog` test) with `defect_dil` and the change `w = s y`.

## Dyadic three-point atoms in Lean (2026-12-24, this session)

`DyadicAtomTowerV1`, `DyadicWeilAtomV1`: `lean --trust=0` RC 0 (`*.log`), `leanchecker` RC 0 without
`--fresh` (`*.leanchecker.log`; imported objects not re-checked), axioms [propext, Classical.choice,
Quot.sound] for every printed theorem, no `sorry`, no `native_decide`, Lean 4.33.1 + Mathlib `0df444a3`.
A second build of `DyadicAtomTowerV1` gave a byte-identical `.olean`. No replay from the pushed
blobs yet.

Import cones. `DyadicWeilAtomV1` has the 27 repository imports of `R5.closure.tsv` (same module
list). `DyadicAtomTowerV1` imports `CvSAtomInversionV1`, whose chain brings 132 repository modules
(`DyadicAtomTowerV1.closure.tsv`): 85 byte-identical to `AegisRH/PR606/`, `AegisRH/SmallWindow/` or
`research/rh/feshbach_lean_v1/` on this branch (`WeilThreeBlockTranslatedPacketsV22` without its
final newline), 47 not on this branch, each with the sha256 of its W1316-08 `ORIGIN.tsv` source
(among them the Hadamard and Li-criterion modules of Bulka, an input, and the Krein modules).

What is new. The stencil `(-1/4, 1/2, -1/4)` of the CvS atoms has symbol `-sinh²(c log 2 / 2)`,
which vanishes only at `c = 0`: it preserves the Weil moment conditions but does not create them.
The Weil stencil `(1, -w0, 1)` has symbol `2^c + 2^{-c} - w0`, which vanishes exactly at `c = ±1/2`.
So every smooth profile gives a moment-zero test (`watom_test`), a dyadic tower is a moment-zero
test as soon as its coefficients satisfy `Σ b k 2^{±k/2} = 0` (`tower_test`), and such a tower is a
tower of Weil atoms (`tower_eq_watomTower`).

Not done here. The identification of `RHDyadicTowerV13.towerPacket` with `tower` is in
`DyadicTowerBridgeV1` (next section). The sign bound of `RHDyadicTowerV13` needs a moment-zero
mother packet of half-width `2^{-m}`, `m ≥ max 10 (N+2)`, and its cross terms use that moment
condition, so it does not transfer to `watom φ` of a wide profile `φ` or to wide towers. For a
narrow mother packet the moment condition is removed in `DyadicTowerSignV1` (section after next).
RH is not claimed.

## Bridge to `RHDyadicTowerV13` in Lean (2026-12-28, this session)

Inputs: `RHFourBlockPrimeEightV3`, `RHGramExpansionV13`, `RHDyadicWindowV13`, `RHDyadicTowerV13`
from AEGIS-OMEGA commit `2c3d041b` (the commit of `AEGISOverlay/RH_GLOBALIZATION_OBSTRUCTION_V1.md`),
byte-identical to `research/rh/aegis_source_4d7578e/lean/*.lean.src` on this branch (git blobs in
`v13_inputs/ORIGIN.tsv`; the first three have one blob across all AEGIS-OMEGA branches,
`RHFourBlockPrimeEightV3` has three and the one at `2c3d041b` is used). Built here against the
W1316-08 objects: `lean --trust=0` RC 0 for all four (`v13_inputs/*.log`; `dyadic_tower`,
`tower_coercive`, `margin_pos` with axioms [propext, Classical.choice, Quot.sound]) and
`leanchecker` RC 0 without `--fresh`.

`DyadicTowerBridgeV1`: `lean --trust=0` RC 0, `leanchecker` RC 0 without `--fresh`, axioms [propext,
Classical.choice, Quot.sound] for every printed theorem, no `sorry`. Import cone
(`DyadicTowerBridgeV1.closure.tsv`): 109 repository modules, 75 on this branch (byte-identical,
the four V13 inputs included; `WeilThreeBlockTranslatedPacketsV22` without its final newline) and
34 only in W1316-08 with the sha256 of their `ORIGIN.tsv` source (among them Bulka's Hadamard and
Li-criterion modules, an input, and `RHDyadicDiagonalV13`).

What the join gives. `RHDyadicTowerV13.towerPacket_moments` needs `WeilMomentConditionsV1 g`.
`towerPacket_moments_iff` is the exact condition for every `g`: the moments of the tower are the
symbol `S(±1/2) z` times the moments of `g`. So the V13 family is moment-zero in two ways: `g`
moment-zero (the V13 case, any `z`), or `S(±1/2) z = 0` (any `g`); in the second case the tower is a
tower of Weil atoms of `logLift g.1` (`towerPacket_eq_watomTower`). The sign of the Weil form is
proved by `RHDyadicTowerV13` only in the first case (narrow moment-zero `g`); for narrow `g` the
second case is `DyadicTowerSignV1` (next section). RH is not claimed.

## The V13 sign bound without the moment condition of `g` (2026-12-28, this session)

`DyadicTowerSignV1`: `lean --trust=0` RC 0, `leanchecker` RC 0 without `--fresh`, axioms [propext,
Classical.choice, Quot.sound] for all 7 printed theorems, no `sorry`. Import cone
(`DyadicTowerSignV1.closure.tsv`): the same 109 repository modules as `DyadicTowerBridgeV1`, no
`New.*` module.

Where V13 uses the moment condition. In `RHDyadicWindowV13.gap_B_norm_bound` the hypothesis
`WeilMomentConditionsV1 g` enters only through `translated_arch_norm_bound`
(`WeilSeparatedArchBridgeV31`), which subtracts `(6/5) e^{-u/2} × logCross` (its integral is zero
by the moments) to bound the Archimedean part of a cross term by `E/100` at packet width `1/32`.
The prime part (`gap_prime_sum_exact`), the diagonal (`translates_diag`), the Gram bound
(`gram_re_le`) and the margin (`margin_pos`) do not use it.

What is proved. At the tower widths, half-width `r = 2^{-m}`, `m ≥ 10`, the difference interval of
two translates has length `4r` and lies in `u ≥ log 2 - 2r > 1/2`, where the kernel is at most `2`;
so `‖arch‖ ≤ 8 r E ≤ E/128` with no cancellation and no moment condition (`gap_arch_norm_le`). The
cross ceiling `(log 2 · 2^{-k/2} + 1/100) E` of V13 then holds for every `g`, and with the V13
diagonal, Gram and margin lemmas used as imported: `Re W(towerPacket N g z) ≤ 0` for every narrow
`g` and every `z` (`tower_arithmetic_nonpositive_free`). The zero side needs the tower to be
moment-zero (`WeilAutocorrelationExplicitFormulaV10`): by `towerPacket_moments_iff` this holds when
`g` is moment-zero (V13) or when `S(±1/2) z = 0` (`dyadic_tower_symbol`, new). Example:
the Weil atom `(1, -w0, 1)` of any `g` of half-width `2^{-10}` (`weil_atom_zero_side`).

Limits. The quantifiers of `RHDyadicTowerV13.dyadic_tower` are kept: the half-width `2^{-m}`
depends on the tower length `N`, and the tests are finite dyadic towers of one narrow packet. This
is positivity of the Weil form on a restricted class of tests, not on all tests; it does not give
RH. RH is not claimed.

## Dyadic combs of different narrow packets (2026-12-28, this session)

`DyadicCombSignV1`: `lean --trust=0` RC 0, `leanchecker` RC 0 without `--fresh`, axioms [propext,
Classical.choice, Quot.sound] for all 6 printed theorems, no `sorry`. Import cone
(`DyadicCombSignV1.closure.tsv`): the same 109 repository modules as `DyadicTowerBridgeV1`, no
`New.*` module.

The class. `comb N g z = Σ_{i ≤ N} z i T_{i log 2} (g i)`, the `g i` arbitrary repository tests of
half-width `2^{-m}` about one centre `a`, `m ≥ max 10 (N+2)`. In log coordinates a comb is
supported in the `N + 1` teeth `[a + i log 2 - 2^{-m}, a + i log 2 + 2^{-m}]`; conversely every
test with log-support in these teeth splits into one piece per tooth (paper remark, cut-offs and
`ClassLinkV1.ofLog`; not stated in Lean). The towers of `DyadicTowerSignV1` are the case `g i = g`.

What changes against the tower. (1) The cross term of two different packets: the prime part is
again the single sample at `2^k` and the Archimedean part the crude bound, now with the correlation
bounded by `(t E p + E q / t)/2` (`comb_cross_le`). (2) The Gram bound with an energy per packet
(`gram_re_le_w`): choosing `t = ‖z i‖/‖z j‖` per pair turns `‖z i‖ ‖z j‖ (t E i + E j / t)/2` into
`(‖z i‖² E i + ‖z j‖² E j)/2`, so no common energy and no square roots are needed. The diagonal,
row-sum and margin lemmas of `RHDyadicTowerV13` are used as imported. Result:
`Re W(comb) ≤ 0` (`comb_arithmetic_nonpositive`), and the zero side is `≥ 0` whenever the two
moment conditions `Σ_i z i 2^{∓i/2} m∓(g i) = 0` hold (`comb_moments_iff`, `comb_zero_side`).

Limits. The tooth width `2^{-m}` shrinks with the number of teeth (`m ≥ N + 2`, single-sample
condition at every gap `k ≤ N`), and the teeth sit at the dyadic positions `a + i log 2` only. Not
positivity on all tests; RH is not claimed.

OPEN: R6 (the real induction) and its premise `λ(L) > 0` at every good window (RH-strength).
RH is not claimed.
