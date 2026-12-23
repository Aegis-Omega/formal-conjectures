# Lemma R, steps R1 to R4 (right-openness of the Weil windows without a uniform margin)

Local `lean --trust=0`, Lean 4.33.1, Mathlib `0df444a3` (the pin of this branch). The modules import
Mathlib and each other only: no `New.*`, no Alpöge module, no other AEGIS module. `#print axioms` for every theorem:
`[propext, Classical.choice, Quot.sound]`. `leanchecker` RC 0 for every module. No `sorry`.
NOT checked: the pin of `main` (Lean 4.34.1, Mathlib `d13f23b7`). No CI run.

| File | Result |
|---|---|
| `StripMassV1.lean` | `strip_le_defect`, `strip_le_defect_left`: if `g` vanishes beyond the edge `M`, its `L²` mass in a strip of width `δ` at the edge is at most `∫ ‖g (v ± h) - g v‖²` for every `h ≥ δ`. `mass_mul_log_le`: averaged with weight `dh/h` over `[δ, 1]`, mass · `log δ⁻¹` ≤ `∫_δ^1 φ h / h`. |
| `AveragedTranslationV1.lean` | Log coordinates, `G` continuous with compact support. `ac_sub_le`: `‖ac G (u + a) - ac G u‖ ≤ t/2 · defect G a + 1/(2t) · ∫ ‖G‖²` for every `t > 0`. `integral_defect_comp_le`: `∫_ε^η φ (u r) / r dr ≤ ∫_0^1 φ a / a da` for `u > 0`, `u η ≤ 1`, `φ ≥ 0`. `exists_le_of_log_average`: if `∫_ε^η D r / r ≤ K < B · log (η/ε)` then `D r ≤ B` for some `r ∈ [ε, η]`. |
| `ArchDilationV1.lean` | Archimedean energy in log coordinates, `archE G = ∫_{w>0} κ w · defect G w`, `κ w = e^{-w/2}/(1 - e^{-2w}) = e^{w/2}/(2 sinh w)`. `defect_dil`: `defect (G (·/s)) u = s · defect G (u/s)`. `archE_dil`: `archE (G (·/s)) = s · ∫_{w>0} s κ(s w) · defect G w`. `kernel_diff_le`: `s κ(s w) - κ w ≤ (1-s) · Bk w` for `1/2 ≤ s ≤ 1`, `w > 0`, with `Bk w = e^{-w/4}(w/2 + 1/2) + (1+w)(1+2w) e^{-3w/2}/w` (only `e^t ≥ 1 + t` is used). `archE_dil_le`: `archE (G (·/s)) - s · archE G ≤ s (1-s) ∫_{w>0} Bk w · defect G w`, one-sided, under three integrability hypotheses stated explicitly. |
| `MomentKillV1.lean` | Mathlib only. `mom c G = ∫ G v · e^{c v}`; the two Weil moments of `g` are `mom (±1/2) G` for `G v = g (e^v) e^{v/2}` (paper identification). `mom_dil`: `mom c (G (·/s)) = s · mom (c s) G`. `mom_dil_le`: if `G` vanishes for `\|v\| > M` and `mom c G = 0`, then `‖mom c (G (·/s))‖ ≤ s (1-s) · \|c\| M e^{\|c\| M} · ∫ ‖G‖` for `0 < s ≤ 1`. `exists_biorthogonal`: for every `r > 0`, smooth `φp`, `φm` with compact support in `(-r, r)` and `∫ φ e^{±v/2}` equal to the identity matrix (two `ContDiffBump`s at `±r/2`). `kill_moments`: `G - mom (1/2) G · φp - mom (-1/2) G · φm` has both moments zero. `norm_kill_sub_le`: pointwise size of that correction. `dil_kill`: contraction then correction, both moments zero, both coefficients at most `s (1-s) (M/2) e^{M/2} ∫ ‖G‖`. |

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
