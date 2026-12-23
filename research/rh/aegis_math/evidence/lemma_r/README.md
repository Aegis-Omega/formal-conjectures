# Lemma R, steps R1 and R2 (right-openness of the Weil windows without a uniform margin)

Local `lean --trust=0`, Lean 4.33.1, Mathlib `0df444a3` (the pin of this branch). Both modules import
Mathlib only: no `New.*`, no Alpöge module, no AEGIS module. `#print axioms` for every theorem:
`[propext, Classical.choice, Quot.sound]`. `leanchecker` RC 0 for both modules. No `sorry`.
NOT checked: the pin of `main` (Lean 4.34.1, Mathlib `d13f23b7`). No CI run.

| File | Result |
|---|---|
| `StripMassV1.lean` | `strip_le_defect`, `strip_le_defect_left`: if `g` vanishes beyond the edge `M`, its `L²` mass in a strip of width `δ` at the edge is at most `∫ ‖g (v ± h) - g v‖²` for every `h ≥ δ`. `mass_mul_log_le`: averaged with weight `dh/h` over `[δ, 1]`, mass · `log δ⁻¹` ≤ `∫_δ^1 φ h / h`. |
| `AveragedTranslationV1.lean` | Log coordinates, `G` continuous with compact support. `ac_sub_le`: `‖ac G (u + a) - ac G u‖ ≤ t/2 · defect G a + 1/(2t) · ∫ ‖G‖²` for every `t > 0`. `integral_defect_comp_le`: `∫_ε^η φ (u r) / r dr ≤ ∫_0^1 φ a / a da` for `u > 0`, `u η ≤ 1`, `φ ≥ 0`. `exists_le_of_log_average`: if `∫_ε^η D r / r ≤ K < B · log (η/ε)` then `D r ≤ B` for some `r ∈ [ε, η]`. |

## Role in Lemma R (paper; not in Lean)

Lemma R (target): with `N(g)² = ‖g‖₂² + ∫_0^1 defect g h / h dh` and `λ(L) = inf Q / N²` over the
moment-zero tests of window `L`, `λ(L) > 0` implies `WindowArithmeticNonpositiveV1 (L + ε)` for some
`ε > 0`. With `leftClosedAt_all` (W1316-07) and W1316-02 this gives: if every good window has a strict
margin (not a uniform one), RH holds. R1 handles the new prime powers at the window edge, R2 the
movement of the prime points under the dilation. OPEN: R3 (archimedean term under dilation), R4
(moment correction), R5 (assembly against `WeilExplicitRightSideV1`), R6 (real induction).
The premise of R6 is RH-strength. RH is not claimed.
