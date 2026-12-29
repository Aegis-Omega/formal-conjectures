/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import CvSWindowL138ProbeV1

/-!
# The Gram premises of the 13/8 window, reduced to one matrix inequality

`Brow := rowBudget lam` (the exact row quantity at `NP = 1500`, `Tτ = 19`, `ε = 7/5`) makes `hfin`
hold by `le_rfl`. For the same `Brow`, `hlow` follows from the single inequality
`hB : ∀ c, rowBudget lam c ≤ 63 · lowForm c`, `κ ≥ 63` (`kappa_ge_63`) and `lowForm ≥ 0`, which is a
consequence of `hB` because `rowBudget ≥ 0` (`gramTail2 ≥ 0` from `rows_gram_le2`).
`window_L138_of_hB` is the 13/8 window with `hB` as its only open premise. Not a closed window; not RH.
-/

open MeasureTheory FourierTransform Complex Set Filter Finset
open scoped ComplexConjugate

noncomputable section

namespace AEGIS.CvSWindowL138GramV1

open AEGIS.CvSWindowL138ProbeV1 AEGIS.CvSMomentBasisV1 AEGIS.CvSLowBlockMatrixV1
open AEGIS.CvSCrossCertV1 AEGIS.CvSGramTail2V1 AEGIS.CvSRowTailV1
open AEGIS.WeilCriticalLineKreinFormV1 AEGIS.RHDyadicDiagonalV13
open AEGIS.RHKreinZetaBridgeV1 AEGIS.RHKreinZetaBridgeV3

/-- The unscaled low quadratic form of `hlow`. -/
def lowForm (c : Fin 719 → ℂ) : ℝ :=
  (∑ a ∈ lowFreq (fun i => sinSqSupport (center i)),
    ∑ b ∈ lowFreq (fun i => sinSqSupport (center i)),
      lowCoeff (13 / 8) (fun i => sinSqSupport (center i)) (fun i => sinSqWeight (center i)) c a *
        conj (lowCoeff (13 / 8) (fun i => sinSqSupport (center i))
          (fun i => sinSqWeight (center i)) c b) * (cvsEntry 5 (13 / 8) a b : ℂ)).re

/-- The exact row quantity of `hfin` at `NP = 1500`, `Tτ = 19`, `ε = 7/5`. -/
def rowBudget (lam : (Fin 719 → ℂ) → Fin 719 → ℂ) (c : Fin 719 → ℂ) : ℝ :=
  (∑ a ∈ Finset.Icc (-((1500 : ℕ) : ℤ)) (1500 : ℕ),
    ‖crossRow 5 (13 / 8) (lowFreq fun i => sinSqSupport (center i))
        (lowCoeff (13 / 8) (fun i => sinSqSupport (center i))
          (fun i => sinSqWeight (center i)) c) a -
      ∑ i, lam c i * atomRow (13 / 8) (fun i => sinSqSupport (center i))
        (fun i => sinSqWeight (center i)) i a‖ ^ 2) +
    gramTail2 5 (13 / 8) (lowFreq fun i => sinSqSupport (center i))
      (lowCoeff (13 / 8) (fun i => sinSqSupport (center i))
        (fun i => sinSqWeight (center i)) c) 19 (7 / 5) 1500

theorem freq_bound_gen {p : ℕ} (ι : Fin p → ℤ) {R : ℕ} (hRι : ∀ i, |ι i| + 1 ≤ (R : ℤ)) :
    ∀ n ∈ lowFreq (fun i => sinSqSupport (ι i)), |(n : ℝ)| ≤ R := by
  intro n hn
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hn
  have hn' : n = ι i - 1 ∨ n = ι i ∨ n = ι i + 1 := by
    simpa [sinSqSupport] using hi
  have h1 := hRι i
  have h2 := neg_abs_le (ι i)
  have h3 := le_abs_self (ι i)
  have hz : |n| ≤ (R : ℤ) := by
    rw [abs_le]
    rcases hn' with h | h | h <;> subst h <;> constructor <;> linarith
  have := (Int.cast_le (R := ℝ)).mpr hz
  rwa [Int.cast_abs, Int.cast_natCast] at this

theorem freq_bound : ∀ n ∈ lowFreq (fun i => sinSqSupport (center i)), |(n : ℝ)| ≤ (360 : ℕ) :=
  freq_bound_gen center center_bound

theorem gramTail2_nonneg (a : ℤ → ℂ) :
    0 ≤ gramTail2 5 (13 / 8) (lowFreq fun i => sinSqSupport (center i)) a 19 (7 / 5) 1500 := by
  have h := rows_gram_le2 5 (by norm_num : (0 : ℝ) < 13 / 8) freq_bound (by norm_num) a
    (fun m hm => AEGIS.CvSTauFarL138ShortV1.tau_abs_le_after_1500 le_rfl hm)
    (by norm_num : (0 : ℝ) < 7 / 5) 0
  exact le_trans (Finset.sum_nonneg fun _ _ => by positivity) h

theorem rowBudget_nonneg (lam : (Fin 719 → ℂ) → Fin 719 → ℂ) (c : Fin 719 → ℂ) :
    0 ≤ rowBudget lam c :=
  add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (gramTail2_nonneg _)

/-- `hlow` for `Brow = rowBudget lam`, from the matrix inequality `hB`. -/
theorem hlow_of_hB (lam : (Fin 719 → ℂ) → Fin 719 → ℂ)
    (hB : ∀ c, rowBudget lam c ≤ 63 * lowForm c) (c : Fin 719 → ℂ) :
    rowBudget lam c / (2 * Real.pi * (13 / 8)) / (11 / 10 - (21 / 50) / (2 * Real.pi)) ≤
      2 * Real.pi * lowForm c := by
  have hb := hB c
  have hQ : 0 ≤ lowForm c := by nlinarith [rowBudget_nonneg lam c]
  have hk := AEGIS.CvSTraceKappaL138V1.kappa_ge_63 (le_refl (21 / 50 : ℝ))
  have hgap := AEGIS.CvSTraceKappaL138V1.gap_pos (le_refl (21 / 50 : ℝ))
  have hden : 0 < 2 * Real.pi * (13 / 8 : ℝ) := by have := Real.pi_pos; positivity
  rw [div_div, div_le_iff₀ (mul_pos hden hgap)]
  have h1 := mul_le_mul_of_nonneg_right hk hQ
  have e : 2 * Real.pi * lowForm c * (2 * Real.pi * (13 / 8) * (11 / 10 - 21 / 50 / (2 * Real.pi))) =
      (2 * Real.pi) ^ 2 * (13 / 8) * (11 / 10 - 21 / 50 / (2 * Real.pi)) * lowForm c := by ring
  rw [e]
  linarith

set_option maxRecDepth 100000 in
/-- **The 13/8 window with the single open premise `hB`.** -/
theorem window_L138_of_hB (lam : (Fin 719 → ℂ) → Fin 719 → ℂ)
    (hB : ∀ c, rowBudget lam c ≤ 63 * lowForm c)
    (g : WeilCompactSmoothGV1) (hm : WeilMomentConditionsV1 g) (r a : ℝ)
    (hw : HalfWidthAt g r a) (h2r : 2 * r ≤ 13 / 8) :
    0 ≤ (∑' rho : RiemannNontrivialZeroIndexV2,
        WeilZeroIndexSummandV1 (WeilAutocorrelationV1 g) rho).re :=
  window_L138_of_gram (ε := 7 / 5) (by norm_num) lam (rowBudget lam) (fun c => le_rfl)
    (hlow_of_hB lam hB) g hm r a hw h2r

end AEGIS.CvSWindowL138GramV1

#print axioms AEGIS.CvSWindowL138GramV1.gramTail2_nonneg
#print axioms AEGIS.CvSWindowL138GramV1.hlow_of_hB
#print axioms AEGIS.CvSWindowL138GramV1.window_L138_of_hB
