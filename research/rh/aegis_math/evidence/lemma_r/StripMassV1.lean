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

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Lemma R, step R1: mass of a test near the edge of its window

For `g : ℝ → ℂ` vanishing on `(M, ∞)`, the `L²` mass of `g` in the strip `(M - δ, M]` is at most
the translation defect `∫ ‖g (v + h) - g v‖²` for every `h ≥ δ`. Averaging over `h ∈ [δ, 1]`
with weight `dh / h` bounds the strip mass by the log-energy divided by `log (1/δ)`.
Mirror statements hold at the left edge. Pure real analysis; Mathlib only.
-/

open MeasureTheory Set

namespace AEGIS.StripMassV1

/-- Right edge: strip mass ≤ translation defect at any `h ≥ δ`. -/
theorem strip_le_defect {g : ℝ → ℂ} {M δ h : ℝ} (hg : ∀ x, M < x → g x = 0) (hδh : δ ≤ h)
    (hint : Integrable (fun v => ‖g (v + h) - g v‖ ^ 2)) :
    ∫ v in Ioc (M - δ) M, ‖g v‖ ^ 2 ≤ ∫ v, ‖g (v + h) - g v‖ ^ 2 := by
  have h1 : EqOn (fun v => ‖g v‖ ^ 2) (fun v => ‖g (v + h) - g v‖ ^ 2) (Ioc (M - δ) M) := by
    intro v hv
    have hv' : M < v + h := by linarith [hv.1]
    simp only [hg _ hv', zero_sub, norm_neg]
  rw [setIntegral_congr_fun measurableSet_Ioc h1]
  exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => by positivity)

/-- Left edge: strip mass ≤ translation defect (shift `-h`) at any `h ≥ δ`. -/
theorem strip_le_defect_left {g : ℝ → ℂ} {M δ h : ℝ} (hg : ∀ x, x < -M → g x = 0)
    (hδh : δ ≤ h) (hint : Integrable (fun v => ‖g (v - h) - g v‖ ^ 2)) :
    ∫ v in Ico (-M) (-M + δ), ‖g v‖ ^ 2 ≤ ∫ v, ‖g (v - h) - g v‖ ^ 2 := by
  have h1 : EqOn (fun v => ‖g v‖ ^ 2) (fun v => ‖g (v - h) - g v‖ ^ 2) (Ico (-M) (-M + δ)) := by
    intro v hv
    have hv' : v - h < -M := by linarith [hv.2]
    simp only [hg _ hv', zero_sub, norm_neg]
  rw [setIntegral_congr_fun measurableSet_Ico h1]
  exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => by positivity)

/-- Log-averaged form: if the strip mass `m` is below `φ h` for every `h ∈ [δ, 1]` and
`∫_δ^1 φ h / h ≤ B`, then `m · log δ⁻¹ ≤ B`. -/
theorem mass_mul_log_le {m B δ : ℝ} {φ : ℝ → ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : ∀ h ∈ Icc δ 1, m ≤ φ h)
    (hφ : IntervalIntegrable (fun h => φ h / h) MeasureTheory.volume δ 1)
    (hB : ∫ h in δ..1, φ h / h ≤ B) :
    m * Real.log δ⁻¹ ≤ B := by
  have hlog : ∫ h in δ..1, m / h = m * Real.log δ⁻¹ := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hδ one_pos, one_div]
  have hcont : IntervalIntegrable (fun h => m / h) MeasureTheory.volume δ 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro x hx
    rw [uIcc_of_le hδ1] at hx
    exact (lt_of_lt_of_le hδ hx.1).ne'
  rw [← hlog]
  refine le_trans (intervalIntegral.integral_mono_on hδ1 hcont hφ ?_) hB
  intro h hh
  exact div_le_div_of_nonneg_right (hm h hh) (lt_of_lt_of_le hδ hh.1).le

end AEGIS.StripMassV1

#print axioms AEGIS.StripMassV1.strip_le_defect
#print axioms AEGIS.StripMassV1.strip_le_defect_left
#print axioms AEGIS.StripMassV1.mass_mul_log_le
