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
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Lemma R, step R2: autocorrelation values under dilation, by averaging the dilation

In log coordinates a test is `G : ℝ → ℂ`, continuous with compact support. Its autocorrelation is
`ac G u = ∫ G (v + u) * conj (G v)` and its translation defect is `defect G a = ∫ ‖G (v + a) - G v‖²`.

* `ac_sub_le`: `‖ac G (u + a) - ac G u‖ ≤ t/2 · defect G a + 1/(2t) · ‖G‖₂²` for every `t > 0`.
* `integral_defect_comp_le`: `∫_{ε}^{√ε} defect (u r) / r dr ≤ ∫_0^1 defect a / a da` for `0 < u`,
  `u √ε ≤ 1`.
* `exists_le_of_log_average`: a function whose `dr/r`-integral over `[ε, η]` is at most `K` takes a
  value `≤ B` there whenever `B · log (η/ε) > K`.

A dilation `u ↦ u / s` with `1/s = 1 + r` moves each prime point `u` by `u r`; these lemmas pick one
`r` that is good for all prime points at once, with no Lipschitz constant of `G`.
-/

open MeasureTheory Set intervalIntegral

namespace AEGIS.AveragedTranslationV1

/-- Autocorrelation in log coordinates. -/
noncomputable def ac (G : ℝ → ℂ) (u : ℝ) : ℂ := ∫ v, G (v + u) * star (G v)

/-- Translation defect `∫ ‖G (v + a) - G v‖²`. -/
noncomputable def defect (G : ℝ → ℂ) (a : ℝ) : ℝ := ∫ v, ‖G (v + a) - G v‖ ^ 2

lemma defect_nonneg (G : ℝ → ℂ) (a : ℝ) : 0 ≤ defect G a :=
  integral_nonneg fun _ => by positivity

lemma translate_cs {G : ℝ → ℂ} (hG : Continuous G) (hc : HasCompactSupport G) (c : ℝ) :
    Continuous (fun v => G (v + c)) ∧ HasCompactSupport (fun v => G (v + c)) := by
  refine ⟨hG.comp (continuous_add_const c), ?_⟩
  have := hc.comp_homeomorph (Homeomorph.addRight c)
  simpa [Function.comp_def] using this

lemma integrable_prod {G : ℝ → ℂ} (hG : Continuous G) (hc : HasCompactSupport G) (c : ℝ) :
    Integrable (fun v => G (v + c) * star (G v)) := by
  obtain ⟨h1, h2⟩ := translate_cs hG hc c
  have hcs : HasCompactSupport ((fun v => G (v + c)) * fun v => star (G v)) := h2.mul_right
  exact (h1.mul (continuous_star.comp hG)).integrable_of_hasCompactSupport hcs

lemma integrable_defect_integrand {G : ℝ → ℂ} (hG : Continuous G) (hc : HasCompactSupport G)
    (c : ℝ) : Integrable (fun v => ‖G (v + c) - G v‖ ^ 2) := by
  obtain ⟨h1, h2⟩ := translate_cs hG hc c
  have hcs : HasCompactSupport (fun v => G (v + c) - G v) := h2.sub hc
  have hcs2 : HasCompactSupport (fun v => ‖G (v + c) - G v‖ ^ 2) := by
    have := hcs.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
    simpa [Function.comp_def] using this
  exact ((h1.sub hG).norm.pow 2).integrable_of_hasCompactSupport hcs2

lemma integrable_sq {G : ℝ → ℂ} (hG : Continuous G) (hc : HasCompactSupport G) :
    Integrable (fun v => ‖G v‖ ^ 2) := by
  have hcs2 : HasCompactSupport (fun v => ‖G v‖ ^ 2) := by
    have := hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
    simpa [Function.comp_def] using this
  exact (hG.norm.pow 2).integrable_of_hasCompactSupport hcs2

/-- `2xy ≤ t x² + y²/t`. -/
lemma mul_le_half {x y t : ℝ} (ht : 0 < t) : x * y ≤ t / 2 * x ^ 2 + 1 / (2 * t) * y ^ 2 := by
  have h : 0 ≤ (t * x - y) ^ 2 / t := by positivity
  have e : (t * x - y) ^ 2 / t = t * x ^ 2 - 2 * (x * y) + y ^ 2 / t := by
    field_simp
    ring
  rw [e] at h
  have e2 : 1 / (2 * t) * y ^ 2 = (y ^ 2 / t) / 2 := by field_simp
  rw [e2]
  linarith

/-- R2a: one autocorrelation increment is bounded by the translation defect. -/
theorem ac_sub_le {G : ℝ → ℂ} (hG : Continuous G) (hc : HasCompactSupport G) (u a : ℝ)
    {t : ℝ} (ht : 0 < t) :
    ‖ac G (u + a) - ac G u‖ ≤ t / 2 * defect G a + 1 / (2 * t) * ∫ v, ‖G v‖ ^ 2 := by
  have hsub : ac G (u + a) - ac G u = ∫ v, (G (v + (u + a)) - G (v + u)) * star (G v) := by
    unfold ac
    rw [← integral_sub (integrable_prod hG hc _) (integrable_prod hG hc _)]
    congr 1
    funext v
    ring
  have htr : ∫ v, ‖G (v + (u + a)) - G (v + u)‖ ^ 2 = defect G a := by
    unfold defect
    have := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun w => ‖G (w + a) - G w‖ ^ 2) u
    simpa [add_assoc, add_comm a u] using this
  rw [hsub]
  have hbound : Integrable (fun v => t / 2 * ‖G (v + (u + a)) - G (v + u)‖ ^ 2
      + 1 / (2 * t) * ‖G v‖ ^ 2) := by
    have h1 : Integrable (fun v => ‖G (v + (u + a)) - G (v + u)‖ ^ 2) := by
      have := (integrable_defect_integrand hG hc a).comp_add_right u
      simpa [add_assoc, add_comm a u] using this
    exact (h1.const_mul _).add ((integrable_sq hG hc).const_mul _)
  calc ‖∫ v, (G (v + (u + a)) - G (v + u)) * star (G v)‖
      ≤ ∫ v, ‖(G (v + (u + a)) - G (v + u)) * star (G v)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v, (t / 2 * ‖G (v + (u + a)) - G (v + u)‖ ^ 2 + 1 / (2 * t) * ‖G v‖ ^ 2) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          hbound (Filter.Eventually.of_forall fun v => ?_)
        simp only [norm_mul, norm_star]
        exact mul_le_half ht
    _ = t / 2 * defect G a + 1 / (2 * t) * ∫ v, ‖G v‖ ^ 2 := by
        have h1 : Integrable (fun v => ‖G (v + (u + a)) - G (v + u)‖ ^ 2) := by
          have := (integrable_defect_integrand hG hc a).comp_add_right u
          simpa [add_assoc, add_comm a u] using this
        rw [integral_add (h1.const_mul _) ((integrable_sq hG hc).const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, htr]

/-- R2b: change of variables `a = u r` and enlargement to `(0, 1]`. -/
theorem integral_defect_comp_le {φ : ℝ → ℝ} (hφ : ∀ a, 0 ≤ φ a) {u ε η : ℝ} (hu : 0 < u)
    (hε : 0 < ε) (hεη : ε ≤ η) (hη1 : u * η ≤ 1)
    (hint : IntervalIntegrable (fun a => φ a / a) volume 0 1) :
    ∫ r in ε..η, φ (u * r) / r ≤ ∫ a in (0:ℝ)..1, φ a / a := by
  have heq : EqOn (fun r => φ (u * r) / r) (fun r => u * (φ (u * r) / (u * r))) (uIcc ε η) := by
    intro r hr
    rw [uIcc_of_le hεη] at hr
    have hr0 : 0 < r := lt_of_lt_of_le hε hr.1
    field_simp
  rw [integral_congr heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun a => φ a / a) hu.ne', smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
  refine intervalIntegral.integral_mono_interval (mul_pos hu hε).le
    (mul_le_mul_of_nonneg_left hεη hu.le) hη1 ?_ hint
  refine (ae_restrict_iff' (measurableSet_Ioc (a := (0:ℝ)) (b := 1))).mpr
    (Filter.Eventually.of_forall fun a ha => ?_)
  exact div_nonneg (hφ a) ha.1.le

/-- R2c: averaging with weight `dr/r`. -/
theorem exists_le_of_log_average {D : ℝ → ℝ} {ε η K B : ℝ} (hε : 0 < ε) (hεη : ε ≤ η)
    (hint : IntervalIntegrable (fun r => D r / r) volume ε η)
    (hK : ∫ r in ε..η, D r / r ≤ K) (hB : K < B * Real.log (η / ε)) :
    ∃ r ∈ Icc ε η, D r ≤ B := by
  by_contra hno
  push Not at hno
  have hcont : IntervalIntegrable (fun r => B / r) volume ε η := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro x hx
    rw [uIcc_of_le hεη] at hx
    exact (lt_of_lt_of_le hε hx.1).ne'
  have hlow : ∫ r in ε..η, B / r ≤ ∫ r in ε..η, D r / r := by
    refine intervalIntegral.integral_mono_on hεη hcont hint fun r hr => ?_
    exact div_le_div_of_nonneg_right (hno r hr).le (lt_of_lt_of_le hε hr.1).le
  have hval : ∫ r in ε..η, B / r = B * Real.log (η / ε) := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε (lt_of_lt_of_le hε hεη),
      div_eq_mul_inv]
  linarith

end AEGIS.AveragedTranslationV1

#print axioms AEGIS.AveragedTranslationV1.ac_sub_le
#print axioms AEGIS.AveragedTranslationV1.integral_defect_comp_le
#print axioms AEGIS.AveragedTranslationV1.exists_le_of_log_average
