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

import WeilCriterionCompactSmoothV1

/-!
Bounds for multiplicative autocorrelations of a family of tests with a common
support interval `[α, β]`, a common sup bound and a common Lipschitz constant.
-/

open MeasureTheory Set Complex Filter Topology

namespace AEGIS.AutocorrelationBoundsV1

variable {α β S K : ℝ}

/-- The autocorrelation integral of a plain function. -/
noncomputable def AC (h : ℝ → ℂ) (x : ℝ) : ℂ := ∫ y in Ioi (0 : ℝ), h (x * y) * star (h y)

lemma ac_eq_Icc {h : ℝ → ℂ} (hα : 0 < α) (hz : ∀ x, x < α ∨ β < x → h x = 0) (x : ℝ) :
    AC h x = ∫ y in Icc α β, h (x * y) * star (h y) := by
  unfold AC
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun y (hy : y ∈ Icc α β) => (lt_of_lt_of_le hα hy.1 : (0:ℝ) < y)) fun y hy => ?_
  have : y < α ∨ β < y := by
    rcases hy with ⟨_, hy⟩; simp only [mem_Icc, not_and_or, not_le] at hy; exact hy
  simp [hz y this]

lemma ac_hi {h : ℝ → ℂ} (hα : 0 < α) (hz : ∀ x, x < α ∨ β < x → h x = 0) {x : ℝ}
    (hx : β / α < x) : AC h x = 0 := by
  rw [ac_eq_Icc hα hz]
  refine (setIntegral_congr_fun measurableSet_Icc fun y hy => ?_).trans (integral_zero _ _)
  have hy0 : 0 < y := lt_of_lt_of_le hα hy.1
  have : β < x * y := by
    have h1 : β / α * α ≤ β / α * y := mul_le_mul_of_nonneg_left hy.1 (by
      have : 0 ≤ β := le_trans hα.le (hy.1.trans hy.2); positivity)
    have h2 : β / α * y < x * y := mul_lt_mul_of_pos_right hx hy0
    rw [div_mul_cancel₀ _ hα.ne'] at h1; linarith
  simp [hz _ (Or.inr this)]

lemma ac_lo {h : ℝ → ℂ} (hα : 0 < α) (hz : ∀ x, x < α ∨ β < x → h x = 0) {x : ℝ}
    (hx0 : 0 < x) (hx : x < α / β) : AC h x = 0 := by
  rw [ac_eq_Icc hα hz]
  refine (setIntegral_congr_fun measurableSet_Icc fun y hy => ?_).trans (integral_zero _ _)
  have hβ : 0 < β := lt_of_lt_of_le hα (hy.1.trans hy.2)
  have : x * y < α := by
    calc x * y ≤ x * β := mul_le_mul_of_nonneg_left hy.2 hx0.le
      _ < α / β * β := mul_lt_mul_of_pos_right hx hβ
      _ = α := div_mul_cancel₀ _ hβ.ne'
  simp [hz _ (Or.inl this)]

lemma ac_norm_le {h : ℝ → ℂ} (hα : 0 < α) (hαβ : α ≤ β)
    (hz : ∀ x, x < α ∨ β < x → h x = 0) (hS : ∀ x, ‖h x‖ ≤ S) (x : ℝ) :
    ‖AC h x‖ ≤ S ^ 2 * (β - α) := by
  rw [ac_eq_Icc hα hz]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc α β) (C := S ^ 2)
    (f := fun y => h (x * y) * star (h y)) measure_Icc_lt_top (fun y _ => by
      rw [norm_mul, norm_star, sq]
      exact mul_le_mul (hS _) (hS _) (norm_nonneg _) (le_trans (norm_nonneg _) (hS 0)))
  rwa [Real.volume_real_Icc_of_le hαβ] at this

lemma ac_lipschitz {h : ℝ → ℂ} (hα : 0 < α) (hαβ : α ≤ β) (hc : Continuous h)
    (hz : ∀ x, x < α ∨ β < x → h x = 0) (hS : ∀ x, ‖h x‖ ≤ S)
    (hK : ∀ x y, ‖h x - h y‖ ≤ K * |x - y|) (x x' : ℝ) :
    ‖AC h x - AC h x'‖ ≤ K * S * β * (β - α) * |x - x'| := by
  rw [ac_eq_Icc hα hz, ac_eq_Icc hα hz]
  have hi : ∀ t : ℝ, IntegrableOn (fun y => h (t * y) * star (h y)) (Icc α β) := fun t =>
    ((hc.comp (continuous_const.mul continuous_id)).mul (continuous_star.comp hc)).continuousOn
      |>.integrableOn_Icc
  rw [← integral_sub (hi x) (hi x')]
  have hS0 : 0 ≤ S := le_trans (norm_nonneg _) (hS 0)
  have hK0 : 0 ≤ K := by
    have := hK 1 0; have h0 := norm_nonneg (h 1 - h 0); simp at this; nlinarith
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc α β) (C := K * S * β * |x - x'|)
    (f := fun y => h (x * y) * star (h y) - h (x' * y) * star (h y)) measure_Icc_lt_top (fun y hy => by
      have hy0 : 0 ≤ y := le_trans hα.le hy.1
      rw [← sub_mul, norm_mul, norm_star]
      calc ‖h (x * y) - h (x' * y)‖ * ‖h y‖ ≤ (K * |x * y - x' * y|) * S :=
            mul_le_mul (hK _ _) (hS _) (norm_nonneg _) (by positivity)
        _ = K * S * y * |x - x'| := by
            rw [← sub_mul, abs_mul, abs_of_nonneg hy0]; ring
        _ ≤ K * S * β * |x - x'| := by
            gcongr; exact hy.2)
  rw [Real.volume_real_Icc_of_le hαβ] at this
  calc _ ≤ K * S * β * |x - x'| * (β - α) := this
    _ = _ := by ring

lemma ac_tendsto {h : ℕ → ℝ → ℂ} {H : ℝ → ℂ} (hα : 0 < α)
    (hc : ∀ n, Continuous (h n)) (hz : ∀ n x, x < α ∨ β < x → h n x = 0)
    (hS : ∀ n x, ‖h n x‖ ≤ S) (hpt : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 (H x))) (x : ℝ) :
    Tendsto (fun n => AC (h n) x) atTop (𝓝 (AC H x)) := by
  have hHz : ∀ x, x < α ∨ β < x → H x = 0 := fun y hy =>
    tendsto_nhds_unique (hpt y) (by simp [hz _ y hy])
  simp only [ac_eq_Icc hα (hz _), ac_eq_Icc hα hHz]
  refine tendsto_integral_of_dominated_convergence (fun _ => S ^ 2) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ((hpt _).mul ((hpt y).star)))
  · exact (((hc n).comp (continuous_const.mul continuous_id)).mul
      (continuous_star.comp (hc n))).aestronglyMeasurable
  · rw [norm_mul, norm_star, sq]
    exact mul_le_mul (hS _ _) (hS _ _) (norm_nonneg _) (le_trans (norm_nonneg _) (hS 0 0))

lemma ac_continuous {h : ℝ → ℂ} (hα : 0 < α) (hαβ : α ≤ β) (hc : Continuous h)
    (hz : ∀ x, x < α ∨ β < x → h x = 0) (hS : ∀ x, ‖h x‖ ≤ S)
    (hK : ∀ x y, ‖h x - h y‖ ≤ K * |x - y|) : Continuous (AC h) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ac_lipschitz hα hαβ hc hz hS hK y x) ?_
  have : Tendsto (fun y : ℝ => |y - x|) (𝓝 x) (𝓝 0) := by
    have := ((continuous_id.sub (continuous_const (y := x))).abs.tendsto x)
    simpa using this
  simpa using this.const_mul (K * S * β * (β - α))

end AEGIS.AutocorrelationBoundsV1

#print axioms AEGIS.AutocorrelationBoundsV1.ac_lipschitz
#print axioms AEGIS.AutocorrelationBoundsV1.ac_tendsto
#print axioms AEGIS.AutocorrelationBoundsV1.ac_continuous
