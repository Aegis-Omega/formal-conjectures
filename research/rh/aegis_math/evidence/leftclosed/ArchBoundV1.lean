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

open MeasureTheory Set Complex

namespace AEGIS.LeftClosedV1

/-- Numerator identity behind the Lipschitz bound. -/
lemma num_eq (d : ℝ → ℂ) (x : ℝ) (hx : x ≠ 0) :
    d x + (1 / (x : ℂ)) * d x⁻¹ - (2 / (x : ℂ)) * d 1 =
      (d x - d 1) + (1 / (x : ℂ)) * (d x⁻¹ - d 1) + d 1 * (1 - 1 / (x : ℂ)) := by
  have : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  field_simp
  ring

lemma num_bound (d : ℝ → ℂ) {K S : ℝ} (hK : ∀ x y, ‖d x - d y‖ ≤ K * |x - y|)
    (hS : ∀ x, ‖d x‖ ≤ S) {x : ℝ} (hx : 1 < x) :
    ‖d x + (1 / (x : ℂ)) * d x⁻¹ - (2 / (x : ℂ)) * d 1‖ ≤ (2 * K + S) * (x - 1) := by
  have hx0 : 0 < x := by linarith
  rw [num_eq d x hx0.ne']
  have h1 := hK x 1
  have h2 := hK x⁻¹ 1
  have hinv : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx.le
  have hinv0 : 0 < x⁻¹ := inv_pos.mpr hx0
  have hab1 : |x - 1| = x - 1 := abs_of_pos (by linarith)
  have hab2 : |x⁻¹ - 1| = 1 - x⁻¹ := by rw [abs_of_nonpos (by linarith)]; ring
  have hc1 : ‖(1 / (x : ℂ))‖ = x⁻¹ := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, one_div]
  have hc2 : ‖(1 - 1 / (x : ℂ))‖ = 1 - x⁻¹ := by
    have : (1 - 1 / (x : ℂ)) = ((1 - x⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hK0 : 0 ≤ K := by
    have := hK 1 0; have h0 : (0:ℝ) ≤ ‖d 1 - d 0‖ := norm_nonneg _
    simp at this; nlinarith [norm_nonneg (d 1 - d 0)]
  have hS0 : 0 ≤ S := le_trans (norm_nonneg _) (hS 0)
  have hinvle : 1 - x⁻¹ ≤ x - 1 := by
    rw [sub_le_sub_iff]; nlinarith [mul_inv_cancel₀ hx0.ne', inv_pos.mpr hx0]
  calc ‖(d x - d 1) + (1 / (x : ℂ)) * (d x⁻¹ - d 1) + d 1 * (1 - 1 / (x : ℂ))‖
      ≤ ‖d x - d 1‖ + ‖(1 / (x : ℂ))‖ * ‖d x⁻¹ - d 1‖ + ‖d 1‖ * ‖(1 - 1 / (x : ℂ))‖ := by
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _)))
          (norm_mul_le _ _)
    _ ≤ K * (x - 1) + 1 * (K * (1 - x⁻¹)) + S * (1 - x⁻¹) := by
        rw [hc1, hc2]
        refine add_le_add (add_le_add (hab1 ▸ h1) ?_) ?_
        · exact mul_le_mul hinv (hab2 ▸ h2) (norm_nonneg _) zero_le_one
        · exact mul_le_mul_of_nonneg_right (hS 1) (by linarith)
    _ ≤ (2 * K + S) * (x - 1) := by nlinarith

lemma den_eq {x : ℝ} (hx : 1 < x) :
    ((x : ℂ) - ((x⁻¹ : ℝ) : ℂ)) = (((x - 1) * (x + 1) / x : ℝ) : ℂ) := by
  have hx0 : x ≠ 0 := by linarith
  push_cast; field_simp; ring

/-- Pointwise bound of the archimedean integrand near `1`. -/
lemma integrand_bound_near (d : ℝ → ℂ) {K S : ℝ} (hK : ∀ x y, ‖d x - d y‖ ≤ K * |x - y|)
    (hS : ∀ x, ‖d x‖ ≤ S) {x : ℝ} (hx : 1 < x) :
    ‖WeilArchimedeanIntegrandV1 d x‖ ≤ 2 * K + S := by
  unfold WeilArchimedeanIntegrandV1
  rw [den_eq hx, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hx0 : 0 < x := by linarith
  have hpos : 0 < (x - 1) * (x + 1) / x := by positivity
  rw [abs_of_pos hpos, div_le_iff₀ hpos]
  have hK0 : 0 ≤ 2 * K + S := by
    have h1 := num_bound d hK hS hx
    have : 0 ≤ (2 * K + S) * (x - 1) := le_trans (norm_nonneg _) h1
    exact nonneg_of_mul_nonneg_left this (by linarith)
  calc _ ≤ (2 * K + S) * (x - 1) := num_bound d hK hS hx
    _ ≤ (2 * K + S) * ((x - 1) * (x + 1) / x) := by
        apply mul_le_mul_of_nonneg_left _ hK0
        rw [le_div_iff₀ hx0]; nlinarith

/-- Pointwise bound of the archimedean integrand beyond the support. -/
lemma integrand_bound_far (d : ℝ → ℂ) {S b : ℝ} (hS : ∀ x, ‖d x‖ ≤ S)
    (hb : ∀ x, b < x → d x = 0) {x : ℝ} (hx : 1 < x) (hxb : b < x) :
    ‖WeilArchimedeanIntegrandV1 d x‖ ≤ 3 * S / ((x - 1) * (x + 1)) := by
  unfold WeilArchimedeanIntegrandV1
  rw [den_eq hx, hb x hxb, zero_add, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hx0 : 0 < x := by linarith
  have hpos : 0 < (x - 1) * (x + 1) := by nlinarith
  rw [abs_of_pos (by positivity), div_div_eq_mul_div]
  have hc : ‖(1 / (x : ℂ))‖ = x⁻¹ := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, one_div]
  have hc2 : ‖(2 / (x : ℂ))‖ = 2 * x⁻¹ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; simp [div_eq_mul_inv]
  have hN : ‖(1 / (x : ℂ)) * d x⁻¹ - (2 / (x : ℂ)) * d 1‖ ≤ 3 * S * x⁻¹ := by
    calc _ ≤ ‖(1 / (x : ℂ))‖ * ‖d x⁻¹‖ + ‖(2 / (x : ℂ))‖ * ‖d 1‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ x⁻¹ * S + 2 * x⁻¹ * S := by
          rw [hc, hc2]
          exact add_le_add (mul_le_mul_of_nonneg_left (hS _) (by positivity))
            (mul_le_mul_of_nonneg_left (hS _) (by positivity))
      _ = 3 * S * x⁻¹ := by ring
  apply div_le_div_of_nonneg_right _ hpos.le
  calc _ ≤ 3 * S * x⁻¹ * x := mul_le_mul_of_nonneg_right hN hx0.le
    _ = 3 * S := by field_simp

end AEGIS.LeftClosedV1

#print axioms AEGIS.LeftClosedV1.integrand_bound_near
#print axioms AEGIS.LeftClosedV1.integrand_bound_far
