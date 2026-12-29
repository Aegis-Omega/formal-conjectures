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
import CvSOuterRowSumL138V1

/-!
# Perturbation of the outer rows `360 < |m| ≤ 1500` under a change of `τ`

For two sequences `t, t'` with `|t k − t' k| ≤ δ` on `|k| ≤ 1500` and any coefficients `a` on the low
frequencies `|n| ≤ 360`, the difference of the outer rows `∑ₙ aₙ (tₙ − tₘ)/(n − m)` satisfies

  `∑ₘ ‖∑ₙ aₙ ((tₙ − tₘ) − (t'ₙ − t'ₘ))/(n − m)‖² ≤ 4δ² · (2 · 8430801890370 / 2^40) · ∑ₙ ‖aₙ‖²`

(`outer_perturb_le`, Cauchy–Schwarz per row plus `CvSOuterRowSumL138V1.outer_sum_le`). This is the shape of a
`capOut`-type error term; it is independent of the Gram scale and rounding. Not RH.
-/

open Finset

namespace AEGIS.CvSOuterRowPerturbL138V1

open AEGIS.CvSOuterRowSumL138V1

/-- The outer rows. -/
local notation "outer" => outerRows
/-- The low frequencies. -/
local notation "low" => Icc (-360 : ℤ) 360

theorem term_le {δ : ℝ} (t t' : ℤ → ℝ) (ht : ∀ k : ℤ, |k| ≤ 1500 → |t k - t' k| ≤ δ)
    {n m : ℤ} (hn : n ∈ low) (hm : m ∈ outer) :
    (((t n - t m) - (t' n - t' m)) / ((n : ℝ) - m)) ^ 2 ≤ 4 * δ ^ 2 * (1 / ((m : ℝ) - n) ^ 2) := by
  simp only [mem_Icc] at hn
  rw [mem_outerRows] at hm
  have hnm : (n : ℝ) - m ≠ 0 := by
    have : n ≠ m := by omega
    exact sub_ne_zero.mpr (by exact_mod_cast this)
  have h1 := ht n (by rw [abs_le]; omega)
  have h2 := ht m (by rw [abs_le]; omega)
  have hd : |(t n - t m) - (t' n - t' m)| ≤ 2 * δ := by
    have e : (t n - t m) - (t' n - t' m) = (t n - t' n) - (t m - t' m) := by ring
    rw [e]; calc _ ≤ |t n - t' n| + |t m - t' m| := abs_sub _ _
      _ ≤ _ := by linarith
  have hsq : ((t n - t m) - (t' n - t' m)) ^ 2 ≤ (2 * δ) ^ 2 := by
    have := sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2; linarith
  rw [div_pow, show ((m : ℝ) - n) ^ 2 = ((n : ℝ) - m) ^ 2 by ring, mul_one_div]
  have hp : 0 < ((n : ℝ) - m) ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right hp]; nlinarith

set_option maxRecDepth 100000 in
/-- **Perturbation of the outer rows.** -/
theorem outer_perturb_le {δ : ℝ} (t t' : ℤ → ℝ) (ht : ∀ k : ℤ, |k| ≤ 1500 → |t k - t' k| ≤ δ)
    (a : ℤ → ℂ) :
    ∑ m ∈ outer, ‖∑ n ∈ low, a n * ((((t n - t m) - (t' n - t' m)) / ((n : ℝ) - m) : ℝ) : ℂ)‖ ^ 2 ≤
      4 * δ ^ 2 * (2 * 8430801890370 / 2 ^ 40) * ∑ n ∈ low, ‖a n‖ ^ 2 := by
  set w : ℤ → ℤ → ℝ := fun m n => ((t n - t m) - (t' n - t' m)) / ((n : ℝ) - m) with hw
  -- Cauchy–Schwarz in each row
  have row : ∀ m ∈ outer, ‖∑ n ∈ low, a n * ((w m n : ℝ) : ℂ)‖ ^ 2 ≤
      (∑ n ∈ low, (w m n) ^ 2) * ∑ n ∈ low, ‖a n‖ ^ 2 := by
    intro m _
    have h1 : ‖∑ n ∈ low, a n * ((w m n : ℝ) : ℂ)‖ ≤ ∑ n ∈ low, ‖a n‖ * |w m n| := by
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun n _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := sum_mul_sq_le_sq_mul_sq low (fun n => ‖a n‖) (fun n => |w m n|)
    have h0 : 0 ≤ ‖∑ n ∈ low, a n * ((w m n : ℝ) : ℂ)‖ := norm_nonneg _
    have h3 := pow_le_pow_left₀ h0 h1 2
    simp only [sq_abs] at h2
    linarith [mul_comm (∑ n ∈ low, w m n ^ 2) (∑ n ∈ low, ‖a n‖ ^ 2)]
  have hA : 0 ≤ ∑ n ∈ low, ‖a n‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  calc ∑ m ∈ outer, ‖∑ n ∈ low, a n * ((w m n : ℝ) : ℂ)‖ ^ 2
      ≤ ∑ m ∈ outer, (∑ n ∈ low, (w m n) ^ 2) * ∑ n ∈ low, ‖a n‖ ^ 2 := sum_le_sum row
    _ = (∑ m ∈ outer, ∑ n ∈ low, (w m n) ^ 2) * ∑ n ∈ low, ‖a n‖ ^ 2 := by rw [sum_mul]
    _ ≤ (4 * δ ^ 2 * ∑ n ∈ low, ∑ m ∈ outer, 1 / ((m : ℝ) - n) ^ 2) * ∑ n ∈ low, ‖a n‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hA
        rw [sum_comm, mul_sum]
        exact sum_le_sum fun n hn => by
          rw [mul_sum]; exact sum_le_sum fun m hm => term_le t t' ht hn hm
    _ ≤ 4 * δ ^ 2 * (2 * 8430801890370 / 2 ^ 40) * ∑ n ∈ low, ‖a n‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hA
        exact mul_le_mul_of_nonneg_left outer_sum_le' (by positivity)

end AEGIS.CvSOuterRowPerturbL138V1

#print axioms AEGIS.CvSOuterRowPerturbL138V1.term_le
#print axioms AEGIS.CvSOuterRowPerturbL138V1.outer_perturb_le
