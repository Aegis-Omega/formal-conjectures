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

import CvSTauFarL12V1

/-! Segmented version of `CvSSharpStripV1.uniform`.

For `L ≤ log (N+1)` every node `j ≥ N` is clipped to `L`, so its sine is
`sin (2π n) = 0`. Only the `N` prime-power terms below the cut remain, and
`τ` is bounded by the archimedean part plus their absolute weights.
Taking `N + 1 = p_{k+1}` gives one constant per segment
`[log p_k, log p_{k+1})`. The constant grows like `4π e^{L/2}`; no cancellation
between primes is used here (that is what `signed_primes` adds on `[log 4, log 7]`). -/
noncomputable section
open Finset
open AEGIS.CvSRowTailV1 AEGIS.CvSDigammaSeriesV1 AEGIS.CvSArchSourceV1
open AEGIS.RHKreinZetaBridgeV3
open AEGIS.CvSTauFarL12V1 (source_integral_abs_le_inv)
namespace AEGIS.CvSSegmentTauV1

/-- Nodes at or beyond the cut contribute nothing. -/
theorem clipped_zero {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : L ≤ Real.log ((N + 1 : ℕ) : ℝ))
    (n : ℤ) {j : ℕ} (hj : N ≤ j) :
    ppw j * Real.sin (2 * Real.pi * n * node L j / L) = 0 := by
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hle : ((N + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show N + 1 ≤ j + 1 by omega)
  have big : node L j = L :=
    min_eq_right (hN.trans ((Real.log_le_log hpos hle).trans (le_abs_self _)))
  have h2 : 2 * Real.pi * (n : ℝ) = ((2 * n : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [big, mul_div_assoc, div_self hL.ne', mul_one, h2, Real.sin_int_mul_pi, mul_zero]

/-- The prime part of `τ` sees only the first `N` weights. -/
theorem prime_part_le {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : L ≤ Real.log ((N + 1 : ℕ) : ℝ))
    (M : ℕ) (n : ℤ) :
    |∑ j ∈ range M, ppw j * Real.sin (2 * Real.pi * n * node L j / L)| ≤
      ∑ j ∈ range N, |ppw j| := by
  rw [← sum_subset (range_mono (min_le_left M N)) (fun j hjM hjN =>
    clipped_zero hL hN n (by simp only [mem_range] at hjM hjN; omega))]
  calc |∑ j ∈ range (min M N), ppw j * Real.sin (2 * Real.pi * n * node L j / L)|
      ≤ ∑ j ∈ range (min M N), |ppw j| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    _ ≤ ∑ j ∈ range N, |ppw j| :=
        sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right M N))
          (fun _ _ _ => abs_nonneg _)

/-- **Segmented uniform bound.** For every `L ∈ (0, log (N+1)]`, every `M`
and every `n ≠ 0`. With `N + 1 = p_{k+1}` this is `uniform_k` on
`[log p_k, log p_{k+1})`. -/
theorem uniform_k {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : L ≤ Real.log ((N + 1 : ℕ) : ℝ))
    (M : ℕ) {n : ℤ} (hn : n ≠ 0) :
    |tau M L n| ≤ L / |(n : ℝ)| + Real.pi ^ 2 / 2 +
      Real.pi * ∑ j ∈ range N, |ppw j| := by
  rw [tau]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos Real.pi_pos]
  exact add_le_add (source_integral_abs_le_inv hL hn)
    (mul_le_mul_of_nonneg_left (prime_part_le hL hN M n) Real.pi_pos.le)

#print axioms clipped_zero
#print axioms prime_part_le
#print axioms uniform_k

end AEGIS.CvSSegmentTauV1
