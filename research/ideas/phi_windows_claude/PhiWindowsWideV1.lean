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

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Wider prime-power-free windows than the golden ratio q = φ²

Windows sit at `m · log q`, `m = 1, 2, 3`. Autocorrelation of a bump of half-width `r` needs every
prime power `n` to satisfy `|log n − m log q| > 2r`.

For `q = φ²` the supremum of `r` is ≈ 0.01053, and `r = 1/64` already fails (7 enters window 2).
On `[13/5, 21/8]` the best ratio is `119^{1/5}`, with `r_sup ≈ 0.01713`.
Over all `q ≥ 2` the best ratio is `208^{1/6} ≈ 2.43413`: `q³ = √(13·16)` balances between the
prime powers 13 and 16, giving `r_sup = log(16/13)/4 ≈ 0.0519`.

Here: `q = 17/7` (near the optimum) has all three windows free at `r = 1/32`, i.e. `2r = 1/16`.
-/

namespace VortexIdeas.PhiWindowsWideV1

open Real

lemma log_ratio_gt {y : ℝ} (hy : 0 < y) (h : 16 / 15 ≤ y ∨ y ≤ 15 / 16) : 1 / 16 < |log y| := by
  have h15 : log (15 / 16 : ℝ) < -(1 / 16) := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 15 / 16) (by norm_num)
    linarith
  rcases h with h | h
  · have h1 : log (16 / 15 : ℝ) ≤ log y := Real.log_le_log (by norm_num) h
    have h2 : log (16 / 15 : ℝ) = -log (15 / 16) := by
      rw [show (16 / 15 : ℝ) = (15 / 16)⁻¹ by norm_num, Real.log_inv]
    rw [abs_of_pos (by linarith)]; linarith
  · have h1 : log y ≤ log (15 / 16 : ℝ) := Real.log_le_log hy h
    rw [abs_of_neg (by linarith)]; linarith

/-- Integer separation: away from the listed non-prime-powers, `n` is far from `(17/7)^m`. -/
lemma sep (m : ℕ) (hm : m ∈ ({1, 2, 3} : Finset ℕ)) (n : ℕ) :
    16 * 17 ^ m ≤ 15 * n * 7 ^ m ∨ 16 * n * 7 ^ m ≤ 15 * 17 ^ m ∨ n ∈ ({6, 14, 15} : Finset ℕ) := by
  by_cases hn : n < 20
  · revert n; revert m; decide
  · left
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> omega

theorem windows_free (n : ℕ) (hn : IsPrimePow n) (m : ℕ) (hm : m ∈ ({1, 2, 3} : Finset ℕ)) :
    1 / 16 < |log n - m * log (17 / 7 : ℝ)| := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.pos
  have hb : (0 : ℝ) < (17 / 7 : ℝ) ^ m := by positivity
  have hlog : log (n : ℝ) - m * log (17 / 7 : ℝ) = log ((n : ℝ) / (17 / 7) ^ m) := by
    rw [Real.log_div hn0.ne' hb.ne', Real.log_pow]
  rw [hlog]
  refine log_ratio_gt (div_pos hn0 hb) ?_
  rcases sep m hm n with h | h | h
  · left
    rw [le_div_iff₀ hb]
    have : ((16 * 17 ^ m : ℕ) : ℝ) ≤ ((15 * n * 7 ^ m : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    rw [div_pow]; field_simp; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 7) m]
  · right
    rw [div_le_iff₀ hb]
    have : ((16 * n * 7 ^ m : ℕ) : ℝ) ≤ ((15 * 17 ^ m : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    rw [div_pow]; field_simp; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 7) m]
  · exfalso
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact (by decide : ¬ IsPrimePow 6) hn
    · exact (by decide : ¬ IsPrimePow 14) hn
    · obtain ⟨p, -, hu⟩ := isPrimePow_iff_unique_prime_dvd.1 hn
      have h3 := hu 3 ⟨Nat.prime_three, by norm_num⟩
      have h5 := hu 5 ⟨Nat.prime_five, by norm_num⟩
      omega

end VortexIdeas.PhiWindowsWideV1

#print axioms VortexIdeas.PhiWindowsWideV1.windows_free
