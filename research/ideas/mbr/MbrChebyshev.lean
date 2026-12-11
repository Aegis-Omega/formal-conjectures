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

import Mathlib
import VortexMobiusResonanceV1

/-!
# MBR §8.13: the full-range μ·log square-wave sum is exactly an alternating Chebyshev sum

For `n ≤ N`, with `r d n = (-1)^(n/d)` and `ψ m = Σ_{k ≤ m} Λ k`:

  `Σ_{d ≤ N} μ(d) log d · r d n = C_N + 2 ψ(n) − 4 ψ(⌊n/2⌋)`,   `C_N = Σ_{d ≤ N} μ(d) log d`.

So the MBR energy of the coefficients `μ·log` on the full range equals
`Σ_n (C_N + 2Δ(n) − 4Δ(n/2) + O(1))²` with `Δ = ψ − id`: it is the mean square of the
prime-number-theorem error, i.e. exactly the RH-strength quantity. This is an identity,
not a bound; it does not prove anything about the size of `ψ − x`.
-/

namespace VortexIdeas.MbrChebyshev
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open VortexIdeas.MobiusResonanceV1 (r)

/-- `Σ_{d ≤ N} f(d) ⌊n/d⌋ = Σ_{m ≤ n} Σ_{d ∣ m} f(d)` for `n ≤ N`. -/
theorem floor_sum (f : ℕ → ℝ) {n N : ℕ} (hn : n ≤ N) :
    ∑ d ∈ Ioc 0 N, f d * ((n / d : ℕ) : ℝ) = ∑ m ∈ Ioc 0 n, ∑ d ∈ m.divisors, f d := by
  have h1 : ∀ d ∈ Ioc 0 N, f d * ((n / d : ℕ) : ℝ) =
      ∑ m ∈ Ioc 0 n, (if d ∣ m then f d else 0) := by
    intro d _
    rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp only [mem_filter, mem_Ioc, Nat.mem_divisors] at hm ⊢
  constructor
  · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
  · rintro ⟨h, _⟩
    have := Nat.le_of_dvd (by omega) h
    exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), by omega⟩, h⟩

/-- Chebyshev function on naturals. -/
noncomputable def ψ (m : ℕ) : ℝ := ∑ k ∈ Ioc 0 m, ArithmeticFunction.vonMangoldt k

theorem mu_log_floor {n N : ℕ} (hn : n ≤ N) :
    ∑ d ∈ Ioc 0 N, (μ d : ℝ) * Real.log d * ((n / d : ℕ) : ℝ) = -ψ n := by
  rw [floor_sum (fun d => (μ d : ℝ) * Real.log d) hn, ψ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← sum_moebius_mul_log_eq]
  rfl

/-- Square wave in floors: `(-1)^⌊n/d⌋ = 1 − 2⌊n/d⌋ + 4⌊⌊n/2⌋/d⌋`. -/
theorem r_floor (d n : ℕ) :
    (r d n : ℝ) = 1 - 2 * ((n / d : ℕ) : ℝ) + 4 * (((n / 2) / d : ℕ) : ℝ) := by
  have h : n / 2 / d = n / d / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [h, r]
  rcases Nat.even_or_odd (n / d) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, show (k + k) / 2 = k by omega, ← two_mul, pow_mul]; push_cast; ring
  · rw [hk, show (2 * k + 1) / 2 = k by omega, pow_succ, pow_mul]; push_cast; ring

/-- **Exact identity.** For `n ≤ N`:
`Σ_{d ≤ N} μ(d) log d (-1)^⌊n/d⌋ = C_N + 2ψ(n) − 4ψ(⌊n/2⌋)`. -/
theorem mbr_mu_log_chebyshev {n N : ℕ} (hn : n ≤ N) :
    ∑ d ∈ Ioc 0 N, (μ d : ℝ) * Real.log d * (r d n : ℝ) =
      (∑ d ∈ Ioc 0 N, (μ d : ℝ) * Real.log d) + 2 * ψ n - 4 * ψ (n / 2) := by
  have h2 : n / 2 ≤ N := (Nat.div_le_self n 2).trans hn
  simp_rw [r_floor]
  have e : ∀ d ∈ Ioc 0 N, (μ d : ℝ) * Real.log d *
      (1 - 2 * ((n / d : ℕ) : ℝ) + 4 * (((n / 2) / d : ℕ) : ℝ)) =
      (μ d : ℝ) * Real.log d - 2 * ((μ d : ℝ) * Real.log d * ((n / d : ℕ) : ℝ)) +
        4 * ((μ d : ℝ) * Real.log d * (((n / 2) / d : ℕ) : ℝ)) := fun _ _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, mu_log_floor hn, mu_log_floor h2]
  ring

#print axioms floor_sum
#print axioms mu_log_floor
#print axioms r_floor
#print axioms mbr_mu_log_chebyshev

end VortexIdeas.MbrChebyshev
