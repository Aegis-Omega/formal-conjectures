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

/-!
# MBR §8.12: bounded partial sums of mean-zero divisor-periodic coefficients

`F*F*1(d) = Σ_{a,b ≤ U} μ(a)μ(b) [ab ∣ d]` is a finite combination of indicator functions
of multiples. Its partial sums differ from `N · (mean)` by at most `Σ |coefficients|`
(here `Σ_{a,b≤U} |μ(a)μ(b)| ≤ U²`). Combined with Abel summation over the shells
`n/(k+1) < d ≤ n/k`, this gives `E(I') ≪ U⁴ X³ log²X / lo²` for the recentred Type I part
on any sector `(lo, hi]`, which is `o(X²)` once `lo ≥ X^{1/2+ε} U²`.
-/

namespace VortexIdeas.MbrPeriodic
open Finset

/-- `0 ≤ N/m − ⌊N/m⌋ < 1` in `ℝ`. -/
theorem div_floor_gap (N m : ℕ) (hm : 0 < m) :
    |((N / m : ℕ) : ℝ) - (N : ℝ) / m| ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m := Nat.cast_div_le
  have h2 : (N : ℝ) / m < ((N / m : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hm']
    have : N < (N / m + 1) * m := by
      have h := Nat.mod_lt N hm
      calc N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
        _ < m * (N / m) + m := by omega
        _ = (N / m + 1) * m := by ring
    exact_mod_cast this
  rw [abs_le]; constructor <;> linarith

/-- Partial sums of a finite combination of multiple-indicators deviate from `N · mean`
by at most the ℓ¹ norm of the coefficients. -/
theorem multiples_sum_dev {ι : Type*} (s : Finset ι) (c : ι → ℝ) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i) (N : ℕ) :
    |∑ d ∈ Ioc 0 N, ∑ i ∈ s, (if m i ∣ d then c i else 0) - N * ∑ i ∈ s, c i / m i|
      ≤ ∑ i ∈ s, |c i| := by
  have hcnt : ∀ i ∈ s, ∑ d ∈ Ioc 0 N, (if m i ∣ d then c i else 0) = c i * ((N / m i : ℕ) : ℝ) := by
    intro i _
    rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_comm, Finset.sum_congr rfl hcnt, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ s, (c i * ((N / m i : ℕ) : ℝ) - N * (c i / m i))|
      ≤ ∑ i ∈ s, |c i * ((N / m i : ℕ) : ℝ) - N * (c i / m i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |c i| := by
      refine Finset.sum_le_sum fun i hi => ?_
      have : c i * ((N / m i : ℕ) : ℝ) - N * (c i / m i) = c i * (((N / m i : ℕ) : ℝ) - N / m i) := by ring
      rw [this, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (div_floor_gap N (m i) (hm i hi))

#print axioms multiples_sum_dev

open ArithmeticFunction in
/-- Instance for `F*F*1` with `F = μ·1_{≤U}`: partial sums deviate from `N·m_U²` by at most `U²`,
where `m_U² = Σ_{a,b≤U} μ(a)μ(b)/(ab)`. -/
theorem ff1_partial_dev (U N : ℕ) :
    |∑ d ∈ Ioc 0 N, ∑ p ∈ Icc 1 U ×ˢ Icc 1 U,
        (if p.1 * p.2 ∣ d then ((moebius p.1 * moebius p.2 : ℤ) : ℝ) else 0) -
      N * ∑ p ∈ Icc 1 U ×ˢ Icc 1 U, ((moebius p.1 * moebius p.2 : ℤ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)| ≤ (U : ℝ) ^ 2 := by
  have hpos : ∀ p ∈ Icc 1 U ×ˢ Icc 1 U, 0 < p.1 * p.2 := by
    intro p hp
    simp only [mem_product, mem_Icc] at hp
    exact Nat.mul_pos (by omega) (by omega)
  have key := multiples_sum_dev (Icc 1 U ×ˢ Icc 1 U) (fun p => ((moebius p.1 * moebius p.2 : ℤ) : ℝ))
    (fun p => p.1 * p.2) hpos N
  refine le_trans key ?_
  have h1 : ∀ p ∈ Icc 1 U ×ˢ Icc 1 U, |((moebius p.1 * moebius p.2 : ℤ) : ℝ)| ≤ 1 := by
    intro p _
    rw [← Int.cast_abs, abs_mul]
    have ha := abs_moebius_le_one (n := p.1)
    have hb := abs_moebius_le_one (n := p.2)
    have : |moebius p.1| * |moebius p.2| ≤ 1 := by
      calc |moebius p.1| * |moebius p.2| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
        _ = 1 := by norm_num
    have h2 : ((|moebius p.1| * |moebius p.2| : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := Int.cast_le.mpr this
    simpa using h2
  calc ∑ p ∈ Icc 1 U ×ˢ Icc 1 U, |((moebius p.1 * moebius p.2 : ℤ) : ℝ)| ≤ ∑ p ∈ Icc 1 U ×ˢ Icc 1 U, (1 : ℝ) :=
        Finset.sum_le_sum h1
    _ = (U : ℝ) ^ 2 := by
      rw [Finset.sum_const, card_product, Nat.card_Icc, nsmul_eq_mul, mul_one]
      push_cast; ring

#print axioms ff1_partial_dev

/-- Abel step: if all partial sums of `q` up to `n` are bounded by `Q`, then
`|Σ_{i<n} f i · q i| ≤ Q · (|f (n-1)| + Σ_{i<n-1} |f (i+1) − f i|)`
(sup plus total variation of the weight). -/
theorem abel_bound (f q : ℕ → ℝ) (n : ℕ) (Q : ℝ)
    (hQ : ∀ k ≤ n, |∑ i ∈ range k, q i| ≤ Q) :
    |∑ i ∈ range n, f i * q i| ≤
      Q * (|f (n - 1)| + ∑ i ∈ range (n - 1), |f (i + 1) - f i|) := by
  have h := Finset.sum_range_by_parts f q n
  simp only [smul_eq_mul] at h
  rw [h]
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ 0 (Nat.zero_le _))
  calc |f (n - 1) * ∑ i ∈ range n, q i -
          ∑ i ∈ range (n - 1), (f (i + 1) - f i) * ∑ j ∈ range (i + 1), q j|
      ≤ |f (n - 1) * ∑ i ∈ range n, q i| +
          |∑ i ∈ range (n - 1), (f (i + 1) - f i) * ∑ j ∈ range (i + 1), q j| := abs_sub _ _
    _ ≤ |f (n - 1)| * Q + ∑ i ∈ range (n - 1), |f (i + 1) - f i| * Q := by
      gcongr
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hQ n le_rfl) (abs_nonneg _)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left (hQ (i + 1) ?_) (abs_nonneg _)
        have := Finset.mem_range.1 hi; omega
    _ = Q * (|f (n - 1)| + ∑ i ∈ range (n - 1), |f (i + 1) - f i|) := by
      rw [← Finset.sum_mul]; ring

#print axioms abel_bound

end VortexIdeas.MbrPeriodic
