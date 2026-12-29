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

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Finset
open scoped BigOperators

namespace AEGIS.MbrPrimitive

theorem freq_separation (a b : ℤ) (q r : ℕ) (hq : 0 < q) (hr : 0 < r)
    (hne : a * (r : ℤ) ≠ b * (q : ℤ)) :
    (1 : ℝ) / (2 * (q : ℝ) * (r : ℝ)) ≤
      |(a : ℝ) / (2 * (q : ℝ)) - (b : ℝ) / (2 * (r : ℝ))| := by
  have hd : (1 : ℤ) ≤ |a * (r : ℤ) - b * (q : ℤ)| := by
    have h : a * (r : ℤ) - b * (q : ℤ) ≠ 0 := sub_ne_zero.mpr hne
    by_cases h0 : 0 ≤ a * (r : ℤ) - b * (q : ℤ)
    · rw [abs_of_nonneg h0]
      omega
    · rw [abs_of_neg (lt_of_not_ge h0)]
      omega
  have hdR : (1 : ℝ) ≤ |((a * (r : ℤ) - b * (q : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast hd
  push_cast at hdR
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hrr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have he : (a : ℝ) / (2 * (q : ℝ)) - (b : ℝ) / (2 * (r : ℝ)) =
      ((a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ)) / (2 * (q : ℝ) * (r : ℝ)) := by
    field_simp
  rw [he, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (q : ℝ) * (r : ℝ))]
  exact div_le_div_of_nonneg_right hdR (by positivity)

theorem dyadic_freq_separation (a b : ℤ) (q r Q : ℕ) (hq : 0 < q) (hr : 0 < r)
    (hqQ : q ≤ 2 * Q) (hrQ : r ≤ 2 * Q)
    (hne : a * (r : ℤ) ≠ b * (q : ℤ)) :
    (1 : ℝ) / (8 * (Q : ℝ)^2) ≤
      |(a : ℝ) / (2 * (q : ℝ)) - (b : ℝ) / (2 * (r : ℝ))| := by
  have hq' : (q : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hqQ
  have hr' : (r : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hrQ
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hprod := mul_le_mul hq' hr' hr0.le (by positivity : 0 ≤ (2 : ℝ) * Q)
  have hbound : (2 : ℝ) * q * r ≤ 8 * (Q : ℝ)^2 := by nlinarith
  exact (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 * q * r) hbound).trans
    (freq_separation a b q r hq hr hne)

theorem dyadic_g_bounds (D q g : ℕ) (hq : 0 < q)
    (hl : D < q * g) (hu : q * g ≤ 2 * D) :
    D / q + 1 ≤ g ∧ g ≤ 2 * (D / q) + 1 := by
  have hlow : D / q < g :=
    (Nat.div_lt_iff_lt_mul hq).2 (by simpa [Nat.mul_comm] using hl)
  have hrem : D < (D / q + 1) * q :=
    (Nat.div_lt_iff_lt_mul hq).1 (Nat.lt_succ_self _)
  have hg : g ≤ (2 * D) / q :=
    (Nat.le_div_iff_mul_le hq).2 (by simpa [Nat.mul_comm] using hu)
  have htop : 2 * D < (2 * (D / q + 1)) * q := by nlinarith
  have hupper : (2 * D) / q < 2 * (D / q + 1) :=
    (Nat.div_lt_iff_lt_mul hq).2 htop
  omega

theorem dyadic_reciprocal_mass (K : ℕ) (s : Finset ℕ)
    (hs : ∀ g ∈ s, K + 1 ≤ g ∧ g ≤ 2 * K + 1) :
    (∑ g ∈ s, (1 : ℝ) / (g : ℝ)) ≤ 1 := by
  have hsub : s ⊆ Finset.Icc (K + 1) (2 * K + 1) := by
    intro g hg
    exact Finset.mem_Icc.mpr (hs g hg)
  have hc : s.card ≤ K + 1 := by
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h
    omega
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hc' : (s.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hc
  calc
    (∑ g ∈ s, (1 : ℝ) / (g : ℝ)) ≤
        ∑ g ∈ s, (1 : ℝ) / ((K : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro g hg
      exact one_div_le_one_div_of_le hK (by exact_mod_cast (hs g hg).1)
    _ = (s.card : ℝ) * (1 / ((K : ℝ) + 1)) := by simp
    _ ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_one hK).2 hc'

theorem dyadic_group_bound (D q : ℕ) (s : Finset ℕ) (hq : 0 < q)
    (hs : ∀ g ∈ s, D < q * g ∧ q * g ≤ 2 * D)
    (w : ℕ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hw : ∀ g ∈ s, |w (q*g)| ≤ A) :
    |∑ g ∈ s, w (q*g) / (g : ℝ)| ≤ A := by
  have hmass := dyadic_reciprocal_mass (D / q) s
    (fun g hg => dyadic_g_bounds D q g hq (hs g hg).1 (hs g hg).2)
  calc
    |∑ g ∈ s, w (q*g) / (g : ℝ)| ≤ ∑ g ∈ s, |w (q*g) / (g : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ s, A * ((1 : ℝ) / (g : ℝ)) := by
      apply Finset.sum_le_sum
      intro g hg
      have hg0 : (0 : ℝ) ≤ (g : ℝ) := by positivity
      rw [abs_div, abs_of_nonneg hg0, mul_one_div]
      exact div_le_div_of_nonneg_right (hw g hg) hg0
    _ = A * (∑ g ∈ s, (1 : ℝ) / (g : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ A := by simpa using mul_le_mul_of_nonneg_left hmass hA

#print axioms freq_separation
#print axioms dyadic_freq_separation
#print axioms dyadic_g_bounds
#print axioms dyadic_reciprocal_mass
#print axioms dyadic_group_bound

end AEGIS.MbrPrimitive
