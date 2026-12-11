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

import MbrResidualAnalytic

/-! Exact finite Abel and dilation identities for the arithmetic residual. -/
namespace VortexIdeas.MbrCentered
open Finset ArithmeticFunction Filter
open scoped Topology
open VortexIdeas.MbrChebyshev (ψ)

noncomputable def vmC (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ)

noncomputable def evenDilation (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if 2 ∣ n then g (n/2) else 0

noncomputable def residualCoeff (n : ℕ) : ℂ :=
  vmC n - 2 * evenDilation vmC n

theorem finite_abel_complex (g w : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ range (N+1), (∑ k ∈ range (n+1), g k) * (w n - w (n+1)) =
      (∑ n ∈ range (N+1), g n * w n) -
        (∑ k ∈ range (N+1), g k) * w (N+1) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [sum_range_succ (fun n => (∑ k ∈ range (n+1), g k) * (w n-w (n+1))) (N+1), ih,
      sum_range_succ (fun n => g n*w n) (N+1), sum_range_succ g (N+1)]
    ring

theorem finite_evenDilation (g w : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ range (N+1), evenDilation g n * w n =
      ∑ k ∈ range (N/2+1), g k * w (2*k) := by
  have he : (∑ n ∈ range (N+1), evenDilation g n * w n) =
      ∑ n ∈ (range (N+1)).filter (fun n => 2 ∣ n), g (n/2)*w n := by
    rw [sum_filter]
    refine sum_congr rfl fun n hn => ?_
    unfold evenDilation
    split <;> simp_all
  rw [he]
  refine sum_bij (fun n _ => n/2) ?_ ?_ ?_ ?_
  · intro n hn
    have h := (mem_filter.mp hn).1
    simp only [mem_range] at h ⊢
    omega
  · intro n hn m hm he
    have h1 := (mem_filter.mp hn).2
    have h2 := (mem_filter.mp hm).2
    omega
  · intro k hk
    simp only [mem_range] at hk
    refine ⟨2*k,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,by omega⟩
  · intro n hn
    have h := (mem_filter.mp hn).2
    rw [show 2*(n/2) = n by omega]

theorem vmC_zero : vmC 0 = 0 := by simp [vmC]

theorem vmC_one : vmC 1 = 0 := by simp [vmC, ArithmeticFunction.vonMangoldt_apply_one]

theorem psi_prefixC (N : ℕ) :
    ∑ k ∈ range (N+1), vmC k = (ψ N : ℂ) := by
  have hs : range (N+1) = insert 0 (Ioc 0 N) := by
    ext k
    simp only [mem_range,mem_insert,mem_Ioc]
    omega
  rw [hs,sum_insert (by simp),vmC_zero,zero_add]
  unfold vmC ψ
  push_cast
  rfl

theorem residualCoeff_prefix (N : ℕ) :
    ∑ k ∈ range (N+1), residualCoeff k = (dyadicResidual ψ N : ℂ) := by
  have h := finite_evenDilation vmC (fun _ => (1:ℂ)) N
  simp only [mul_one] at h
  unfold residualCoeff dyadicResidual
  rw [sum_sub_distrib,← mul_sum,h,psi_prefixC,psi_prefixC]
  push_cast
  rfl

theorem residual_zero : dyadicResidual ψ 0 = 0 := by
  have h := residualCoeff_prefix 0
  simp [residualCoeff,evenDilation,vmC_zero] at h
  exact_mod_cast h.symm

theorem residual_one : dyadicResidual ψ 1 = 0 := by
  have h := residualCoeff_prefix 1
  norm_num [sum_range_succ,residualCoeff,evenDilation,vmC_zero,vmC_one] at h
  exact_mod_cast h.symm

/-- The exact finite Abel identity, including the terminal term. -/
theorem residual_abel_finite (z : ℂ) (N : ℕ) :
    ∑ n ∈ range (N+1), abelTerm (dyadicResidual ψ) n z =
      (∑ n ∈ range (N+1), residualCoeff n * (n:ℂ)^(-z)) -
        (dyadicResidual ψ N : ℂ)*(↑(N+1:ℕ):ℂ)^(-z) := by
  have h := finite_abel_complex residualCoeff (fun n => (n:ℂ)^(-z)) N
  simp_rw [residualCoeff_prefix] at h
  rw [← h]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : 2 ≤ n
  · simp [abelTerm,hn]
  · have hh : n = 0 ∨ n = 1 := by omega
    rcases hh with rfl|rfl <;> simp [abelTerm,residual_zero,residual_one]

theorem finite_vm_dilation (z : ℂ) (N : ℕ) :
    ∑ n ∈ range (N+1), evenDilation vmC n*(n:ℂ)^(-z) =
      (2:ℂ)^(-z)*(∑ k ∈ range (N/2+1), vmC k*(k:ℂ)^(-z)) := by
  rw [finite_evenDilation vmC (fun n => (n:ℂ)^(-z)) N,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h := Complex.mul_cpow_ofReal_nonneg (show 0 ≤ (2:ℝ) by norm_num)
    (show 0 ≤ (k:ℝ) by positivity) (-z)
  push_cast at h
  rw [Nat.cast_mul,Nat.cast_ofNat,h]
  ring

theorem residual_dirichlet_finite (z : ℂ) (N : ℕ) :
    ∑ n ∈ range (N+1), residualCoeff n*(n:ℂ)^(-z) =
      (∑ n ∈ range (N+1), vmC n*(n:ℂ)^(-z)) -
        (2:ℂ)^(1-z)*(∑ k ∈ range (N/2+1), vmC k*(k:ℂ)^(-z)) := by
  unfold residualCoeff
  simp_rw [sub_mul,mul_assoc]
  rw [sum_sub_distrib,← mul_sum,finite_vm_dilation]
  have hp : (2:ℂ)^(1-z) = 2*(2:ℂ)^(-z) := by
    rw [sub_eq_add_neg, Complex.cpow_add 1 (-z) (by norm_num : (2:ℂ) ≠ 0), Complex.cpow_one]
  rw [hp]
  ring

#print axioms finite_abel_complex
#print axioms finite_evenDilation
#print axioms psi_prefixC
#print axioms residualCoeff_prefix
#print axioms residual_abel_finite
#print axioms finite_vm_dilation
#print axioms residual_dirichlet_finite

end VortexIdeas.MbrCentered
