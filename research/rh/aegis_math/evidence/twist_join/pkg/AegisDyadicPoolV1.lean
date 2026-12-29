/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE in the parent project.
-/
import AegisDyadicGramV1

set_option maxHeartbeats 2900000
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic

open Finset

variable {p r M U : ℕ}

open Real Chebyshev

/-- No input from the analytic Q20 chain. All primes above U are allowed. -/
def pool (U : ℕ) := (Ioc U (core U)).filter Nat.Prime

lemma core_cost {u : ℝ} (hu : 100 ≤ u) :
    3*u + (1+4*u) + 2*u^2*(4*u) ≤ u^4/4 := by
  have hp : 1 ≤ u := by linarith
  have h₁ : u ≤ u^3 := le_self_pow₀ hp (by decide)
  have h₂ := mul_le_mul_of_nonneg_right hu (show 0 ≤ u^3 by positivity)
  linarith only [h₂,h₁,hp]

lemma lower_density (U : ℕ) (hu : 100 ≤ U) :
    (core U:ℝ) / 4 ≤ Chebyshev.theta (core U) - Chebyshev.theta U := by
  have hh : 100 ≤ (U:ℝ) := by exact_mod_cast hu
  have hp : 0 < (U:ℝ) := by linarith
  have hy : 1 ≤ (core U:ℝ) := by
    unfold core
    rw [Nat.cast_pow]
    exact one_le_pow₀ (by linarith)
  have hsy : √(core U:ℝ) = (U:ℝ)^2 := by
    unfold core
    rw [Nat.cast_pow,show (U:ℝ)^4=(U^2:ℝ)^2 by ring,Real.sqrt_sq (by positivity)]
  have hly : Real.log (core U) ≤ 4*U := by
    unfold core
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos hp]
  have h₂ : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith only [h]
  have hl : Real.log ((core U:ℝ)+1) ≤ 1+4*U := by
    have hm := Real.log_le_log (by positivity : 0 < (core U:ℝ)+1)
      (show (core U:ℝ)+1 ≤ 2*core U by linarith only [hy])
    rw [Real.log_mul (by norm_num) (by positivity)] at hm
    linarith only [hm,hly,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlo := theta_ge (core U)
  rw [hsy] at hlo
  have hupp := theta_le_log4_mul_x hp.le
  have hh₁ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (core U))
  have hh₂ := mul_le_mul_of_nonneg_left hly (show 0 ≤ 2*(U:ℝ)^2 by positivity)
  have hh₃ := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)) hp.le
  have he : (core U:ℝ) = (U:ℝ)^4 := by simp [core]
  linarith only [core_cost hh,hlo,hupp,hl,hh₁,hh₂,hh₃,he]

/-- An elementary lower bound for the pool. -/
theorem pool_count (U : ℕ) (hu : 100 ≤ U) :
    (core U:ℝ) ≤ 4 * (pool U).card * Real.log (core U) := by
  have hU : U ≤ core U := le_self_pow₀ (by omega : 1 ≤ U) (by decide)
  have split : Chebyshev.theta (core U) - Chebyshev.theta U =
      ∑ p ∈ pool U, Real.log p := by
    unfold pool
    rw [Chebyshev.theta,Chebyshev.theta,Nat.floor_natCast,Nat.floor_natCast,sum_filter,sum_filter,sum_filter]
    rw [← sum_Ioc_consecutive _ (Nat.zero_le U) hU,add_sub_cancel_left]
  have h := lower_density U hu
  rw [split] at h
  rw [mul_assoc,←nsmul_eq_mul,←sum_const]
  have hh : ∑ p ∈ pool U, Real.log p ≤ ∑ _p ∈ pool U, Real.log (core U) := by
    refine sum_le_sum ?_
    intro p hp
    obtain ⟨ht,pr⟩ := mem_filter.mp hp
    exact Real.log_le_log (Nat.cast_pos.mpr pr.pos) (by exact_mod_cast (mem_Ioc.mp ht).2)
  linarith only [h,hh]

#print axioms pool_count

end AegisOmega.KernelMean.Packet.Dyadic
