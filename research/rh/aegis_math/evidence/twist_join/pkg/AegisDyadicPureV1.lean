/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE in the parent project.
-/
import AegisDyadicTwistV1

set_option maxHeartbeats 2900000
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic

open Finset

variable {p r M U : ℕ}

/-- For any selection of distinct odd primes up to U, a single prime D
balances the unweighted Legendre sum. Pure Mathlib, independent of Q20. -/
theorem balance_at_prime (P : Finset ℕ) (U : ℕ) (hu : 100 ≤ U) (hc : P.card ≤ U)
    (hs : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≤ U) :
    ∃ d ∈ pool U, reflected P d ^ 2 ≤ 32 * P.card * Real.log (core U) := by
  have hz := reflected_volume P U hu hc hs
  have h₀ : (0:ℝ) < core U := by
    have hp : 0 < U := by omega
    unfold core
    positivity
  have ht := pool_count U hu
  have hn : (pool U).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero,zero_mul] at ht
    exact h₀.not_ge ht
  by_contra! bad
  have hb : ∑ _d ∈ pool U, 32 * P.card * Real.log (core U) <
      ∑ a ∈ pool U, reflected P a ^ 2 :=
    sum_lt_sum_of_nonempty hn bad
  rw [sum_const,nsmul_eq_mul] at hb
  linarith only [hb,hz,mul_le_mul_of_nonneg_right ht (show (0:ℝ) ≤ P.card by positivity)]

theorem selected_twist (P : Finset ℕ) (U : ℕ) (hu : 100 ≤ U)
    (hs : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≤ U) :
    ∃ d : ℕ, ∃ hd : d.Prime, U < d ∧ d ≤ U^4 ∧
      (∑ p ∈ P, (@legendreSym d ⟨hd⟩ p:ℝ))^2 ≤ 128 * P.card * Real.log U := by
  have hp : P ⊆ Ioc 0 U := fun p h => mem_Ioc.mpr ⟨(hs p h).1.pos,(hs p h).2.2⟩
  have hc : P.card ≤ U := by simpa using card_le_card hp
  obtain ⟨d,hd,hb⟩ := balance_at_prime P U hu hc hs
  obtain ⟨h,pr⟩ := mem_filter.mp hd
  let _ : Fact d.Prime := ⟨pr⟩
  refine ⟨d,pr,(mem_Ioc.mp h).1,(mem_Ioc.mp h).2,?_⟩
  simp only [reflected,symbol_at,core,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hb
  linarith only [hb]

#print axioms balance_at_prime
#print axioms selected_twist

end AegisOmega.KernelMean.Packet.Dyadic
