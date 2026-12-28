/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE in the parent project.
-/
import AegisDyadicPoolV1

set_option maxHeartbeats 2900000
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic

open Finset

variable {p r M U : ℕ}

def reflected (P : Finset ℕ) (a : ℕ) := ∑ p ∈ P, symbol a p

/-- Reciprocity requires two columns. The second column changes sign
when the auxiliary prime is 3 modulo 4. -/
lemma reflect_at (hp : p.Prime) (ho : p ≠ 2) (ha : r.Prime) (hr : r ≠ 2) :
    symbol r p =
      if p % 4 = 1 then symbol p r else
        (if r % 4 = 1 then (1:ℝ) else -1) * symbol p r := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact r.Prime := ⟨ha⟩
  rw [symbol_at,symbol_at]
  by_cases h₁ : p%4 = 1
  · rw [if_pos h₁, legendreSym.quadratic_reciprocity_one_mod_four h₁ hr]
  rw [if_neg h₁]
  by_cases h₂ : r%4 = 1
  · rw [if_pos h₂, one_mul,legendreSym.quadratic_reciprocity_one_mod_four h₂ ho]
  have h₃ := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr ho
  have h₄ := (Nat.Prime.mod_two_eq_one_iff_ne_two ha).mpr hr
  rw [if_neg h₂, legendreSym.quadratic_reciprocity_three_mod_four
    (show p%4=3 by omega) (show r%4=3 by omega)]
  simp

lemma reflect_sq (P : Finset ℕ) (hs : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (a : ℕ) (ha : a.Prime) (hr : a ≠ 2) :
    reflected P a ^ 2 ≤
      2 * (column (P.filter fun p => p%4=1) a ^ 2 +
        column (P.filter fun p => ¬ p%4=1) a ^ 2) := by
  let b := fun p : ℕ => p%4=1
  let _ : DecidablePred b := fun p => inferInstanceAs (Decidable (p%4=1))
  let v := column (P.filter b) a
  let w := column (P.filter fun p => ¬ b p) a
  let z := if a%4=1 then (1:ℝ) else -1
  have he : reflected P a = v + z*w := by
    unfold v w column reflected
    rw [mul_sum,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [reflect_at (hs p hp).1 (hs p hp).2 ha hr]
    by_cases h : p%4=1 <;> simp [b,h,z]
  change _ ≤ 2 * (v^2 + w^2)
  rw [he]
  have hz : (z*w)^2 = w^2 := by unfold z; split <;> simp
  linarith only [sq_nonneg (v-z*w),hz]

/-- Quadratic energy on all auxiliary primes. Only the final incomplete
period is bounded absolutely in the estimate of the off-diagonal. -/
theorem reflected_volume (P : Finset ℕ) (U : ℕ) (hu : 100 ≤ U) (hc : P.card ≤ U)
    (hs : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≤ U) :
    ∑ a ∈ pool U, reflected P a ^ 2 ≤ 8*(core U:ℝ)*P.card := by
  let b := fun p : ℕ => p%4=1
  let _ : DecidablePred b := fun p => inferInstanceAs (Decidable (p%4=1))
  have small : ∀ T : Finset ℕ, T ⊆ P →
      ∑ a ∈ pool U, column T a ^ 2 ≤ 4*(core U:ℝ)*T.card := by
    intro T ht
    have hpool : pool U ⊆ range (2*core U+1) := by
      intro a ha
      have ha' := (mem_Ioc.mp (mem_filter.mp ha).1).2
      exact mem_range.mpr (by omega)
    exact (sum_le_sum_of_subset_of_nonneg hpool (fun _ _ _ => sq_nonneg _)).trans
      (volume T U (by omega) ((card_le_card ht).trans hc) (fun p hp => hs p (ht hp)))
  calc
    _ ≤ ∑ a ∈ pool U, 2 * (column (P.filter b) a ^ 2 +
        column (P.filter fun p => ¬ b p) a ^ 2) := by
      apply sum_le_sum
      intro a ha
      have ha' := (mem_Ioc.mp (mem_filter.mp ha).1).1
      exact reflect_sq P (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)
        a (mem_filter.mp ha).2 (by omega)
    _ ≤ 2 * (4*(core U:ℝ)*(P.filter b).card +
        4*(core U:ℝ)*(P.filter fun p => ¬ b p).card) := by
      rw [← mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (small _ (filter_subset _ _)) (small _ (filter_subset _ _))) (by norm_num)
    _ = _ := by
      rw [←mul_add,←Nat.cast_add,card_filter_add_card_filter_not]
      ring

#print axioms reflect_at
#print axioms reflected_volume

end AegisOmega.KernelMean.Packet.Dyadic
