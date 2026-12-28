/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE in the parent project.
-/
import AegisDyadicPeriodsV1

set_option maxHeartbeats 2900000
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic

open Finset

variable {p r M U : ℕ}

def column (P : Finset ℕ) (n : ℕ) := ∑ p ∈ P, symbol p n

/-- Expand with signs intact. There are no weights from an independent prime set. -/
lemma gram (P : Finset ℕ) (M : ℕ) :
    ∑ n ∈ range M, column P n ^ 2 =
      ∑ p ∈ P, ∑ r ∈ P, ∑ n ∈ range M, symbol p n * symbol r n := by
  simp_rw [column,pow_two,sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem columns (P : Finset ℕ) (M U : ℕ)
    (hs : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≤ U) :
    ∑ n ∈ range M, column P n ^ 2 ≤ P.card * ((M:ℝ) + P.card * (U:ℝ)^2) := by
  rw [gram]
  have hrow : ∀ p ∈ P, (∑ r ∈ P, ∑ n ∈ range M, symbol p n * symbol r n) ≤
      M + P.card * (U:ℝ)^2 := by
    intro p hp
    obtain ⟨pp,po,pu⟩ := hs p hp
    calc
      _ ≤ ∑ r ∈ P, ((if r=p then (M:ℝ) else 0) + (U:ℝ)^2) := by
        refine sum_le_sum (fun r hr => ?_)
        obtain ⟨rp,_,ru⟩ := hs r hr
        apply (le_abs_self _).trans
        by_cases he : r=p
        · rw [if_pos he]
          exact (short_block pp rp M).trans (le_add_of_nonneg_right (sq_nonneg _))
        rw [if_neg he,zero_add,sq]
        exact (off_diag pp rp po (Ne.symm he) M).trans (by gcongr)
      _ = _ := by
        rw [sum_add_distrib]
        simp [hp]
  exact (sum_le_sum hrow).trans (by rw [sum_const,nsmul_eq_mul])

def core (U : ℕ) := U^4

lemma volume (P : Finset ℕ) (U : ℕ) (hu : 1 ≤ U) (hc : P.card ≤ U)
    (hs : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≤ U) :
    ∑ n ∈ range (2*core U+1), column P n ^ 2 ≤ 4*(core U:ℝ)*(P.card:ℝ) := by
  apply (columns P _ U hs).trans
  have h₁ : 1 ≤ core U := one_le_pow₀ hu
  have h₂ : P.card * U^2 ≤ core U := by
    have h₃ : P.card ≤ U^2 := hc.trans (by rw [sq];exact Nat.le_mul_of_pos_right U hu)
    exact (Nat.mul_le_mul_right (U^2) h₃).trans_eq (by unfold core; ring)
  have h₄ : (2*core U+1) + P.card*U^2 ≤ 4*core U := by omega
  rw [mul_comm (4*(core U:ℝ))]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h₄) (by positivity)

#print axioms gram
#print axioms columns
#print axioms volume

end AegisOmega.KernelMean.Packet.Dyadic
