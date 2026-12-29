/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE in the parent project.
-/
import Mathlib

set_option maxHeartbeats 2900000
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic

open Finset

variable {p r M U : ℕ}

/-- The first argument is the denominator. The second argument need not be prime. -/
def symbol (p n : ℕ) : ℝ :=
  if hp : p.Prime then (letI : Fact p.Prime := ⟨hp⟩; (legendreSym p n:ℝ)) else 0

lemma symbol_at (p : ℕ) [Fact p.Prime] (n : ℕ) :
    symbol p n = (legendreSym p n:ℝ) := by
  simp [symbol,(Fact.out : p.Prime)]

lemma symbol_z (p : ℕ) [Fact p.Prime] (n : ℕ) :
    symbol p n = (quadraticChar (ZMod p) (n:ZMod p):ℝ) := by
  rw [symbol_at,legendreSym,Int.cast_natCast]

lemma symbol_bound (p : ℕ) [Fact p.Prime] (n : ℕ) :
    |symbol p n| ≤ 1 := by
  rw [symbol_at]
  by_cases h : ((n:ℤ):ZMod p) = 0
  · simp [(legendreSym.eq_zero_iff p n).mpr h]
  rcases legendreSym.eq_one_or_neg_one p h with h|h <;> simp [h]

lemma range_eq_mod (M : ℕ) [NeZero M] (g : ZMod M → ℝ) :
    ∑ i ∈ range M, g i = ∑ z : ZMod M, g z := by
  refine sum_bij (fun i _ => (i:ZMod M)) (fun i _ => mem_univ _) ?_ ?_ (fun i _ => rfl)
  · intro i hi j hj hij
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),ZMod.val_natCast_of_lt
      (mem_range.mp hj)] using congrArg ZMod.val hij
  intro z _
  exact ⟨z.val,mem_range.mpr (ZMod.val_lt z),ZMod.natCast_zmod_val z⟩

/-- Exact off-diagonal cancellation in one *complete* period. -/
theorem cross_zero (hp : p.Prime) (hr : r.Prime) (ho : p ≠ 2) (hne : p ≠ r) :
    ∑ n ∈ range (p*r), symbol p n * symbol r n = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact r.Prime := ⟨hr⟩
  let f : ZMod p × ZMod r → ℝ :=
    fun z => (quadraticChar (ZMod p) z.1:ℝ) * (quadraticChar (ZMod r) z.2:ℝ)
  let e := ZMod.chineseRemainder (Nat.coprime_primes hp hr |>.mpr hne)
  have hz : ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℝ) = 0 := by
    have hc : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using ho
    exact_mod_cast quadraticChar_sum_zero hc
  calc
    _ = ∑ n ∈ range (p*r), f (e n) := by
      apply sum_congr rfl
      intro n _
      rw [symbol_z,symbol_z,map_natCast e]
      rfl
    _ = ∑ z : ZMod (p*r), f (e z) := range_eq_mod _ (fun z => f (e z))
    _ = ∑ z : ZMod p × ZMod r, f z := e.toEquiv.sum_comp f
    _ = 0 := by
      rw [Fintype.sum_prod_type,sum_comm]
      apply sum_eq_zero
      intro z _
      dsimp only [f]
      rw [← sum_mul,hz,zero_mul]

#print axioms cross_zero

end AegisOmega.KernelMean.Packet.Dyadic
