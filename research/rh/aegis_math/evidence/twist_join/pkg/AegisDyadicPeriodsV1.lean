/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE in the parent project.
-/
import AegisDyadicCRTV1

set_option maxHeartbeats 2900000
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic

open Finset

variable {p r M U : ℕ}

lemma shift (p r n : ℕ) [Fact p.Prime] :
    symbol p (p*r+n) = symbol p n := by
  simp [symbol_z,Nat.cast_add,Nat.cast_mul]

lemma cross_bound (hp : p.Prime) (hr : r.Prime) (n : ℕ) :
    |symbol p n * symbol r n| ≤ 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact r.Prime := ⟨hr⟩
  rw [abs_mul]
  simpa only [one_mul] using
    mul_le_mul (symbol_bound p n) (symbol_bound r n) (abs_nonneg _) zero_le_one

lemma short_block (hp : p.Prime) (hr : r.Prime) (M : ℕ) :
    |∑ n ∈ range M, symbol p n * symbol r n| ≤ M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (s:=range M) (fun n _ => cross_bound hp hr n)).trans (by simp)

/-- The final incomplete period costs at most p*r, uniformly in the length. -/
theorem off_diag (hp : p.Prime) (hr : r.Prime) (ho : p ≠ 2) (hne : p ≠ r) (M : ℕ) :
    |∑ n ∈ range M, symbol p n * symbol r n| ≤ (p:ℝ)*r := by
  have hs := Nat.mul_pos hp.pos hr.pos
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact r.Prime := ⟨hr⟩
  induction M using Nat.strong_induction_on with
  | h M ih =>
    rcases le_or_gt M (p*r) with hb|hb
    · exact (short_block hp hr M).trans (by exact_mod_cast hb)
    have h := ih (M-p*r) (by omega)
    have e : ∑ n ∈ range M, symbol p n * symbol r n =
        ∑ n ∈ range (M-p*r), symbol p n * symbol r n := by
      nth_rw 1 [← Nat.add_sub_of_le hb.le]
      rw [sum_range_add,cross_zero hp hr ho hne,zero_add]
      refine sum_congr rfl fun n _ => ?_
      rw [shift p r, Nat.mul_comm p r, shift r p]
    rwa [e]

#print axioms off_diag

end AegisOmega.KernelMean.Packet.Dyadic
