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
import HasseSnowflakeCurve

/-! The affine trace of the conductor-36 curve and its mod-9 residue classes. -/

namespace Snowflake36a1

open Finset

/-- For good primes this equals the projective Frobenius trace, since there is
one point at infinity. At 2 and 3 this definition counts affine points. -/
def affineTrace (p : ℕ) [NeZero p] : ℤ :=
  (p : ℤ) - Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + 1}

/-- The trace vanishes at inert good primes. -/
theorem affineTrace_eq_zero_of_inert (p : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (h : p % 3 = 2) : affineTrace p = 0 := by
  have hN := HasseSnowflake.card_sub_eq p hp
  rw [HasseSnowflake.sum_eq_zero_of_two p hp h] at hN
  unfold affineTrace
  omega

/-- The sign uses the Frobenius convention (p-N_{mathrm{aff}}). -/
theorem affineTrace_eq_neg_jacobi (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (h : p % 3 = 1) (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ = 3) :
    (affineTrace p : ℂ) = -(jacobiSum χ (HasseSnowflake.qC p) +
      star (jacobiSum χ (HasseSnowflake.qC p))) := by
  have hN := HasseSnowflake.card_sub_eq p hp
  have he := HasseSnowflake.sum_eq_jacobi_add p hp h hχ
  rw [HasseSnowflake.jacobi_inv_eq_star] at he
  rw [← he, ← hN]
  push_cast [affineTrace]
  ring

private theorem card_eq_sum_by_y (p : ℕ) [Fact p.Prime] :
    Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + 1} =
      ∑ y : ZMod p, #{x : ZMod p | x ^ 3 = y ^ 2 - 1} := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  have he : y ^ 2 = x ^ 3 + 1 ↔ x ^ 3 = y ^ 2 - 1 := by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp only [he]

/-- A split prime has affine point count congruent to 2 modulo 3. -/
theorem affineCount_mod_three_of_split (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (h : p % 3 = 1) :
    (Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + 1} : ZMod 3) = 2 := by
  rw [card_eq_sum_by_y, Nat.cast_sum]
  have hfiber (y : ZMod p) :
      (#{x : ZMod p | x ^ 3 = y ^ 2 - 1} : ZMod 3) = if y ^ 2 = 1 then 1 else 0 := by
    by_cases hy : y ^ 2 = 1
    · have hzero : (Finset.univ.filter fun x : ZMod p => x ^ 3 = y ^ 2 - 1) = {0} := by
        ext x
        simp [hy]
      rw [if_pos hy, hzero, Finset.card_singleton, Nat.cast_one]
    · simp only [if_neg hy]
      by_cases he : ∃ x : ZMod p, x ^ 3 = y ^ 2 - 1
      · obtain ⟨x, hx⟩ := he
        have hx0 : x ≠ 0 := by
          intro hh
          apply hy
          apply sub_eq_zero.mp
          simpa only [hh, zero_pow (by decide : 3 ≠ 0)] using hx.symm
        rw [← hx, HasseSnowflake.card_cube_roots_of_cube p h hx0]
        decide
      · have he' : (Finset.univ.filter fun x : ZMod p => x ^ 3 = y ^ 2 - 1) = ∅ := by
          ext x
          simpa using fun hx => he ⟨x, hx⟩
        simp [he']
  simp_rw [hfiber]
  rw [← Finset.sum_filter, Finset.sum_const]
  have hroot : #{y : ZMod p | y ^ 2 = 1} = 2 := by
    have he : (Finset.univ.filter fun y : ZMod p => y ^ 2 = 1) = {1, -1} := by
      ext y
      simp [sq_eq_one_iff]
    rw [he, Finset.card_pair]
    intro hh
    have htwo : (2 : ZMod p) = 0 := by linear_combination hh
    have hdiv := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp htwo
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  rw [hroot]
  decide

/-- The mod-9 vortex residues, ordered by repeated doubling of 1. -/
def vortex : Fin 6 → ℕ := ![1, 2, 4, 8, 7, 5]

/-- On the vortex, the trace vanishes exactly at the odd positions (zero-based). -/
theorem affineTrace_vortex_iff (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (i : Fin 6) (hi : p % 9 = vortex i) : affineTrace p = 0 ↔ i.val % 2 = 1 := by
  have hmod : p % 3 = vortex i % 3 := by
    have he : (p % 9) % 3 = p % 3 := Nat.mod_mod_of_dvd p (by decide)
    rw [hi] at he
    exact he.symm
  have parity : ∀ j : Fin 6, vortex j % 3 = if j.val % 2 = 1 then 2 else 1 := by decide
  rw [parity] at hmod
  by_cases hj : i.val % 2 = 1
  · simp only [hj, if_true] at hmod
    simp [hj, affineTrace_eq_zero_of_inert p hp hmod]
  · simp only [hj, if_false] at hmod
    simp only [hj, iff_false]
    intro hz
    have hc := affineCount_mod_three_of_split p hp hmod
    have hp3 : (p : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff' p 1 3).2 hmod
    have he : Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + 1} = p := by
      exact_mod_cast (sub_eq_zero.mp hz).symm
    rw [he, hp3] at hc
    exact (by decide : (1 : ZMod 3) ≠ 2) hc

/-- Euler's criterion computes the trace using one modular test per x-coordinate. -/
def affineTraceEuler (p : ℕ) [NeZero p] : ℤ :=
  -∑ x : ZMod p, let a := x ^ 3 + 1
    if a = 0 then 0 else if a ^ (p / 2) = 1 then 1 else -1

/-- The fast table evaluator returns the actual affine point-count trace. -/
theorem affineTrace_eq_euler (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    affineTrace p = affineTraceEuler p := by
  unfold affineTrace affineTraceEuler
  rw [← neg_sub, HasseSnowflake.card_sub_eq p hp]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  dsimp
  let a : ZMod p := x ^ 3 + 1
  change quadraticChar (ZMod p) a =
    (if a = 0 then 0 else if a ^ (p / 2) = 1 then 1 else -1)
  by_cases ha : a = 0
  · simp [ha]
  · rw [if_neg ha]
    by_cases he : a ^ (p / 2) = 1
    · rw [if_pos he]
      exact (quadraticChar_one_iff_isSquare ha).2 ((ZMod.euler_criterion p ha).2 he)
    · rw [if_neg he]
      rcases quadraticChar_dichotomy ha with h | h
      · exact (he ((ZMod.euler_criterion p ha).1
          ((quadraticChar_one_iff_isSquare ha).1 h))).elim
      · exact h

#print axioms affineTrace_eq_zero_of_inert
#print axioms affineTrace_eq_neg_jacobi
#print axioms affineCount_mod_three_of_split
#print axioms affineTrace_vortex_iff
#print axioms affineTrace_eq_euler

end Snowflake36a1
