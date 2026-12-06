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
import SexticTraceV1

/-! The quadratic and cubic parity bits for all split good primes. -/

namespace Snowflake36a1
open Finset

private abbrev count (p : ℕ) [NeZero p] (d : ℤ) : ℕ :=
  Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + (d : ZMod p)}

private theorem count_by_y (p : ℕ) [Fact p.Prime] (d : ℤ) :
    count p d = ∑ y : ZMod p, #{x : ZMod p | x ^ 3 = y ^ 2 - (d : ZMod p)} := by
  unfold count
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  have he : y ^ 2 = x ^ 3 + (d : ZMod p) ↔ x ^ 3 = y ^ 2 - (d : ZMod p) := by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp only [he]

private theorem cube_fibre (p : ℕ) [Fact p.Prime] (hs : p % 3 = 1) (w : ZMod p) :
    #{x : ZMod p | x ^ 3 = w} = 1 ∧ w = 0 ∨
      #{x : ZMod p | x ^ 3 = w} = 3 ∧ w ≠ 0 ∨
      #{x : ZMod p | x ^ 3 = w} = 0 ∧ w ≠ 0 := by
  by_cases hw : w = 0
  · subst w
    have he : (Finset.univ.filter fun x : ZMod p => x ^ 3 = 0) = {0} := by
      ext x
      simp
    exact Or.inl ⟨by rw [he, Finset.card_singleton], rfl⟩
  · by_cases he : ∃ x : ZMod p, x ^ 3 = w
    · obtain ⟨x, hx⟩ := he
      have hx0 : x ≠ 0 := by
        intro hh
        exact hw (by simpa [hh] using hx.symm)
      exact Or.inr (Or.inl ⟨by
        rw [← hx]
        exact HasseSnowflake.card_cube_roots_of_cube p hs hx0, hw⟩)
    · have hh : (Finset.univ.filter fun x : ZMod p => x ^ 3 = w) = ∅ := by
        ext x
        simpa using fun hx => he ⟨x,hx⟩
      exact Or.inr (Or.inr ⟨by rw [hh, Finset.card_empty], hw⟩)

/-- The square class of D determines the trace modulo 3 for every split good prime. -/
theorem sexticTrace_mod_three (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hs : p % 3 = 1)
    (d : ℤ) (hd : (d : ZMod p) ≠ 0) :
    (sexticTrace p d : ZMod 3) = if (d : ZMod p) ^ (p / 2) = 1 then 2 else 1 := by
  have hf (y : ZMod p) :
      (#{x : ZMod p | x ^ 3 = y ^ 2 - (d : ZMod p)} : ZMod 3) =
        if y ^ 2 = (d : ZMod p) then 1 else 0 := by
    rcases cube_fibre p hs (y ^ 2 - (d : ZMod p)) with h | h | h
    · rw [h.1, if_pos (sub_eq_zero.mp h.2), Nat.cast_one]
    · have hh : y ^ 2 ≠ (d : ZMod p) := sub_ne_zero.mp h.2
      simp [h.1, hh, show (3 : ZMod 3) = 0 by decide]
    · have hh : y ^ 2 ≠ (d : ZMod p) := sub_ne_zero.mp h.2
      simp [h.1, hh]
  have hc : (count p d : ZMod 3) = (#{y : ZMod p | y ^ 2 = (d : ZMod p)} : ZMod 3) := by
    rw [count_by_y, Nat.cast_sum]
    simp_rw [hf]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard :
      ((#{y : ZMod p | y ^ 2 = (d : ZMod p)} : ℕ) : ℤ) =
        quadraticChar (ZMod p) (d : ZMod p) + 1 := by
    rw [← quadraticChar_card_sqrts (HasseSnowflake.ringChar_ne_two p hp), Set.toFinset_ofPred]
  have hp3 : (p : ZMod 3) = 1 :=
    (ZMod.natCast_eq_natCast_iff' p 1 3).2 hs
  unfold sexticTrace
  push_cast
  change (p : ZMod 3) - (count p d : ZMod 3) = _
  rw [hp3, hc, ← Int.cast_natCast, hcard, Int.cast_add, Int.cast_one]
  by_cases he : (d : ZMod p) ^ (p / 2) = 1
  · have hh := (quadraticChar_one_iff_isSquare hd).2 ((ZMod.euler_criterion p hd).2 he)
    rw [if_pos he, hh]
    decide
  · rw [if_neg he]
    rcases quadraticChar_dichotomy hd with h | h
    · exact (he ((ZMod.euler_criterion p hd).1 ((quadraticChar_one_iff_isSquare hd).1 h))).elim
    · rw [h]
      decide

private theorem count_by_x (p : ℕ) [Fact p.Prime] (d : ℤ) :
    count p d = ∑ x : ZMod p, #{y : ZMod p | y ^ 2 = x ^ 3 + (d : ZMod p)} := by
  unfold count
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.card_filter]

/-- At a split good prime the trace is even exactly when D is a cube. -/
theorem sexticTrace_mod_two (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hs : p % 3 = 1)
    (d : ℤ) (hd : (d : ZMod p) ≠ 0) :
    (sexticTrace p d : ZMod 2) = 0 ↔ ∃ x : ZMod p, x ^ 3 = (d : ZMod p) := by
  have hf (x : ZMod p) :
      (#{y : ZMod p | y ^ 2 = x ^ 3 + (d : ZMod p)} : ZMod 2) =
        if x ^ 3 = -(d : ZMod p) then 1 else 0 := by
    have hcard :
        ((#{y : ZMod p | y ^ 2 = x ^ 3 + (d : ZMod p)} : ℕ) : ℤ) =
          quadraticChar (ZMod p) (x ^ 3 + (d : ZMod p)) + 1 := by
      rw [← quadraticChar_card_sqrts (HasseSnowflake.ringChar_ne_two p hp), Set.toFinset_ofPred]
    rw [← Int.cast_natCast, hcard, Int.cast_add, Int.cast_one]
    by_cases hz : x ^ 3 = -(d : ZMod p)
    · rw [if_pos hz, hz, neg_add_cancel, quadraticChar_zero]
      decide
    · rw [if_neg hz]
      rcases quadraticChar_dichotomy (show x ^ 3 + (d : ZMod p) ≠ 0 from
        fun h => hz (eq_neg_of_add_eq_zero_left h)) with h | h
      · rw [h]
        decide
      · rw [h]
        decide
  have hc : (count p d : ZMod 2) = (#{x : ZMod p | x ^ 3 = -(d : ZMod p)} : ZMod 2) := by
    rw [count_by_x, Nat.cast_sum]
    simp_rw [hf]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have he : (∃ x : ZMod p, x ^ 3 = -(d : ZMod p)) ↔ ∃ x : ZMod p, x ^ 3 = (d : ZMod p) := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨-x, ?_⟩
      rw [neg_pow, show (-1 : ZMod p) ^ 3 = -1 by ring, hx]
      ring
    · rintro ⟨x, hx⟩
      refine ⟨-x, ?_⟩
      rw [neg_pow, show (-1 : ZMod p) ^ 3 = -1 by ring, hx]
      ring
  have hmod := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_iff.mpr (by omega : 3 ≤ p))
  have hp2 : (p : ZMod 2) = 1 := (ZMod.natCast_eq_natCast_iff' p 1 2).2 hmod
  unfold sexticTrace
  push_cast
  change ((p : ZMod 2) - (count p d : ZMod 2) = 0) ↔ _
  rw [hp2, hc, ← he]
  by_cases hex : ∃ x : ZMod p, x ^ 3 = -(d : ZMod p)
  · obtain ⟨x, hx⟩ := hex
    have hx0 : x ≠ 0 := by
      intro hz
      exact hd (by simpa [hz] using hx.symm)
    have hcount := HasseSnowflake.card_cube_roots_of_cube p hs hx0
    have hcount' : #{y : ZMod p | y ^ 3 = -(d : ZMod p)} = 3 := by
      simpa only [hx] using hcount
    rw [hcount']
    exact iff_of_true (by decide) ⟨x, hx⟩
  · have hh : (Finset.univ.filter fun x : ZMod p => x ^ 3 = -(d : ZMod p)) = ∅ := by
      ext x
      simpa using fun hx => hex ⟨x, hx⟩
    rw [hh, Finset.card_empty]
    exact iff_of_false (by decide) hex

#print axioms sexticTrace_mod_three
#print axioms sexticTrace_mod_two
end Snowflake36a1
