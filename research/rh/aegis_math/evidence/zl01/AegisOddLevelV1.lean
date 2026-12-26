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


import AegisEvenObstructionV1

/-!
# ZL-16: for `q ≥ 3` some quadratic twist is even, so ZL-12a never yields `hzero`

For `q ≥ 3` there is an odd character `ψ` mod `q` (`ψ(-1) = -1`, from character separation in
Mathlib). For an odd prime `d ∤ q`, the twist `ψ (·/d)` takes the value `ψ(-1) (-1/d)` at
`q d - 1`; choosing `ψ = 1` or `ψ` odd makes this `1`, so that twist is even and, by ZL-15, has a
negative partial sum. Hence the positivity route of ZL-12a–ZL-14 covers at most `q ∈ {1, 2}`.
This is a limit of the method, not a statement about zeros; RH is not proved.
-/

namespace AegisOmega.OddLevel
open Complex DirichletCharacter Finset
open AegisOmega.GqAnalytic AegisOmega.EvenObstruction

variable {q : ℕ} [NeZero q]

/-- **ZL-16.** For `q ≥ 3` there is an odd Dirichlet character mod `q`. -/
theorem exists_odd (hq : 3 ≤ q) : ∃ ψ : DirichletCharacter ℂ q, ψ (-1) = -1 := by
  have : Fact (2 < q) := ⟨by omega⟩
  obtain ⟨ψ, hψ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ (ZMod.neg_one_ne_one (n := q))
  refine ⟨ψ, ?_⟩
  have hsq : ψ (-1) * ψ (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  rcases mul_self_eq_one_iff.1 hsq with h | h
  · exact absurd h hψ
  · exact h

lemma cast_pred (a b : ℕ) (hb : 0 < a * b) : (((a * b - 1 : ℕ)) : ZMod a) = -1 := by
  rw [Nat.cast_sub (Nat.one_le_of_lt hb), Nat.cast_mul, ZMod.natCast_self, zero_mul, Nat.cast_one, zero_sub]

/-- **ZL-16.** For `q ≥ 3` and an odd prime `d ∤ q`, some twist `ψ (·/d)` fails the
positivity hypothesis of ZL-12a. -/
theorem exists_twist_not_nonneg (d : ℕ) [Fact d.Prime] (hq : 3 ≤ q) (hd2 : d ≠ 2)
    (hc : q.Coprime d) :
    ∃ ψ : DirichletCharacter ℂ q, ¬ ∀ n : ℕ, 0 ≤ ∑ k ∈ Icc 1 n, (quadTwist ψ d k).re := by
  have hd0 : 0 < d := (Fact.out : d.Prime).pos
  have hN : 2 ≤ q * d := by have := (Fact.out : d.Prime).two_le; nlinarith
  have hqd : ((q * d - 1 : ℕ) : ZMod q) = -1 := cast_pred q d (by omega)
  have hdq : ((q * d - 1 : ℕ) : ZMod d) = -1 := by rw [mul_comm]; exact cast_pred d q (by rw [mul_comm]; omega)
  set s : ℤ := quadraticChar (ZMod d) (-1)
  have hs : s = 1 ∨ s = -1 := quadraticChar_dichotomy (neg_ne_zero.2 one_ne_zero)
  have key : ∀ ψ : DirichletCharacter ℂ q, ψ (-1) * (s : ℂ) = 1 →
      ¬ ∀ n : ℕ, 0 ≤ ∑ k ∈ Icc 1 n, (quadTwist ψ d k).re := fun ψ hψ =>
    not_nonneg_of_even (quadTwist ψ d) hN (quadTwist_ne_one d hd2 hc ψ) (by
      have h := quadTwist_apply d ψ (q * d - 1)
      rw [show (((q * d - 1 : ℕ)) : ZMod (q * d)) = ((q * d - 1 : ℕ) : ZMod (q * d)) from rfl, h,
        hqd]
      unfold chiK; rw [hdq]; exact hψ)
  rcases hs with h | h
  · exact ⟨1, key 1 (by rw [MulChar.one_apply isUnit_one.neg, h]; simp)⟩
  · obtain ⟨ψ, hψ⟩ := exists_odd hq
    exact ⟨ψ, key ψ (by rw [hψ, h]; simp)⟩

end AegisOmega.OddLevel
