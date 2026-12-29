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


import AegisFeketeV1

/-!
# ZL-15: the positivity criterion ZL-12a never applies to an even character

For a Dirichlet character `χ ≠ 1` mod `N ≥ 2` with `χ(N - 1) = 1` (an even character), the sum
`∑_{k=1}^{N-2} χ(k)` equals `-1`. So the hypothesis "all partial sums are `≥ 0`" of ZL-12a fails
for every even nonprincipal character. Instance: for `q = 1` and a prime `d ≡ 1 (mod 4)` the twist
`(·/d)` is even, so ZL-12a cannot give `hzero` there. This is a limit of the method, not a
statement about zeros; RH is not proved.
-/

namespace AegisOmega.EvenObstruction
open Complex DirichletCharacter Finset
open AegisOmega.GqAnalytic

variable {N : ℕ} [NeZero N]

lemma sum_range_eq_univ (χ : DirichletCharacter ℂ N) :
    ∑ k ∈ range N, χ k = ∑ a : ZMod N, χ a := by
  have hbij : Function.Bijective (fun i : Fin N => ((i : ℕ) : ZMod N)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => Fin.ext ?_, by simp⟩
    have := (ZMod.natCast_eq_natCast_iff' i j N).1 h
    rwa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this
  rw [← Fin.sum_univ_eq_sum_range (fun i => χ i)]
  exact Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)

lemma sum_Icc_eq (g : ℕ → ℂ) (n : ℕ) : ∑ k ∈ Icc 1 n, g k = ∑ k ∈ range (n + 1), g k - g 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ (n := n + 1)]; ring

/-- **ZL-15.** An even nonprincipal character has a negative partial sum. -/
theorem even_partial_sum (χ : DirichletCharacter ℂ N) (hN : 2 ≤ N) (hχ : χ ≠ 1)
    (heven : χ ((N - 1 : ℕ) : ZMod N) = 1) :
    ∑ k ∈ Icc 1 (N - 2), (χ k).re = -1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  simp only [show M + 2 - 2 = M by omega, show M + 2 - 1 = M + 1 by omega] at heven ⊢
  have h0 : χ ((0 : ℕ) : ZMod (M + 2)) = 0 := by
    have : Nontrivial (ZMod (M + 2)) := ZMod.nontrivial_iff.2 (by omega)
    rw [Nat.cast_zero]; exact MulChar.map_zero χ
  have htot : ∑ k ∈ range (M + 2), χ k = 0 := by
    rw [sum_range_eq_univ χ]; exact MulChar.sum_eq_zero_of_ne_one hχ
  have hsplit : ∑ k ∈ range (M + 2), χ k = ∑ k ∈ range (M + 1), χ k + χ ((M + 1 : ℕ) : ZMod (M + 2)) :=
    sum_range_succ _ _
  have hc : ∑ k ∈ Icc 1 M, χ k = -1 := by
    rw [sum_Icc_eq (fun k => χ k), h0]
    rw [hsplit, heven] at htot
    linear_combination htot
  have := congrArg Complex.re hc
  rw [Complex.re_sum] at this; simpa using this

/-- **ZL-15.** The ZL-12a hypothesis fails for every even nonprincipal character. -/
theorem not_nonneg_of_even (χ : DirichletCharacter ℂ N) (hN : 2 ≤ N) (hχ : χ ≠ 1)
    (heven : χ ((N - 1 : ℕ) : ZMod N) = 1) :
    ¬ ∀ n : ℕ, 0 ≤ ∑ k ∈ Icc 1 n, (χ k).re := fun h => by
  have := h (N - 2); rw [even_partial_sum χ hN hχ heven] at this; norm_num at this

/-- **ZL-15.** For `q = 1` and a prime `d ≡ 1 (mod 4)`, the twist `(·/d)` is even. -/
theorem twist_even (d : ℕ) [Fact d.Prime] (hd : d % 4 = 1) (ψ : DirichletCharacter ℂ 1) :
    ¬ ∀ n : ℕ, 0 ≤ ∑ k ∈ Icc 1 n, (quadTwist ψ d k).re := by
  have hd2 : d ≠ 2 := by omega
  have h5 : 2 ≤ 1 * d := by have := (Fact.out : d.Prime).two_le; omega
  refine not_nonneg_of_even (quadTwist ψ d) h5
    (quadTwist_ne_one (q := 1) d hd2 (Nat.coprime_one_left d) ψ) ?_
  have hch : ringChar (ZMod d) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [quadTwist_apply, level_one ψ,
    MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
  unfold chiK
  rw [show ((1 * d - 1 : ℕ) : ZMod d) = -1 by
      rw [one_mul, Nat.cast_sub (by omega), ZMod.natCast_self]; simp,
    quadraticChar_neg_one hch, ZMod.card, ZMod.χ₄_nat_one_mod_four hd]
  simp

end AegisOmega.EvenObstruction
