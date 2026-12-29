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


import AegisRealZeroFreeV1
import AegisGqPrincipalV1

/-!
# ZL-13: Fekete-type primes — ZL-09 for `q = 1` needs only `hlow` (AEGIS-independent)

Let `d` be an odd prime such that the partial sums `∑_{k ≤ r} (k/d)` are `≥ 0` for `r < d` (a
finite condition, checked by `decide` for a given `d`). Since `(·/d)` sums to `0` over a period
(Mathlib `quadraticChar_sum_zero`), the partial sums are `d`-periodic, hence `≥ 0` and `< d`
for all `n`. ZL-12a then gives `L(x, (·/d)) ≠ 0` for every real `x > 0`, and for `q = 1`
hypothesis `hzero` of ZL-09 holds outright. Instances: `d = 7, 23, 31`. Numerically
114 of the 164 primes `d ≡ 7 (mod 8)` below 5000 satisfy the condition (127 is the first that
does not). This covers fixed pairs `(1, d)` only; RH is not proved.
-/

namespace AegisOmega.Fekete
open Complex DirichletCharacter MeasureTheory Set Finset
open AegisOmega.GqAnalytic AegisOmega.RealZeroFree

variable (d : ℕ) [Fact d.Prime]

/-- The integer symbol `(k/d)`. -/
def c (k : ℕ) : ℤ := chiK d k

/-- Partial sums over `0 ≤ k ≤ n` (the `k = 0` term is `0`). -/
def P (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), c d k

lemma c_zero : c d 0 = 0 := by
  unfold c chiK; rw [Nat.cast_zero]; exact quadraticChar_zero

lemma block (hd2 : d ≠ 2) (m : ℕ) : ∑ i ∈ range d, c d (m + i) = 0 := by
  have hd0 : 0 < d := (Fact.out : d.Prime).pos
  have hbij : Function.Bijective (fun i : Fin d => ((m + i : ℕ) : ZMod d)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => ?_, by simp⟩
    simp only [Nat.cast_add, add_right_inj] at h
    exact Fin.ext (by
      have := (ZMod.natCast_eq_natCast_iff' i j d).1 h
      rwa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this)
  rw [← Fin.sum_univ_eq_sum_range (fun i => c d (m + i))]
  unfold c chiK
  rw [Fintype.sum_bijective _ hbij (fun i : Fin d => quadraticChar (ZMod d) ((m + i : ℕ) : ZMod d))
    (fun a => quadraticChar (ZMod d) a) (fun _ => rfl)]
  exact quadraticChar_sum_zero (by rwa [ZMod.ringChar_zmod_n])

lemma P_add (hd2 : d ≠ 2) (n : ℕ) : P d (n + d) = P d n := by
  unfold P
  rw [show n + d + 1 = (n + 1) + d by ring, sum_range_add, block d hd2, add_zero]

lemma P_mod (hd2 : d ≠ 2) (n : ℕ) : P d n = P d (n % d) := by
  have hd0 : 0 < d := (Fact.out : d.Prime).pos
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < d
    · rw [Nat.mod_eq_of_lt hn]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + d := ⟨n - d, by omega⟩
      rw [P_add d hd2, Nat.add_mod_right]; exact ih m (by omega)

lemma P_le (n : ℕ) : P d n ≤ n := by
  unfold P
  rw [sum_range_succ']
  have h1 : ∀ i ∈ range n, c d (i + 1) ≤ 1 := by
    intro i _; unfold c chiK
    by_cases h0 : ((i + 1 : ℕ) : ZMod d) = 0
    · rw [h0, quadraticChar_zero]; norm_num
    · rcases quadraticChar_dichotomy h0 with h | h
      · rw [h]
      · rw [h]; norm_num
  calc _ ≤ ∑ i ∈ range n, (1:ℤ) + 0 := by
        rw [c_zero]; exact add_le_add (sum_le_sum h1) le_rfl
    _ = n := by simp

lemma sum_Icc_eq_P (n : ℕ) : ∑ k ∈ Icc 1 n, c d k = P d n := by
  induction n with
  | zero => simp [P, c_zero]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih]; unfold P; rw [sum_range_succ (n := n + 1)]

lemma twist_apply (ψ : DirichletCharacter ℂ 1) (k : ℕ) :
    quadTwist ψ d k = ((c d k : ℤ) : ℂ) := by
  rw [quadTwist_apply, level_one ψ, MulChar.one_apply (isUnit_of_subsingleton _), one_mul]; rfl

/-- **ZL-13.** Fekete-type `d`: `L(x, ψ (·/d)) ≠ 0` for every real `x > 0`. -/
theorem entL_twist_ne_zero (hd2 : d ≠ 2) (hF : ∀ r < d, 0 ≤ P d r)
    (ψ : DirichletCharacter ℂ 1) {x : ℝ} (hx : 0 < x) :
    entL (quadTwist ψ d) (x : ℂ) ≠ 0 := by
  have hne := quadTwist_ne_one (q := 1) d hd2 (Nat.coprime_one_left d) ψ
  unfold entL; rw [if_neg hne]
  have hd0 : 0 < d := (Fact.out : d.Prime).pos
  have hre : ∀ n : ℕ, ∑ k ∈ Icc 1 n, (quadTwist ψ d k).re = (P d n : ℝ) := by
    intro n
    rw [← sum_Icc_eq_P]; push_cast
    exact sum_congr rfl fun k _ => by rw [twist_apply]; simp
  refine LFunction_ofReal_ne_zero hne (fun n => by rw [twist_apply]; simp) (B := d) ?_ ?_ hx
  · intro n; rw [hre, P_mod d hd2]
    have := P_le d (n % d); have := Nat.mod_lt n hd0
    exact_mod_cast (show P d (n % d) ≤ d by omega)
  · intro n; rw [hre, P_mod d hd2]; exact_mod_cast hF _ (Nat.mod_lt n hd0)

/-- **ZL-13.** ZL-09 for `q = 1` and a Fekete-type `d`: only `hlow` remains. -/
theorem continuation_q1 (hd2 : d ≠ 2) (hF : ∀ r < d, 0 ≤ P d r) {β C : ℝ}
    (hβ : -1 < β) (hβ1 : β < 1)
    (hlow : ∀ v : ℝ, 0 < v → -(C * Real.exp (β * v)) ≤ primeRem d 1 (Real.exp v)) :
    (∀ σ : ℝ, β < σ → IntegrableOn (fun v => (primeRem d 1 (Real.exp v) +
        C * Real.exp (β * v)) * Real.exp (-(σ * v))) (Ioi 0)) ∧
    ∃ F : ℂ → ℂ, (∀ z : ℂ, β < z.re → AnalyticAt ℂ F z) ∧
      ∀ z : ℂ, 1 < z.re → F z = Gq d 1 (z + 1) / (z + 1) :=
  continuation_of_lower_bound_v2 (q := 1) d hd2 (Nat.coprime_one_left d) hβ hβ1 hlow
    fun x hx _ => ⟨fun ψ hψ => absurd (level_one ψ) hψ,
      fun ψ => entL_twist_ne_zero d hd2 hF ψ (by linarith)⟩

instance fact23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩
instance fact31 : Fact (Nat.Prime 31) := ⟨by norm_num⟩

/-- The finite Fekete condition for `d = 23`, by kernel `decide`. -/
theorem fekete_23 : ∀ r < 23, 0 ≤ P 23 r := by unfold P c chiK; decide

/-- The finite Fekete condition for `d = 31`, by kernel `decide`. -/
theorem fekete_31 : ∀ r < 31, 0 ≤ P 31 r := by unfold P c chiK; decide

theorem continuation_q1_d23 {β C : ℝ} (hβ : -1 < β) (hβ1 : β < 1)
    (hlow : ∀ v : ℝ, 0 < v → -(C * Real.exp (β * v)) ≤ primeRem 23 1 (Real.exp v)) :
    (∀ σ : ℝ, β < σ → IntegrableOn (fun v => (primeRem 23 1 (Real.exp v) +
        C * Real.exp (β * v)) * Real.exp (-(σ * v))) (Ioi 0)) ∧
    ∃ F : ℂ → ℂ, (∀ z : ℂ, β < z.re → AnalyticAt ℂ F z) ∧
      ∀ z : ℂ, 1 < z.re → F z = Gq 23 1 (z + 1) / (z + 1) :=
  continuation_q1 23 (by norm_num) fekete_23 hβ hβ1 hlow

theorem continuation_q1_d31 {β C : ℝ} (hβ : -1 < β) (hβ1 : β < 1)
    (hlow : ∀ v : ℝ, 0 < v → -(C * Real.exp (β * v)) ≤ primeRem 31 1 (Real.exp v)) :
    (∀ σ : ℝ, β < σ → IntegrableOn (fun v => (primeRem 31 1 (Real.exp v) +
        C * Real.exp (β * v)) * Real.exp (-(σ * v))) (Ioi 0)) ∧
    ∃ F : ℂ → ℂ, (∀ z : ℂ, β < z.re → AnalyticAt ℂ F z) ∧
      ∀ z : ℂ, 1 < z.re → F z = Gq 31 1 (z + 1) / (z + 1) :=
  continuation_q1 31 (by norm_num) fekete_31 hβ hβ1 hlow

end AegisOmega.Fekete
