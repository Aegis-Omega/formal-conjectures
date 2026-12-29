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
# ZL-14: periodic nonnegative partial sums; ZL-09 for `q = 2` needs only `hlow`

`partial_bounds` is a general lemma: an integer sequence with period `T`, zero sum over one period,
values `≤ 1` and nonnegative partial sums on the first period has all partial sums in `[0, T]`.
With ZL-12a this gives `L(x, 1₂ · (·/d)) ≠ 0` for real `x > 0` when the partial sums of
`k ↦ [k odd] (k/d)` over `k < 2d` are nonnegative (checked by `decide` for `d = 3, 11, 19`).
Every character mod 2 is principal (ZL-11), so `hzero` of ZL-09 holds for `q = 2` and these `d`.
For `q = 3` or `4` this positivity method cannot work: the two twists have opposite parity, and an
even real character `≠ 1` never has nonnegative partial sums (paper argument, not formalized
here). Fixed pairs `(2, d)` only; `hlow` remains open; RH is not proved.
-/

namespace AegisOmega.LevelTwo
open Complex DirichletCharacter MeasureTheory Set Finset
open AegisOmega.GqAnalytic AegisOmega.RealZeroFree

/-- Partial sums over `0 ≤ k ≤ n`. -/
def S (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), f k

lemma block {f : ℕ → ℤ} {T : ℕ} (hper : ∀ k, f (k + T) = f k)
    (hsum : ∑ k ∈ range T, f k = 0) (m : ℕ) : ∑ i ∈ range T, f (m + i) = 0 := by
  induction m with
  | zero => simpa using hsum
  | succ m ih =>
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    have h1 := sum_range_succ (fun i => f (m + i)) T
    have h2 := sum_range_succ' (fun i => f (m + i)) T
    simp only [add_zero, hper m] at h1 h2
    have : ∑ i ∈ range T, f (m + 1 + i) = ∑ i ∈ range T, f (m + (i + 1)) :=
      sum_congr rfl fun i _ => by rw [add_assoc, add_comm 1 i]
    linarith

lemma S_add {f : ℕ → ℤ} {T : ℕ} (hper : ∀ k, f (k + T) = f k)
    (hsum : ∑ k ∈ range T, f k = 0) (n : ℕ) : S f (n + T) = S f n := by
  unfold S
  rw [show n + T + 1 = (n + 1) + T by ring, sum_range_add, block hper hsum, add_zero]

lemma S_le {f : ℕ → ℤ} (hb : ∀ k, f k ≤ 1) (n : ℕ) : S f n ≤ n + 1 := by
  unfold S
  calc _ ≤ ∑ k ∈ range (n + 1), (1:ℤ) := sum_le_sum fun k _ => hb k
    _ = n + 1 := by simp

/-- **ZL-14.** Periodic sequences: nonnegative partial sums on one period propagate. -/
theorem partial_bounds {f : ℕ → ℤ} {T : ℕ} (hT : 0 < T) (hper : ∀ k, f (k + T) = f k)
    (hsum : ∑ k ∈ range T, f k = 0) (hb : ∀ k, f k ≤ 1) (hF : ∀ r < T, 0 ≤ S f r) (n : ℕ) :
    0 ≤ S f n ∧ S f n ≤ T := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < T
    · exact ⟨hF n hn, by have := S_le hb n; omega⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + T := ⟨n - T, by omega⟩
      rw [S_add hper hsum]; exact ih m (by omega)

lemma level_two (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  ext u
  have : u = 1 := by
    refine Units.ext ?_
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (u : ZMod 2) with h | h
    · exact absurd h u.ne_zero
    · rw [h, Units.val_one]
  simp [this]

variable (d : ℕ) [Fact d.Prime]

/-- The integer values of `1₂ · (·/d)`. -/
def f (k : ℕ) : ℤ := if k % 2 = 1 then chiK d k else 0

lemma twist_apply (ψ : DirichletCharacter ℂ 2) (k : ℕ) : quadTwist ψ d k = ((f d k : ℤ) : ℂ) := by
  rw [quadTwist_apply, level_two ψ, f]
  split_ifs with h
  · have hu : IsUnit ((k : ℕ) : ZMod 2) := by
      rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]; omega
    rw [MulChar.one_apply hu, one_mul]
  · have hu : ¬ IsUnit ((k : ℕ) : ZMod 2) := by
      rw [isUnit_iff_ne_zero, not_not, ZMod.natCast_eq_zero_iff]; omega
    rw [MulChar.map_nonunit _ hu, zero_mul, Int.cast_zero]

lemma f_per (k : ℕ) : f d (k + 2 * d) = f d k := by
  unfold f chiK
  rw [show (k + 2 * d) % 2 = k % 2 by omega, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
    mul_zero, add_zero]

lemma f_le (k : ℕ) : f d k ≤ 1 := by
  unfold f chiK; split_ifs
  · by_cases h0 : ((k : ℕ) : ZMod d) = 0
    · rw [h0, quadraticChar_zero]; norm_num
    · rcases quadraticChar_dichotomy h0 with h | h
      · rw [h]
      · rw [h]; norm_num
  · norm_num

lemma sum_Icc_eq_S (n : ℕ) : ∑ k ∈ Icc 1 n, f d k = S (f d) n := by
  have h0 : f d 0 = 0 := by simp [f]
  induction n with
  | zero => simp [S, h0]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih]; unfold S; rw [sum_range_succ (n := n + 1)]

/-- **ZL-14.** `L(x, ψ (·/d)) ≠ 0` for `ψ` mod 2 and real `x > 0`, under the finite check. -/
theorem entL_twist_ne_zero (hd2 : d ≠ 2) (hsum : ∑ k ∈ range (2 * d), f d k = 0)
    (hF : ∀ r < 2 * d, 0 ≤ S (f d) r) (ψ : DirichletCharacter ℂ 2) {x : ℝ} (hx : 0 < x) :
    entL (quadTwist ψ d) (x : ℂ) ≠ 0 := by
  have hcop : Nat.Coprime 2 d := (Nat.coprime_primes Nat.prime_two (Fact.out)).2 (Ne.symm hd2)
  have hne := quadTwist_ne_one (q := 2) d hd2 hcop ψ
  unfold entL; rw [if_neg hne]
  have hT : 0 < 2 * d := by have := (Fact.out : d.Prime).pos; omega
  have hb := partial_bounds hT (f_per d) hsum (f_le d) hF
  have hre : ∀ n : ℕ, ∑ k ∈ Icc 1 n, (quadTwist ψ d k).re = (S (f d) n : ℝ) := by
    intro n
    rw [← sum_Icc_eq_S]; push_cast
    exact sum_congr rfl fun k _ => by rw [twist_apply]; simp
  refine LFunction_ofReal_ne_zero hne (fun n => by rw [twist_apply]; simp) (B := 2 * d) ?_ ?_ hx
  · intro n; rw [hre]; exact_mod_cast (hb n).2
  · intro n; rw [hre]; exact_mod_cast (hb n).1

/-- **ZL-14.** ZL-09 for `q = 2`: only `hlow` remains, under the finite check on `d`. -/
theorem continuation_q2 (hd2 : d ≠ 2) (hsum : ∑ k ∈ range (2 * d), f d k = 0)
    (hF : ∀ r < 2 * d, 0 ≤ S (f d) r) {β C : ℝ} (hβ : -1 < β) (hβ1 : β < 1)
    (hlow : ∀ v : ℝ, 0 < v → -(C * Real.exp (β * v)) ≤ primeRem d 2 (Real.exp v)) :
    (∀ σ : ℝ, β < σ → IntegrableOn (fun v => (primeRem d 2 (Real.exp v) +
        C * Real.exp (β * v)) * Real.exp (-(σ * v))) (Ioi 0)) ∧
    ∃ F : ℂ → ℂ, (∀ z : ℂ, β < z.re → AnalyticAt ℂ F z) ∧
      ∀ z : ℂ, 1 < z.re → F z = Gq d 2 (z + 1) / (z + 1) :=
  continuation_of_lower_bound_v2 (q := 2) d hd2
    ((Nat.coprime_primes Nat.prime_two (Fact.out)).2 (Ne.symm hd2)) hβ hβ1 hlow
    fun x hx _ => ⟨fun ψ hψ => absurd (level_two ψ) hψ,
      fun ψ => entL_twist_ne_zero d hd2 hsum hF ψ (by linarith)⟩

instance fact3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
instance fact11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance fact19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩

theorem check_3 : ∑ k ∈ range (2 * 3), f 3 k = 0 ∧ ∀ r < 2 * 3, 0 ≤ S (f 3) r := by
  unfold S f chiK; decide
theorem check_11 : ∑ k ∈ range (2 * 11), f 11 k = 0 ∧ ∀ r < 2 * 11, 0 ≤ S (f 11) r := by
  unfold S f chiK; decide
theorem check_19 : ∑ k ∈ range (2 * 19), f 19 k = 0 ∧ ∀ r < 2 * 19, 0 ≤ S (f 19) r := by
  unfold S f chiK; decide

end AegisOmega.LevelTwo
