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
# ZL-12b: `L(s, (·/7))` has no real zero in `s > 0`; ZL-09 for `q = 1, d = 7` needs only `hlow`

The partial sums of `(k/7)` over `k = 1, …, n` are `1, 2, 1, 2, 1, 0` and repeat with period 7,
so they lie in `[0, 2]`. ZL-12a gives `L(x, (·/7)) ≠ 0` for all real `x > 0`. For `q = 1` the
only character is principal, handled by ZL-11, so hypothesis `hzero` of ZL-09 holds outright
and `continuation_q1_d7` needs only `hlow`. This is one fixed pair `(q, d)`; it says nothing
about general `q` or `d`, and RH is not proved.
-/

namespace AegisOmega.ChiMinus7
open Complex DirichletCharacter MeasureTheory Set
open AegisOmega.GqAnalytic AegisOmega.RealZeroFree

instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The integer symbol `(k/7)`. -/
def c (k : ℕ) : ℤ := chiK 7 k

lemma c_add7 (k : ℕ) : c (k + 7) = c k := by
  unfold c; rw [Nat.cast_add, ZMod.natCast_self, add_zero]

lemma c_vals : c 0 = 0 ∧ c 1 = 1 ∧ c 2 = 1 ∧ c 3 = -1 ∧ c 4 = 1 ∧ c 5 = -1 ∧ c 6 = -1 := by
  unfold c chiK; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

lemma block (m : ℕ) : c m + c (m+1) + c (m+2) + c (m+3) + c (m+4) + c (m+5) + c (m+6) = 0 := by
  induction m with
  | zero => obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := c_vals; simp [h0, h1, h2, h3, h4, h5, h6]
  | succ m ih =>
    have h7 := c_add7 m
    simp only [show m + 1 + 1 = m + 2 by ring, show m + 1 + 2 = m + 3 by ring,
      show m + 1 + 3 = m + 4 by ring, show m + 1 + 4 = m + 5 by ring,
      show m + 1 + 5 = m + 6 by ring, show m + 1 + 6 = m + 7 by ring, h7]
    linarith

/-- Partial sums `P n = ∑_{k=1}^{n} (k/7)`. -/
def P (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, c k

lemma P_succ (n : ℕ) : P (n + 1) = P n + c (n + 1) := by
  unfold P; rw [Finset.sum_Icc_succ_top (by omega)]

lemma P_add7 (n : ℕ) : P (n + 7) = P n := by
  have hb := block (n + 1)
  rw [show n + 7 = n + 6 + 1 from rfl, P_succ, show n + 6 = n + 5 + 1 from rfl, P_succ,
    show n + 5 = n + 4 + 1 from rfl, P_succ, show n + 4 = n + 3 + 1 from rfl, P_succ,
    show n + 3 = n + 2 + 1 from rfl, P_succ, show n + 2 = n + 1 + 1 from rfl, P_succ, P_succ]
  simp only [show n + 1 + 1 = n + 2 by ring, show n + 1 + 2 = n + 3 by ring,
    show n + 1 + 3 = n + 4 by ring, show n + 1 + 4 = n + 5 by ring,
    show n + 1 + 5 = n + 6 by ring, show n + 1 + 6 = n + 7 by ring] at hb ⊢
  linarith

lemma P_bounds (n : ℕ) : 0 ≤ P n ∧ P n ≤ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 7
    · obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := c_vals
      interval_cases n <;> simp [P, Finset.sum_Icc_succ_top, h1, h2, h3, h4, h5, h6]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      rw [P_add7]; exact ih m (by omega)

/-- The character `ψ (·/7)` at level `1 · 7`, with `ψ` the unique character mod 1. -/
lemma twist_apply (ψ : DirichletCharacter ℂ 1) (k : ℕ) :
    quadTwist ψ 7 k = ((c k : ℤ) : ℂ) := by
  rw [quadTwist_apply, level_one ψ, MulChar.one_apply (isUnit_of_subsingleton _), one_mul]; rfl

/-- **ZL-12b.** `L(x, ψ (·/7)) ≠ 0` for every real `x > 0`. -/
theorem entL_twist7_ne_zero (ψ : DirichletCharacter ℂ 1) {x : ℝ} (hx : 0 < x) :
    entL (quadTwist ψ 7) (x : ℂ) ≠ 0 := by
  have hne := quadTwist_ne_one (q := 1) 7 (by norm_num) (Nat.coprime_one_left 7) ψ
  unfold entL; rw [if_neg hne]
  have hre : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (quadTwist ψ 7 k).re = (P n : ℝ) := by
    intro n; simp only [twist_apply, Complex.intCast_re, P]; push_cast; rfl
  refine LFunction_ofReal_ne_zero hne (fun n => by rw [twist_apply]; simp) (B := 2) ?_ ?_ hx
  · intro n; rw [hre]; exact_mod_cast (P_bounds n).2
  · intro n; rw [hre]; exact_mod_cast (P_bounds n).1

/-- **ZL-12b.** ZL-09 for `q = 1`, `d = 7`: only the one-sided bound `hlow` remains. -/
theorem continuation_q1_d7 {β C : ℝ} (hβ : -1 < β) (hβ1 : β < 1)
    (hlow : ∀ v : ℝ, 0 < v → -(C * Real.exp (β * v)) ≤ primeRem 7 1 (Real.exp v)) :
    (∀ σ : ℝ, β < σ → IntegrableOn (fun v => (primeRem 7 1 (Real.exp v) +
        C * Real.exp (β * v)) * Real.exp (-(σ * v))) (Ioi 0)) ∧
    ∃ F : ℂ → ℂ, (∀ z : ℂ, β < z.re → AnalyticAt ℂ F z) ∧
      ∀ z : ℂ, 1 < z.re → F z = Gq 7 1 (z + 1) / (z + 1) :=
  continuation_of_lower_bound_v2 (q := 1) 7 (by norm_num) (Nat.coprime_one_left 7) hβ hβ1 hlow
    fun x hx _ => ⟨fun ψ hψ => absurd (level_one ψ) hψ,
      fun ψ => entL_twist7_ne_zero ψ (by linarith)⟩

end AegisOmega.ChiMinus7
