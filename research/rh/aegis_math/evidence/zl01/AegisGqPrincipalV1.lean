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


import ZetaRealNegV1
import AegisGqContinuationV1
import AegisGqRealV1

/-!
# ZL-11: principal half of (hzero), and ZL-09 with fewer hypotheses (AEGIS-independent)

For the principal character, `entL 1 x = (x - 1) ∏_{p ∣ N} (1 - p^{-x}) ζ(x)`, and each
factor is nonzero for real `0 < x < 1` (`ζ(x) ≠ 0` there by `ZetaRealNegV1`). Together with
ZL-10 (`Im G_q(1) = 0`) this removes `hreal` and the principal-character part of `hzero`
from ZL-09. What remains open: `hlow`, and real zeros of non-principal `L(s, ψ)` and of the
twists `L(s, ψ (·/d))` in `(1 + β, 1)`. RH is not proved.
-/

namespace AegisOmega.GqAnalytic
open Complex DirichletCharacter MeasureTheory Set

/-- The completed principal `L`-function has no real zero in `(0, 1)`. -/
theorem entL_one_ofReal_ne_zero {N : ℕ} [NeZero N] {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    entL (1 : DirichletCharacter ℂ N) (x : ℂ) ≠ 0 := by
  have hx1 : (x : ℂ) ≠ 1 := by
    intro h; exact h1.ne (by exact_mod_cast h)
  unfold entL
  rw [if_pos rfl, LFunctionTrivChar₁, Function.update_of_ne hx1,
    LFunctionTrivChar_eq_mul_riemannZeta hx1]
  refine mul_ne_zero (sub_ne_zero.2 hx1) (mul_ne_zero ?_ ?_)
  · refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hlt : (p : ℝ) ^ (-x) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    have hc : (p : ℂ) ^ (-(x : ℂ)) = (((p : ℝ) ^ (-x) : ℝ) : ℂ) := by
      rw [ofReal_cpow (Nat.cast_nonneg p), ofReal_neg, ofReal_natCast]
    rw [hc, sub_ne_zero]
    intro h
    have := congrArg re h
    simp only [one_re, ofReal_re] at this
    linarith
  · exact AegisOmega.ZetaReal.riemannZeta_ofReal_ne_zero h0 h1

variable {q : ℕ} [NeZero q] (d : ℕ) [Fact d.Prime]

/-- **ZL-11.** ZL-09 without `hreal` (ZL-10) and without the principal character in `hzero`. -/
theorem continuation_of_lower_bound_v2 (hd2 : d ≠ 2) (hcop : q.Coprime d) {β C : ℝ}
    (hβ : -1 < β) (hβ1 : β < 1)
    (hlow : ∀ v : ℝ, 0 < v → -(C * Real.exp (β * v)) ≤ primeRem d q (Real.exp v))
    (hzero : ∀ x : ℝ, 1 + β < x → x < 1 →
      (∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 → entL ψ x ≠ 0) ∧
      ∀ ψ : DirichletCharacter ℂ q, entL (quadTwist ψ d) x ≠ 0) :
    (∀ σ : ℝ, β < σ → IntegrableOn (fun v => (primeRem d q (Real.exp v) +
        C * Real.exp (β * v)) * Real.exp (-(σ * v))) (Ioi 0)) ∧
    ∃ F : ℂ → ℂ, (∀ z : ℂ, β < z.re → AnalyticAt ℂ F z) ∧
      ∀ z : ℂ, 1 < z.re → F z = Gq d q (z + 1) / (z + 1) := by
  refine continuation_of_lower_bound d hd2 hcop hβ hβ1 hlow (Gq_one_im d hd2 hcop) ?_
  intro x hx hx1 ψ
  refine ⟨?_, (hzero x hx hx1).2 ψ⟩
  rcases eq_or_ne ψ 1 with rfl | hψ
  · exact entL_one_ofReal_ne_zero (by linarith) hx1
  · exact (hzero x hx hx1).1 ψ hψ

end AegisOmega.GqAnalytic
