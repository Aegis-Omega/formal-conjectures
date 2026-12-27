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

/-
AEGIS (ZL lane), Mathlib only, no grh-lean import. Module port of
research/rh/aegis_math/evidence/zl01/AegisGqAnalyticV1.lean (ZL-07): header and imports only.
-/

module

public import Mathlib

@[expose] public section

/-!
# AEGIS Ω: analyticity of `G_q(s)/s` on `Re s ≥ 1`

Mathlib only. The definitions below are AEGIS's own, built directly on Mathlib's
`DirichletCharacter.LFunction`, `LFunctionTrivChar₁` and `quadraticChar`:

* `entL χ` is `L(s, χ)` for `χ ≠ 1` and the entire `(s − 1) L(s, 1)` for `χ = 1`;
* `quadTwist ψ d` is `ψ · (·/d)` at level `q d`;
* `Gq d q s = (∑_ψ (L'/L(s, ψ (·/d)) − L'/L(s, ψ)) − 1) / φ(q)`, with the logarithmic
  derivatives taken of `entL`, so the pole of the trivial character is multiplied away.

Theorem: `Gq d q` and `s ↦ Gq d q s / s` are analytic at every `s` with `1 ≤ Re s`.
The only arithmetic input is Mathlib's `LFunction_ne_zero_of_one_le_re`.
-/

namespace AegisOmega.GqAnalytic
open Complex DirichletCharacter
noncomputable section

variable {N : ℕ} [NeZero N]

/-- `L(s, χ)` for `χ ≠ 1`; the entire `(s − 1) L(s, 1)` for `χ = 1`. -/
def entL (χ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  if χ = 1 then LFunctionTrivChar₁ N else LFunction χ

lemma entL_diff (χ : DirichletCharacter ℂ N) : Differentiable ℂ (entL χ) := by
  unfold entL
  split_ifs with h
  · exact differentiable_LFunctionTrivChar₁ N
  · exact differentiable_LFunction h

lemma entL_ne_zero (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 ≤ s.re) : entL χ s ≠ 0 := by
  unfold entL
  split_ifs with hχ
  · obtain rfl | hs1 := eq_or_ne s 1
    · exact LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [LFunctionTrivChar₁, Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.2 hs1) (LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs)
  · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

lemma analyticAt_logDeriv_entL (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (logDeriv (entL χ)) s := by
  have hf : AnalyticAt ℂ (entL χ) s := (entL_diff χ).analyticAt s
  have hd : AnalyticAt ℂ (deriv (entL χ)) s := hf.deriv
  have : logDeriv (entL χ) = fun z => deriv (entL χ) z / entL χ z := by
    funext z; rfl
  rw [this]
  exact hd.div hf (entL_ne_zero χ hs)

/-- The Legendre symbol `(·/d)` as an integer-valued character modulo a prime `d`. -/
def chiK (d : ℕ) [Fact d.Prime] : DirichletCharacter ℤ d := quadraticChar (ZMod d)

instance (q d : ℕ) [NeZero q] [Fact d.Prime] : NeZero (q * d) :=
  ⟨mul_ne_zero (NeZero.ne q) (Fact.out : d.Prime).ne_zero⟩

/-- `ψ · (·/d)` as a character modulo `q d`. -/
def quadTwist {q : ℕ} (ψ : DirichletCharacter ℂ q) (d : ℕ) [Fact d.Prime] :
    DirichletCharacter ℂ (q * d) :=
  ψ.changeLevel ⟨d, rfl⟩ * .changeLevel (by simp) ((chiK d).ringHomComp (algebraMap ℤ ℂ))

/-- `G_q(s) = (∑_ψ (L'/L(s, ψ (·/d)) − L'/L(s, ψ)) − 1) / φ(q)`. -/
def Gq (d q : ℕ) [Fact d.Prime] [NeZero q] (s : ℂ) : ℂ :=
  (∑ ψ : DirichletCharacter ℂ q,
    (logDeriv (entL (quadTwist ψ d)) s - logDeriv (entL ψ) s) - 1) / (Nat.totient q : ℂ)

theorem analyticAt_Gq (d q : ℕ) [Fact d.Prime] [NeZero q] {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (Gq d q) s := by
  have hsum : AnalyticAt ℂ (fun z => ∑ ψ : DirichletCharacter ℂ q,
      (logDeriv (entL (quadTwist ψ d)) z - logDeriv (entL ψ) z)) s := by
    have := Finset.analyticAt_fun_sum (Finset.univ : Finset (DirichletCharacter ℂ q))
      (f := fun ψ z => logDeriv (entL (quadTwist ψ d)) z - logDeriv (entL ψ) z)
      (fun ψ _ => (analyticAt_logDeriv_entL _ hs).sub (analyticAt_logDeriv_entL ψ hs))
    simpa using this
  exact (hsum.sub analyticAt_const).div_const

/-- **`G_q(s)/s` is analytic on `Re s ≥ 1`.** -/
theorem analyticAt_Gq_div (d q : ℕ) [Fact d.Prime] [NeZero q] {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (fun z => Gq d q z / z) s := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h, zero_re] at hs; linarith
  exact (analyticAt_Gq d q hs).div analyticAt_id hs0

end
end AegisOmega.GqAnalytic

#print axioms AegisOmega.GqAnalytic.analyticAt_Gq_div
