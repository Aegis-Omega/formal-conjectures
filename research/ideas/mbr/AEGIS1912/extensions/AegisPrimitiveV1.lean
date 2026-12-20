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
import AegisDenseComparisonV1
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
The definition and theorem header below come from the Formal Conjectures
Authors, FormalConjectures/Millennium/RiemannHypothesis.lean, lines 74–77 and
83–86, blob 5b1dcd5c46ab4a5f449d7d4a5c5ddce7c89c3542. We use a separate
namespace. No theorem from that source is imported. The boundary argument
uses the functional equation in Mathlib and nonvanishing at Re(s) ≥ 1.
-/

open Complex DirichletCharacter
open scoped Classical
noncomputable section
namespace AegisOmega.Primitive

def trivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * (n + 1) | (n : ℕ) } else
    if χ.Odd then { -2 * n - 1 | (n : ℕ) } else
      { - 2 * n | (n : ℕ) }

private theorem gamma_ne {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : χ.LFunction s = 0) (ht : s ∉ Int.cast '' trivialZeros χ) :
    gammaFactor χ s ≠ 0 := by
  intro hγ
  by_cases hq : q = 1
  · subst q
    have hχ : χ.Even := by
      unfold DirichletCharacter.Even
      rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one]
    rw [hχ.gammaFactor_def] at hγ
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hγ
    cases n with
    | zero =>
      have : s = 0 := by simpa using hn
      rw [LFunction_modOne_eq, this, riemannZeta_zero] at hs
      norm_num at hs
    | succ n =>
      apply ht
      unfold trivialZeros
      rw [if_pos rfl]
      refine ⟨_, ⟨n, rfl⟩, ?_⟩
      rw [hn]
      push_cast
      ring
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def] at hγ
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hγ
    apply ht
    unfold trivialZeros
    rw [if_neg hq, if_neg h.not_odd]
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    rw [hn]
    push_cast
    ring
  · rw [h.gammaFactor_def] at hγ
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hγ
    apply ht
    unfold trivialZeros
    rw [if_neg hq, if_pos h]
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    rw [eq_sub_of_add_eq hn]
    push_cast
    ring

theorem generalized_riemann_hypothesis (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (s : ℂ) (hs : χ.LFunction s = 0)
    (hs_nontrivial : s ∉ Int.cast '' trivialZeros χ) :
    s.re = 1 / 2 := by
  have hnon (hq : q ≠ 1) : χ ≠ 1 := by
    intro h
    exact hq (((isPrimitive_def χ).mp hχ).symm.trans (by rw [h,conductor_one]))
  have ht : s.re < 1 := by
    by_contra! h
    apply LFunction_ne_zero_of_one_le_re χ _ h hs
    by_cases hq : q = 1
    · subst q
      right
      intro h1
      rw [LFunction_modOne_eq,h1] at hs
      exact riemannZeta_one_ne_zero hs
    exact Or.inl (hnon hq)
  apply AegisOmega.dirichlet_strip χ _ ht hs
  by_contra! hz
  have hzq : s ≠ 0 ∨ q ≠ 1 := by
    by_cases hq : q = 1
    · subst q
      left
      intro h0
      rw [LFunction_modOne_eq,h0,riemannZeta_zero] at hs
      norm_num at hs
    exact Or.inr hq
  have hc : completedLFunction χ s = 0 := by
    rw [LFunction_eq_completed_div_gammaFactor χ s hzq] at hs
    exact (div_eq_zero_iff.1 hs).resolve_right (gamma_ne χ s
      ((LFunction_eq_completed_div_gammaFactor χ s hzq).trans hs) hs_nontrivial)
  have hi : (χ⁻¹).IsPrimitive := by rwa [isPrimitive_def, conductor_inv, ← isPrimitive_def]
  have hL : (χ⁻¹).LFunction (1 - s) = 0 := by
    rw [LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s)
      (.inl (by intro e; have he := sub_eq_zero.mp e; rw [← he,one_re] at ht; exact (lt_irrefl _ ht))),
      hi.completedLFunction_one_sub, inv_inv, hc, mul_zero, zero_div]
  exact LFunction_ne_zero_of_one_le_re χ⁻¹
    (hzq.elim (fun he => Or.inr (by simpa using he))
      (fun hq => Or.inl (inv_ne_one.mpr (hnon hq))))
    (by rw [sub_re,one_re]; linarith) hL

#print axioms gamma_ne
#print axioms generalized_riemann_hypothesis
end AegisOmega.Primitive
