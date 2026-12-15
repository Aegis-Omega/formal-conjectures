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
/- This file was copied from openai/math (lean/OAI) and was modified. -/
module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Rational
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain
public import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.CriticalStrip

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain
open scoped Classical

/-- Every number field has an entire pole-removed Dedekind zeta function,
nonzero at one, with all strip zeros on the critical line. -/
theorem dedekindZeta_criticalLine :
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) :=
  critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound

/-- The rational case implies the Riemann hypothesis in Mathlib's formulation. -/
theorem riemannHypothesis : _root_.RiemannHypothesis :=
  CriticalLine.riemannHypothesis dedekindZeta_criticalLine

/-- For every finite-order Hecke character, omitting any finite set of Euler
factors gives a continuation analytic in the strip with all strip zeros on
the critical line. -/
theorem exists_heckeLFunction :
  ∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K),
    ∃ D, HasHeckeEulerFactors χ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s) ∧ RegularOffCriticalLine L :=
  heckeCriticalStrip_of_criticalLine dedekindZeta_criticalLine

/-- For every finite-dimensional Artin representation, omitting any finite set of
Euler factors gives a continuation with all strip zeros and poles on the critical line. -/
theorem exists_artinLFunction :
  ∀ (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] [IsGalois K F]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(F/K) V),
    ∃ D, HasArtinEulerFactors ρ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      RegularOffCriticalLine L :=
  artinCriticalStrip_of_criticalLine dedekindZeta_criticalLine

end OAI.NumberTheory.ExtendedRiemannHypothesis
