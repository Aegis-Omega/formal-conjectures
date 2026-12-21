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

import Mathlib

/-!
# AEGIS Ω: exact statement of the quadratic-character bridge (statement only)

This file contains **statements, not proofs**: each target is a `Prop`
definition. There is no `theorem`, no `sorry` and no axiom.

Object: a quadratic Dirichlet character `χ` mod `N` (`χ ≠ 1`, `χ² = 1`), the
twisted Chebyshev function `ψ(x, χ) = Σ_{0<n≤x} χ(n) Λ(n)` (real, because χ is
real-valued) and Mathlib's `DirichletCharacter.LFunction χ`, entire since
`χ ≠ 1`. There is no main term `x`, because `L(s, χ)` has no pole at `s = 1`.

The two signs are **not** symmetric:

* `QuadLowerBridge`: a lower bound `−C x^β ≤ ψ(x, χ)` should exclude *every*
  zero with `Re ρ > β`, real zeros included. At the largest real zero `ρ₀`,
  `L(b, s)` with `b = C n^β + ψ(n, χ) ≥ 0` would tend to `−∞` as `s ↓ ρ₀ + 1`,
  which a nonnegative series cannot do.
* `QuadUpperBridge`: an upper bound `ψ(x, χ) ≤ C x^β` cannot exclude a real
  zero: a Siegel zero `ρ₀` makes `ψ(x, χ) ≈ −x^{ρ₀}/ρ₀`, which is consistent
  with the bound. The exact target is weaker: every non-real zero with
  `Re ρ > β` lies on or left of some real zero `σ₀ ∈ [Re ρ, 1)`.

Both are OPEN here: neither is proved. The residue-class and smoothing bridges
are separate and are not stated here.
-/

namespace AegisOmega.QuadBridge
open Complex Filter Finset

/-- A quadratic Dirichlet character: nontrivial and of order two. -/
def IsQuadratic {N : ℕ} (χ : DirichletCharacter ℂ N) : Prop := χ ≠ 1 ∧ χ ^ 2 = 1

/-- The twisted Chebyshev function `ψ(x, χ) = Σ_{0<n≤x} χ(n) Λ(n)`. -/
noncomputable def psiChi {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, (χ n).re * ArithmeticFunction.vonMangoldt n

/-- **Lower-bound bridge (target).** `−C x^β ≤ ψ(x, χ)` for large `x`
excludes every zero of `L(s, χ)` with `Re s > β`. -/
def QuadLowerBridge : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), IsQuadratic χ →
  ∀ β : ℝ, 1/2 < β → β < 1 →
  (∃ C : ℝ, ∀ᶠ x : ℝ in atTop, -(C * x ^ β) ≤ psiChi χ x) →
  ∀ ρ : ℂ, β < ρ.re → DirichletCharacter.LFunction χ ρ ≠ 0

/-- **Upper-bound bridge (target).** `ψ(x, χ) ≤ C x^β` for large `x`: every
non-real zero with `Re ρ > β` has a real zero `σ₀` with `Re ρ ≤ σ₀ < 1`. -/
def QuadUpperBridge : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), IsQuadratic χ →
  ∀ β : ℝ, 1/2 < β → β < 1 →
  (∃ C : ℝ, ∀ᶠ x : ℝ in atTop, psiChi χ x ≤ C * x ^ β) →
  ∀ ρ : ℂ, β < ρ.re → ρ.im ≠ 0 → DirichletCharacter.LFunction χ ρ = 0 →
  ∃ σ₀ : ℝ, ρ.re ≤ σ₀ ∧ σ₀ < 1 ∧ DirichletCharacter.LFunction χ (σ₀ : ℂ) = 0

/-- Corollary shape of the upper bridge in the absence of real zeros. -/
def QuadUpperBridgeNoReal : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), IsQuadratic χ →
  ∀ β : ℝ, 1/2 < β → β < 1 →
  (∀ σ : ℝ, β < σ → σ < 1 → DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) →
  (∃ C : ℝ, ∀ᶠ x : ℝ in atTop, psiChi χ x ≤ C * x ^ β) →
  ∀ ρ : ℂ, β < ρ.re → DirichletCharacter.LFunction χ ρ ≠ 0

end AegisOmega.QuadBridge

-- Sanity checks: every name is well-typed against Mathlib.
#check @AegisOmega.QuadBridge.QuadLowerBridge
#check @AegisOmega.QuadBridge.QuadUpperBridge
#check @AegisOmega.QuadBridge.QuadUpperBridgeNoReal
#check @DirichletCharacter.LFunction_ne_zero_of_one_le_re
#check @DirichletCharacter.differentiable_LFunction
#check @DirichletCharacter.LSeries_twist_vonMangoldt_eq
#print axioms AegisOmega.QuadBridge.QuadLowerBridge
#print axioms AegisOmega.QuadBridge.QuadUpperBridge
