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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Modular

/-!
# Sizes and dilation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

/-- Scale and normalization. -/
class ScalingLaws : Prop where
  nonneg {K S : Type} [Field K] (p : Rates K S) (x) : 0 ≤ p x
  zero {K S : Type} [Field K] (p : Rates K S) : p 0 = 0
  mul {K S : Type} [Field K] (p : Rates K S) (x y : Obj K S)
    (_ : x ≠ 0) (_ : y ≠ 0) : p (x*y) = p x + p y
  res {K S : Type} [Field K] (p : Rates K S) (x y : Obj K S)
    (_ : x.Res y) : p y ≤ p x
  pure {K S X : Type} [Field K] (p : Rates K S) [Finite X]
    (L : Layout S X) (t : X → K) (_ : L.Pure t) :
    p (Raw.of L t).obj = 0

  scale {K S : Type} [Field K] [Finite S] [Nonempty S]
    (φ : Point K S) (a : ℝ) (_ : 0 ≤ a) :
    ∃ p : Rates K S, (∀ x, p x = a * Real.logb 2 (φ x)) ∧ p.width id = a ∧
      (φ.Modular → IsModRates p)
  normalize {K S I : Type} [Field K] [Finite I] [Nonempty I]
    (p : Rates K S) (f : I → S) :
    (p.width f = 0 ∧ ∀ x, p (Obj.map f x) = 0) ∨
    (0 < p.width f ∧ ∃ φ : Point K I,
      (∀ x, p (Obj.map f x) = p.width f * Real.logb 2 (φ x)) ∧
      (IsModRates p → φ.Modular))

open Filter Topology

structure Grow {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Rates K E) : Prop where
  translate (v : E) (x : Obj K E) : p (Obj.map (· + v) x) = p x
  mono (x : Obj K E) :
    MonotoneOn (fun r : ℝ => p (Obj.map (r • ·) x) / r) (Set.Ioi 0)
  limit :
    ∃ q : Rates K E,
      q.d = dist ∧ ConeRates (q : Obj K E → ℝ) ∧
      (∀ x, p x ≤ q x) ∧
      (∀ x, Tendsto (fun r : ℝ => p (Obj.map (r • ·) x) / r) atTop (𝓝 (q x))) ∧
      (∀ x (r : ℝ), 0 < r → p (Obj.map (r • ·) x) / r ≤ q x) ∧
      (∀ {I : Type} (x y : Obj K I),
        (∀ f : I → E, p (Obj.map f x) ≤ p (Obj.map f y)) →
        ∀ f : I → E, q (Obj.map f x) ≤ q (Obj.map f y)) ∧
      (IsModRates p → IsModRates q)

def FlatDilation : Prop :=
  ∀ {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Rates K E), p.d = dist → Grow p

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
