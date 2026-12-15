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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Pricing

/-!
# Residue cost comparison assumption

Used in extraction for both digit copies and the auxiliary prime.
-/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

/-- Integral tensors do not get more expensive under reduction.
In particular the pressure of the catalyst system in characteristic zero
can be bounded below after reduction. -/
@[expose] public def IsReduction {A R k : Type} [Field A] [CommRing R] [Field k]
    (P : Pricing R A) (ρ : R →+* k) (J : ColdPrice k) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → R),
    J.val L (ρ ∘ T) ≤ P.price.val L (P.map ∘ T)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
