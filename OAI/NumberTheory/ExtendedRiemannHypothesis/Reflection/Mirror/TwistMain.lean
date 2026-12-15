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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistSpec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacitySpec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceLaws
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.CopyLaw
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistWire

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

theorem statement [PriceCorrespondence] (copy : CopyLaw) (cap : Capacity.ControlledVectors) :
    Statement := by
  intro K _ _ S hS p hp
  have : Nonempty ↥S := ⟨⟨0, hS.origin⟩⟩
  refine ⟨twistPrice p, ⟨twistPrice_laws p copy, ?_⟩, ?_⟩
  · exact wire_price copy cap hS p hp
  · intro A _ _ a b hb D _ _
    exact mirror_limit p copy a b hb D

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
