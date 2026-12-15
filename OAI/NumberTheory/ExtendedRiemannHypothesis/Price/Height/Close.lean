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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.HeightProfile
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Obstruction
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.TensorHeight

/-!
# Height input (unconditional)

Apply the height obstruction to obtain a cold price satisfying the height inequality.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence.Schanuel

public theorem exists_price : HeightInput := by
  intro K _ h
  obtain ⟨H, ho, ht⟩ := exists_of_heightObstruction heightObstruction K h
  exact ⟨H, archOnly_height ho, ht⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
