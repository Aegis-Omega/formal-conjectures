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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.API
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Cost
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.ComparisonMain

/-! # Radial probe rules -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

/-- Radial probes for finite tensors, given the upstream finite-read and
mask laws. See `Reflection.Probes.API` for the statement. -/
public theorem rulebook [FiniteRead] [Mask.Law] : Rulebook := by
  intro q hq J E hE hne T
  obtain ⟨D, hD⟩ := exists_tariff J T
  exact D.extend hD

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
