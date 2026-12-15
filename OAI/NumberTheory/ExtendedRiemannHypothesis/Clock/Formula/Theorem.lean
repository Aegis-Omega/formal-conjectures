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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.API
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Template
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Assemble

/-!
# The clock correction formula

Combine the algebraic construction of the correction template with its efficient realization.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- Existence of the correction formula (one job at the formal level). -/
public theorem formulaThm : FormulaThm :=
  Formula.of_template (@Window.hasTemplate)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
